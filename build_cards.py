#!/usr/bin/env python3
"""Build the singles (cards) catalog for the FairBid app from TCGCSV.

Source: https://tcgcsv.com (free daily mirror of TCGplayer data, no
key/account). English Pokemon = category 3. A product counts as a card
when its extendedData carries a collector "Number" (sealed products do
not). One output row per (product, price subtype): Normal / Holofoil /
Reverse Holofoil / 1st Edition etc. each get their own market price.
TCGCSV has NO per-condition prices (no SKU data), so each row carries a
single market price -- the NM/LP/PSA grid needs a licensed source later
(see ../CARDS-PHASE-PLAN.md).

Usage guidelines (from https://tcgcsv.com/docs - be a good neighbor):
  - Run at most once a day; TCGCSV rebuilds once daily ~20:00 UTC.
  - Check last-updated.txt first; skip if unchanged.
  - Send a custom User-Agent; sleep 100ms between requests.
  - Never call TCGCSV from the user-facing app; the app reads the
    static cards.json.gz this script produces instead.

Downloads are cached under .cache/cards/<price_date>/ so re-runs on the
same day (and format tweaks) do not re-hit TCGCSV. Use --force to
refetch anyway.

Output (compact columnar JSON, gzipped twin for the app/repo):
  {
    "price_date": "2026-12-11",
    "source": "...",
    "card_count": N,          # rows (product x subtype)
    "product_count": M,       # distinct card products
    "sets":     [[groupId, name, abbreviation, publishedOn], ...],
    "rarities": ["Common", ...],
    "variants": ["Normal", "Holofoil", ...],
    "attacks":  ["Shred|Rampaging Thunder", ...],  # interned combos
    "cards":    [[id, name, setIdx, number, rarityIdx, variantIdx,
                  marketCentsOrNull, hpOrNull, attackComboIdx], ...]
  }
Columns 7-8 (v1.4.2): HP + attack/ability names from extendedData
(present on ~81% of card products; null/-1 when TCGCSV lacks them).
Overlay raw-front matching corroborates name reads with the HP and
attack text printed on the card. Appended columns only, so older
parsers (Dart/web index access) ignore them safely.
Card image URL is derivable from id (TCGplayer CDN), not stored:
  https://tcgplayer-cdn.tcgplayer.com/product/{id}_200w.jpg

Price quarantine (Dec 28, 2026, Lugia Aquapolis 149/147): TCGplayer's
market price for an illiquid vintage card can be reset overnight by a
single misclassified sale (a $120 reprint sale under the $4,500
original). A row whose previously published price was >= $50 and whose
new market price is < 10% of that previous price, or > 10x it, is
published with a null price instead (honest "no price" -> MARKET/NM
dash) and logged as a QUARANTINE line in the run output. The previous
catalog is the file already at --out before this run overwrites it
(the GitHub Actions checkout holds yesterday's published cards.json /
cards-jp.json, so the daily workflow needs no extra step or file);
--previous overrides that path for dry runs. First run / no previous
file / new product / previous price null or < $50: price passes
through unchanged.

Publishing null would make tomorrow's "previous" null and let the
contaminated price straight back in, so quarantine state (last trusted
price per row) is carried in a top-level "quarantined" list that app /
web / jp-map parsers ignore (they read fields by name):
  [[productId, variant, lastTrustedCents, firstQuarantinedDate,
    lastSeenCents, observations, lastPriceDate], ...]
While quarantined, a price back inside the 10%..10x band of the last
trusted price publishes immediately and clears the state. A price
still outside the band stays null for QUARANTINE_HOLD_OBSERVATIONS
daily observations; the next consecutive observation at that level is
accepted as the new baseline (a genuine >90% crash dashes for a week,
then publishes -- a dash is honest, a contaminated price is not).
Same-day re-runs do not advance the observation count.

Seeded quarantine (Dec 28, 2026, Paul-approved): three rows were
already contaminated before the guard existed, so yesterday's
published price cannot catch them. SEEDED_QUARANTINE below carries
their last trusted prices (Lugia Aquapolis 149/147 $4,500, Scizor ex
EX Unseen Forces 108/115 $299.95, Pikachu (Korean) PW 3 $74.99); on
first priced encounter each is treated exactly like a fresh
quarantine against that trusted price -- dash now, recovery inside
the 10%..10x band releases immediately, otherwise held 7 daily
observations and the 8th accepts the new baseline. A seed is
consumed once (recorded in the catalog's
"quarantine_seeds_consumed" list, ignored by parsers) so it never
re-arms after expiry or recovery; no fake price is ever published.

Market-vs-low guard (Dec 28, 2026, Paul-approved): stable
contamination (Mew ex EX Legend Maker 88/92, confirmed by Paul as
the long-standing "$1.20 expensive card": market $1.45, low
$969.69) never crashes, so no previous-price rule catches it. A row
whose market price is <= $5 while its cheapest listing (lowPrice)
is >= $50 and market is < 2% of low publishes null. This guard
re-evaluates every run with no expiry: it dashes while the low
listing refutes the market and releases the first day the condition
no longer holds (market > $5, market >= 2% of low, or low < $50 /
absent). The $5 absolute cap keeps aspirational-low false positives
(Charizard 1st Edition market $500 vs $100,000 low) out of scope.
Guard order: market-vs-low first (it is the live signal), then
carried quarantine state, then seeded, then previous-price; a
market-vs-low hold also creates/carries quarantine state when a
trusted baseline exists, so the row cannot slip back in the day the
low listing disappears.

Usage:
    python3 build_cards.py [--force] [--out cards.json]
                           [--previous cards.json]

Exit code 0 on success (even if unchanged), 1 on failure.
"""

import argparse
import gzip
import json
import math
import os
import re
import sys
import time
import urllib.request
from datetime import datetime, timezone

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_OUT = os.path.join(SCRIPT_DIR, "cards.json")
CACHE_ROOT = os.path.join(SCRIPT_DIR, ".cache", "cards")

TCGCSV_BASE = "https://tcgcsv.com"
SOURCE = "TCGCSV daily mirror of TCGplayer Market Price (singles)"
USER_AGENT = "FairBidBackend/1.0 (daily backend refresh)"
POKEMON_CATEGORY_ID = 3

# --- Price quarantine (Dec 28, 2026) ---------------------------------
# Only rows previously published at or above this floor are guarded:
# sub-$50 cards swing wildly on thin sales and dashing them costs more
# honesty than it buys. Exact thresholds: a new price of exactly 10%
# or exactly 10x the previous price passes; strictly outside is held.
QUARANTINE_FLOOR_CENTS = 5000  # $50.00
# Daily observations an out-of-band price stays null before it is
# accepted as the new baseline (the next consecutive observation
# publishes). 7 = a genuine crash dashes for a week; a contaminated
# price is kept out at least that long. Tune here if Paul wants a
# longer/shorter hold; 1 reproduces a one-day-only guard.
QUARANTINE_HOLD_OBSERVATIONS = 7

# Seeded quarantine (Dec 28, 2026): rows already contaminated before
# the guard existed, keyed by (productId, variant) -> last trusted
# cents (pre-crash published price; never published itself, only
# the band baseline). Each seed applies once, on first priced
# encounter, then is recorded consumed in the catalog so expiry /
# recovery is permanent. English-catalog product ids; the JP build
# simply never encounters these keys.
SEEDED_QUARANTINE = {
    # Lugia Aquapolis 149/147 Holofoil: $4,500 Dec 11-25, then a
    # $120 reprint sale reset market Dec 26.
    (86905, "Holofoil"): 450000,
    # Scizor ex EX Unseen Forces 108/115 Holofoil: $299.95, then
    # $0.53 Dec 18 (low $250).
    (88967, "Holofoil"): 29995,
    # Pikachu (Korean) PW 3 Holofoil: $74.99, then $0.10 Dec 25
    # (low $100).
    (215155, "Holofoil"): 7499,
}

# Market-vs-low guard thresholds (Dec 28, 2026): publish null when
# market <= $5.00 AND low >= $50.00 AND market < 2% of low.
# Boundaries: market exactly $5.00 is in scope; low exactly $50.00
# is in scope; market exactly 2% of low passes (strictly below is
# held). Integer-cent arithmetic throughout.
MARKET_VS_LOW_MAX_MARKET_CENTS = 500   # $5.00
MARKET_VS_LOW_MIN_LOW_CENTS = 5000     # $50.00


def is_market_vs_low(market_cents, low_cents):
    """True when a <=$5 market price is refuted by a >=$50 cheapest
    listing at >50x the market. Null on either side never trips
    (no low listing = no signal; the overlay ratio guard is the
    backstop there)."""
    if market_cents is None or low_cents is None:
        return False
    return market_cents <= MARKET_VS_LOW_MAX_MARKET_CENTS \
        and low_cents >= MARKET_VS_LOW_MIN_LOW_CENTS \
        and market_cents * 50 < low_cents


def is_quarantine_move(previous_cents, new_cents):
    """True when new_cents is a >90% crash or >10x spike versus a
    previously published price at/above the $50 floor. Integer-cent
    arithmetic, so exact 10% / 10x boundaries are not float-fuzzy.
    Null on either side is never a quarantine move (null already
    publishes as an honest dash)."""
    if previous_cents is None or new_cents is None:
        return False
    if previous_cents < QUARANTINE_FLOOR_CENTS:
        return False
    return new_cents * 10 < previous_cents \
        or new_cents > previous_cents * 10


def _valid_cents(value):
    """Catalog cents cell -> int cents or None; rejects bools and
    non-finite / non-numeric values instead of crashing the build."""
    if value is None or isinstance(value, bool):
        return None
    if isinstance(value, (int, float)) and math.isfinite(value):
        return int(round(value))
    return None


def _price_to_cents(value):
    """Upstream dollar price -> int cents or None (same validation)."""
    if value is None or isinstance(value, bool):
        return None
    if isinstance(value, (int, float)) and math.isfinite(value):
        return round(value * 100)
    return None


def load_previous_catalog(path):
    """Load the previously published catalog at `path` (falling back
    to path + ".gz", which the workflow also commits) as the
    quarantine baseline.

    Returns None when no previous file exists (first run: quarantine
    inactive). Raises ValueError/OSError when a file exists but cannot
    be parsed -- publishing unguarded because the baseline was corrupt
    would silently drop the guard, so the caller fails the run and
    yesterday's catalog stays live instead.

    Result: {"path", "price_date", "prices", "state", "skipped_rows"}
    where prices maps (productId, variant) -> cents-or-None and state
    maps (productId, variant) -> quarantine state dict (see
    apply_quarantine). Variant is part of the key: printings of one
    product legitimately differ by >10x (1st Edition vs Unlimited).
    """
    candidates = [path] if path.endswith(".gz") else [path, path + ".gz"]
    used = next((p for p in candidates if os.path.exists(p)), None)
    if used is None:
        return None
    if used.endswith(".gz"):
        with gzip.open(used, "rt", encoding="utf-8") as f:
            data = json.load(f)
    else:
        with open(used, encoding="utf-8") as f:
            data = json.load(f)
    if not isinstance(data, dict) \
            or not isinstance(data.get("cards"), list) \
            or not isinstance(data.get("variants"), list):
        raise ValueError(f"{used}: not a cards catalog "
                         "(missing cards/variants lists)")
    variants = data["variants"]
    prices = {}
    skipped = 0
    for row in data["cards"]:
        if not isinstance(row, list) or len(row) < 7 \
                or not isinstance(row[0], int) \
                or isinstance(row[0], bool) \
                or not isinstance(row[5], int) \
                or isinstance(row[5], bool) \
                or not 0 <= row[5] < len(variants):
            skipped += 1
            continue
        prices[(row[0], variants[row[5]])] = _valid_cents(row[6])
    state = {}
    for entry in data.get("quarantined") or []:
        # [pid, variant, trustedCents, firstDate, lastSeenCents,
        #  observations, lastPriceDate, origin?]; malformed entries
        # are dropped (that row simply re-baselines), never fatal.
        if not isinstance(entry, list) or len(entry) < 7 \
                or not isinstance(entry[0], int) \
                or isinstance(entry[0], bool) \
                or not isinstance(entry[1], str):
            continue
        trusted = _valid_cents(entry[2])
        if trusted is None or trusted < QUARANTINE_FLOOR_CENTS:
            continue
        observations = entry[5] if isinstance(entry[5], int) \
            and not isinstance(entry[5], bool) and entry[5] >= 1 else 1
        state[(entry[0], entry[1])] = {
            "trusted_cents": trusted,
            "first_date": entry[3] if isinstance(entry[3], str) else "",
            "last_seen_cents": _valid_cents(entry[4]),
            "observations": observations,
            "last_date": entry[6] if isinstance(entry[6], str) else "",
            "origin": entry[7] if len(entry) > 7
            and isinstance(entry[7], str) else "",
        }
    seeds_consumed = set()
    for entry in data.get("quarantine_seeds_consumed") or []:
        if isinstance(entry, list) and len(entry) >= 2 \
                and isinstance(entry[0], int) \
                and not isinstance(entry[0], bool) \
                and isinstance(entry[1], str):
            seeds_consumed.add((entry[0], entry[1]))
    return {
        "path": used,
        "price_date": data.get("price_date"),
        "prices": prices,
        "state": state,
        "seeds_consumed": seeds_consumed,
        "skipped_rows": skipped,
    }


def apply_quarantine(key, new_cents, price_date, previous_prices,
                     previous_state, new_state, report, context=None,
                     seeds_consumed=None):
    """Decide the published cents for one row; returns cents or None.

    key is (productId, variant). previous_prices / previous_state come
    from load_previous_catalog (empty dicts on first run). Carried or
    newly created quarantine state is written into new_state; every
    quarantine/release decision appends a dict to report for the run
    log. context carries log-only fields (name/set/number) plus
    low_cents, the market-vs-low guard signal. seeds_consumed is the
    mutable set of SEEDED_QUARANTINE keys already applied in earlier
    runs (build() carries it into the catalog); a seed encountered
    here is added so it never re-arms.

    Guard order: market-vs-low (live signal, no expiry), carried
    quarantine state, seeded quarantine, previous-price move.
    """
    context = context or {}
    if seeds_consumed is None:
        seeds_consumed = set()
    state = previous_state.get(key)
    low_cents = context.get("low_cents")
    seeded_trusted = SEEDED_QUARANTINE.get(key)
    seed_pending = seeded_trusted is not None \
        and key not in seeds_consumed

    def log(action, guard, baseline_cents, observations):
        report.append({
            "action": action,
            "guard": guard,
            "product_id": key[0],
            "variant": key[1],
            "name": context.get("name") or "",
            "set": context.get("set") or "",
            "number": context.get("number") or "",
            "previous_cents": baseline_cents,
            "new_cents": new_cents,
            "low_cents": low_cents,
            "observations": observations,
        })

    if new_cents is None:
        # Upstream has no market price: publish the honest dash and
        # keep any quarantine state alive for when a price returns.
        # No observation is counted -- absence is not evidence the
        # new level persisted. A pending seed stays pending.
        if state is not None:
            new_state[key] = dict(state)
        return None

    # Any priced encounter with a seeded row consumes the seed,
    # whatever the outcome: held rows carry state from here, and a
    # recovered/in-band price means the seed is no longer needed.
    # The previous-price guard still protects later genuine crashes.
    if seed_pending:
        seeds_consumed.add(key)

    if is_market_vs_low(new_cents, low_cents):
        # Stable contamination: dash while the cheapest listing
        # refutes the market, re-evaluated every run. Also
        # create/carry quarantine state when a trusted baseline
        # exists (carried state, seed, or previous >= $50), so the
        # row cannot slip back in the day the low listing vanishes;
        # the observation clock does not advance while this guard
        # is the one holding the row.
        if state is not None:
            new_state[key] = dict(state)
            observations = state["observations"]
        else:
            trusted = seeded_trusted
            origin = "seeded" if seed_pending else ""
            if trusted is None:
                previous_cents = previous_prices.get(key)
                if previous_cents is not None \
                        and previous_cents >= QUARANTINE_FLOOR_CENTS:
                    trusted = previous_cents
                    origin = "previous-price"
            observations = 1
            if trusted is not None:
                new_state[key] = {
                    "trusted_cents": trusted,
                    "first_date": price_date,
                    "last_seen_cents": new_cents,
                    "observations": 1,
                    "last_date": price_date,
                    "origin": origin,
                }
        log("quarantined-market-vs-low", "market-vs-low",
            low_cents, observations)
        return None

    if state is not None:
        trusted = state["trusted_cents"]
        guard = state.get("origin") or "previous-price"
        if not is_quarantine_move(trusted, new_cents):
            log("released-recovered", guard, trusted,
                state["observations"])
            return new_cents
        last_seen = state["last_seen_cents"]
        if price_date == state["last_date"]:
            observations = state["observations"]
            first_date = state["first_date"]
        elif last_seen is not None and (
                new_cents * 10 < last_seen
                or new_cents > last_seen * 10):
            # Jumped to yet another out-of-band level: restart the
            # persistence clock, keep the original trusted baseline.
            observations = 1
            first_date = price_date
        else:
            observations = state["observations"] + 1
            first_date = state["first_date"]
        if observations > QUARANTINE_HOLD_OBSERVATIONS:
            log("released-persisted", guard, trusted, observations)
            return new_cents
        new_state[key] = {
            "trusted_cents": trusted,
            "first_date": first_date,
            "last_seen_cents": new_cents,
            "observations": observations,
            "last_date": price_date,
            "origin": state.get("origin", ""),
        }
        log("quarantined-held", guard, trusted, observations)
        return None

    if seed_pending:
        if is_quarantine_move(seeded_trusted, new_cents):
            new_state[key] = {
                "trusted_cents": seeded_trusted,
                "first_date": price_date,
                "last_seen_cents": new_cents,
                "observations": 1,
                "last_date": price_date,
                "origin": "seeded",
            }
            log("quarantined-seeded", "seeded", seeded_trusted, 1)
            return None
        # Back inside the seeded band: publish immediately and do
        # not let the contaminated previous baseline (e.g. Lugia
        # $120 published) spike-quarantine the genuine recovery.
        return new_cents

    previous_cents = previous_prices.get(key)
    if is_quarantine_move(previous_cents, new_cents):
        new_state[key] = {
            "trusted_cents": previous_cents,
            "first_date": price_date,
            "last_seen_cents": new_cents,
            "observations": 1,
            "last_date": price_date,
            "origin": "previous-price",
        }
        log("quarantined-new", "previous-price", previous_cents, 1)
        return None
    # New product, previous null, previous below the $50 floor, a
    # move inside the 10%..10x band, or a seeded row already back
    # inside its band: publish as-is.
    return new_cents


def format_quarantine_report(report):
    """One grep-able log line per quarantine/release decision."""
    lines = []
    for e in report:
        ratio = e["new_cents"] / e["previous_cents"] \
            if e["previous_cents"] else float("nan")
        low = f"${e['low_cents'] / 100:,.2f}" \
            if e["low_cents"] is not None else "n/a"
        guard = e.get("guard") or "previous-price"
        if guard == "market-vs-low":
            baseline = f"low ${e['previous_cents'] / 100:,.2f}"
        else:
            baseline = f"previous ${e['previous_cents'] / 100:,.2f}"
        lines.append(
            f"QUARANTINE {e['action']} [{guard}]: "
            f"product {e['product_id']} "
            f"\"{e['name']}\" ({e['set']} {e['number']}, "
            f"{e['variant']}) {baseline} "
            f"new ${e['new_cents'] / 100:,.2f} ratio {ratio:.4f}x "
            f"low {low} observations "
            f"{e['observations']}/{QUARANTINE_HOLD_OBSERVATIONS}")
    return lines


def http_get_json(url, timeout=120):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.load(resp)


def http_get_text(url, timeout=30):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8").strip()


def fetch_cached(cache_dir, name, url, force):
    """GET JSON with a per-day on-disk cache; 100ms neighbor sleep on
    real network fetches only."""
    path = os.path.join(cache_dir, name)
    if not force and os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    time.sleep(0.1)
    data = http_get_json(url)
    os.makedirs(cache_dir, exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f)
    os.replace(tmp, path)
    return data


def clean_card_name(name, number):
    """'Masquerain - 003/103' -> 'Masquerain'. Only strips the exact
    trailing ' - <number>' TCGplayer appends; variant brackets stay."""
    if number:
        suffix = f" - {number}"
        if name.endswith(suffix):
            return name[: -len(suffix)].strip()
    return name.strip()


def attack_names(ext):
    """Attack/ability names from extendedData, e.g.
    '[CCC] Shred (70)<br> This attack...' -> 'Shred'. Ability names
    come from CardText ('Ability — Toxic Powder'). Names only --
    the overlay OCR reads the printed attack name, not its text."""
    names = []
    for key in ("Attack 1", "Attack 2", "Attack 3", "Attack 4"):
        raw = ext.get(key) or ""
        raw = re.sub(r"^\s*\[[^\]]*\]\s*", "", raw)
        raw = raw.split("<")[0]
        raw = re.sub(r"\(\d+x?\+?\)\s*$", "", raw).strip()
        raw = re.sub(r"\s+", " ", raw)
        if raw and len(raw) <= 40 and len(raw.split()) <= 5 \
                and raw not in names:
            names.append(raw)
    text = ext.get("CardText") or ""
    for m in re.finditer(r"Ability\s*[—-]\s*([^<\r\n]+)", text):
        name = re.sub(r"\s+", " ", m.group(1)).strip()
        if name and len(name) <= 40 and len(name.split()) <= 5 \
                and name not in names:
            names.append(name)
    return names


def build(price_date, groups, products_by_group, prices_by_group,
          previous=None, quarantine_enabled=True):
    """Build the catalog dict; returns (catalog, quarantine_report).

    previous is a load_previous_catalog() result (or None on first
    run, when the previous-price guard is inactive; seeded and
    market-vs-low guards still apply). quarantine_enabled=False is
    the emergency --disable-quarantine path: upstream prices publish
    unguarded and all quarantine state is cleared. The catalog
    carries the carried-forward "quarantined" state list and
    "quarantine_seeds_consumed"; quarantine_report holds one dict
    per held/released row for the run log.
    """
    previous_prices = previous["prices"] if previous else {}
    previous_state = previous["state"] if previous else {}
    seeds_consumed = set(previous.get("seeds_consumed") or ()) \
        if previous else set()
    if not quarantine_enabled:
        previous_prices = {}
        previous_state = {}
        seeds_consumed = set()
    new_state = {}
    quarantine_report = []
    seen_keys = set()
    sets = []
    set_index = {}
    rarities = []
    rarity_index = {}
    variants = []
    variant_index = {}
    attacks = []
    attack_index = {}
    cards = []
    product_ids = set()

    def intern(table, index, value):
        if value not in index:
            index[value] = len(table)
            table.append(value)
        return index[value]

    for group in groups:
        gid = group["groupId"]
        products = products_by_group.get(gid, [])
        # Card products only: extendedData carries a collector Number.
        card_products = {}
        for p in products:
            ext = {e["name"]: e["value"] for e in p.get("extendedData", [])}
            number = ext.get("Number")
            if not number:
                continue
            hp_raw = str(ext.get("HP") or "").strip()
            hp = int(hp_raw) if hp_raw.isdigit() else None
            combo = "|".join(attack_names(ext))
            card_products[p["productId"]] = (
                p, number, ext.get("Rarity"), hp,
                intern(attacks, attack_index, combo) if combo else -1,
            )
        if not card_products:
            continue
        sidx = intern(
            sets,
            set_index,
            gid,
        )
        # intern() stored the id; replace with the full set row once.
        if isinstance(sets[sidx], int):
            # JP groups name the set code as a prefix
            # ("S12a: VSTAR Universe"); abbreviation is often
            # empty there. Code is printed bottom-left on JP
            # cards and is the exact-match key (v1.4.25).
            gname = group.get("name") or ""
            abbrev = group.get("abbreviation") or ""
            if not abbrev and ":" in gname:
                abbrev = gname.split(":", 1)[0].strip()
            sets[sidx] = [
                gid,
                gname,
                abbrev,
                (group.get("publishedOn") or "")[:10],
            ]
        priced = set()
        for entry in prices_by_group.get(gid, []):
            pid = entry.get("productId")
            if pid not in card_products:
                continue
            p, number, rarity, hp, atk_idx = card_products[pid]
            variant = entry.get("subTypeName") or "Normal"
            name = clean_card_name(p.get("name") or "", number)
            key = (pid, variant)
            seen_keys.add(key)
            market_cents = _price_to_cents(entry.get("marketPrice"))
            if quarantine_enabled:
                published_cents = apply_quarantine(
                    key,
                    market_cents,
                    price_date,
                    previous_prices,
                    previous_state,
                    new_state,
                    quarantine_report,
                    context={
                        "name": name,
                        "set": group.get("name") or "",
                        "number": number,
                        # Market-vs-low guard signal + log field;
                        # never enters the app payload.
                        "low_cents": _price_to_cents(
                            entry.get("lowPrice")),
                    },
                    seeds_consumed=seeds_consumed,
                )
            else:
                published_cents = market_cents
            cards.append([
                pid,
                name,
                sidx,
                number,
                intern(rarities, rarity_index, rarity or ""),
                intern(variants, variant_index, variant),
                published_cents,
                hp, atk_idx,
            ])
            priced.add(pid)
            product_ids.add(pid)
        # Cards with no price row at all still belong in the catalog
        # (searchable, honest "no price"), as a Normal-variant row.
        for pid, (p, number, rarity, hp, atk_idx) in card_products.items():
            if pid in priced:
                continue
            key = (pid, "Normal")
            seen_keys.add(key)
            # No price row upstream: honest null, but keep any
            # quarantine state for this row alive (apply_quarantine
            # with new_cents=None carries it without counting an
            # observation).
            if quarantine_enabled:
                apply_quarantine(
                    key, None, price_date, previous_prices,
                    previous_state, new_state, quarantine_report,
                    seeds_consumed=seeds_consumed)
            cards.append([
                pid,
                clean_card_name(p.get("name") or "", number),
                sidx,
                number,
                intern(rarities, rarity_index, rarity or ""),
                intern(variants, variant_index, "Normal"),
                None, hp, atk_idx,
            ])
            product_ids.add(pid)

    # Rows absent from this build entirely keep their quarantine
    # state, so a contaminated price cannot sneak back by the product
    # dropping out of the feed for a day.
    for key, state in previous_state.items():
        if key not in seen_keys and key not in new_state:
            new_state[key] = dict(state)

    cards.sort(key=lambda c: (c[6] is None, -(c[6] or 0), c[1].lower()))
    catalog = {
        "price_date": price_date,
        "source": SOURCE,
        "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "card_count": len(cards),
        "product_count": len(product_ids),
        "sets": sets,
        "rarities": rarities,
        "variants": variants,
        "attacks": attacks,
        "cards": cards,
        # Quarantine state for the next run (see module docstring).
        # Always present, possibly empty; parsers read fields by name
        # and ignore it.
        "quarantined": [
            [pid, variant, state["trusted_cents"], state["first_date"],
             state["last_seen_cents"], state["observations"],
             state["last_date"], state.get("origin", "")]
            for (pid, variant), state in sorted(new_state.items())
        ],
        # Seeded-quarantine keys already applied (see docstring);
        # carried forever so a seed never re-arms after expiry.
        "quarantine_seeds_consumed": [
            [pid, variant]
            for (pid, variant) in sorted(seeds_consumed)
        ],
    }
    return catalog, quarantine_report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--force", action="store_true",
                        help="refetch from TCGCSV even if today's cache exists")
    parser.add_argument("--out", default=DEFAULT_OUT,
                        help="output path (default: cards.json next to this script)")
    parser.add_argument("--category", type=int,
                        default=POKEMON_CATEGORY_ID,
                        help="TCGCSV category (3=Pokemon EN, 85=Pokemon Japan)")
    parser.add_argument("--since", default="",
                        help="only groups published on/after YYYY-MM-DD")
    parser.add_argument("--min-rows", type=int, default=10000,
                        help="refuse to publish below this row count")
    parser.add_argument("--previous", default=None,
                        help="previously published catalog used as the "
                             "price-quarantine baseline (default: the "
                             "--out file before it is overwritten, "
                             "which is yesterday's catalog in the "
                             "GitHub Actions checkout; .gz fallback)")
    parser.add_argument("--disable-quarantine", action="store_true",
                        help="EMERGENCY ONLY: publish upstream prices "
                             "unguarded and clear quarantine state. "
                             "Never set this in the daily workflow.")
    args = parser.parse_args()

    try:
        last_updated = http_get_text(f"{TCGCSV_BASE}/last-updated.txt")
    except Exception as exc:
        print(f"ERROR: cannot reach TCGCSV last-updated.txt: {exc}",
              file=sys.stderr)
        return 1
    price_date = last_updated[:10]
    cache_dir = os.path.join(CACHE_ROOT, price_date,
                             str(args.category))

    # Price-quarantine baseline: the previously published catalog.
    # In GitHub Actions the checkout already holds yesterday's
    # cards.json / cards-jp.json at the --out path, so the daily
    # workflow needs no change. --force (refetch) does NOT bypass
    # quarantine; only the explicit emergency flag does.
    previous = None
    if args.disable_quarantine:
        print("WARNING: --disable-quarantine set; publishing upstream "
              "prices unguarded and clearing quarantine state.",
              file=sys.stderr)
    else:
        previous_path = args.previous or args.out
        try:
            previous = load_previous_catalog(previous_path)
        except Exception as exc:
            print(f"ERROR: previous catalog {previous_path} exists but "
                  f"cannot be read ({exc}); refusing to publish "
                  "without the quarantine baseline. Yesterday's "
                  "catalog stays live.", file=sys.stderr)
            return 1
        if previous is None and args.previous:
            print(f"ERROR: --previous {args.previous} not found "
                  "(also tried .gz); refusing to guess the quarantine "
                  "baseline.", file=sys.stderr)
            return 1
        if previous is None:
            print(f"Previous:    none at {previous_path} (first run); "
                  "previous-price guard inactive, seeded and "
                  "market-vs-low guards still apply")
        else:
            print(f"Previous:    {previous['path']} "
                  f"(price_date {previous['price_date']}, "
                  f"{len(previous['prices'])} rows, "
                  f"{len(previous['state'])} quarantined carried, "
                  f"{len(previous.get('seeds_consumed') or ())} "
                  "seeds consumed)")
            if previous["skipped_rows"]:
                print(f"WARNING: skipped {previous['skipped_rows']} "
                      "malformed rows in previous catalog",
                      file=sys.stderr)

    # Never publish older than the existing file (same guard as sealed).
    if os.path.exists(args.out) and not args.force:
        try:
            with open(args.out, encoding="utf-8") as f:
                old_date = json.load(f).get("price_date")
            if old_date and price_date < old_date:
                print(f"Feed date {price_date} is older than existing file "
                      f"({old_date}); keeping existing catalog.")
                return 0
        except (json.JSONDecodeError, OSError):
            pass

    try:
        groups_page = fetch_cached(
            cache_dir, "groups.json",
            f"{TCGCSV_BASE}/tcgplayer/{args.category}/groups",
            args.force)
        groups = groups_page.get("results", [])
        if args.since:
            groups = [g for g in groups
                      if (g.get("publishedOn") or "")[:10] >= args.since]
        products_by_group = {}
        prices_by_group = {}
        for i, group in enumerate(groups):
            gid = group["groupId"]
            try:
                products_by_group[gid] = fetch_cached(
                    cache_dir, f"{gid}-products.json",
                    f"{TCGCSV_BASE}/tcgplayer/{args.category}/{gid}/products",
                    args.force).get("results", [])
                prices_by_group[gid] = fetch_cached(
                    cache_dir, f"{gid}-prices.json",
                    f"{TCGCSV_BASE}/tcgplayer/{args.category}/{gid}/prices",
                    args.force).get("results", [])
            except Exception as exc:
                print(f"WARNING: group {gid} failed: {exc}", file=sys.stderr)
            if (i + 1) % 50 == 0:
                print(f"  ...{i + 1}/{len(groups)} groups", file=sys.stderr)
    except Exception as exc:
        print(f"ERROR: TCGCSV fetch failed: {exc}", file=sys.stderr)
        return 1

    catalog, quarantine_report = build(
        price_date, groups, products_by_group, prices_by_group,
        previous=previous,
        quarantine_enabled=not args.disable_quarantine)
    for line in format_quarantine_report(quarantine_report):
        print(line)
    if catalog["card_count"] < args.min_rows:
        print(f"ERROR: only {catalog['card_count']} card rows built; "
              "refusing to publish a truncated catalog.", file=sys.stderr)
        return 1

    raw = json.dumps(catalog, ensure_ascii=False,
                     separators=(",", ":")).encode("utf-8")
    tmp = args.out + ".tmp"
    with open(tmp, "wb") as f:
        f.write(raw)
    os.replace(tmp, args.out)
    gz_path = args.out + ".gz"
    with open(gz_path + ".tmp", "wb") as f:
        f.write(gzip.compress(raw, compresslevel=9, mtime=0))
    os.replace(gz_path + ".tmp", gz_path)

    priced = sum(1 for c in catalog["cards"] if c[6] is not None)
    held = [e for e in quarantine_report
            if e["action"].startswith("quarantined")]
    released = [e for e in quarantine_report
                if e["action"].startswith("released")]
    if held and os.environ.get("GITHUB_ACTIONS") == "true":
        # Surface in the Actions run summary, not just the step log.
        print(f"::warning::FairBid price quarantine held {len(held)} "
              "row(s) at null this run; see QUARANTINE lines in the "
              "build step log.")
    print(f"Source:      {SOURCE}")
    print(f"Price date:  {price_date}")
    print(f"Sets:        {len(catalog['sets'])}")
    print(f"Products:    {catalog['product_count']} card products")
    print(f"Rows:        {catalog['card_count']} (product x variant), "
          f"{priced} priced")
    print(f"Variants:    {', '.join(catalog['variants'])}")
    print(f"Quarantine:  {len(held)} row(s) held at null "
          f"({sum(1 for e in held if e['action'] == 'quarantined-new')} "
          f"new, {sum(1 for e in held if e['action'] == 'quarantined-held')} "
          f"carried, {sum(1 for e in held if e['action'] == 'quarantined-seeded')} "
          f"seeded, {sum(1 for e in held if e['action'] == 'quarantined-market-vs-low')} "
          f"market-vs-low), {len(released)} released, "
          f"{len(catalog['quarantined'])} state entr"
          f"{'y' if len(catalog['quarantined']) == 1 else 'ies'} "
          "carried to next run")
    print(f"Wrote:       {args.out} ({len(raw):,} bytes), "
          f"{gz_path} ({os.path.getsize(gz_path):,} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
