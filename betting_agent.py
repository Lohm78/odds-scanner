#!/usr/bin/env python3
"""
Betting-agent för fotboll: 1X2, Över/Under och BTTS.
- Odds: The Odds API (https://the-odds-api.com)
- Statistik: football-data.org (https://www.football-data.org)

Hittar: ARBITRAGE, VALUE (mot no-vig-konsensus), AVVIKER (odds långt över median)
och MODELL (enkel Poisson-modell från lagens senaste 10 matcher).

Resultatet skrivs både i terminalen och till betting_report.html (öppna i webbläsaren).

Setup:
    pip install requests
    export ODDS_API_KEY=din_nyckel
    export FOOTBALL_DATA_KEY=din_nyckel      # valfri, men krävs för statistik/modell
    python betting_agent.py

OBS: BTTS hämtas per match och kostar extra API-kvot. Stäng av med ENABLE_BTTS = False.
Ingen garanti för vinst. Spela ansvarsfullt (stodlinjen.se, 020-819 100).
"""
import os
import sys
import html
import datetime
import math
import difflib
import statistics
from collections import defaultdict

import requests

ODDS_KEY = os.getenv("ODDS_API_KEY")
FD_KEY = os.getenv("FOOTBALL_DATA_KEY")

LEAGUES = {  # Odds API-nyckel -> football-data.org-kod
    "soccer_epl": "PL",
    "soccer_spain_la_liga": "PD",
    "soccer_germany_bundesliga": "BL1",
    "soccer_italy_serie_a": "SA",
    "soccer_france_ligue_one": "FL1",
}

REGIONS = os.getenv("REGIONS", "eu,uk")            # färre regioner = lägre API-kostnad
ENABLE_BTTS = os.getenv("ENABLE_BTTS", "1") == "1"
VALUE_THRESHOLD = 0.04      # 4 % edge mot konsensus
OUTLIER_THRESHOLD = 0.08    # 8 % över medianodds
MODEL_THRESHOLD = 0.08      # modellen är grov, så högre tröskel
SHARP_BOOK = "pinnacle"
# Bolag du faktiskt kan spela hos. Övriga används bara som referens för "rättvisa" odds.
# Lägg till/ta bort nycklar efter vad som syns i loggen (t.ex. "svenskaspel").
BETTABLE = {"unibet_se", "betsson", "nordicbet", "coolbet", "leovegas_se"}
MAX_ODDS = 8.0              # ignorera value på extrema outsiders (mest brus)
ARB_MIN = 0.005             # arbitrage måste ge minst 0,5 % för att flaggas
MIN_BOOKS = 3


# ---------- Odds ----------
def api_get(url, params):
    params = {"apiKey": ODDS_KEY, "regions": REGIONS, "oddsFormat": "decimal", **params}
    r = requests.get(url, params=params, timeout=20)
    r.raise_for_status()
    return r


def fetch_events(sport):
    r = api_get(f"https://api.the-odds-api.com/v4/sports/{sport}/odds",
                {"markets": "h2h,totals"})
    print(f"  (API-kvot kvar: {r.headers.get('x-requests-remaining')})")
    return r.json()


def fetch_btts(sport, event_id):
    try:
        r = api_get(f"https://api.the-odds-api.com/v4/sports/{sport}/events/{event_id}/odds",
                    {"markets": "btts"})
        return r.json().get("bookmakers", [])
    except requests.RequestException:
        return []


def collect_groups(bookmaker_lists):
    """(marknad, linje) -> bolag -> {utfall: odds}"""
    groups = defaultdict(lambda: defaultdict(dict))
    for bms in bookmaker_lists:
        for bm in bms:
            for m in bm["markets"]:
                for o in m["outcomes"]:
                    groups[(m["key"], o.get("point"))][bm["key"]][o["name"]] = o["price"]
    return groups


def label(market, point):
    return {"h2h": "1X2", "btts": "BTTS"}.get(market, f"O/U {point}")


def no_vig(outcomes):
    """Power-metod: tar mer marginal från outsiders än en enkel proportionell metod,
    vilket ger färre falska value-signaler på höga odds."""
    p = {k: 1 / v for k, v in outcomes.items()}
    lo, hi = 0.5, 5.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if sum(x ** mid for x in p.values()) > 1:
            lo = mid
        else:
            hi = mid
    k = (lo + hi) / 2
    return {n: x ** k for n, x in p.items()}


def analyze_group(lbl, books, expected):
    books = {b: o for b, o in books.items() if len(o) == expected}
    if len(books) < MIN_BOOKS:
        return [], None
    bet = {b: o for b, o in books.items() if b in BETTABLE}
    if not bet:
        return [], None
    names = list(next(iter(books.values())).keys())
    out = []

    # Arbitrage (bara mellan bolag du kan spela hos)
    best = {n: max(((o[n], b) for b, o in bet.items() if n in o), key=lambda x: x[0])
            for n in names}
    margin = sum(1 / best[n][0] for n in names)
    if margin < 1 - ARB_MIN:
        out.append(("ARBITRAGE", f"{lbl}: {(1 / margin - 1) * 100:.2f}% garanterat | "
                    + ", ".join(f"{n} @{best[n][0]} ({best[n][1]})" for n in names)))

    # Rättvisa odds från ALLA bolag (Pinnacle om det finns, annars snitt)
    if SHARP_BOOK in books:
        fair, ref = no_vig(books[SHARP_BOOK]), SHARP_BOOK
    else:
        pb = [no_vig(o) for o in books.values()]
        fair, ref = {n: statistics.mean(p[n] for p in pb) for n in names}, "konsensus"

    for b, odds in bet.items():
        for n in names:
            if odds[n] > MAX_ODDS:
                continue
            edge = odds[n] * fair[n] - 1
            if edge >= VALUE_THRESHOLD:
                out.append(("VALUE", f"{lbl}: {n} @{odds[n]} hos {b} | fair "
                            f"{1 / fair[n]:.2f} ({ref}) | edge {edge * 100:.1f}%"))

    # Avvikare: dina bolag mot medianen för alla
    for n in names:
        med = statistics.median(o[n] for o in books.values())
        for b, o in bet.items():
            if o[n] >= med * (1 + OUTLIER_THRESHOLD) and o[n] <= MAX_ODDS:
                out.append(("AVVIKER", f"{lbl}: {n} @{o[n]} hos {b} (median {med:.2f})"))
    return out, best


# ---------- Statistik & modell ----------
_cache = {}


def team_stats(code):
    if not FD_KEY:
        return {}
    if code in _cache:
        return _cache[code]
    try:
        r = requests.get(f"https://api.football-data.org/v4/competitions/{code}/matches",
                         headers={"X-Auth-Token": FD_KEY},
                         params={"status": "FINISHED"}, timeout=20)
        r.raise_for_status()
    except requests.RequestException as e:
        body = e.response.text[:300] if getattr(e, "response", None) is not None else ""
        print(f"  (statistik misslyckades: {e} | svar: {body})")
        return {}

    games = defaultdict(list)
    for m in sorted(r.json()["matches"], key=lambda x: x["utcDate"]):
        hg, ag = m["score"]["fullTime"]["home"], m["score"]["fullTime"]["away"]
        if hg is None:
            continue
        games[m["homeTeam"]["name"]].append((hg, ag))
        games[m["awayTeam"]["name"]].append((ag, hg))

    out = {}
    for t, g in games.items():
        l10, l5 = g[-10:], g[-5:]
        n = len(l10)
        out[t] = {
            "form": "".join("V" if f > a else "O" if f == a else "F" for f, a in l5),
            "gf": sum(f for f, _ in l10) / n,
            "ga": sum(a for _, a in l10) / n,
            "o25": sum(f + a > 2.5 for f, a in l10) / n,
            "btts": sum(f > 0 and a > 0 for f, a in l10) / n,
            "n": n,
        }
    _cache[code] = out
    return out


def find_team(name, stats):
    hit = difflib.get_close_matches(name, stats.keys(), n=1, cutoff=0.5)
    return stats[hit[0]] if hit else None


def fmt(s):
    if not s:
        return "n/a"
    return (f"{s['form']} | mål {s['gf']:.1f}-{s['ga']:.1f} | "
            f">2.5: {s['o25'] * 100:.0f}% | BTTS: {s['btts'] * 100:.0f}% (sen {s['n']} matcher)")


def pois_cdf(k, lam):
    return sum(math.exp(-lam) * lam ** i / math.factorial(i) for i in range(k + 1))


def model_probs(h, a):
    """Grov Poisson-modell (ingen hemmafördel). Returnerar (lam_total, p_btts, lam_h, lam_a)."""
    lh, la = (h["gf"] + a["ga"]) / 2, (a["gf"] + h["ga"]) / 2
    p_btts = (1 - math.exp(-lh)) * (1 - math.exp(-la))
    return lh, la, p_btts


def model_findings(lbl, market, point, best, h, a):
    if not best or not h or not a:
        return []
    lh, la, p_btts = model_probs(h, a)
    p = {}
    if market == "btts":
        p = {"Yes": p_btts, "No": 1 - p_btts}
    elif market == "totals" and point is not None and point % 1 == 0.5:
        over = 1 - pois_cdf(int(point), lh + la)
        p = {"Over": over, "Under": 1 - over}
    out = []
    for n, prob in p.items():
        if n in best:
            edge = best[n][0] * prob - 1
            if edge >= MODEL_THRESHOLD:
                out.append(("MODELL", f"{lbl}: {n} @{best[n][0]} ({best[n][1]}) | "
                            f"modell {prob * 100:.0f}% = {1 / prob:.2f} | edge {edge * 100:.1f}%"))
    return out


# ---------- HTML-rapport ----------
TEMPLATE = """<!DOCTYPE html>
<html lang="sv"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Betting-scanner</title>
<style>
:root{--bg:#f6f7f9;--card:#fff;--tx:#1a1d21;--mut:#6b7280;--bd:#e5e7eb;
--arb:#16a34a;--val:#2563eb;--mod:#9333ea;--avv:#d97706}
@media(prefers-color-scheme:dark){:root{--bg:#0f1115;--card:#181b21;--tx:#e8eaee;--mut:#9aa3b2;--bd:#2a2f38}}
*{box-sizing:border-box}body{margin:0;padding:16px;background:var(--bg);color:var(--tx);
font:15px/1.45 -apple-system,Segoe UI,Roboto,sans-serif;max-width:760px;margin-inline:auto}
h1{font-size:20px;margin:0 0 2px}.ts{color:var(--mut);font-size:13px;margin-bottom:12px}
.bar{display:flex;gap:8px;flex-wrap:wrap;margin-bottom:14px}
button{border:1px solid var(--bd);background:var(--card);color:var(--tx);padding:6px 12px;
border-radius:999px;font-size:13px;cursor:pointer}button.on{background:var(--tx);color:var(--bg)}
.card{background:var(--card);border:1px solid var(--bd);border-radius:12px;padding:14px;margin-bottom:12px}
.lg{font-size:12px;color:var(--mut);text-transform:uppercase;letter-spacing:.04em}
h2{font-size:17px;margin:2px 0 6px}.st{font-size:12.5px;color:var(--mut);margin-bottom:8px}
.f{padding:7px 0;border-top:1px solid var(--bd);font-size:14px}
.b{display:inline-block;min-width:76px;font-size:11px;font-weight:700;color:#fff;border-radius:6px;
padding:2px 6px;margin-right:8px;text-align:center}
.arbitrage .b{background:var(--arb)}.value .b{background:var(--val)}
.modell .b{background:var(--mod)}.avviker .b{background:var(--avv)}
.empty{color:var(--mut);text-align:center;padding:40px 0}
</style></head><body>
<h1>Betting-scanner</h1><div class="ts">Uppdaterad %%TS%% · %%N%% matcher med fynd</div>
<div class="bar" id="bar">
<button class="on" data-k="ALL">Alla</button><button data-k="ARBITRAGE">Arbitrage</button>
<button data-k="VALUE">Value</button><button data-k="MODELL">Modell</button>
<button data-k="AVVIKER">Avviker</button></div>
<div id="list">%%CARDS%%</div>
<p class="ts">Modellen är grov och odds ändras snabbt. Kontrollera alltid hos bolaget. Spela ansvarsfullt: stodlinjen.se, 020-819 100.</p>
<script>
const bar=document.getElementById('bar');
bar.addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;
bar.querySelectorAll('button').forEach(x=>x.classList.toggle('on',x===b));
const k=b.dataset.k;
document.querySelectorAll('.card').forEach(c=>{let any=false;
c.querySelectorAll('.f').forEach(f=>{const s=k==='ALL'||f.dataset.k===k;f.style.display=s?'':'none';if(s)any=true});
c.style.display=any?'':'none'})});
</script></body></html>"""


def write_html(report, path="betting_report.html"):
    cards = []
    for r in report:
        rows = "".join(
            f'<div class="f {k.lower()}" data-k="{k}"><span class="b">{k}</span>{html.escape(m)}</div>'
            for k, m in r["findings"])
        cards.append(
            f'<section class="card"><div class="lg">{html.escape(r["league"])} · '
            f'{html.escape(r["time"])}</div><h2>{html.escape(r["match"])}</h2>'
            f'<div class="st">Hemma: {html.escape(r["home"])}<br>Borta: {html.escape(r["away"])}</div>'
            f'{rows}</section>')
    body = "".join(cards) or '<div class="empty">Inga fynd just nu.</div>'
    page = (TEMPLATE.replace("%%CARDS%%", body).replace("%%N%%", str(len(report)))
            .replace("%%TS%%", datetime.datetime.now().strftime("%Y-%m-%d %H:%M")))
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(page)
    print(f"\nRapport sparad: {os.path.abspath(path)}")


# ---------- Main ----------
def main():
    if not ODDS_KEY:
        sys.exit("Sätt ODDS_API_KEY först.")
    report = []
    only = [x for x in os.getenv("LEAGUES", "").split(",") if x]
    for sport, code in LEAGUES.items():
        if only and sport not in only:
            continue
        print(f"\n=== {sport} ===")
        try:
            events = fetch_events(sport)
        except requests.RequestException as e:
            print(f"  fel: {e}")
            continue
        stats = team_stats(code)

        for ev in events:
            bm_lists = [ev.get("bookmakers", [])]
            if ENABLE_BTTS:
                bm_lists.append(fetch_btts(sport, ev["id"]))
            h = find_team(ev["home_team"], stats)
            a = find_team(ev["away_team"], stats)

            findings = []
            for (market, point), books in collect_groups(bm_lists).items():
                lbl = label(market, point)
                f, best = analyze_group(lbl, books, 3 if market == "h2h" else 2)
                findings += f + model_findings(lbl, market, point, best, h, a)
            if not findings:
                continue

            print(f"\n{ev['home_team']} - {ev['away_team']}  ({ev['commence_time']})")
            print(f"  Hemma: {fmt(h)}")
            print(f"  Borta: {fmt(a)}")
            for kind, msg in findings:
                print(f"  [{kind}] {msg}")
            report.append({
                "league": sport.replace("soccer_", "").replace("_", " ").title(),
                "time": ev["commence_time"].replace("T", " ").replace("Z", " UTC"),
                "match": f"{ev['home_team']} - {ev['away_team']}",
                "home": fmt(h), "away": fmt(a), "findings": findings,
            })
    write_html(report)


if __name__ == "__main__":
    main()
