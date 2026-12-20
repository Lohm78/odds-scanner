#!/usr/bin/env python3
"""
Betting-agent för fotboll: 1X2, Över/Under och BTTS.
- Odds: The Odds API (https://the-odds-api.com)
- Resultat/form: football-data.org (https://www.football-data.org); för skotska och danska ligorna Sportmonks (gratisplan)
- Skott, skott på mål, hörnor, kort, fouls: football-data.co.uk (gratis CSV, ingen nyckel)
- Odds på totalt antal hörnor och kort (valfritt, ENABLE_CC=1): The Odds API, kostar extra kvot

Flaggor:  ARBITRAGE, VALUE (mot no-vig-marknad), AVVIKER (odds över median),
          MODELL (försiktig Poisson-modell blandad med marknaden, bara O/U och BTTS).

TOPPLISTA: rangordnar de mest intressanta spelen (poäng 0-100) och visar dem överst.
Loggar VALUE-, MODELL- och TOPP-signaler till signals.csv, rättar dem mot verkliga resultat
vid senare körningar och visar träffprocent/ROI på rapportsidan (betting_report.html).

Setup:
    pip install requests
    export ODDS_API_KEY=...   FOOTBALL_DATA_KEY=...
    python betting_agent.py

Ingen garanti för vinst. Spela ansvarsfullt (stodlinjen.se, 020-819 100).
"""
import io
import os
import re
import sys
import csv
import math
import html
import difflib
import datetime
import statistics
import unicodedata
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
    "soccer_spl": "SPL",                    # Scottish Premiership
    "soccer_denmark_superliga": "DNK",      # Danish Superliga
}
# Ligor som inte finns gratis hos football-data.org hämtar resultat från Sportmonks (liga-id)
SM_LEAGUE = {"SPL": 501, "DNK": 271}
SM_KEY = os.getenv("SPORTMONKS_KEY")
SM_BASE = "https://api.sportmonks.com/v3/football"
LEAGUE_NAMES = {"soccer_epl": "Premier League", "soccer_spain_la_liga": "La Liga",
                "soccer_germany_bundesliga": "Bundesliga", "soccer_italy_serie_a": "Serie A",
                "soccer_france_ligue_one": "Ligue 1", "soccer_spl": "Scottish Premiership",
                "soccer_denmark_superliga": "Danish Superliga"}

REGIONS = os.getenv("REGIONS", "eu,uk")
ENABLE_BTTS = os.getenv("ENABLE_BTTS", "1") == "1"
LOG_FILE = os.getenv("LOG_FILE", "signals.csv")

VALUE_THRESHOLD = 0.04      # 4 % edge mot marknaden
OUTLIER_THRESHOLD = 0.08    # 8 % över medianodds
MODEL_THRESHOLD = 0.03      # edge efter blandning med marknaden
SHARP_BOOK = "pinnacle"
MIN_BOOKS = 3
# Bolag du kan spela hos. Övriga används bara som referens för "rättvisa" odds.
BETTABLE = {"unibet_se", "betsson", "nordicbet", "coolbet", "leovegas_se"}
MAX_ODDS = 8.0
ARB_MIN = 0.005

# Modellinställningar
W_MODEL = 0.30              # 30 % modell, 70 % marknad
K_PRIOR = 6                 # "låtsasmatcher" som drar lagens snitt mot ligasnittet
N_SPLIT = 8                 # antal senaste hemma-/bortamatcher som används
SIGNAL_KINDS = {"VALUE", "MODELL"}
N_X = 10                    # antal senaste matcher för skott/hörnor/kort
W_SHOTS = float(os.getenv("W_SHOTS", "0.35"))   # vikt för skottbaserad måluppskattning
def env_num(name, default):
    v = os.getenv(name)
    return float(v) if v else default


ENABLE_CC = os.getenv("ENABLE_CC", "0") == "1"       # odds på hörnor/kort (kostar extra API-kvot)
CC_FIELD = {"alternate_totals_corners": "corners", "alternate_totals_cards": "cards"}
CC_HOURS = env_num("CC_HOURS", 48)                   # bara matcher som börjar inom så många timmar
CC_MAX_EVENTS = int(env_num("CC_MAX_EVENTS", 3))     # max matcher per liga och körning
CC_MIN_BOOKS = 2
W_CC = 0.25                                          # modellens vikt för hörnor/kort
CSV_LEAGUE = {"PL": "E0", "PD": "SP1", "BL1": "D1", "SA": "I1", "FL1": "F1", "SPL": "SC0"}
STUCK_DAYS = env_num("STUCK_DAYS", 3)   # varna när en signal väntat längre än så
LOGGED_KINDS = SIGNAL_KINDS | {"TOPP"}

# Topplista: hårda krav, sedan poäng
TOP_N = 5
TOP_MIN_EDGE = 0.025        # minst 2,5 % edge mot MARKNADEN (inte bara modellen)
TOP_MAX_EDGE = 0.10         # över 10 % är oftast gamla odds
TOP_MAX_ODDS = 5.0
TOP_MAX_HOURS = 168         # max 7 dagar till avspark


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


def fetch_cc(sport, event_id):
    """Total hörnor/kort för en match. Kostar (antal marknader x antal regioner) kvotenheter."""
    try:
        r = api_get(f"https://api.the-odds-api.com/v4/sports/{sport}/events/{event_id}/odds",
                    {"markets": ",".join(CC_FIELD)})
        return r.json().get("bookmakers", [])
    except requests.RequestException as e:
        print(f"  (hörnor/kort misslyckades: {e})")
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
    return {"h2h": "1X2", "btts": "BTTS", "alternate_totals_corners": f"Hörnor O/U {point}",
            "alternate_totals_cards": f"Kort O/U {point}"}.get(market, f"O/U {point}")


def no_vig(outcomes):
    """Power-metod: tar mer marginal från outsiders än en proportionell metod."""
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


def analyze_group(lbl, books, expected, min_books=MIN_BOOKS):
    """Returnerar (texter, bästa odds, rättvisa sannolikheter, strukturerade signaler)."""
    books = {b: o for b, o in books.items() if len(o) == expected}
    if len(books) < min_books:
        return [], None, None, [], {}
    bet = {b: o for b, o in books.items() if b in BETTABLE}
    if not bet:
        return [], None, None, [], {}
    names = list(next(iter(books.values())).keys())
    out, sigs = [], []

    best = {n: max(((o[n], b) for b, o in bet.items() if n in o), key=lambda x: x[0])
            for n in names}
    margin = sum(1 / best[n][0] for n in names)
    if margin < 1 - ARB_MIN:
        out.append(("ARBITRAGE", f"{lbl}: {(1 / margin - 1) * 100:.2f}% garanterat | "
                    + ", ".join(f"{n} @{best[n][0]} ({best[n][1]})" for n in names)))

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
                sigs.append({"kind": "VALUE", "selection": n, "book": b,
                             "odds": odds[n], "prob": fair[n], "edge": edge})

    for n in names:
        med = statistics.median(o[n] for o in books.values())
        for b, o in bet.items():
            if o[n] >= med * (1 + OUTLIER_THRESHOLD) and o[n] <= MAX_ODDS:
                out.append(("AVVIKER", f"{lbl}: {n} @{o[n]} hos {b} (median {med:.2f})"))
    cand = {}
    for n in names:
        nb = sum(1 for o in bet.values() if o[n] * fair[n] - 1 >= 0.015)
        cand[n] = {"odds": best[n][0], "book": best[n][1], "fair": fair[n],
                   "edge_mkt": best[n][0] * fair[n] - 1, "n_books": nb}
    return out, best, fair, sigs, cand


# ---------- Namn ----------
STOP = {"fc", "cf", "afc", "sc", "ssc", "ac", "as", "cd", "ca", "fsv", "tsg", "vfb",
        "vfl", "sv", "rc", "us", "ud", "1", "04", "05"}


def norm(name):
    n = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode().lower()
    n = re.sub(r"[^a-z0-9 ]", " ", n.replace("&", " and "))
    return " ".join(t for t in n.split() if t not in STOP)


ALIAS = {
    "man united": "manchester united", "man city": "manchester city",
    "nott m forest": "nottingham forest", "spurs": "tottenham hotspur",
    "tottenham": "tottenham hotspur", "wolves": "wolverhampton wanderers",
    "newcastle": "newcastle united", "west ham": "west ham united",
    "brighton": "brighton and hove albion", "leeds": "leeds united",
    "ipswich": "ipswich town", "leicester": "leicester city", "hull": "hull city",
    "coventry": "coventry city", "norwich": "norwich city", "west brom": "west bromwich albion",
    "ath madrid": "atletico madrid", "ath bilbao": "athletic bilbao", "sociedad": "real sociedad",
    "vallecano": "rayo vallecano", "betis": "real betis", "celta": "celta vigo",
    "espanol": "espanyol", "m gladbach": "borussia monchengladbach",
    "dortmund": "borussia dortmund", "leverkusen": "bayer leverkusen",
    "ein frankfurt": "eintracht frankfurt", "paris sg": "paris saint germain",
    "inter": "inter milan", "lyon": "olympique lyonnais", "st etienne": "saint etienne",
    "man utd": "manchester united", "olympique de marseille": "marseille",
    "stade rennais": "rennes", "kbenhavn": "copenhagen",
    "parma calcio 1913": "parma", "santander": "real racing club de santander",
    "racing santander": "real racing club de santander",
    "deportivo alaves": "alaves", "stade brestois 29": "brest",
    "rcd espanyol de barcelona": "espanyol", "stade rennais 1901": "rennes",
}


def an(name):
    n = norm(name)
    return ALIAS.get(n, n)


def sim(a, b):
    return difflib.SequenceMatcher(None, an(a), an(b)).ratio()


def find_team(name, stats):
    best, score = None, 0.6
    for k in stats:
        s = sim(name, k)
        if s >= score:
            best, score = k, s
    return stats[best] if best else None


# ---------- Statistik & modell ----------
_cache, _league, _results = {}, {}, {}


def _sm_json(url):
    r = requests.get(url, headers={"Authorization": SM_KEY}, timeout=30)
    if r.status_code in (401, 403):
        r = requests.get(url + "&api_token=" + SM_KEY, timeout=30)
    if r.status_code in (400, 422) and "&filters=" in url:
        return _sm_json(re.sub(r"&filters=[^&]*", "", url))
    r.raise_for_status()
    return r.json()


def sportmonks_matches(code):
    """Avslutade matcher (senaste 150 dagarna) för en liga från Sportmonks, i samma format som football-data.org."""
    lid = SM_LEAGUE[code]
    today = datetime.datetime.now(UTC).date()
    start = today - datetime.timedelta(days=150)
    out, page = [], 1
    while page <= 15:
        data = _sm_json(f"{SM_BASE}/fixtures/between/{start}/{today}?include=participants;scores;state"
                        f"&filters=fixtureLeagues:{lid}&per_page=50&page={page}")
        for f in data.get("data") or []:
            if f.get("league_id") != lid or (f.get("state") or {}).get("short_name") not in ("FT", "AET", "FT_PEN"):
                continue
            names = {(p.get("meta") or {}).get("location"): p.get("name") for p in f.get("participants") or []}
            goals = {}
            for sc in f.get("scores") or []:
                if sc.get("description") == "CURRENT":
                    goals[(sc.get("score") or {}).get("participant")] = (sc.get("score") or {}).get("goals")
            if not (names.get("home") and names.get("away")) or None in (goals.get("home"), goals.get("away")):
                continue
            try:
                d = datetime.datetime.strptime(f["starting_at"], "%Y-%m-%d %H:%M:%S").strftime("%Y-%m-%dT%H:%M:%SZ")
            except (KeyError, ValueError):
                continue
            out.append({"home": names["home"], "away": names["away"], "date": d,
                        "hg": int(goals["home"]), "ag": int(goals["away"])})
        if not (data.get("pagination") or {}).get("has_more"):
            break
        page += 1
    return sorted(out, key=lambda m: m["date"])


def team_stats(code):
    if code in _cache:
        return _cache[code]
    if code in SM_LEAGUE:
        if not SM_KEY:
            print("  (SPORTMONKS_KEY saknas: ingen form/statistik och inga resultat för den här ligan)")
            return {}
        try:
            matches = sportmonks_matches(code)
        except requests.RequestException as e:
            body = e.response.text[:200] if getattr(e, "response", None) is not None else ""
            print(f"  (Sportmonks misslyckades: {e} | svar: {body})")
            return {}
    else:
        if not FD_KEY:
            return {}
        try:
            r = requests.get(f"https://api.football-data.org/v4/competitions/{code}/matches",
                             headers={"X-Auth-Token": FD_KEY},
                             params={"status": "FINISHED"}, timeout=20)
            r.raise_for_status()
        except requests.RequestException as e:
            body = e.response.text[:300] if getattr(e, "response", None) is not None else ""
            print(f"  (statistik misslyckades: {e} | svar: {body})")
            return {}
        matches = []
        for m in sorted(r.json()["matches"], key=lambda x: x["utcDate"]):
            hg, ag = m["score"]["fullTime"]["home"], m["score"]["fullTime"]["away"]
            if hg is not None:
                matches.append({"home": m["homeTeam"]["name"], "away": m["awayTeam"]["name"],
                                "date": m["utcDate"], "hg": hg, "ag": ag})
    return build_team_stats(code, matches)


def build_team_stats(code, matches):
    games = defaultdict(list)       # lag -> [(hemma?, gjorda, insläppta)]
    results, hg_tot, ag_tot, n_tot = [], 0, 0, 0
    for m in matches:
        hg, ag, h, a = m["hg"], m["ag"], m["home"], m["away"]
        games[h].append((True, hg, ag))
        games[a].append((False, ag, hg))
        results.append(m)
        hg_tot, ag_tot, n_tot = hg_tot + hg, ag_tot + ag, n_tot + 1

    _league[code] = {"home": hg_tot / n_tot if n_tot else 1.5,
                     "away": ag_tot / n_tot if n_tot else 1.2}
    _results[code] = results

    out = {}
    for t, g in games.items():
        l10, l5 = g[-10:], g[-5:]
        home = [x for x in g if x[0]][-N_SPLIT:]
        away = [x for x in g if not x[0]][-N_SPLIT:]
        n = len(l10)
        out[t] = {
            "form": "".join("V" if f > a else "O" if f == a else "F" for _, f, a in l5),
            "gf": sum(f for _, f, _ in l10) / n,
            "ga": sum(a for _, _, a in l10) / n,
            "o25": sum(f + a > 2.5 for _, f, a in l10) / n,
            "btts": sum(f > 0 and a > 0 for _, f, a in l10) / n,
            "n": n,
            "hgf": sum(f for _, f, _ in home), "hga": sum(a for _, _, a in home), "hn": len(home),
            "agf": sum(f for _, f, _ in away), "aga": sum(a for _, _, a in away), "an": len(away),
        }
    _cache[code] = out
    return out


# ---------- Extra statistik (skott, hörnor, kort) ----------
_xcache, _xleague, _xresults = {}, {}, {}


def season_codes(now):
    start = now.year if now.month >= 7 else now.year - 1
    return f"{start % 100:02d}{(start + 1) % 100:02d}", f"{(start - 1) % 100:02d}{start % 100:02d}"


def fetch_csv_rows(season, name):
    r = requests.get(f"https://www.football-data.co.uk/mmz4281/{season}/{name}.csv", timeout=25)
    r.raise_for_status()
    return list(csv.DictReader(io.StringIO(r.content.decode("utf-8-sig", errors="replace"))))


def _num(r, k):
    try:
        v = r.get(k)
        return float(v) if v not in (None, "") else None
    except (ValueError, TypeError):
        return None


def _mean(xs):
    xs = [x for x in xs if x is not None]
    return sum(xs) / len(xs) if xs else None


def _side(r, p):
    return {"g": _num(r, f"FT{p}G"), "s": _num(r, f"{p}S"), "t": _num(r, f"{p}ST"),
            "c": _num(r, f"{p}C"), "f": _num(r, f"{p}F"),
            "y": _num(r, f"{p}Y"), "r": _num(r, f"{p}R")}


def parse_csv_date(txt):
    for f in ("%d/%m/%Y", "%d/%m/%y"):
        try:
            return datetime.datetime.strptime(txt.strip(), f).date()
        except ValueError:
            pass
    return None


def extra_stats(code):
    """Snitt per lag över senaste N_X matcherna: gjorda/insläppta mål, skott, skott på mål,
    hörnor, kort och fouls. Källa: football-data.co.uk."""
    if code in _xcache:
        return _xcache[code]
    name = CSV_LEAGUE.get(code)
    if not name:
        return {}
    cur, prev = season_codes(datetime.datetime.now(UTC))
    try:
        rows = [r for r in fetch_csv_rows(cur, name) if _num(r, "FTHG") is not None]
        if len(rows) < 60:
            try:
                rows = [r for r in fetch_csv_rows(prev, name) if _num(r, "FTHG") is not None] + rows
            except requests.RequestException:
                pass
    except requests.RequestException as e:
        print(f"  (extra statistik misslyckades: {e})")
        return {}

    games, all_g, all_t, xres = defaultdict(list), [], [], []
    for r in rows:
        hm, aw = _side(r, "H"), _side(r, "A")
        d = parse_csv_date(r.get("Date", ""))
        if d and r.get("HomeTeam") and r.get("AwayTeam"):
            xres.append({"home": r["HomeTeam"], "away": r["AwayTeam"], "date": d,
                         "corners": None if None in (hm["c"], aw["c"]) else hm["c"] + aw["c"],
                         "cards": None if None in (hm["y"], aw["y"]) else
                         hm["y"] + aw["y"] + (hm["r"] or 0) + (aw["r"] or 0)})
        for team, own, opp in ((r.get("HomeTeam"), hm, aw), (r.get("AwayTeam"), aw, hm)):
            if not team:
                continue
            games[team].append({"gf": own["g"], "ga": opp["g"], "sf": own["s"], "sa": opp["s"],
                                "tf": own["t"], "ta": opp["t"], "cf": own["c"], "ca": opp["c"],
                                "yf": own["y"], "rf": own["r"], "ff": own["f"]})
            all_g.append(own["g"])
            all_t.append(own["t"])

    out = {}
    for t, g in games.items():
        last = g[-N_X:]
        d = {k: _mean([x[k] for x in last]) for k in last[0]}
        d["n"] = len(last)
        out[t] = d
    gm, tm = _mean(all_g), _mean(all_t)
    if gm and tm:
        _xleague[code] = {"goals": gm, "sot": tm, "conv": gm / tm}
    _xcache[code] = out
    _xresults[code] = xres
    return out


def _v(x, d=1):
    return "–" if x is None else f"{x:.{d}f}"


def fmt_x(x):
    if not x:
        return "n/a"
    return (f"skott {_v(x['sf'])} (mot {_v(x['sa'])}) | på mål {_v(x['tf'])} ({_v(x['ta'])}) | "
            f"hörnor {_v(x['cf'])} ({_v(x['ca'])}) | gula {_v(x['yf'])} | röda {_v(x['rf'], 2)} | "
            f"fouls {_v(x['ff'])}")


def match_expect(hx, ax):
    """Grov förväntan för matchen: medelvärde av lagets egna snitt och motståndarens insläppta."""
    if not (hx and ax):
        return ""
    parts = []
    if None not in (hx["cf"], hx["ca"], ax["cf"], ax["ca"]):
        parts.append(f"hörnor ~{(hx['cf'] + ax['ca']) / 2 + (ax['cf'] + hx['ca']) / 2:.1f}")
    if None not in (hx["yf"], ax["yf"]):
        parts.append(f"gula ~{hx['yf'] + ax['yf']:.1f}")
    if None not in (hx["rf"], ax["rf"]):
        parts.append(f"röda ~{hx['rf'] + ax['rf']:.2f}")
    if None not in (hx["sf"], hx["sa"], ax["sf"], ax["sa"]):
        parts.append(f"skott ~{(hx['sf'] + ax['sa']) / 2 + (ax['sf'] + hx['sa']) / 2:.0f}")
    if None not in (hx["tf"], hx["ta"], ax["tf"], ax["ta"]):
        parts.append(f"på mål ~{(hx['tf'] + ax['ta']) / 2 + (ax['tf'] + hx['ta']) / 2:.1f}")
    return "Förväntat i matchen (grovt snitt): " + " | ".join(parts) if parts else ""


def fmt(s):
    if not s:
        return "n/a"
    return (f"{s['form']} | mål {s['gf']:.1f}-{s['ga']:.1f} | "
            f">2.5: {s['o25'] * 100:.0f}% | BTTS: {s['btts'] * 100:.0f}% (sen {s['n']} matcher)")


def shrink(total, n, prior):
    return (total + K_PRIOR * prior) / (n + K_PRIOR)


def expected_goals(h, a, lg, hx=None, ax=None, lgx=None):
    """Hemma-/borta-uppdelat, dragit mot ligasnittet. Blandas med en skottbaserad
    uppskattning (skott på mål x ligans målandel) när skottdata finns."""
    lh = (shrink(h["hgf"], h["hn"], lg["home"]) + shrink(a["aga"], a["an"], lg["home"])) / 2
    la = (shrink(a["agf"], a["an"], lg["away"]) + shrink(h["hga"], h["hn"], lg["away"])) / 2
    need = ("tf", "ta")
    if (W_SHOTS > 0 and hx and ax and lgx and all(hx.get(k) is not None for k in need)
            and all(ax.get(k) is not None for k in need)):
        def sh(x, k):
            return shrink(x[k] * x["n"], x["n"], lgx["sot"])
        avg = (lg["home"] + lg["away"]) / 2
        lh_s = (sh(hx, "tf") + sh(ax, "ta")) / 2 * lgx["conv"] * lg["home"] / avg
        la_s = (sh(ax, "tf") + sh(hx, "ta")) / 2 * lgx["conv"] * lg["away"] / avg
        lh = (1 - W_SHOTS) * lh + W_SHOTS * lh_s
        la = (1 - W_SHOTS) * la + W_SHOTS * la_s
    return lh, la


def pois_cdf(k, lam):
    return sum(math.exp(-lam) * lam ** i / math.factorial(i) for i in range(k + 1))


def cc_lambda(market, hx, ax):
    """Förväntat antal hörnor eller kort (gula + röda) i matchen, utifrån lagens snitt."""
    if not (hx and ax):
        return None
    if market == "alternate_totals_corners":
        v = (hx["cf"], hx["ca"], ax["cf"], ax["ca"])
        return None if None in v else (v[0] + v[3]) / 2 + (v[2] + v[1]) / 2
    if market == "alternate_totals_cards":
        if None in (hx["yf"], ax["yf"]):
            return None
        return hx["yf"] + (hx["rf"] or 0) + ax["yf"] + (ax["rf"] or 0)
    return None


def model_probs(market, point, h, a, lg, hx=None, ax=None, lgx=None):
    """Modellens råa sannolikheter per utfall, eller None om modell saknas."""
    if market in CC_FIELD:
        lam = cc_lambda(market, hx, ax)
        if lam is None or point is None or point % 1 != 0.5:
            return None
        over = 1 - pois_cdf(int(point), lam)
        return {"Over": over, "Under": 1 - over}
    if not (h and a and lg):
        return None
    lh, la = expected_goals(h, a, lg, hx, ax, lgx)
    if market == "btts":
        pm = (1 - math.exp(-lh)) * (1 - math.exp(-la))
        return {"Yes": pm, "No": 1 - pm}
    if market == "totals" and point is not None and point % 1 == 0.5:
        over = 1 - pois_cdf(int(point), lh + la)
        return {"Over": over, "Under": 1 - over}
    return None


def model_findings(lbl, market, point, best, fair, h, a, lg, hx=None, ax=None, lgx=None):
    probs = model_probs(market, point, h, a, lg, hx, ax, lgx)
    if not (best and fair and probs):
        return [], []
    out, sigs = [], []
    for n, p_model in probs.items():
        if n not in best or n not in fair or best[n][0] > MAX_ODDS:
            continue
        p_mkt = fair[n]
        w = W_CC if market in CC_FIELD else W_MODEL
        p_blend = w * p_model + (1 - w) * p_mkt
        edge = best[n][0] * p_blend - 1
        if edge >= MODEL_THRESHOLD:
            out.append(("MODELL", f"{lbl}: {n} @{best[n][0]} ({best[n][1]}) | marknad "
                        f"{p_mkt * 100:.0f}% | modell {p_model * 100:.0f}% | blandad "
                        f"{p_blend * 100:.0f}% | edge {edge * 100:.1f}%"))
            sigs.append({"kind": "MODELL", "selection": n, "book": best[n][1],
                         "odds": best[n][0], "prob": p_blend, "edge": edge})
    return out, sigs


def score_pick(c, p_model, hours):
    """Poäng 0-100. Edge mot marknaden väger tyngst; modellen kan bara stödja eller dra ned."""
    why = [f"edge mot marknaden {c['edge_mkt'] * 100:.1f}%"]
    pts = min(c["edge_mkt"], 0.08) / 0.08 * 40
    nb = c["n_books"]
    pts += min(nb, 3) / 3 * 20
    why.append(f"{nb} av dina bolag ligger över marknaden")
    if p_model is not None:
        if p_model >= c["fair"]:
            pts += 20
            why.append("modellen håller med")
        elif p_model < c["fair"] - 0.03:
            pts -= 10
            why.append("modellen håller INTE med")
        else:
            why.append("modellen neutral")
    if c["odds"] <= 3.5:
        pts += 10
    elif c["odds"] <= 5:
        pts += 5
    if hours <= 48:
        pts += 10
    elif hours <= 96:
        pts += 5
    when = f"om {hours:.0f} h" if hours < 48 else f"om {hours / 24:.0f} dagar"
    why.append(f"avspark {when}")
    return max(0, min(100, round(pts))), why


# ---------- Signallogg ----------
FIELDS = ["id", "logged_at", "commence_time", "sport", "code", "event_id", "home", "away",
          "kind", "market", "point", "selection", "book", "odds", "prob", "edge",
          "status", "profit", "score"]
UTC = datetime.timezone.utc
try:
    from zoneinfo import ZoneInfo
    TZ = ZoneInfo("Europe/Stockholm")
except Exception:  # saknar tidszonsdata (t.ex. Windows utan tzdata)
    TZ = UTC
WD = ["mån", "tis", "ons", "tors", "fre", "lör", "sön"]
MON = ["jan", "feb", "mar", "apr", "maj", "jun", "jul", "aug", "sep", "okt", "nov", "dec"]


def parse_t(s):
    return datetime.datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=UTC)


def local_dt(iso):
    return parse_t(iso).astimezone(TZ)


def fmt_time(iso):
    return local_dt(iso).strftime("%Y-%m-%d %H:%M")


def date_key(iso):
    return local_dt(iso).strftime("%Y-%m-%d")


def day_label(key):
    d = datetime.date.fromisoformat(key)
    today = datetime.datetime.now(TZ).date()
    if d == today:
        return "Idag"
    if d == today + datetime.timedelta(days=1):
        return "Imorgon"
    return f"{WD[d.weekday()].capitalize()} {d.day} {MON[d.month - 1]}"


def make_row(now, info, kind, selection, book, odds, prob, edge, score=""):
    return {"id": f"{info['event_id']}|{info['market']}|{info['point']}|{selection}|{kind}",
            "logged_at": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
            "commence_time": info["commence_time"], "sport": info["sport"], "code": info["code"],
            "event_id": info["event_id"], "home": info["home"], "away": info["away"],
            "kind": kind, "market": info["market"],
            "point": "" if info["point"] is None else info["point"], "selection": selection,
            "book": book, "odds": odds, "prob": round(prob, 4), "edge": round(edge, 4),
            "status": "pending", "profit": "", "score": score}


def load_log():
    if not os.path.exists(LOG_FILE):
        return []
    with open(LOG_FILE, newline="", encoding="utf-8") as fh:
        return list(csv.DictReader(fh))


def save_log(rows):
    with open(LOG_FILE, "w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=FIELDS)
        w.writeheader()
        w.writerows(rows)


def did_win(row, hg, ag):
    sel, mk = row["selection"], row["market"]
    if mk == "h2h":
        return (hg > ag) if sel == row["home"] else (ag > hg) if sel == row["away"] else hg == ag
    if mk == "totals":
        total, pt = hg + ag, float(row["point"])
        return total > pt if sel == "Over" else total < pt
    if mk == "btts":
        both = hg > 0 and ag > 0
        return both if sel == "Yes" else not both
    return None


def find_result(row, results):
    t0, best, score = parse_t(row["commence_time"]), None, 0
    for r in results:
        if abs((parse_t(r["date"]) - t0).total_seconds()) > 36 * 3600:
            continue
        s1, s2 = sim(row["home"], r["home"]), sim(row["away"], r["away"])
        if s1 >= 0.6 and s2 >= 0.6 and s1 + s2 > score:
            best, score = r, s1 + s2
    return best


def find_xvalue(row):
    """Faktiskt antal hörnor/kort från football-data.co.uk-CSV (kan släpa några dagar)."""
    t0 = parse_t(row["commence_time"]).date()
    best, score = None, 0
    for r in _xresults.get(row["code"], []):
        if abs((r["date"] - t0).days) > 1:
            continue
        s1, s2 = sim(row["home"], r["home"]), sim(row["away"], r["away"])
        if s1 >= 0.6 and s2 >= 0.6 and s1 + s2 > score:
            best, score = r, s1 + s2
    return best.get(CC_FIELD[row["market"]]) if best else None


def settle(log):
    now, done = datetime.datetime.now(UTC), 0
    for row in log:
        if row["status"] != "pending":
            continue
        if parse_t(row["commence_time"]) + datetime.timedelta(hours=3) > now:
            continue
        if row["market"] in CC_FIELD:
            val = find_xvalue(row)
            if val is None:
                continue
            pt = float(row["point"])
            won = val > pt if row["selection"] == "Over" else val < pt
        else:
            res = find_result(row, _results.get(row["code"], []))
            if not res:
                continue
            won = did_win(row, res["hg"], res["ag"])
            if won is None:
                continue
        row["status"] = "won" if won else "lost"
        row["profit"] = round(float(row["odds"]) - 1, 4) if won else -1.0
        done += 1
    return done


def stuck_report(log, now):
    """Signaler som legat som väntande längre än STUCK_DAYS: varför, och förslag på alias."""
    groups = {}
    for r in log:
        if r["status"] != "pending":
            continue
        if now - parse_t(r["commence_time"]) < datetime.timedelta(days=STUCK_DAYS):
            continue
        key = (r["code"], r["home"], r["away"], r["commence_time"])
        g = groups.setdefault(key, {"code": r["code"], "home": r["home"], "away": r["away"],
                                    "commence_time": r["commence_time"], "n": 0, "cc": False})
        g["n"] += 1
        g["cc"] = g["cc"] or r["market"] in CC_FIELD
    out = []
    for g in groups.values():
        t0 = parse_t(g["commence_time"])
        if g["cc"]:
            pool = _xresults.get(g["code"], [])
            window = [r for r in pool if abs((r["date"] - t0.date()).days) <= 1]
        else:
            pool = _results.get(g["code"], [])
            window = [r for r in pool if abs((parse_t(r["date"]) - t0).total_seconds()) <= 36 * 3600]
        g["alias"] = []
        if not pool:
            g["reason"] = ("inga resultat inlästa för ligan (kontrollera nycklarna och felrader högre upp i loggen)"
                           if not g["cc"] else "ingen CSV-statistik inläst för ligan")
        elif not window:
            g["reason"] = ("ingen avslutad match hos källan inom ±36 timmar (uppskjuten, eller resultatet är "
                           "ännu inte inlagt)")
        else:
            best = max(window, key=lambda r: sim(g["home"], r["home"]) + sim(g["away"], r["away"]))
            s1, s2 = sim(g["home"], best["home"]), sim(g["away"], best["away"])
            if s1 >= 0.6 and s2 >= 0.6:
                g["reason"] = "lagnamnen matchar men signalen blev ändå inte rättad (kontrollera marknad och linje)"
            elif s1 + s2 < 0.9:
                g["reason"] = f"ingen trolig match hos källan (närmast: {best['home']} - {best['away']})"
            else:
                g["reason"] = "lagnamn matchar inte mellan odds-källan och resultat-källan"
                for mine, src, sc in ((g["home"], best["home"], s1), (g["away"], best["away"], s2)):
                    if sc < 0.6:
                        g["alias"].append(f'"{norm(src)}": "{an(mine)}",   # {src} = {mine}')
        out.append(g)
    return sorted(out, key=lambda g: g["commence_time"])


def stuck_text(stuck):
    lines = [f"\n=== VARNING: {sum(g['n'] for g in stuck)} signaler på {len(stuck)} matcher har väntat "
             f"längre än {STUCK_DAYS:g} dagar ==="]
    for g in stuck:
        lines.append(f"  {g['home']} - {g['away']} ({fmt_time(g['commence_time'])}, {g['n']} signaler): {g['reason']}")
        lines += [f"      lägg till i ALIAS: {a}" for a in g["alias"]]
    return "\n".join(lines)


def stuck_html(stuck):
    if not stuck:
        return ""
    rows = ""
    for g in stuck:
        al = "".join(f"<br><code>{html.escape(a)}</code>" for a in g["alias"])
        rows += (f'<div class="f"><b>{html.escape(g["home"])} - {html.escape(g["away"])}</b> '
                 f'({html.escape(fmt_time(g["commence_time"]))}, {g["n"]} signaler)<br>'
                 f'{html.escape(g["reason"])}{al}</div>')
    return ('<section class="card"><div class="lg" style="color:#dc2626">Varning: signaler som inte kunnat rättas</div>'
            f'{rows}<div class="st">Väntat längre än {STUCK_DAYS:g} dagar. Alias-raderna läggs i ALIAS-listan i '
            'betting_agent.py.</div></section>')


def summarize(log):
    out = {}
    for kind in sorted(LOGGED_KINDS):
        rows = [r for r in log if r["kind"] == kind]
        done = [r for r in rows if r["status"] in ("won", "lost")]
        n = len(done)
        wins = sum(r["status"] == "won" for r in done)
        profit = sum(float(r["profit"]) for r in done)
        out[kind] = {
            "n": n, "wins": wins, "pending": sum(r["status"] == "pending" for r in rows),
            "hit": wins / n if n else None, "roi": profit / n if n else None,
            "exp": (sum(float(r["prob"]) for r in done) / n) if n else None,
        }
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
table{width:100%;border-collapse:collapse;font-size:14px;margin-top:6px}
th,td{text-align:right;padding:5px 4px;border-top:1px solid var(--bd)}
th:first-child,td:first-child{text-align:left}th{font-weight:600;color:var(--mut);font-size:12px}
.pick{padding:9px 0;border-top:1px solid var(--bd)}.pick:first-of-type{border-top:0}
.lv{display:grid;grid-template-columns:52px 1fr 52px 1fr 16px;gap:6px;align-items:center;padding:5px 0;border-top:1px solid var(--bd);font-size:14px}
.lv .th{text-align:right}.lv .ls{text-align:center;font-weight:700}.lt{font-size:12px;color:var(--mut)}
.lv.in .lt{color:#dc2626;font-weight:700}.lstar{color:var(--avv)}.lgl{margin-top:10px}
.rank{font-weight:700;color:var(--mut);margin-right:6px}.sc{float:right;font-size:12px;font-weight:700;color:var(--val)}
</style></head><body>
<h1>Betting-scanner</h1><div class="ts">Uppdaterad %%TS%% · %%N%% matcher med fynd</div>
<section class="card" id="live"><div class="lg">Live idag · <span id="live-ts">hämtar…</span></div>
<div id="live-body">Hämtar matcher…</div>
<div id="live-err" class="st" style="color:#dc2626"></div>
<div class="st" style="margin-top:8px">Resultat från ESPN:s öppna API, uppdateras var 45:e sekund medan sidan är öppen. ★ = matchen finns i din lista nedan.</div></section>
%%PICKS%%
%%SUMMARY%%
%%WARN%%
%%DAYS%%
<div class="bar" id="bar">
<button class="on" data-k="ALL">Alla typer</button><button data-k="ARBITRAGE">Arbitrage</button>
<button data-k="VALUE">Value</button><button data-k="MODELL">Modell</button>
<button data-k="AVVIKER">Avviker</button></div>
<div id="list">%%CARDS%%</div>
<p class="ts">Modellen är grov och odds ändras snabbt. Kontrollera alltid hos bolaget. Spela ansvarsfullt: stodlinjen.se, 020-819 100.</p>
<script>
const S={k:'ALL',d:'ALL'};
function setOn(bar,btn){bar.querySelectorAll('button').forEach(x=>x.classList.toggle('on',x===btn));}
function apply(){
document.querySelectorAll('#list .card').forEach(c=>{
const dayOk=S.d==='ALL'||c.dataset.d===S.d;let any=false;
c.querySelectorAll('.f').forEach(f=>{const s=dayOk&&(S.k==='ALL'||f.dataset.k===S.k);f.style.display=s?'':'none';if(s)any=true});
c.style.display=any?'':'none'});
let n=0;document.querySelectorAll('#picks .pick').forEach(p=>{const s=S.d==='ALL'||p.dataset.d===S.d;p.style.display=s?'':'none';if(s)n++});
const e=document.getElementById('pk-empty');if(e)e.style.display=n?'none':'';
}
document.getElementById('bar').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;setOn(e.currentTarget,b);S.k=b.dataset.k;apply()});
const db=document.getElementById('dbar');
if(db)db.addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;setOn(db,b);S.d=b.dataset.d;apply()});
</script>
<script>
(function(){
const LEAGUES=[['eng.1','Premier League'],['esp.1','La Liga'],['ger.1','Bundesliga'],['ita.1','Serie A'],['fra.1','Ligue 1'],['sco.1','Scottish Premiership'],['den.1','Danish Superliga']];
const TZ='Europe/Stockholm';
const fDate=new Intl.DateTimeFormat('sv-SE',{timeZone:TZ,year:'numeric',month:'2-digit',day:'2-digit'});
const fTime=new Intl.DateTimeFormat('sv-SE',{timeZone:TZ,hour:'2-digit',minute:'2-digit'});
const dkey=d=>fDate.format(d);
const esc=s=>String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;');
const norm=s=>String(s).toLowerCase().replace(/&/g,'and').normalize('NFD').replace(/[^a-z0-9]/g,'');
function range(){const n=Date.now();const c=t=>dkey(new Date(t)).replace(/-/g,'');return c(n-864e5)+'-'+c(n+864e5);}
let had=false;
async function getEv(url){
const r=await fetch(url);
if(!r.ok)throw new Error('HTTP '+r.status);
const j=await r.json();
return j.events||[];
}
async function one(l){
const base='https://site.api.espn.com/apis/site/v2/sports/soccer/'+l[0]+'/scoreboard';
const t=dkey(new Date()).replace(/-/g,'');
let evs=[],err=null;
try{evs=await getEv(base+'?limit=100&dates='+t);}
catch(e){err=(e&&e.message)||'nätverksfel';}
if(err||!evs.length){
try{const alt=await getEv(base+'?limit=100');if(alt.length){evs=alt;err=null;}else if(err){err=null;}}
catch(e2){}
}
return {name:l[1],events:evs,err:err};
}
async function load(){
const body=document.getElementById('live-body'),ts=document.getElementById('live-ts'),eb=document.getElementById('live-err');
try{
const res=await Promise.all(LEAGUES.map(one));
const errs=res.filter(x=>x.err);
const today=dkey(new Date());
const cards=[].slice.call(document.querySelectorAll('#list .card,#picks')).map(c=>norm(c.textContent));
let html='',total=0,live=0;const cnt=[];
res.forEach(function(p){
const evs=p.events.filter(e=>dkey(new Date(e.date))===today).sort((a,b)=>new Date(a.date)-new Date(b.date));
cnt.push(p.name+': '+p.events.length+' hämtade, '+evs.length+' idag');
if(!evs.length)return;
html+='<div class="lg lgl">'+esc(p.name)+'</div>';
evs.forEach(function(e){
const c=(e.competitions||[])[0]||{},cs=c.competitors||[];
const h=cs.find(x=>x.homeAway==='home')||cs[0]||{},a=cs.find(x=>x.homeAway==='away')||cs[1]||{};
const hn=(h.team&&(h.team.displayName||h.team.name))||'?',an=(a.team&&(a.team.displayName||a.team.name))||'?';
const st=(e.status&&e.status.type)||{},state=st.state||'pre';
let label,cls='';
if(state==='in'){live++;const det=(st.shortDetail||'')+' '+(st.detail||'');label=/HT|Half/i.test(det)?'Paus':((e.status&&e.status.displayClock)||st.shortDetail||'Live');cls='in';}
else if(state==='post'){label=/POSTPONED|CANCEL|SUSPEND|ABANDON/i.test(st.name||'')?'Inställd':'Slut';cls='post';}
else label=fTime.format(new Date(e.date));
const score=state==='pre'?'–':((h.score!=null?h.score:0)+' – '+(a.score!=null?a.score:0));
const nh=norm(hn),na=norm(an),star=cards.some(t=>t.includes(nh)&&t.includes(na));
total++;
html+='<div class="lv '+cls+'"><span class="lt">'+esc(label)+'</span><span class="th">'+esc(hn)+'</span><span class="ls">'+score+'</span><span class="ta">'+esc(an)+'</span>'+(star?'<span class="lstar" title="Finns i din lista">★</span>':'<span></span>')+'</div>';
});});
if(errs.length===res.length){
if(!had)body.innerHTML='<div class="st">Livedata kunde inte hämtas.</div>';
}else{
body.innerHTML=total?html:'<div class="st">Inga matcher i ligorna idag.<br>ESPN gav: '+esc(cnt.join(' · '))+'</div>';had=true;
}
let msg='';
if(errs.length){
msg=(errs.length===res.length?'Ingen liga kunde hämtas. ':'Misslyckades: ')+errs.map(x=>x.name+': '+x.err).join(', ');
if(errs.some(x=>/fetch|load failed|network|cors/i.test(x.err)))msg+=' (webbläsaren verkar blockera anropet, t.ex. CORS eller ett tillägg)';
}
eb.textContent=msg;
ts.textContent=errs.length===res.length?'senaste försöket misslyckades':total+' matcher'+(live?', '+live+' pågår':'')+' · '+new Date().toLocaleTimeString('sv-SE',{timeZone:TZ});
}catch(err){
eb.textContent='Fel i sidans kod: '+(err&&err.message);
ts.textContent='fel';
}}
load();
setInterval(function(){if(!document.hidden)load();},45000);
})();
</script>
</body></html>"""


def pct(x):
    return "–" if x is None else f"{x * 100:.1f}%"


def summary_html(summ):
    rows = ""
    for kind, s in summ.items():
        roi = "–" if s["roi"] is None else f"{s['roi'] * 100:+.1f}%"
        rows += (f"<tr><td>{kind}</td><td>{s['n']}</td><td>{pct(s['hit'])}</td>"
                 f"<td>{pct(s['exp'])}</td><td>{roi}</td><td>{s['pending']}</td></tr>")
    return ('<section class="card"><div class="lg">Utvärdering av egna signaler (1 enhet per spel)</div>'
            '<table><tr><th>Typ</th><th>Avgjorda</th><th>Träff</th><th>Förväntad</th>'
            f'<th>ROI</th><th>Väntar</th></tr>{rows}</table>'
            '<div class="st">Först vid hundratals avgjorda signaler säger ROI något. '
            'Jämför Träff mot Förväntad: ligger Träff konsekvent under, överskattar signalerna sin edge.'
            '</div></section>')


def picks_html(top):
    if not top:
        return ('<section class="card"><div class="lg">Mest intressanta just nu</div>'
                '<div class="st">Inga spel uppfyller kraven just nu.</div></section>')
    items = ""
    for i, p in enumerate(top, 1):
        items += (f'<div class="pick" data-d="{p["date"]}"><span class="sc">poäng {p["score"]}</span>'
                  f'<div><span class="rank">#{i}</span><b>{html.escape(p["label"])}: '
                  f'{html.escape(p["selection"])} @{p["odds"]}</b> hos {html.escape(p["book"])}</div>'
                  f'<div class="st">{html.escape(p["match"])} · {html.escape(p["league"])} · '
                  f'{html.escape(p["time"])}</div>'
                  f'<div class="st">{html.escape(" · ".join(p["why"]))}</div></div>')
    return ('<section class="card" id="picks"><div class="lg">Mest intressanta just nu</div>'
            f'{items}<div class="st" id="pk-empty" style="display:none">Inga toppspel den dagen.</div>'
            '<div class="st">Rangordnat efter poäng (0-100). Krav: minst 2,5 % edge mot marknaden, '
            'odds under 5, avspark inom 7 dagar. Poäng över 50 är ovanligt. Kolla alltid oddsen, '
            'startelvor och skador innan du gör något.</div></section>')


def write_html(report, summ, top, warn="", path="betting_report.html"):
    cards = []
    for r in report:
        rows = "".join(
            f'<div class="f {k.lower()}" data-k="{k}"><span class="b">{k}</span>{html.escape(m)}</div>'
            for k, m in r["findings"])
        cards.append(
            f'<section class="card" data-d="{r["date"]}"><div class="lg">{html.escape(r["league"])} · '
            f'{html.escape(r["time"])}</div><h2>{html.escape(r["match"])}</h2>'
            f'<div class="st">Hemma: {html.escape(r["home"])}<br>Borta: {html.escape(r["away"])}{r.get("extra", "")}</div>'
            f'{rows}</section>')
    days = sorted({r["date"] for r in report} | {p["date"] for p in top})
    day_bar = ('<div class="bar" id="dbar"><button class="on" data-d="ALL">Alla dagar</button>'
               + "".join(f'<button data-d="{d}">{html.escape(day_label(d))}</button>' for d in days)
               + "</div>") if days else ""
    body = "".join(cards) or '<div class="empty">Inga fynd just nu.</div>'
    page = (TEMPLATE.replace("%%CARDS%%", body).replace("%%N%%", str(len(report)))
            .replace("%%DAYS%%", day_bar).replace("%%PICKS%%", picks_html(top)).replace("%%SUMMARY%%", summary_html(summ)).replace("%%WARN%%", warn)
            .replace("%%TS%%", datetime.datetime.now().strftime("%Y-%m-%d %H:%M")))
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(page)
    print(f"\nRapport sparad: {os.path.abspath(path)}")


# ---------- Main ----------
def main():
    if not ODDS_KEY:
        sys.exit("Sätt ODDS_API_KEY först.")
    log = load_log()
    known = {r["id"] for r in log}
    now = datetime.datetime.now(UTC)
    report, picks = [], []
    cc_stats = {"events": 0, "books": set(), "dead": False}
    unmatched = set()
    live_skipped = 0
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
        lg = _league.get(code)
        xs = extra_stats(code)
        lgx = _xleague.get(code)

        cc_left = CC_MAX_EVENTS
        for ev in sorted(events, key=lambda e: e["commence_time"]):
            if parse_t(ev["commence_time"]) <= now:
                live_skipped += 1      # pågående match: live-odds är inte jämförbara mellan bolag
                continue
            bm_lists = [ev.get("bookmakers", [])]
            if ENABLE_BTTS:
                bm_lists.append(fetch_btts(sport, ev["id"]))
            ev_hours = (parse_t(ev["commence_time"]) - now).total_seconds() / 3600
            if ENABLE_CC and not cc_stats["dead"] and 0 < ev_hours <= CC_HOURS and cc_left > 0:
                cc_left -= 1
                cc_bms = fetch_cc(sport, ev["id"])
                bm_lists.append(cc_bms)
                cc_stats["events"] += 1
                for bm in cc_bms:
                    if bm["markets"]:
                        cc_stats["books"].add(bm["key"])
                if cc_stats["events"] >= 2 and not (cc_stats["books"] & BETTABLE):
                    cc_stats["dead"] = True
                    print("  (Inget av dina bolag har hörnor/kort i API:et, hämtar inga fler matcher för att spara kvot)")
            h = find_team(ev["home_team"], stats)
            a = find_team(ev["away_team"], stats)
            hx = find_team(ev["home_team"], xs)
            ax = find_team(ev["away_team"], xs)
            for nm, got, src, srcname in ((ev["home_team"], h, stats, "resultat"),
                                          (ev["away_team"], a, stats, "resultat"),
                                          (ev["home_team"], hx, xs, "extra"),
                                          (ev["away_team"], ax, xs, "extra")):
                if src and not got:
                    unmatched.add((nm, srcname, tuple(sorted(src, key=lambda k: -sim(nm, k))[:2])))
            hours = (parse_t(ev["commence_time"]) - now).total_seconds() / 3600
            upcoming = hours > 0

            findings, new = [], {}
            for (market, point), books in collect_groups(bm_lists).items():
                if market in CC_FIELD and (point is None or point % 1 != 0.5
                                           or point > (10.5 if market.endswith("cards") else 20)):
                    continue  # hel-/kvartslinjer och bookingpoäng hoppas över
                lbl = label(market, point)
                info = {"event_id": ev["id"], "commence_time": ev["commence_time"],
                        "sport": sport, "code": code, "home": ev["home_team"],
                        "away": ev["away_team"], "market": market, "point": point}
                f, best, fair, sigs, cand = analyze_group(lbl, books, 3 if market == "h2h" else 2,
                                                         CC_MIN_BOOKS if market in CC_FIELD else MIN_BOOKS)
                mf, msigs = model_findings(lbl, market, point, best, fair, h, a, lg, hx, ax, lgx)
                findings += f + mf
                if not upcoming:
                    continue

                for s_ in sigs + msigs:
                    row = make_row(now, info, s_["kind"], s_["selection"], s_["book"],
                                   s_["odds"], s_["prob"], s_["edge"])
                    sid = row["id"]
                    if sid in known or (sid in new and float(new[sid]["odds"]) >= s_["odds"]):
                        continue
                    new[sid] = row

                mp = model_probs(market, point, h, a, lg, hx, ax, lgx)
                for n, c in cand.items():
                    if not (TOP_MIN_EDGE <= c["edge_mkt"] <= TOP_MAX_EDGE
                            and c["odds"] <= TOP_MAX_ODDS and hours <= TOP_MAX_HOURS):
                        continue
                    score, why = score_pick(c, mp.get(n) if mp else None, hours)
                    picks.append({"info": info, "label": lbl, "selection": n, "book": c["book"],
                                  "odds": c["odds"], "fair": c["fair"], "edge": c["edge_mkt"],
                                  "score": score, "why": why,
                                  "match": f"{ev['home_team']} - {ev['away_team']}",
                                  "league": LEAGUE_NAMES.get(sport, sport.replace("soccer_", "").replace("_", " ").title()),
                                  "time": fmt_time(ev["commence_time"]),
                                  "date": date_key(ev["commence_time"])})
            log.extend(new.values())
            known.update(new)

            if not findings:
                continue
            print(f"\n{ev['home_team']} - {ev['away_team']}  ({fmt_time(ev['commence_time'])} svensk tid)")
            print(f"  Hemma: {fmt(h)}")
            print(f"  Borta: {fmt(a)}")
            exp = match_expect(hx, ax)
            if hx or ax:
                print(f"  Hemma extra: {fmt_x(hx)}")
                print(f"  Borta extra: {fmt_x(ax)}")
                if exp:
                    print(f"  {exp}")
            for kind, msg in findings:
                print(f"  [{kind}] {msg}")
            report.append({
                "league": LEAGUE_NAMES.get(sport, sport.replace("soccer_", "").replace("_", " ").title()),
                "time": fmt_time(ev["commence_time"]),
                "date": date_key(ev["commence_time"]),
                "match": f"{ev['home_team']} - {ev['away_team']}",
                "home": fmt(h), "away": fmt(a), "findings": findings,
                "extra": ("<br>Hemma extra: " + html.escape(fmt_x(hx)) + "<br>Borta extra: "
                          + html.escape(fmt_x(ax)) + ("<br>" + html.escape(exp) if exp else ""))
                         if (hx or ax) else "",
            })

    if live_skipped:
        print(f"\n({live_skipped} pågående matcher hoppades över: live-odds går inte att jämföra mellan bolag)")
    if unmatched:
        print("\nLagnamn utan träff (lägg till i ALIAS i betting_agent.py om du vill ha statistik för dem):")
        for nm, srcname, near in sorted(unmatched):
            print(f"  {nm} ({srcname}) - närmast: {', '.join(near)}")
    if ENABLE_CC:
        print(f"\nHörnor/kort: {cc_stats['events']} matcher hämtade. Bolag med marknaden i API:et: "
              f"{', '.join(sorted(cc_stats['books'])) or 'inga'}")
    picks.sort(key=lambda p: (-p["score"], -p["edge"]))
    top = picks[:TOP_N]
    print("\n=== TOPPLISTA: mest intressanta just nu ===")
    if not top:
        print("  Inga spel uppfyller kraven.")
    for i, p in enumerate(top, 1):
        print(f"  #{i} [{p['score']}] {p['label']}: {p['selection']} @{p['odds']} ({p['book']}) | "
              f"{p['match']} | {' · '.join(p['why'])}")
        row = make_row(now, p["info"], "TOPP", p["selection"], p["book"], p["odds"],
                       p["fair"], p["edge"], p["score"])
        if row["id"] not in known:
            log.append(row)
            known.add(row["id"])

    settled = settle(log)
    stuck = stuck_report(log, now)
    if stuck:
        print(stuck_text(stuck))
    save_log(log)
    summ = summarize(log)
    print(f"\nLogg: {len(log)} signaler, {settled} avgjorda i denna körning.")
    for k, s_ in summ.items():
        print(f"  {k}: {s_['n']} avgjorda, träff {pct(s_['hit'])}, "
              f"ROI {'–' if s_['roi'] is None else format(s_['roi'] * 100, '+.1f') + '%'}, "
              f"{s_['pending']} väntar")
    write_html(report, summ, top, stuck_html(stuck))


if __name__ == "__main__":
    main()
