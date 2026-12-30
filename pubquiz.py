#!/usr/bin/env python3
"""
Live pub quiz. One file, nothing to install.

    python3 pubquiz.py                 start (or resume) the quiz
    python3 pubquiz.py --new           forget the saved game and start fresh
    python3 pubquiz.py --questions x.json   use a specific question file
    python3 pubquiz.py --port 9000     use another port

At home: the laptop running this must be on the same Wi-Fi as the phones.
On a web host (Render and similar, which set PORT): phones can be on any network.
Open /host there and enter the QUIZMASTER_CODE to get the big screen.

QUESTIONS: put a file called questions.json next to this one, or load it from
"Teams and settings" on the big screen. Three kinds of question:

    {"q": "Pick one",      "options": ["A", "B", "C", "D"], "answer": "B"}
    {"q": "Type it",       "answer": "Grapes", "accept": ["grape", "druiven"]}
    {"q": "Closest wins",  "closest": 1907, "unit": ""}

Optional on a round or a question: "points", "seconds". See DUMMY below.

PICTURES: any question can show one. The question shows it zoomed in, the answer
shows all of it. "zoom" (1 = no zoom), "focus" and "credit" are optional; "focus"
is the point to zoom in on, in percent from the left and from the top:

    {"q": "What is this?", "answer": "A cow", "image": "https://...",
     "zoom": 3, "focus": [40, 25], "credit": "Photo: name, licence"}

"photo" (optional) holds the picture itself as "data:image/jpeg;base64,...". The app
then serves it, and only uses the "image" link if its own copy is gone.
"""
import argparse
import base64
import binascii
import copy
import difflib
import functools
import hashlib
import json
import os
import re
import secrets
import socket
import socketserver
import subprocess
import sys
import threading
import time
import unicodedata
import urllib.request
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

HERE = os.path.dirname(os.path.abspath(__file__))

DUMMY = {
    "title": "New Year's Eve Pub Quiz",
    "rounds": [
        {"name": "Dummy round: pick one", "questions": [
            {"q": "Dummy question 1. The right answer is the second option.",
             "options": ["First", "Second", "Third", "Fourth"], "answer": "Second"},
            {"q": "Dummy question 2. The right answer is the last option.",
             "options": ["North", "East", "South", "West"], "answer": "West"},
            {"q": "Dummy question 3. True or false: this is a dummy question.",
             "options": ["True", "False"], "answer": "True"}]},
        {"name": "Dummy round: type it", "questions": [
            {"q": "Dummy question 4. Type the word: champagne",
             "answer": "Champagne", "accept": ["bubbles"]},
            {"q": "Dummy question 5. Type the word: fireworks",
             "answer": "Fireworks", "accept": ["vuurwerk"]},
            {"q": "Dummy question 6. Type the word: midnight",
             "answer": "Midnight", "accept": ["middernacht"]}]},
        {"name": "Dummy round: closest wins", "note": "The closest team gets the points. Ties all score.",
         "points": 2, "questions": [
            {"q": "Dummy question 7. Guess a number. The answer is 100.", "closest": 100},
            {"q": "Dummy question 8. Guess a year. The answer is 2027.", "closest": 2027},
            {"q": "Dummy question 9. Guess a distance. The answer is 42.2 km.", "closest": 42.2, "unit": "km"}]},
    ],
    "tiebreak": {"q": "Dummy tie-break. Closest to 365 wins the quiz.", "closest": 365, "unit": "days"},
}

GRACE = 1.5          # seconds after zero in which a last-moment answer still counts
POLL = 20            # seconds a phone's request waits for news
COND = threading.Condition(threading.RLock())
BOOT = secrets.token_hex(3)
VERSION = 1
DIRTY = False
PHONES = {}          # phone id -> [team id, last seen]
ADDRS = []           # [(label, ip)]
PORT = 8080
SAVE = ""
G = {}
HOSTED = bool(os.environ.get("PORT"))       # running on a web host instead of a laptop
PUBLIC = os.environ.get("RENDER_EXTERNAL_URL", "")
WIPED = {"blank": False, "touched": False, "restored": 0}   # did the web host lose our game?
CACHE = {"v": None, "base": None}
PHOTOS = {}          # name -> (type, bytes): pictures that came inside the question file. Not part of G, so never in a backup


# ---------------------------------------------------------------- questions

def clean_quiz(raw):
    """Check a question file and turn it into the shape the game uses."""
    if not isinstance(raw, dict) or not isinstance(raw.get("rounds"), list) or not raw["rounds"]:
        raise ValueError('The file needs a "rounds" list with at least one round.')

    def question(src, where, points, seconds):
        if not isinstance(src, dict) or not str(src.get("q", "")).strip():
            raise ValueError(where + ': the question text ("q") is missing.')
        out = {"q": str(src["q"]).strip(), "points": src.get("points", points), "seconds": src.get("seconds", seconds)}
        for f in ("points", "seconds"):
            if out[f] is not None and (isinstance(out[f], bool) or not isinstance(out[f], (int, float)) or out[f] < 0):
                raise ValueError('%s: "%s" must be a number.' % (where, f))
        if src.get("image") or src.get("photo"):
            pic, link = str(src.get("photo") or src["image"]).strip(), str(src.get("image") or "").strip()
            if pic.startswith("data:"):
                pic = keep_photo(pic, where)
            if not link.startswith("https://"):
                link = ""
            if not (link or pic.startswith("/pic/")):
                raise ValueError(where + ': "image" must be a link that starts with https://')
            zoom, focus = src.get("zoom", 1), src.get("focus", [50, 50])
            if isinstance(zoom, bool) or not isinstance(zoom, (int, float)) or not 1 <= zoom <= 20:
                raise ValueError(where + ': "zoom" must be a number from 1 to 20.')
            if not (isinstance(focus, list) and len(focus) == 2
                    and all(isinstance(x, (int, float)) and not isinstance(x, bool) and 0 <= x <= 100 for x in focus)):
                raise ValueError(where + ': "focus" must be two numbers from 0 to 100, like [40, 25].')
            out.update(image=pic, link=link, zoom=zoom, focus=focus, credit=str(src.get("credit", "") or ""))
        if "options" in src:
            opts = [str(o) for o in src["options"]] if isinstance(src["options"], list) else []
            if not 2 <= len(opts) <= 6:
                raise ValueError(where + ": give 2 to 6 options.")
            if str(src.get("answer")) not in opts:
                raise ValueError(where + ': "answer" must be exactly one of the options.')
            out.update(kind="mc", options=opts, answer=opts.index(str(src["answer"])))
        elif "closest" in src:
            val = src["closest"] if isinstance(src["closest"], (int, float)) else number(str(src["closest"]))
            if val is None or isinstance(val, bool):
                raise ValueError(where + ': "closest" must be a number.')
            out.update(kind="number", answer=val, unit=str(src.get("unit", "") or ""))
        elif str(src.get("answer", "")).strip():
            acc = src.get("accept", [])
            out.update(kind="text", answer=str(src["answer"]).strip(),
                       accept=[str(a) for a in (acc if isinstance(acc, list) else [acc])])
        else:
            raise ValueError(where + ': add "answer", or "closest" for a number.')
        return out

    quiz = {"title": str(raw.get("title") or "Pub Quiz"), "rounds": [], "tiebreak": None, "dummy": raw is DUMMY}
    for r, rd in enumerate(raw["rounds"], 1):
        if not isinstance(rd, dict) or not isinstance(rd.get("questions"), list) or not rd["questions"]:
            raise ValueError("Round %d has no questions." % r)
        quiz["rounds"].append({
            "name": str(rd.get("name") or "Round %d" % r), "note": str(rd.get("note", "") or ""),
            "questions": [question(q, "Round %d, question %d" % (r, i), rd.get("points", 1), rd.get("seconds"))
                          for i, q in enumerate(rd["questions"], 1)]})
    if raw.get("tiebreak"):
        quiz["tiebreak"] = question(raw["tiebreak"], "Tie-break", 0, None)
        if quiz["tiebreak"]["kind"] != "number":
            raise ValueError('Tie-break: use a "closest" question.')
    return quiz


def keep_photo(data, where):
    """Take a picture out of the question file and return the address where the app serves it."""
    m = re.match(r"data:(image/(?:jpeg|png|webp));base64,", data)
    try:
        body = base64.b64decode(data[m.end():], validate=True) if m else b""
    except (binascii.Error, ValueError):
        body = b""
    if not body:
        raise ValueError(where + ': "photo" must be a jpeg, png or webp as data:image/...;base64,...')
    name = hashlib.sha256(body).hexdigest()[:16]
    PHOTOS[name] = (m.group(1), body)
    return "/pic/" + name


def number(text):
    """Read 1907, 1.907, 1,907, 39,4 and 42.2 the way people mean them."""
    s = re.sub(r"[\s'\u2019_]", "", str(text))
    m = re.search(r"-?\d[\d.,]*", s)
    if not m:
        return None
    s = m.group().rstrip(".,")
    seps = re.findall(r"[.,]", s)
    if len(set(seps)) == 2:
        dec = seps[-1]
        s = s.replace("," if dec == "." else ".", "").replace(dec, ".")
    elif len(seps) > 1:
        s = s.replace(seps[0], "")
    elif seps:
        head, tail = s.split(seps[0])
        thousands = len(tail) == 3 and 1 <= len(head.lstrip("-")) <= 3 and head.lstrip("-") != "0"
        s = head + ("" if thousands else ".") + tail
    try:
        return float(s)
    except ValueError:
        return None


def show_number(v):
    return ("%d" % v) if float(v).is_integer() else ("%.6f" % v).rstrip("0").rstrip(".")


def plain(text, drop_articles=False):
    s = unicodedata.normalize("NFKD", str(text)).casefold()
    s = "".join(c for c in s if not unicodedata.combining(c))
    s = re.sub(r"[^\w]+|_", " ", s).strip()
    if drop_articles:
        s = re.sub(r"^(the|a|an|de|het|een) ", "", s)
    return s


def distance(a, b):
    row = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        new = [i]
        for j, y in enumerate(b, 1):
            new.append(min(row[j] + 1, new[-1] + 1, row[j - 1] + (x != y)))
        row = new
    return row[-1]


def text_ok(given, q):
    return matches(given, tuple([q["answer"]] + q["accept"]))


@functools.lru_cache(maxsize=4000)
def matches(given, wanted):
    g = plain(given, True)
    if not g:
        return False
    for want in wanted:
        w = plain(want, True)
        if not w:
            continue
        if g == w or g.replace(" ", "") == w.replace(" ", ""):
            return True
        if any(c.isdigit() for c in w):
            continue
        slack = 0 if len(w) < 5 else 1 if len(w) < 9 else 2
        if distance(g, w) <= slack or (len(w) > 2 and re.search(r"\b%s\b" % re.escape(w), g)):
            return True
    return False


# ---------------------------------------------------------------- game

def fresh(quiz, keep=None):
    keep = keep or {}
    return {"quiz": quiz, "key": keep.get("key") or secrets.token_urlsafe(6), "step": 0, "tb": False,
            "teams": {}, "answers": {}, "marks": {}, "deadline": None, "left": None, "secs": 0,
            "locked": False, "paused": False, "hurried": False, "autoAt": None,
            "times": {}, "spots": {}, "opened": 0, "held": None, "started": None, "gold": {}, "ended": None,
            "settings": keep.get("settings") or {"seconds": 30, "auto": False, "url": "", "sound": True}}


def steps():
    out = [("lobby",), ("rules",), ("overview",)]
    for r, rd in enumerate(G["quiz"]["rounds"]):
        n = range(len(rd["questions"]))
        out += [("intro", r)] + [("q", r, i) for i in n] + [("reveal", r, i) for i in n] + [("scores", r)]
    if G["tb"]:
        out += [("q", "tb", 0), ("reveal", "tb", 0)]
    return out + [("final",)]


def here():
    all_steps = steps()
    G["step"] = max(0, min(G["step"], len(all_steps) - 1))
    return all_steps[G["step"]]


def question_at(r, i):
    return G["quiz"]["tiebreak"] if r == "tb" else G["quiz"]["rounds"][r]["questions"][i]


def qkey(r, i):
    return "%s.%s" % (r, i)


def last_scores():
    return max(i for i, s in enumerate(steps()) if s[0] == "scores")


def tied_leaders():
    t = totals(last_scores())
    top = max(t.values()) if t else 0
    return [k for k, v in t.items() if v == top]


def correct(r, i):
    """team id -> right or wrong, with the quizmaster's own marks on top."""
    key = qkey(r, i)
    void = key in (G["ended"] or {}).get("skip", ())        # not played, because the quiz was ended early
    q, given = question_at(r, i), {} if void else G["answers"].get(key, {})
    teams = [t for t in (tied_leaders() if r == "tb" else G["teams"]) if t in G["teams"]]
    res = {t: False for t in teams}
    if q["kind"] == "number":
        off = {t: abs(given[t] - q["answer"]) for t in teams if t in given}
        if off:
            best = min(off.values())
            res.update({t: d - best < 1e-9 for t, d in off.items()})
    else:
        for t in teams:
            if t in given:
                res[t] = given[t] == q["answer"] if q["kind"] == "mc" else text_ok(given[t], q)
    res.update({t: ok for t, ok in ({} if void else G["marks"].get(key, {})).items() if t in res})
    return res


def totals(upto):
    """Points per team, counting only answers already shown on screen. Ending early counts every closed question."""
    pts = {t: d["adj"] + (1 if d.get("bribe") else 0) for t, d in G["teams"].items()}
    for s in steps()[:upto + 1]:
        if s[0] == "reveal" and s[1] != "tb":
            worth = question_at(s[1], s[2])["points"]
            for t, ok in correct(s[1], s[2]).items():
                pts[t] += worth if ok else 0
        elif s[0] == "scores" and G["gold"].get(str(s[1]), {}).get("team") in pts:
            pts[G["gold"][str(s[1])]["team"]] += 1
    return pts


def standings():
    all_steps, at = steps(), G["step"]
    now, s = totals(at), here()
    before = totals(all_steps.index(("intro", s[1]))) if s[0] == "scores" else now
    crown = {}
    if G["tb"] and at >= all_steps.index(("reveal", "tb", 0)):
        crown = correct("tb", 0)

    def ranks(pts, use_crown):
        keys = {t: (pts[t], 1 if use_crown and crown.get(t) else 0) for t in pts}
        return {t: 1 + sum(1 for o in keys.values() if o > k) for t, k in keys.items()}

    rank, prev = ranks(now, True), ranks(before, False)
    count = phones()
    rows = [{"id": t, "name": d["name"], "phones": count.get(t, 0), "total": now[t], "before": before[t],
             "rank": rank[t], "prev": prev[t], "crown": bool(crown.get(t)), "bribed": bool(d.get("bribe")), "no": i}
            for i, (t, d) in enumerate(G["teams"].items())]
    return rows if s[0] == "lobby" else sorted(rows, key=lambda x: (x["rank"], x["name"].casefold()))


def nonsense(r):
    """Every wrong answer of a round, typed ones first: the candidates for the Golden Nonsense."""
    out = []
    for i, q in enumerate(G["quiz"]["rounds"][r]["questions"]):
        ok = correct(r, i)
        out += [{"q": qkey(r, i), "team": t, "name": G["teams"][t]["name"], "text": show_answer(q, v),
                 "question": q["q"], "kind": q["kind"]}
                for t, v in G["answers"].get(qkey(r, i), {}).items() if t in G["teams"] and not ok.get(t)]
    return sorted(out, key=lambda x: ("text", "number", "mc").index(x["kind"]))


def averages(played):
    """team id -> (average seconds per answer, number of answers)"""
    out = {}
    for t in G["teams"]:
        took = [G["times"][k][t] for k in played if t in G["times"].get(k, {}) and t in G["answers"].get(k, {})]
        if took:
            out[t] = (sum(took) / len(took), len(took))
    return out


def played_questions():
    skip = (G["ended"] or {}).get("skip", ())
    return [(r, i) for r, rd in enumerate(G["quiz"]["rounds"]) for i in range(len(rd["questions"])) if qkey(r, i) not in skip]


def awards():
    """The five stats on the last screen. The later ones step in when nobody bribed or talked nonsense."""
    out, played = [], played_questions()
    right = {p: correct(*p) for p in played}

    def give(title, teams, text, who=None):
        names = sorted((G["teams"][t]["name"] for t in teams), key=str.casefold)
        out.append({"title": title, "teams": list(teams), "text": text,
                    "who": who or (" & ".join(names) if len(names) < 4 else "%d teams" % len(names))})

    def best(score):
        top = max(score.values(), default=0)
        return top, [t for t, v in score.items() if v == top]

    if not played or not G["teams"]:
        return out
    avg = {t: a for t, (a, n) in averages([qkey(*p) for p in played]).items() if n * 2 >= len(played)}
    if avg:
        fast = min(avg, key=avg.get)
        give("Quickest Fuse", [fast], "%.1f seconds per answer on average" % avg[fast])

    subjects = []
    longest = max(sum(1 for p in played if p[0] == r) for r in {p[0] for p in played})
    for r, rd in enumerate(G["quiz"]["rounds"]):
        asked = [p for p in played if p[0] == r]
        top, who = best({t: sum(right[p][t] for p in asked) for t in G["teams"]})
        if top and len(asked) >= min(3, longest):
            rest = max((sum(right[p][t] for p in asked) for t in G["teams"] if t not in who), default=0)
            subjects.append(((len(who) == 1, (top - rest) / len(asked), top / len(asked)), rd["name"], who, top, len(asked)))
    if subjects:
        _, name, who, top, n = max(subjects, key=lambda x: x[0])
        give("The Oracle of " + re.sub(r"^The ", "the ", name), who, "%d of %d right" % (top, n))

    bribes = {t: d["bribe"] for t, d in G["teams"].items() if d.get("bribe")}
    if bribes:
        first = min(bribes, key=bribes.get)
        late = (bribes[first] - (G["started"] or bribes[first] + 1)) / 60
        give("Smoothest Briber", [first], "Paid up before the quiz had even started" if late < 0
             else "Paid up within the first minute" if late < 1 else "Paid up after %d minute%s" % (late, "" if late < 2 else "s"))

    gold = [G["gold"][k] for k in sorted(G["gold"]) if G["gold"][k]["team"] in G["teams"]]
    if gold:
        top, who = best({t: sum(1 for g in gold if g["team"] == t) for t in G["teams"]})
        give("Golden Nonsense", who, "\u201c%s\u201d" % [g["text"] for g in gold if g["team"] in who][-1])

    runs = {}
    for t in G["teams"]:
        run = runs[t] = 0
        for p in played:
            run = run + 1 if right[p][t] else 0
            runs[t] = max(runs[t], run)
    top, who = best(runs)
    if top > 1:
        give("On a Roll", who, "%d right in a row" % top)

    knew = {p: [t for t, ok in right[p].items() if ok] for p in played if question_at(*p)["kind"] != "number"}
    top, who = best({t: sum(1 for w in knew.values() if w == [t]) for t in G["teams"]})
    if top and len(G["teams"]) > 1:
        give("Lone Genius", who, "The only team that knew it, " + ("once" if top == 1 else "%d times" % top))
    if knew:
        hard = min(knew, key=lambda p: len(knew[p]))
        n = len(knew[hard])
        if n < len(G["teams"]):
            give("The Quizmaster\u2019s Revenge", knew[hard], question_at(*hard)["q"],
                 "Nobody knew it" if not n else "Only %d of %d teams knew it" % (n, len(G["teams"])))
    return out[:5]


def phones():
    out, now = {}, time.time()
    for team, seen in PHONES.values():
        if now - seen < POLL + 8:
            out[team] = out.get(team, 0) + 1
    return out


def bump():
    global VERSION, DIRTY
    VERSION += 1
    DIRTY = True
    COND.notify_all()


def clock(run):
    """Start or stop the watch that times the answers. Pauses don't count."""
    now = time.time()
    if run and G["held"]:
        G["opened"], G["held"] = G["opened"] + now - G["held"], None
    elif not run and not G["held"]:
        G["held"] = now


def enter(step):
    G["step"] = step
    s = here()
    G.update(locked=False, paused=False, hurried=False, left=None, deadline=None, autoAt=None, secs=0)
    if s[0] == "q":
        secs = question_at(s[1], s[2])["seconds"]
        secs = G["settings"]["seconds"] if secs is None else secs
        G["secs"] = secs
        G["deadline"] = time.time() + secs if secs else None
        G.update(opened=time.time(), held=None)
    plan_auto()
    bump()


def plan_auto():
    """Autopilot runs a round by itself and always stops at the scoreboard."""
    s = here()
    G["autoAt"] = None
    if G["settings"]["auto"]:
        wait = {"intro": 8, "reveal": 9}.get(s[0]) or (3 if s[0] == "q" and G["locked"] else None)
        G["autoAt"] = time.time() + wait if wait else None


def everyone_in():
    s = here()
    given = G["answers"].get(qkey(s[1], s[2]), {})
    need = tied_leaders() if s[1] == "tb" else list(G["teams"])
    return bool(need) and all(t in given for t in need)


def lock_answers():
    clock(False)
    G.update(locked=True, paused=False, left=None)
    plan_auto()
    bump()


def advance():
    s, at = here(), G["step"]
    if s[0] == "lobby" and not G["teams"]:
        raise ValueError("No teams yet. Scan the code and enter a team name first.")
    if s[0] == "q" and not G["locked"]:     # call time; the clock locks after the grace period
        now = time.time()
        if not (G["deadline"] and G["deadline"] <= now):
            G.update(deadline=now, left=None, paused=False)
            bump()
        return
    if s[0] == "scores" and at == last_scores():
        G["tb"] = bool(G["quiz"]["tiebreak"]) and len(tied_leaders()) > 1
    if s[0] == "lobby":
        G["started"] = G["started"] or time.time()
    if s[0] != "final":
        enter(at + 1)


def tick():
    """Background clock: time's up, autopilot, phones going quiet, saving."""
    global DIRTY, ADDRS
    last_count, last_net = None, 0
    while True:
        time.sleep(0.1)
        now = time.time()
        if now - last_net > 10:
            last_net, found = now, [] if HOSTED else find_addresses()
            with COND:
                if found != ADDRS:
                    ADDRS = found
                    bump()
        with COND:
            s = here()
            if not G["paused"]:
                if s[0] == "q" and not G["locked"]:
                    if (everyone_in() and not G["hurried"]) or (G["deadline"] and now >= G["deadline"] + GRACE):
                        lock_answers()
                elif G["autoAt"] and now >= G["autoAt"]:
                    advance()
            count = phones()
            if count != last_count:
                last_count = count
                bump()
            if DIRTY:
                DIRTY = False
                save()


def save():
    try:
        with open(SAVE + ".tmp", "w", encoding="utf-8") as f:
            json.dump(dict(G, port=PORT), f, ensure_ascii=False)
        os.replace(SAVE + ".tmp", SAVE)
    except OSError:
        pass


# ---------------------------------------------------------------- what each screen gets

def show_answer(q, v):
    if v is None:
        return None
    if q["kind"] == "mc":
        return q["options"][v]
    if q["kind"] == "number":
        return (show_number(v) + " " + q["unit"]).strip()
    return v


def join_url():
    custom = G["settings"].get("url")
    if custom:
        return custom if "://" in custom else "http://" + custom
    if HOSTED:
        return PUBLIC
    return "http://%s:%d" % (ADDRS[0][1], PORT) if ADDRS else ""


def each(rd):
    """What every question in a round is worth, or None when that differs."""
    pts = {q["points"] for q in rd["questions"]}
    return pts.pop() if len(pts) == 1 else None


def shared():
    """Everything the screens have in common. Worked out once per change, however many phones ask."""
    if CACHE["v"] == VERSION:
        return CACHE["base"]
    s = here()
    rounds = G["quiz"]["rounds"]
    out = {"v": "%s.%d" % (BOOT, VERSION), "phase": s[0], "step": G["step"],
           "title": G["quiz"]["title"], "rounds": len(rounds), "teams": standings(),
           "paused": G["paused"], "left": G["left"], "plan": [len(r["questions"]) for r in rounds]}
    if len(s) > 1:
        r = s[1]
        out["round"] = r
        out["roundName"] = "Tie-break" if r == "tb" else rounds[r]["name"]
        out["note"] = "" if r == "tb" else rounds[r]["note"]
        out["count"] = 1 if r == "tb" else len(rounds[r]["questions"])
    if s[0] == "intro":
        out["points"] = each(rounds[s[1]])
    if s[0] == "overview":
        out["list"] = [{"name": r["name"], "count": len(r["questions"]), "points": each(r)} for r in rounds]
    if s[0] == "scores":
        gold = G["gold"].get(str(s[1]))
        out["gold"] = dict(gold, name=G["teams"][gold["team"]]["name"]) if gold and gold["team"] in G["teams"] else None
    if s[0] == "final":
        avg = averages([qkey(*p) for p in played_questions()])
        out["awards"] = awards()
        for t in out["teams"]:
            t["avg"] = round(avg[t["id"]][0], 1) if t["id"] in avg else None
    marks = {}
    if s[0] in ("q", "reveal"):
        q, key = question_at(s[1], s[2]), qkey(s[1], s[2])
        given = G["answers"].get(key, {})
        out.update(index=s[2], qkey=key, playing=tied_leaders() if s[1] == "tb" else None,
                   q={"text": q["q"], "kind": q["kind"], "points": q["points"],
                      "options": q.get("options"), "unit": q.get("unit", "")})
        if q.get("image"):
            out["q"].update(image=q["image"], link=q.get("link", ""), credit=q["credit"] if s[0] == "reveal" else "",
                            zoom=q["zoom"] if s[0] == "q" else 1, focus=q["focus"])
        if s[0] == "q":
            out.update(deadline=G["deadline"], secs=G["secs"], locked=G["locked"], hurried=G["hurried"])
            for t in out["teams"]:
                t["in"] = t["id"] in given
                if t["in"]:
                    t.update(at=G["spots"].get(key, {}).get(t["id"]), took=G["times"].get(key, {}).get(t["id"], 0))
        else:
            marks = correct(s[1], s[2])
            out["answer"] = show_answer(q, q["answer"])
            if q["kind"] == "mc":
                out["answerIndex"] = q["answer"]
    CACHE.update(v=VERSION, base=(out, marks))
    return CACHE["base"]


def view(team=None):
    base, marks = shared()
    s, out = here(), dict(base, now=time.time())
    if s[0] in ("q", "reveal"):
        q, given = question_at(s[1], s[2]), G["answers"].get(base["qkey"], {})
        if team:
            out["mine"] = {"raw": given.get(team), "text": show_answer(q, given.get(team)), "ok": marks.get(team)}
        elif s[0] == "reveal":
            out["teams"] = [dict(t, given=show_answer(q, given.get(t["id"])), ok=marks.get(t["id"])) for t in base["teams"]]
    if team:
        out["you"] = team
        return out
    all_steps = steps()
    if s[0] == "intro":     # let the big screen fetch this round's pictures in advance
        out["pics"] = [q["image"] for q in G["quiz"]["rounds"][s[1]]["questions"] if q.get("image")]
    out.update(settings=G["settings"], url=join_url(), addrs=ADDRS, port=PORT, hosted=HOSTED,
               next=all_steps[G["step"] + 1][0] if G["step"] + 1 < len(all_steps) else None,
               lastScores=s[0] == "scores" and G["step"] == last_scores(), autoAt=G["autoAt"],
               dummy=G["quiz"].get("dummy", False), questions=sum(len(r["questions"]) for r in G["quiz"]["rounds"]))
    if s[0] == "scores":
        out["wrong"] = nonsense(s[1])
    if HOSTED:
        out.update(boot=BOOT, blank=WIPED["blank"] and not WIPED["touched"], restored=WIPED["restored"],
                   backup={k: v for k, v in G.items() if k != "key"})
    return out


def resume(old):
    """Pick a saved game up where it stopped. A running question restarts its clock, paused."""
    G["teams"] = old["teams"]
    if old.get("step"):
        G.update({k: old[k] for k in ("quiz", "step", "tb", "answers", "marks", "locked", "times", "spots", "started", "gold", "ended")
                  if k in old})
        G.update(deadline=None, left=None, paused=False, autoAt=None, hurried=False, opened=time.time(), held=time.time())
        if here()[0] == "q" and not G["locked"]:
            q = question_at(here()[1], here()[2])
            G["secs"] = G["settings"]["seconds"] if q["seconds"] is None else q["seconds"]
            G.update(paused=True, left=G["secs"] or None)


# ---------------------------------------------------------------- actions from phones and host

def join(d):
    name = re.sub(r"\s+", " ", str(d.get("name", ""))).strip()[:28]
    if not name:
        raise ValueError("Type a team name first.")

    def norm(n):
        return plain(n).replace(" ", "") or n.casefold()

    want, team = norm(name), None
    for t, data in G["teams"].items():
        if norm(data["name"]) == want:
            team = t
    if not team:
        near = [x["name"] for x in G["teams"].values()
                if difflib.SequenceMatcher(None, norm(x["name"]), want).ratio() >= 0.75
                or (min(len(want), len(norm(x["name"]))) >= 4
                    and (want in norm(x["name"]) or norm(x["name"]) in want))]
        running = here()[0] != "lobby"
        if (near or running) and not d.get("create"):
            return {"ask": True, "name": name, "near": near, "running": running,
                    "teams": [x["name"] for x in G["teams"].values()]}
        team = secrets.token_hex(4)
        G["teams"][team] = {"name": name, "adj": 0}
    PHONES[str(d.get("c", ""))[:40]] = [team, time.time()]
    bump()
    save()
    return {"team": team, "name": G["teams"][team]["name"]}


def answer(d):
    s, team = here(), d.get("team")
    if team not in G["teams"]:
        raise ValueError("Your team is no longer in the game. Join again.")
    if s[0] != "q" or d.get("q") != qkey(s[1], s[2]) or G["locked"]:
        raise ValueError("Too late, answers are locked.")
    if s[1] == "tb" and team not in tied_leaders():
        raise ValueError("Only the tied teams play the tie-break.")
    q, v = question_at(s[1], s[2]), d.get("v")
    if q["kind"] == "mc":
        if not isinstance(v, int) or not 0 <= v < len(q["options"]):
            raise ValueError("Pick one of the options.")
    elif q["kind"] == "number":
        v = number(v)
        if v is None:
            raise ValueError("Type a number.")
    else:
        v = str(v or "").strip()[:80]
        if not v:
            raise ValueError("Type an answer first.")
    given = G["answers"].setdefault(qkey(s[1], s[2]), {})
    if d.get("draft") and team in given:
        return {"ok": True}
    if given.get(team) != v:        # the time of the answer that counts; sending the same one again changes nothing
        took = (G["held"] or time.time()) - G["opened"]
        G["times"].setdefault(qkey(s[1], s[2]), {})[team] = round(max(0, took), 1)
        left = G["left"] if G["left"] is not None else G["deadline"] and G["deadline"] - time.time()
        if left is not None and G["secs"]:      # where the hand was, for the marker on the clock
            G["spots"].setdefault(qkey(s[1], s[2]), {})[team] = round(min(1, max(0, 1 - left / G["secs"])), 3)
    given[team] = v
    bump()
    save()          # on disk before the phone hears "answer in"
    return {"ok": True}


def restore(d):
    """The web host restarted and forgot everything: the big screen hands the game back."""
    at, old = float(d.get("at") or 0), d.get("game")
    if not HOSTED or not WIPED["blank"] or WIPED["touched"] or at <= WIPED["restored"] or not isinstance(old, dict):
        return {"ok": False}
    if old["quiz"].get("dummy") and not G["quiz"].get("dummy"):     # a test game never replaces the real questions
        return {"ok": False}
    old = copy.deepcopy(old)
    late = {} if WIPED["restored"] else dict(G["teams"])
    G["settings"].update({k: v for k, v in old["settings"].items() if k in G["settings"]})
    G["quiz"] = old["quiz"]
    if old.get("teams"):
        resume(old)
        have = {plain(t["name"]) for t in G["teams"].values()}
        G["teams"].update({t: x for t, x in late.items() if plain(x["name"]) not in have})
    WIPED["restored"] = at
    bump()
    return {"ok": True}


def host(d):
    cmd, s = d.get("cmd"), here()
    if cmd == "restore":
        return restore(d)
    if WIPED["blank"] and not WIPED["touched"]:
        WIPED["touched"] = True
    if cmd == "next":
        if d.get("step") == G["step"]:      # ignore a double click that arrives late
            advance()
    elif cmd == "back":
        if d.get("step") == G["step"] and G["step"] > 0:
            ended, G["ended"] = G["ended"], None
            enter(ended["step"] if ended else G["step"] - 1)
    elif cmd == "finish":           # straight to the final scores; Back returns to where we were
        if d.get("step") == G["step"] and s[0] in ("intro", "q", "reveal", "scores"):
            at, all_steps = G["step"], steps()
            G["ended"] = {"step": at, "skip": [qkey(x[1], x[2]) for i, x in enumerate(all_steps)
                                               if x[0] == "q" and (i > at or (i == at and not G["locked"]))]}
            enter(len(all_steps) - 1)
            return {"ok": True, "msg": "Quiz ended. Press Back to undo."}
    elif cmd == "pause":
        if G["paused"]:
            G["paused"] = False
            clock(True)
            if G["left"] is not None:
                G["deadline"], G["left"] = time.time() + G["left"], None
            if G["autoAt"]:
                G["autoAt"] = time.time() + 4
        else:
            G["paused"] = True
            clock(False)
            if s[0] == "q" and G["deadline"] and not G["locked"]:
                G["left"], G["deadline"] = max(1, G["deadline"] - time.time()), None
        bump()
    elif cmd == "more":
        if s[0] == "q":
            G["hurried"] = everyone_in()        # reopened with every answer in: let the clock run this time
            if G["locked"]:
                clock(True)
                G.update(locked=False, autoAt=None, deadline=time.time() + 15, secs=max(G["secs"], 15))
            elif G["left"] is not None:
                G["left"] += 15
            elif G["deadline"]:
                G["deadline"] += 15
            G["secs"] = max(G["secs"], (G["left"] or (G["deadline"] or 0) - time.time()))
            bump()
    elif cmd == "mark":
        if d.get("team") in G["teams"]:
            G["marks"].setdefault(str(d.get("q")), {})[d["team"]] = bool(d.get("ok"))
            bump()
    elif cmd == "rename":
        name = re.sub(r"\s+", " ", str(d.get("name", ""))).strip()[:28]
        if name and d.get("team") in G["teams"]:
            G["teams"][d["team"]]["name"] = name
            bump()
    elif cmd == "adjust":
        if d.get("team") in G["teams"]:
            G["teams"][d["team"]]["adj"] += 1 if d.get("by", 0) > 0 else -1
            bump()
    elif cmd == "bribe":            # once per team, worth a point; pressing again takes it back
        team = G["teams"].get(d.get("team"))
        if team:
            if not team.pop("bribe", None):
                team["bribe"] = time.time()
            bump()
            return {"ok": True, "msg": ("Bribe accepted, 1 point for " if team.get("bribe") else "Bribe taken back from ") + team["name"] + "."}
    elif cmd == "gold":             # one per round; picking the same answer again takes it back
        pick = next((x for x in (nonsense(s[1]) if s[0] == "scores" else [])
                     if x["q"] == d.get("q") and x["team"] == d.get("team")), None)
        if pick:
            old = G["gold"].pop(str(s[1]), {})
            if (old.get("q"), old.get("team")) != (pick["q"], pick["team"]):
                G["gold"][str(s[1])] = {"team": pick["team"], "q": pick["q"], "text": pick["text"]}
            bump()
    elif cmd == "remove":
        G["teams"].pop(d.get("team"), None)
        G["gold"] = {r: x for r, x in G["gold"].items() if x["team"] != d.get("team")}
        for book in (G["answers"], G["marks"], G["times"], G["spots"]):
            for row in book.values():
                row.pop(d.get("team"), None)
        bump()
    elif cmd == "settings":
        for k, kind in (("seconds", int), ("auto", bool), ("url", str), ("sound", bool)):
            if k in d:
                G["settings"][k] = kind(d[k])
        if "auto" in d and not G["paused"]:
            plan_auto()
        bump()
    elif cmd == "restart":
        teams = {} if d.get("clear") else {t: {"name": x["name"], "adj": 0} for t, x in G["teams"].items()}
        new = fresh(G["quiz"], G)
        new["teams"] = teams
        G.clear()
        G.update(new)
        if d.get("clear"):
            PHONES.clear()
        bump()
    elif cmd == "load":
        if s[0] != "lobby":
            raise ValueError("Start over first, then load new questions.")
        G["quiz"] = clean_quiz(d.get("quiz"))
        bump()
        n = sum(len(r["questions"]) for r in G["quiz"]["rounds"])
        return {"ok": True, "msg": "Loaded %d rounds, %d questions." % (len(G["quiz"]["rounds"]), n)}
    else:
        raise ValueError("Unknown command.")
    return {"ok": True}


# ---------------------------------------------------------------- web server

class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    timeout = 150 if HOSTED else 75

    def log_message(self, *a):
        pass

    def send(self, body, kind="application/json", code=200, cache="no-store"):
        if not isinstance(body, (bytes, str)):
            body = json.dumps(body, ensure_ascii=False)
        body = body.encode("utf-8") if isinstance(body, str) else body
        try:
            self.send_response(code)
            self.send_header("Content-Type", kind + ("" if kind.startswith(("font", "image")) else "; charset=utf-8"))
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", cache)
            self.end_headers()
            self.wfile.write(body)
        except OSError:
            self.close_connection = True

    def do_HEAD(self):              # web hosts knock like this to see if we are up
        self.send_response(200)
        self.send_header("Content-Length", "0")
        self.end_headers()

    def do_GET(self):
        global PUBLIC
        u = urlparse(self.path)
        a = {k: v[0] for k, v in parse_qs(u.query).items()}
        if u.path == "/":
            return self.send(page(PLAY_HTML), "text/html")
        if u.path == "/host":
            if a.get("k") != G["key"]:
                time.sleep(0.4 if a.get("k") else 0)
                return self.send(page(LOGIN_HTML), "text/html", 403 if a.get("k") else 200)
            if HOSTED and not PUBLIC and re.match(r"^[\w.:-]+$", self.headers.get("Host", "")):
                PUBLIC = "%s://%s" % ("https" if self.headers.get("X-Forwarded-Proto", "").startswith("https") else "http",
                                      self.headers["Host"])
            return self.send(page(HOST_HTML), "text/html")
        if u.path.startswith("/font/") and u.path[6:] in FONTS:
            return self.send(base64.b64decode(FONTS[u.path[6:]]), "font/woff2", cache="max-age=86400")
        if u.path.startswith("/pic/") and u.path[5:] in PHOTOS:
            kind, body = PHOTOS[u.path[5:]]
            return self.send(body, kind, cache="max-age=86400")
        if u.path == "/api/ping":
            return self.send({"app": "pubquiz", "version": os.environ.get("RENDER_GIT_COMMIT", "")[:7]})
        if u.path == "/api/teams":
            with COND:
                return self.send({"title": G["quiz"]["title"], "teams": [t["name"] for t in G["teams"].values()]})
        if u.path == "/api/state":
            return self.state(a)
        self.send("Not found", "text/plain", 404)

    def state(self, a):
        with COND:
            team = a.get("team")
            if team is None and a.get("k") != G["key"]:
                return self.send({"error": "Not the quizmaster."}, code=403)
            if team is not None:
                if team not in G["teams"] and WIPED["blank"] and not WIPED["touched"]:
                    COND.wait_for(lambda: team in G["teams"], timeout=12)   # the big screen may be restoring it
                if team not in G["teams"]:
                    return self.send({"gone": True})
                PHONES[a.get("c", "")[:40]] = [team, time.time()]
            COND.wait_for(lambda: "%s.%d" % (BOOT, VERSION) != a.get("v"), timeout=POLL)
            if team is not None and team not in G["teams"]:
                body = {"gone": True}
            else:
                body = view(team)
        self.send(body)

    def do_POST(self):
        try:
            size = int(self.headers.get("Content-Length") or 0)
            if size > 5000000:
                self.close_connection = True
                return self.send({"error": "That file is too big."}, code=413)
            d = json.loads(self.rfile.read(size) or b"{}")
            with COND:
                if self.path == "/api/join":
                    res = join(d)
                elif self.path == "/api/answer":
                    res = answer(d)
                elif self.path == "/api/host":
                    if d.get("k") != G["key"]:
                        return self.send({"error": "Not the quizmaster."}, code=403)
                    res = host(d)
                else:
                    return self.send({"error": "Not found"}, code=404)
            self.send(res)
        except (ValueError, TypeError, KeyError, AttributeError) as e:
            self.send({"error": str(e) or "That did not work."}, code=400)


class Server(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 64

    def server_bind(self):          # skip the slow name lookup http.server does on a Mac
        socketserver.TCPServer.server_bind(self)
        self.server_name, self.server_port = "quiz", self.server_address[1]

    def handle_error(self, request, client_address):
        pass                        # a phone that drops off is not an error


@functools.lru_cache(maxsize=None)
def page(html):
    return html.replace("/*COMMON_CSS*/", COMMON_CSS).replace("/*COMMON_JS*/", COMMON_JS)


def find_addresses():
    """This computer's Wi-Fi/network addresses, most likely one first. VPN tunnels are skipped."""
    text = ""
    for cmd in (["/sbin/ifconfig"], ["ifconfig"], ["ip", "-4", "addr"], ["ipconfig"]):
        try:
            text = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=4).stdout.decode("utf-8", "ignore")
            break
        except (OSError, subprocess.SubprocessError):
            continue
    found, name = [], ""
    for line in text.splitlines():
        head = re.match(r"^(?:\d+: )?([^\s:][^:]*):", line)
        if head and not line.startswith((" ", "\t")):
            name = head.group(1)
        m = re.search(r"(?:inet |IPv4[^:]*: )(\d+\.\d+\.\d+\.\d+)", line)
        if m and not m.group(1).startswith(("127.", "169.254.")):
            if not re.match(r"(lo|utun|tun|tap|ppp|ipsec|docker|veth|vmnet|vEthernet|wg)", name, re.I):
                found.append((name, m.group(1)))
    if not found:
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.connect(("192.0.2.1", 9))         # no packet is sent, this only picks a route
                found = [("network", s.getsockname()[0])]
        except OSError:
            pass
    return sorted(found, key=lambda x: (x[0] != "en0", not re.match(r"(en|eth|wl|Wi)", x[0]), x[0]))


def read_json(path):
    with open(path, encoding="utf-8-sig") as f:
        return json.load(f)


def main():
    global PORT, SAVE, ADDRS
    ap = argparse.ArgumentParser(description="Live pub quiz for phones on the same Wi-Fi.")
    ap.add_argument("--port", type=int)
    ap.add_argument("--questions")
    ap.add_argument("--new", action="store_true", help="forget the saved game")
    ap.add_argument("--no-browser", action="store_true")
    ap.add_argument("--save", default="", help="where to keep the saved game")
    args = ap.parse_args()
    SAVE = args.save or os.path.join(HERE if os.access(HERE, os.W_OK) else os.path.expanduser("~"), "pubquiz-save.json")

    source = args.questions or os.path.join(HERE, "questions.json")
    try:
        quiz = clean_quiz(read_json(source)) if args.questions or os.path.exists(source) else clean_quiz(DUMMY)
    except (OSError, ValueError) as e:
        sys.exit("Problem in %s\n  %s" % (source, e))

    old = {}
    if not args.new and os.path.exists(SAVE):
        try:
            old = read_json(SAVE)
        except (OSError, ValueError):
            old = {}
    G.update(fresh(quiz, old))
    if old.get("teams"):
        resume(old)
    if HOSTED:
        WIPED["blank"] = not old.get("teams")
        G["key"] = os.environ.get("QUIZMASTER_CODE", "").strip() or G["key"]
        PORT = int(os.environ["PORT"])
        server = Server(("", PORT), Handler)
        threading.Thread(target=tick, daemon=True).start()
        print("Quiz is up. Big screen: %s/host%s" % (
            PUBLIC, "" if os.environ.get("QUIZMASTER_CODE") else "   quizmaster code: " + G["key"]), flush=True)
        return server.serve_forever()

    server = None
    for port in ([args.port] if args.port else [old.get("port") or 8080] + list(range(8080, 8100))):
        try:
            with urllib.request.urlopen("http://127.0.0.1:%d/api/ping" % port, timeout=1) as r:
                if json.load(r).get("app") == "pubquiz":
                    sys.exit("The quiz is already running on port %d. Use that window, or stop it with Ctrl+C first." % port)
        except (OSError, ValueError, AttributeError):
            pass
        try:
            server = Server(("", port), Handler)
            PORT = port
            break
        except OSError:
            continue
    if not server:
        sys.exit("No free port found. Try: python3 pubquiz.py --port 9000")

    ADDRS = find_addresses()
    threading.Thread(target=tick, daemon=True).start()
    threading.Thread(target=server.serve_forever, daemon=True).start()
    if sys.platform == "darwin":        # keep the laptop and screen awake while the quiz runs
        try:
            subprocess.Popen(["caffeinate", "-dims", "-w", str(os.getpid())])
        except OSError:
            pass

    big = "http://localhost:%d/host?k=%s" % (PORT, G["key"])
    print("\n  %s is running%s\n" % (G["quiz"]["title"], " (saved game resumed)" if old.get("teams") else ""))
    print("  Big screen:  " + big)
    print("  Phones:      " + (join_url() or "connect this computer to Wi-Fi first"))
    print("\n  Keep this window open. Ctrl+C stops the quiz; starting it again resumes the game.\n", flush=True)
    if not args.no_browser:
        webbrowser.open(big)
    try:
        while True:
            time.sleep(3600)
    except KeyboardInterrupt:
        with COND:
            save()
        print("\n  Stopped. The game is saved.")


COMMON_CSS = r'''@font-face{font-family:Limelight;src:url(/font/limelight) format("woff2");font-display:swap}
@font-face{font-family:Josefin;font-weight:400 700;src:url(/font/josefin) format("woff2");font-display:swap;size-adjust:106%;ascent-override:90%;descent-override:25%;line-gap-override:0%}
:root{--black:#0a0908;--paper:#f7f0e1;--mist:#ebe2cd;--soft:#b5aa94;--gold:#e2b655;--red:#c8202f;--line:#e2b65547;color-scheme:light}
*{box-sizing:border-box;min-width:0}
[hidden]{display:none!important}
body{margin:0;background:var(--black);color:var(--paper);font:500 1rem/1.4 Josefin,"Avenir Next",Futura,system-ui,sans-serif;-webkit-text-size-adjust:100%}
h1,h2,h3,.big{font-weight:600;line-height:1.12;margin:0;text-wrap:balance;overflow-wrap:anywhere}
h1,.big,.cheers{font-family:Limelight,Georgia,serif;font-weight:400}h1,.cheers{color:var(--gold)}
p,ul,ol{margin:0;padding:0;list-style:none}
b{font-weight:700}
button,input,select{font:inherit;color:inherit;border-radius:.3rem}
button{border:0;cursor:pointer;touch-action:manipulation;-webkit-tap-highlight-color:transparent}
button:disabled{opacity:.45;cursor:default}
:focus-visible{outline:3px solid var(--gold);outline-offset:3px}
.dial{display:block;width:100%;height:auto}
.art{display:block}
.rules li{display:grid;align-items:baseline}.rules i{font:400 1em Limelight,Georgia,serif;color:var(--gold)}.rules b{display:block}.rules span{color:var(--soft)}
.track{color:var(--soft)}.track div{display:flex;gap:.55rem}.track div>span{display:flex;gap:2px}
.track i{flex:1;height:3px;background:#3d3628}.track i.done{background:#8a7038}.track i.now{background:var(--gold)}
.awards h3{font-family:Limelight,Georgia,serif;font-weight:400;color:var(--gold)}.awards b{display:block;overflow-wrap:anywhere}.awards p{color:var(--soft);overflow-wrap:anywhere}
.dial text{font-weight:700;text-anchor:middle;dominant-baseline:central}
.tag{flex:none;display:inline-grid;place-items:center;width:1.6em;height:1.6em;border-radius:50%;background:var(--c);border:.17em solid var(--c);color:var(--black);font:700 .7em/1 Josefin,system-ui,sans-serif}.tag.ring{background:none;color:var(--c)}
@media (prefers-reduced-motion:reduce){*,*::before,*::after{animation:none!important;transition:none!important}}'''

COMMON_JS = r'''const $=i=>document.getElementById(i);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
/* ---------- picture: zoomed in on the focus point while guessing, whole at the answer ---------- */
// A picture that fails gets two more tries, spread out so that all phones don't ask at the same moment.
// The last try uses the web link, for when the app restarted and lost its own copy.
function picFail(im){
  const n=+(im.dataset.n||0);
  if(n>1)return im.parentNode.classList.add('gone');
  im.dataset.n=n+1;
  setTimeout(()=>{im.src=n&&im.dataset.link||im.src},700+Math.random()*1800);
}
const pic=q=>{
  if(!q.image)return '';
  const z=q.zoom||1,at=c=>z>1?Math.min(100,Math.max(0,(c-50/z)/(1-1/z))).toFixed(1):50;
  return `<figure class="pic${S.phase==='q'?'':' all'}"><img src="${esc(q.image)}" alt="" data-link="${esc(q.link||'')}" style="transform:scale(${z});transform-origin:${at(q.focus[0])}% ${at(q.focus[1])}%" onerror="picFail(this)"><figcaption>${esc(q.credit||'')}</figcaption></figure>`};
const letter=i=>'ABCDEF'[i];
const plural=(n,w)=>n+' '+w+(n===1?'':'s');
const num=n=>Number.isInteger(n)?String(n):String(+n.toFixed(2));
const nth=n=>n+(n%100>10&&n%100<14?'th':['th','st','nd','rd'][n%10]||'th');
let S=null,offset=0;
const now=()=>Date.now()/1000+offset;

/* A clock face. As a timer, the hand sweeps towards 12 and the gold part is the time left. It turns red for the last five seconds. */
const at=(a,r)=>{const t=(a-90)*Math.PI/180;return (100+r*Math.cos(t)).toFixed(2)+' '+(100+r*Math.sin(t)).toFixed(2)};
const wedge=(a,b,r)=>b-a>=359.9?`M100 ${100-r}A${r} ${r} 0 1 1 99.99 ${100-r}Z`:`M100 100L${at(a,r)}A${r} ${r} 0 ${b-a>180?1:0} 1 ${at(b,r)}Z`;
const ticks=(r1,r2)=>Array.from({length:12},(_,i)=>`<path d="M${at(i*30,i?r1:r1-5)}L${at(i*30,r2)}" stroke="#e2b655" stroke-width="${i?3:7}" stroke-linecap="round"/>`).join('');
const rim='<circle cx="100" cy="100" r="97.5" fill="#0a0908" stroke="#e2b655" stroke-width="3"/>';
const dial=cls=>`<svg class="dial ${cls||''}" viewBox="0 0 200 200" role="img" aria-label="Time left">${rim}<path class="w"/>${ticks(83,89)}<path class="h" stroke="#f7f0e1" stroke-width="5" stroke-linecap="round"/><circle cx="100" cy="100" r="37" fill="#0a0908"/><text class="n" x="100" y="102" font-size="42" fill="#f7f0e1"></text><g class="beads"></g></svg>`;
function setDial(el,left,total,text){
  if(!el)return;
  const f=total?Math.max(0,Math.min(1,left/total)):0,a=360*(1-f);
  el.querySelector('.w').setAttribute('d',f>0?wedge(a,360,76):'M0 0');
  el.querySelector('.w').setAttribute('fill',total>5&&left<=5?'#c8202f':'#e2b655');
  el.querySelector('.h').setAttribute('d',`M100 100L${at(a,74)}`);
  const n=el.querySelector('.n');if(n.textContent!==text)n.textContent=text;
}
/* Every team keeps one colour all evening. Any two stay apart, also for colour-blind players. From the ninth team on they come back as an open ring. */
const HUES=['#a57afe','#6ffadb','#f7a3a8','#3c90b8','#8ca507','#f4e300','#b96c7b','#89c4fb'],hue=t=>HUES[t.no%8],ring=t=>t.no%16>7;
const tag=(t,text='')=>`<i class="tag${ring(t)?' ring':''}" style="--c:${hue(t)}">${text||'&nbsp;'}</i>`;
const hand=(to,w,c)=>`<path d="M100 100L${to}" stroke="#0a0908" stroke-width="${w+6}" stroke-linecap="round"/><path d="M100 100L${to}" stroke="${c}" stroke-width="${w}" stroke-linecap="round"/>`;
const hourClock=h=>`<svg class="dial" viewBox="0 0 200 200" aria-hidden="true">${rim}${h%12?`<path d="${wedge(h%12*30,360,76)}" fill="#e2b655"/>`:''}${ticks(83,89)}${hand(at(h%12*30,50),9,'#f7f0e1')}${hand('100 26',5,'#c8202f')}<circle cx="100" cy="100" r="8" fill="#f7f0e1"/></svg>`;
/* The only pictures: a plate of oliebollen and glasses of champagne. Never shown during a question. */
const DUST=[[-15,-19,2.2],[-7,-24,1.8],[2,-21,2.4],[11,-23,1.6],[17,-17,2.2],[-20,-12,1.6],[-10,-13,2],[-2,-14,1.5],[7,-15,2.1],[22,-9,1.6],[14,-9,1.4],[-16,-5,1.3],[-4,-7,1.8],[4,-6,1.2],[-22,-3,1.1],[20,0,1.2],[-9,0,1.1],[10,-1,1.4]];
const ball=(x,y,flip)=>`<g transform="translate(${x} ${y}) scale(${flip} 1)"><path d="M-29 4C-33-9-24-25-9-28C2-34 20-28 26-15C35-5 31 14 21 21C11 32-10 32-21 23C-29 19-31 11-29 4Z" fill="#bd7c32"/><path d="M-28 8C-18 21 12 24 30 4C31 13 27 18 21 21C11 32-10 32-21 23C-26 20-28 14-28 8Z" fill="#935a22"/>${DUST.map(([a,b,r])=>`<circle cx="${a}" cy="${b}" r="${r}" fill="#f7f0e1"/>`).join('')}<g fill="#2c1609"><ellipse cx="-13" cy="8" rx="4" ry="2.8" transform="rotate(20 -13 8)"/><ellipse cx="7" cy="12" rx="3.8" ry="2.7" transform="rotate(-25 7 12)"/><ellipse cx="18" cy="6" rx="3.2" ry="2.4"/></g></g>`;
const plate=ball(51,98,1)+ball(112,98,-1)+ball(81,48,1)+'<path d="M6 127Q82 137 158 127" fill="none" stroke="#f7f0e1" stroke-width="3" stroke-linecap="round"/>';
const glass=(x,y,a)=>`<g transform="translate(${x} ${y}) rotate(${a})"><path d="M-12-56L12-56C12-26 10-8 0-2C-10-8-12-26-12-56Z" fill="#e2b655"/><g fill="#0a0908"><circle cx="-3" cy="-18" r="1.7"/><circle cx="4" cy="-30" r="2"/><circle cx="-4" cy="-42" r="1.6"/><circle cx="3" cy="-49" r="1.2"/></g><path d="M-15-78C-17-34-14-6 0 2C14-6 17-34 15-78M0 2V54M-16 58Q0 50 16 58" fill="none" stroke="#f7f0e1" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></g>`;
const picture=(w,h,body)=>`<svg class="art" viewBox="0 0 ${w} ${h}" aria-hidden="true">${body}</svg>`;
const oliebollen=picture(164,136,plate),treats=picture(222,142,plate+glass(196,80.5,0)),toast=picture(150,170,glass(36.5,108,17)+glass(113.5,108,-17)+'<path d="M75 20V7M61 23L53 12M89 23L97 12" stroke="#e2b655" stroke-width="3" stroke-linecap="round"/>');
const RULES=[
  ['The Quizmaster is always right,','especially when he is wrong.'],
  ['Bribery is legal, once.','Each team may bribe the Quizmaster one time tonight with a drink, a snack or a compliment. A good bribe earns 1 point.'],
  ['The Golden Nonsense.','After each round, the funniest wrong answer earns 1 point.'],
  ['No phones for searching.','Anyone caught must make a toast to the Quizmaster.']];
const rulesList='<ol class="rules">'+RULES.map(([a,b],i)=>`<li><i>${i+1}</i><p><b>${a}</b> <span>${b}</span></p></li>`).join('')+'</ol>';
/* How far along we are: a dash per question, grouped per round. */
function track(){
  if(S.round==null||S.round==='tb')return'';
  const r=S.round,at=S.phase==='q'||S.phase==='reveal'?S.index:-1;
  const asked=S.phase==='intro'?0:S.phase==='q'?S.index+1:S.plan[r],sum=a=>a.reduce((x,y)=>x+y,0);
  const here=S.plan[r]-asked,all=sum(S.plan)-sum(S.plan.slice(0,r))-asked;
  const text=here?`${here} left in this round, ${all} in the quiz`:!all?(S.phase==='q'?'Last question of the quiz':'No questions left')
    :S.phase==='q'?`Last one of this round, ${all} left in the quiz`:plural(all,'question')+' left in the quiz';
  return `<div class="track"><div aria-hidden="true">${S.plan.map((n,k)=>`<span style="flex:${n}">${Array.from({length:n},(_,i)=>`<i class="${k<r||(k===r&&i<asked)?'done':''}${k===r&&i===at?' now':''}"></i>`).join('')}</span>`).join('')}</div><p>${text}</p></div>`;
}
/* The rounds as clocks: each one is an hour closer to midnight, like the clock that opens the round. */
const toMidnight=()=>`${['','One','Two','Three','Four','Five','Six','Seven','Eight','Nine','Ten'][S.rounds]||S.rounds} round${S.rounds===1?'':'s'} to midnight`;
const roundList=()=>S.list.map((r,i)=>`<li style="--i:${i}">${hourClock(12-(S.rounds-1-i))}<p><small>Round ${i+1}</small><b>${esc(r.name)}</b><span>${plural(r.count,'question')}${r.points!=null?', '+(plural(+num(r.points),'point')+' each').replace(/ /g,'\u00a0'):''}</span></p></li>`).join('');
const awardList=()=>S.awards.map((a,i)=>`<li style="--i:${i}" class="${a.teams.includes(S.you)?'me':''}"><h3>${esc(a.title)}</h3><b>${esc(a.who)}</b><p>${esc(a.text)}</p></li>`).join('');
const players=()=>S.teams.filter(t=>!S.playing||S.playing.includes(t.id)),everyoneIn=()=>players().every(t=>t.in);
const timeLeft=()=>S.locked?0:S.left!=null?S.left:S.deadline?Math.max(0,S.deadline-now()):null;

async function post(path,body){
  const r=await fetch(path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});
  const d=await r.json().catch(()=>({error:'The quiz did not answer. Try again.'}));
  if(!r.ok)throw Error(d.error||'That did not work.');
  return d;
}
/* Keep the screen on during the quiz. Browsers only allow this on a secure (https) address. */
let awake=null;
const stayAwake=async()=>{try{if(navigator.wakeLock&&!document.hidden&&!(awake&&!awake.released))awake=await navigator.wakeLock.request('screen')}catch(e){}};
const secure=location.protocol==='https:';
/* Ask for news and wait for it. Survives sleep, lost Wi-Fi and a restart of the quiz. */
function follow(url,onState,onLink){
  let v='',ctl=null,stop=false,fails=0;
  const wake=()=>{if(!document.hidden){v='';ctl&&ctl.abort();stayAwake()}};
  stayAwake();addEventListener('pointerdown',stayAwake);
  document.addEventListener('visibilitychange',wake);addEventListener('online',wake);addEventListener('pageshow',e=>e.persisted&&wake());
  (async()=>{
    while(!stop){
      ctl=new AbortController();const t=setTimeout(()=>ctl.abort(),28000);
      try{
        const r=await fetch(url+'&v='+encodeURIComponent(v),{signal:ctl.signal,cache:'no-store'});
        const d=await r.json();
        if(stop)break;
        if(d.now)offset=d.now-Date.now()/1000;
        fails=0;onLink(true);v=d.v||'';onState(d);
        if(d.gone||d.error)break;
      }catch(e){
        if(e.name!=='AbortError'){if(++fails>1)onLink(false);await new Promise(r=>setTimeout(r,Math.min(3000,500*fails)))}
      }
      clearTimeout(t);
    }
  })();
  return()=>{stop=true;ctl&&ctl.abort()};
}'''

PLAY_HTML = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#0a0908"><title>Pub quiz</title>
<style>
/*COMMON_CSS*/
html,body{height:100%}
body{display:flex;flex-direction:column;min-height:100dvh;font-size:17px;padding:env(safe-area-inset-top) env(safe-area-inset-right) env(safe-area-inset-bottom) env(safe-area-inset-left)}
#top{display:flex;align-items:center;gap:12px;padding:12px 18px}
#track .track{padding:0 18px;font-size:13px}#track p{margin-top:5px}
#top .tag{font-size:.6em;margin-right:.7em;vertical-align:.02em}#top div{flex:1}#top b{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
#top span{font-size:14px;color:var(--soft)}
#top button{background:none;text-decoration:underline;padding:12px 0 12px 12px;font-size:14px;color:var(--soft)}
#link{background:var(--red);text-align:center;padding:10px;font-weight:700}
main{flex:1;display:flex;flex-direction:column;gap:18px;padding:22px 18px 28px;width:100%;max-width:560px;margin:0 auto}
main.mid{justify-content:center}
h1{font-size:clamp(32px,9.8vw,46px)}h2{font-size:clamp(24px,6.8vw,31px);line-height:1.2}
.soft{color:var(--soft)}
form{display:grid;gap:12px}
label{font-weight:700}
input{width:100%;min-height:58px;padding:0 16px;border:0;background:var(--paper);color:var(--black);font-size:20px;font-weight:700}
input::placeholder{color:#6f6654;font-weight:500}
.go{min-height:58px;background:var(--gold);color:var(--black);font-weight:700;font-size:19px;padding:0 18px}
.plain{min-height:52px;background:none;border:1px solid var(--gold);font-weight:700;padding:8px 16px}
.stack{display:grid;gap:10px}
.err{background:var(--red);border-radius:.3rem;padding:12px 14px}
.head{display:grid;grid-template-columns:1fr 84px;gap:14px;align-items:center}
.pic{position:relative;overflow:hidden;aspect-ratio:4/3;border-radius:.6rem;background:#0008;margin:0}
.pic img{display:block;width:100%;height:100%;object-fit:cover}.pic.all img{object-fit:contain}
.pic figcaption{position:absolute;right:0;bottom:0;padding:.2em .6em;background:#000a;font-size:.8rem;border-radius:.6rem 0 0 0}.pic figcaption:empty{display:none}
.pic.gone::after{content:"The picture did not load. Check the internet connection.";position:absolute;inset:0;display:grid;place-items:center;text-align:center;padding:1rem}
.pic{height:min(27vh,68vw);width:auto;margin:auto}
.opts{display:grid;gap:12px}
.opt{display:grid;grid-template-columns:44px 1fr;align-items:center;gap:12px;width:100%;min-height:66px;padding:10px 14px;background:none;border:1.5px solid var(--gold);text-align:left;font-weight:600;font-size:19px;line-height:1.25}
.opt i{font-style:normal;font-size:22px;text-align:center;color:var(--gold)}
.opt.on{background:var(--gold);color:var(--black);font-weight:700}.opt.on i{color:inherit}
.opt:disabled{opacity:1}.opt:disabled:not(.on){opacity:.45}
.ours b{display:block;font-size:26px;line-height:1.25;overflow-wrap:anywhere}
.card .big{font-size:clamp(30px,8.6vw,40px);margin:2px 0 4px;overflow-wrap:anywhere}
.card+.card{color:var(--soft)}.card+.card.yes{background:var(--gold);color:var(--black);border-radius:.3rem;padding:14px 18px}
.rank{display:flex;align-items:center;gap:16px}.rank .big{font-size:clamp(56px,18vw,80px);line-height:1}.rank .art{height:88px;margin-left:auto}
.cheers{font-size:28px}
.rules{display:grid;gap:18px}.rules li{grid-template-columns:34px 1fr;font-size:18px;line-height:1.35}.rules i{font-size:26px}
.awards{display:grid;gap:20px;border-top:1px solid var(--line);padding-top:22px;margin-top:6px}.awards h3{font-size:21px}.awards b{font-size:19px}.awards .me b{color:var(--gold)}
.table li{display:grid;grid-template-columns:28px 1fr auto auto;gap:10px;align-items:baseline;padding:11px 0;font-size:19px;border-top:1px solid var(--line)}
.table li:first-child{border:0}.table li.me{color:var(--gold);font-weight:700}
.table .g{font-size:14px;opacity:.8}.table .t{font-weight:700;min-width:2ch;text-align:right}
.rounds{display:grid;gap:18px}.rounds li{display:grid;grid-template-columns:58px 1fr;gap:16px;align-items:center}.rounds b{display:block;font-size:20px;line-height:1.2}.rounds span{color:var(--soft)}.rounds small{display:none}
.clock{width:min(52vw,210px);margin:0 auto}.wait .art{width:min(58vw,230px);margin:0 auto 14px}
</style></head><body>
<div id="top" hidden><div><b id="tname"></b><span id="tinfo"></span></div><button id="leave" type="button">Switch team</button></div>
<div id="track"></div>
<div id="link" role="status" hidden>Connection lost. Reconnecting…</div>
<main id="m" class="mid"></main>
<script>
{
/*COMMON_JS*/
const m=$('m'),store={get(k){try{return localStorage.getItem('pq-'+k)||''}catch(e){return ''}},set(k,v){try{localStorage.setItem('pq-'+k,v)}catch(e){}}};
let me=store.get('id');if(!me){me=Math.random().toString(36).slice(2)+Date.now().toString(36);store.set('id',me)}
let team=store.get('team'),stop=null,built='',teamsTimer=0,sentDraft='',picked=null;

/* ---------- joining ---------- */
function joinScreen(msg){
  if(stop){stop();stop=null}
  built='join';S=null;$('top').hidden=true;$('track').innerHTML='';$('link').hidden=true;m.className='mid';
  m.innerHTML=`<h1 id="jt">Pub quiz</h1><form id="jf"><label for="jn">Team name</label>
  <input id="jn" maxlength="28" autocomplete="off" autocapitalize="words" spellcheck="false" enterkeyhint="go" placeholder="Same name as your teammates">
  <button class="go">Join</button></form><div id="jm" class="stack" aria-live="polite"></div>
  <p class="soft">New phone or lost your place? Type the same team name and you are back where your team is.</p>
  <div id="jl" class="stack"></div>`;
  $('jn').value=store.get('name');
  if(msg)note(msg);
  $('jf').onsubmit=e=>{e.preventDefault();join($('jn').value)};
  const list=async()=>{
    if(built!=='join')return clearInterval(teamsTimer);
    try{const d=await(await fetch('/api/teams',{cache:'no-store'})).json();
      if(built!=='join')return;
      $('jt').textContent=d.title;document.title=d.title;
      const key=JSON.stringify(d.teams);if($('jl').dataset.k===key)return;$('jl').dataset.k=key;
      $('jl').innerHTML=d.teams.length?'<b>Teams already in</b>'+d.teams.map(t=>`<button type="button" class="plain">${esc(t)}</button>`).join(''):'';
      $('jl').querySelectorAll('button').forEach((b,i)=>b.onclick=()=>join(d.teams[i]));
    }catch(e){}
  };
  clearInterval(teamsTimer);teamsTimer=setInterval(list,3000);list();
}
const note=t=>{$('jm').innerHTML='<p class="err"></p>';$('jm').firstChild.textContent=t};
async function join(name,create){
  try{
    const d=await post('/api/join',{name,c:me,create});
    if(d.ask){
      const near=d.near.length?d.near:d.teams;
      $('jm').innerHTML=`<p class="err">There is no team called “${esc(d.name)}” yet.${near.length?' Did you mean one of these?':''}</p>`+
        near.map(t=>`<button type="button" class="go">Join ${esc(t)}</button>`).join('')+
        `<button type="button" class="plain">Start a new team: ${esc(d.name)}</button>`;
      const b=$('jm').querySelectorAll('button');
      near.forEach((t,i)=>b[i].onclick=()=>join(t));
      b[b.length-1].onclick=()=>join(d.name,true);
      $('jl').hidden=true;$('jm').scrollIntoView({block:'nearest'});
      return;
    }
    team=d.team;store.set('team',team);store.set('name',d.name);
    if(document.activeElement)document.activeElement.blur();
    start();
  }catch(e){note(/fetch|load|network/i.test(e.message)?secure?'Cannot reach the quiz. Check your internet connection.':'Cannot reach the quiz. Is this phone on the party Wi-Fi?':e.message)}
}
$('leave').onclick=()=>{team='';store.set('team','');store.set('name','');joinScreen()};

/* ---------- playing ---------- */
function start(){
  built='';m.className='mid';m.innerHTML='<p class="soft">Getting your team…</p>';
  if(stop)stop();
  stop=follow('/api/state?team='+encodeURIComponent(team)+'&c='+encodeURIComponent(me),d=>{
    if(d.gone){team='';store.set('team','');return joinScreen('That game was cleared. Enter your team name to join again.')}
    S=d;render();
  },ok=>$('link').hidden=ok);
}
const mine=()=>S.teams.find(t=>t.id===S.you)||{};
const canPlay=()=>!S.playing||S.playing.includes(S.you);
const pts=n=>plural(n,'point');

function render(){
  const t=mine(),key=S.step+S.phase+(S.qkey||'');
  $('top').hidden=false;$('tname').innerHTML=tag(t)+esc(t.name);store.set('name',t.name||'');
  $('tinfo').textContent=(['lobby','rules','overview'].includes(S.phase)?'':num(t.total)+' pts, '+nth(t.rank)+' · ')+plural(Math.max(1,t.phones),'phone');
  $('leave').hidden=S.phase==='q'&&!S.locked;
  if(built!==key){built=key;picked=null;sentDraft='';m.innerHTML='';m.className='';(screens[S.phase])(t);scrollTo(0,0)}
  const bar=track();if($('track').dataset.h!==bar){$('track').dataset.h=bar;$('track').innerHTML=bar}
  if(S.phase==='lobby')$('wn').textContent=t.name;
  if(S.phase==='q')patchQ();
  if(S.phase==='reveal')reveal();
  if(S.phase==='scores'||S.phase==='final')table(t);
}
const screens={
  lobby(t){m.className='mid';m.innerHTML=`<div class="wait">${treats}</div><div><p>Welcome,</p><h1 id="wn"></h1></div><p>Good to have you here. Grab a drink and get your teammates to join with the same team name.</p><p class="soft">The quizmaster lets everyone in when all teams are here. This page moves on by itself.</p>`},
  rules(){m.className='mid';m.innerHTML='<h1>House rules</h1>'+rulesList},
  overview(){m.className='mid';m.innerHTML=`<h1>${toMidnight()}</h1><ol class="rounds">${roundList()}</ol>`},
  intro(){m.className='mid';m.innerHTML=`<div class="clock">${hourClock(12-(S.rounds-1-S.round))}</div><div><p>Round ${S.round+1} of ${S.rounds}</p><h1>${esc(S.roundName)}</h1></div><p>${plural(S.count,'question')}${S.points!=null?', '+pts(S.points)+' each':''}.</p>${S.note?`<p class="soft">${esc(S.note)}</p>`:''}`},
  q(){
    const q=S.q,play=canPlay();
    m.innerHTML=`<div class="head"><p>${S.round==='tb'?'Tie-break':`Question ${S.index+1} of ${S.count}`}<br><span class="soft">${q.kind==='number'?'Closest wins':q.points?pts(q.points):''}</span></p>${dial()}</div>${pic(q)}<h2>${esc(q.text)}</h2><div id="ans" class="stack"></div><div id="say" class="stack" aria-live="polite"></div>`;
    if(!play){$('ans').innerHTML='<p class="ours">This one is between the tied teams. Cheer for someone.</p>';return}
    if(q.kind==='mc'){
      $('ans').className='opts';
      $('ans').innerHTML=q.options.map((o,i)=>`<button type="button" class="opt"><i>${letter(i)}</i><span>${esc(o)}</span></button>`).join('');
      [...$('ans').children].forEach((b,i)=>b.onclick=()=>{picked=i;patchQ();send(i)});
    }else{
      $('ans').innerHTML=`<form id="af"><input id="ai" ${q.kind==='number'?'inputmode="decimal"':'autocapitalize="sentences"'} autocomplete="off" autocorrect="off" spellcheck="false" enterkeyhint="send" maxlength="80" aria-label="Your answer" placeholder="${q.kind==='number'?'Type a number'+(q.unit?' ('+esc(q.unit)+')':''):'Type your answer'}"><button class="go">Send for the team</button></form>`;
      $('af').onsubmit=e=>{e.preventDefault();const v=$('ai').value.trim();if(v){sentDraft=v;send(v)}};
    }
  },
  reveal(){},scores(){},final(){}
};
async function send(v,draft){
  try{await post('/api/answer',{team,q:S.qkey,v,draft});if(!draft&&$('ai')){$('ai').value='';$('ai').blur()}if($('oops'))$('oops').remove()}
  catch(e){if(draft)return;picked=null;if(S.phase!=='q')return;patchQ();const p=document.createElement('p');p.id='oops';p.className='err';p.textContent=/fetch|load|network/i.test(e.message)?'Not sent, no connection. Try again.':e.message;if($('oops'))$('oops').remove();$('say').prepend(p)}
}
function patchQ(){
  if(!canPlay())return;
  const a=S.mine||{};
  if(S.q.kind==='mc'){
    if(picked!=null&&a.raw===picked)picked=null;
    const on=picked!=null?picked:a.raw;
    [...$('ans').children].forEach((b,i)=>{b.classList.toggle('on',i===on);b.setAttribute('aria-pressed',i===on);b.disabled=S.locked});
  }else if($('af'))$('af').hidden=S.locked;
  const done=a.raw!=null;
  const html=S.locked?`<div class="ours"><p>${everyoneIn()?'Everyone’s in.':'Time’s up.'} ${done?'Your team said':'No answer from your team.'}</p>${done?`<b>${esc(a.text)}</b>`:''}</div>`
    :S.q.kind==='mc'?`<p class="soft">${done?'Answer in. Anyone in your team can still change it.':'One tap counts for the whole team.'}</p>`
    :done?`<div class="ours"><p>Team answer</p><b>${esc(a.text)}</b><p class="soft">Send again to change it.</p></div>`
    :'<p class="soft">One answer for the whole team.</p>';
  if($('say').dataset.h!==html){$('say').dataset.h=html;$('say').innerHTML=html}
}
function reveal(){
  const a=S.mine||{},play=canPlay(),ok=a.ok,html=`<p>${S.round==='tb'?'Tie-break':`Question ${S.index+1} of ${S.count}`}</p>${pic(S.q)}<h2>${esc(S.q.text)}</h2><div class="card"><p>Answer</p><div class="big">${esc(S.answer)}</div></div>`+
  (play?`<div class="card ${ok?'yes':''}"><p>${a.raw!=null?'Your team said':'Your team did not answer'}</p>${a.raw!=null?`<div class="big">${esc(a.text)}</div>`:''}<p><b>${S.round==='tb'?(ok?'Closest. You win.':'Not the closest.'):ok?'+'+pts(S.q.points):S.q.kind==='number'&&a.raw!=null?'Not the closest':'No points'}</b></p></div>`:'');
  if(m.dataset.h!==html||!m.firstChild){m.dataset.h=html;m.innerHTML=html}
}
function table(t){
  const fin=S.phase==='final',top=S.teams.filter(x=>x.rank===1),win=t.rank===1;
  m.innerHTML=(fin?`<div><p>Final result</p><h1>${win?(top.length>1?'Shared first place!':'You won!'):esc(top.map(x=>x.name).join(' & '))+(top.length>1?' win':' wins')}</h1></div>`:`<p>After round ${S.round+1} of ${S.rounds}</p>`)+
  `<div class="rank"><span class="big">${nth(t.rank)}</span><span><b>${pts(num(t.total)==='1'?1:+num(t.total))}</b>${fin?'':`<br><span class="soft">+${num(t.total-t.before)} this round</span>`}</span>${fin?win?toast:oliebollen:''}</div>
  <ul class="table">${S.teams.map(x=>`<li class="${x.id===S.you?'me':''}"><span>${x.rank}</span><span>${esc(x.name)}</span><span class="g">${fin?x.avg==null?'':x.avg.toFixed(1)+' s avg':'+'+num(x.total-x.before)}</span><span class="t">${num(x.total)}</span></li>`).join('')}</ul>${fin?`<ul class="awards">${awardList()}</ul><p class="cheers">Happy New Year!</p>`:(S.gold?`<p>Golden Nonsense: “${esc(S.gold.text)}” by <b>${esc(S.gold.name)}</b>, +1</p>`:'')+'<p class="soft">Next round starts when the quizmaster is ready.</p>'}`;
}
setInterval(()=>{
  if(!S||S.phase!=='q'||built==='join')return;
  const l=timeLeft();
  setDial(m.querySelector('.dial'),l??1,l==null?1:S.secs,S.locked?'0':S.paused?'II':l==null?'':String(Math.ceil(l)));
  /* time's up with something typed but not sent: send it, unless the team already answered */
  const box=$('ai');
  if(box&&!S.locked&&!S.paused&&l===0&&box.value.trim()&&sentDraft!==box.value.trim()){sentDraft=box.value.trim();send(sentDraft,true)}
},100);
if(team)start();else joinScreen();
}
</script></body></html>'''

HOST_HTML = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#0a0908"><title>Pub quiz, big screen</title>
<style>
/*COMMON_CSS*/
html{font-size:clamp(14px,.62vw + 1.02vh,34px)}
html,body{height:100%}
:root{--u:min(1vw,1.78vh)}
body{display:grid;grid-template-rows:auto minmax(0,1fr) auto;overflow:hidden}
#top{display:flex;align-items:center;gap:1.6rem;padding:1.2rem 2.6rem 0;min-height:5.6rem}
#top.bare{min-height:0;padding-bottom:0}#here{flex:1;display:grid;gap:.45rem}#title,#where{font-size:1.25rem}#title{font-weight:700}#title:has(+#where:not(:empty)){display:none}#where{color:var(--soft)}
.track{display:flex;align-items:center;gap:1.2rem;font-size:1rem}.track div{width:min(26rem,32vw)}#mid{font-weight:700}
#corner{display:flex;align-items:center;gap:.9rem;text-align:right;font-size:.88rem;line-height:1.35}
#corner .qr{width:5.2rem;height:5.2rem}
.qr{background:var(--paper);display:block}
#link{position:fixed;inset:0 0 auto;z-index:9;background:var(--red);text-align:center;padding:.8rem;font-weight:700}
#stage{padding:2rem 2.6rem;overflow:hidden;position:relative}
#bar{display:flex;align-items:center;gap:.7rem;padding:.7rem 2.6rem 1rem;background:var(--black);transition:opacity .4s}
#bar button{min-height:2.9rem;padding:0 1.1rem;background:none;font-weight:600}#bar #bBack{margin-left:-1.1rem}
#bar .go,#panel .go{background:var(--gold);color:var(--black)}
#bar .go{font-size:1.15rem;padding:0 1.6rem}
#bar #bGold{border:1px solid var(--gold)}.idle #bar #bGold{opacity:1}
#say{flex:1;color:var(--soft)}#say.bad{color:var(--gold);font-weight:700}
.idle #bar button:not(.go){opacity:.35}

.lobby{height:100%;display:grid;grid-template-columns:min(46vw,calc(100vh - 13rem)) minmax(0,1fr);gap:3.4rem;align-items:center}
.face{position:relative;aspect-ratio:1;width:100%}
.face .qr{position:absolute;inset:22%;width:56%;height:56%}
.lobby h1{font-size:clamp(2.6rem,calc(5.2*var(--u)),6rem)}.lobby .art{height:min(10rem,17vh);margin-bottom:1.6rem}
.lobby .how{font-size:1.35rem;margin:1.1rem 0 .3rem;max-width:34ch}
.lobby .url{font-size:1.6rem;font-weight:700;overflow-wrap:anywhere}
.lobby .none{background:var(--red);padding:1rem;border-radius:.3rem;font-size:1.2rem}
.chips{display:flex;flex-wrap:wrap;gap:.5rem 2.2rem}
.chips li{font-weight:600;font-size:1.45rem}
.chips li small{font-weight:500;font-size:1rem;color:var(--soft);margin-left:.5rem}
.q .chips:has(li:nth-child(8)){gap:.2rem 1.6rem}.q .chips:has(li:nth-child(8)) li{font-size:1.15rem}
.q .dial{overflow:visible}.beads .new{animation:pop .6s both cubic-bezier(.2,.8,.3,1)}@keyframes pop{from{opacity:0;transform:scale(2.4)}}
.chips .tag{margin-right:.55em;vertical-align:.16em}.lobby .chips .tag{font-size:.5em;vertical-align:.28em}
.q .chips li{color:#8d8470}.q .chips li:not(.in) .tag{opacity:.45}.q .chips li.in{color:var(--paper)}
.lobby .chips{margin-top:2.2rem}.lobby .many{gap:.3rem 1.6rem;margin-top:1.4rem}.lobby .many li{font-size:1.15rem}.lobby .many small{font-size:.85rem}

.intro{height:100%;display:grid;grid-template-columns:min(40vw,calc(100vh - 14rem)) minmax(0,1fr);gap:4rem;align-items:center}
.intro h1{font-size:clamp(2.4rem,calc((6.4 - max(0,var(--n) - 24)*.075)*var(--u)),7.4rem)}.intro p{font-size:1.6rem}.intro .meta{margin-bottom:.8rem}.intro .soft{margin-top:1rem}
.soft{color:var(--soft)}

.house{height:100%;display:grid;align-content:center;gap:2.4rem}.house h1{font-size:clamp(2.6rem,calc(5*var(--u)),5.6rem)}
.house .rules{display:grid;gap:1.7rem}.house .rules li{grid-template-columns:4.4rem 1fr;font-size:1.75rem;line-height:1.3;max-width:62rem}.house .rules i{font-size:2.6rem}

.over{height:100%;display:grid;align-content:center;gap:clamp(1.4rem,6vh,4.4rem)}.over h1{font-size:clamp(2.6rem,calc(5*var(--u)),5.6rem)}
.over ol{display:grid;grid-template-columns:repeat(var(--n),minmax(0,1fr));gap:2.4rem clamp(1.4rem,3.4vw,4.4rem)}
.over li{animation:show .6s both;animation-delay:calc(.3s + var(--i)*.35s)}.over .dial{width:min(100%,32vh);margin-bottom:1.5rem}.over.two .dial{width:min(100%,15vh);margin-bottom:.8rem}
.over small{display:block;font-size:1.1rem;color:var(--gold)}.over b{display:block;font-size:1.75rem;line-height:1.15;margin:.25rem 0 .5rem;text-wrap:balance}.over span{font-size:1.15rem;color:var(--soft)}

.q{height:100%;display:grid;grid-template:minmax(0,1fr) auto/minmax(0,1fr) min(24vw,38vh);gap:1.6rem 3rem}
.q .meta{font-size:1.25rem;margin-bottom:.8rem}
.qt,.rev h1{font-family:inherit;font-weight:600;color:inherit}
.qt{font-size:clamp(1.8rem,calc((5.2 - var(--long,0)*1.75)*var(--u)),6rem)}
.opts{display:grid;grid-template-columns:1fr 1fr;--s:clamp(0,calc((var(--n) - 18)/18),1);gap:calc(1.6rem - var(--s)*.9rem) 2.4rem;margin-top:calc(3rem - var(--s)*1.6rem)}
.opts li{display:grid;grid-template-columns:3.4rem 1fr;align-items:baseline;font-size:calc(2.5rem - var(--s)*1.1rem);font-weight:600;line-height:1.2}
.opts i{font-style:normal;color:var(--gold)}
.type{margin-top:2rem;font-size:1.6rem}
.pic{position:relative;overflow:hidden;aspect-ratio:4/3;border-radius:.6rem;background:#0008;margin:0}
.pic img{display:block;width:100%;height:100%;object-fit:cover}.pic.all img{object-fit:contain}
.pic figcaption{position:absolute;right:0;bottom:0;padding:.2em .6em;background:#000a;font-size:.8rem;border-radius:.6rem 0 0 0}.pic figcaption:empty{display:none}
.pic.gone::after{content:"The picture did not load. Check the internet connection.";position:absolute;inset:0;display:grid;place-items:center;text-align:center;padding:1rem}
.haspic{display:grid;grid-template-columns:auto minmax(0,1fr);gap:0 3rem;align-items:center;--long:1.6!important}
.haspic .pic{height:min(54vh,34vw)}.haspic .qt{font-size:clamp(1.5rem,calc(2.25*var(--u)),2.8rem);line-height:1.15}
.haspic .opts{grid-template-columns:1fr;gap:.7rem;margin-top:1.4rem}.haspic .opts li{font-size:clamp(1.3rem,calc(1.75*var(--u)),2rem)}
.rev .pic{height:min(35vh,34vw);max-width:100%;margin-bottom:1.4rem;animation:show .5s both}.rev .pic~h1{font-size:clamp(1.3rem,calc(1.9*var(--u)),2.2rem)}.rev .pic~.ans{margin-top:1.2rem}.rev .pic~.ans .big{font-size:clamp(1.8rem,calc(4.2*var(--u)),4.6rem)}
.q aside{align-self:center;text-align:center;font-size:1.3rem;font-weight:700}.q aside p{margin-top:1rem}
.q .chips{grid-column:1/-1}
.last .dial{animation:beat 1s infinite}@keyframes beat{0%{transform:scale(1.05)}40%{transform:none}}

.rev{height:100%;display:grid;grid-template-columns:minmax(0,1.05fr) minmax(0,1fr);gap:3rem;align-items:center}
.rev .meta{font-size:1.25rem;margin-bottom:.8rem}
.rev h1{font-size:clamp(1.5rem,calc((3 - var(--long,0)*.8)*var(--u)),3.5rem);font-weight:500;line-height:1.15}
.ans{margin-top:2.4rem;font-size:1.25rem;animation:show .5s .5s both}
.ans .big{font-size:clamp(2.2rem,calc((5.6 - max(0,var(--n) - 14)*.08)*var(--u)),6.4rem);color:var(--gold)}
@keyframes show{from{opacity:0}}
.marks{display:grid;align-content:center;max-height:100%}
.marks button{width:100%;display:grid;grid-template-columns:minmax(0,1.15fr) minmax(0,1fr) 2.2rem;gap:1rem;align-items:center;text-align:left;background:none;border-radius:0;border-top:1px solid var(--line);padding:0;color:var(--soft);height:min(4.6rem,calc((var(--room,60vh) - 2rem)/var(--n)));font-size:min(1.5rem,calc((var(--room,60vh) - 2rem)/var(--n)*.36));animation:show .4s 1.3s both}
.marks li:first-child button{border:0}
.marks b,.marks span{overflow:hidden;display:-webkit-box;-webkit-box-orient:vertical;-webkit-line-clamp:var(--lines,2);line-height:1.15;overflow-wrap:anywhere}
.marks .ok{color:var(--gold)}
.marks svg{width:1.8rem;height:1.8rem;fill:none;stroke:currentColor;stroke-width:4;stroke-linecap:round;stroke-linejoin:round}
.tip{font-size:1rem;color:var(--soft);margin-top:.9rem}
.still *{animation:none!important}

.score{height:100%;display:grid;grid-template-rows:auto minmax(0,1fr);gap:1.4rem}
.score h1{font-size:clamp(2rem,calc(3.8*var(--u)),4.4rem)}
#gw{min-height:1.8rem;margin-top:.5rem;font-size:1.25rem;color:var(--soft)}#gw b{color:var(--paper)}
.board{position:relative;overflow:hidden auto;--h:max(1.5rem,min(6.2rem,calc(var(--room,50vh)/var(--n))))}
.board li{position:absolute;left:0;right:0;height:calc(var(--h)*.87);display:grid;grid-template-columns:2rem minmax(0,1fr) 4rem 5rem;align-items:center;gap:1rem;transform:translateY(calc(var(--h)*var(--pos)));font-size:clamp(1rem,calc(var(--h)*.36),2.2rem)}
.board.go li{transition:transform 1.1s cubic-bezier(.5,0,.2,1)}
.board .pos{color:var(--soft)}
.board .lane{height:100%;position:relative;display:flex;align-items:center}
.board .fill{position:absolute;inset:18% 0 18% 36%;background:#7d6632;transform-origin:left;transform:scaleX(var(--w));transition:transform 1.4s cubic-bezier(.3,0,.2,1)}
.board .nm{width:34%;font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.board .lead .fill{background:var(--gold)}.board .lead .nm,.board .lead .tot{color:var(--gold)}
.board .plus{color:var(--soft);opacity:0;transition:opacity .4s;text-align:right}.board.go .plus{opacity:1}
.board .tot{font-weight:600;font-size:1.45em;line-height:1;text-align:right}

.final{height:100%;display:grid;grid-template:minmax(0,1fr) auto/minmax(0,1.5fr) minmax(0,1fr);gap:1.8rem 3rem}
.won,.side{height:100%;min-height:0;display:flex;flex-direction:column}.side{justify-content:flex-end;gap:1.4rem}.side .art{flex:0 1 20rem;min-height:0;animation:show .6s 3.4s both}
.final h1{font-size:clamp(1.9rem,calc((4.6 - max(0,var(--n) - 24)*.045)*var(--u)),5.4rem);margin-bottom:1.4rem;animation:show .6s 3.4s both}
.pod{flex:1;min-height:0;max-height:24rem;margin-top:auto;display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:1rem;align-items:end}
.pod div{border:2px solid var(--gold);padding:.8rem .6rem;text-align:center;display:flex;flex-direction:column;gap:.1rem;font-size:1.05rem;line-height:1.3;transform-origin:bottom;animation:rise .7s both cubic-bezier(.2,.8,.3,1);overflow:hidden}
.pod .p1{height:100%;background:var(--gold);color:var(--black);animation-delay:2.8s}.pod .p2{height:84%;animation-delay:1.6s}.pod .p3{height:70%;animation-delay:.5s}
.pod .big{font-size:clamp(1.6rem,calc(2.5*var(--u)),3rem)}.pod b{font-size:1.4rem;line-height:1.2;overflow-wrap:anywhere}
@keyframes rise{from{transform:translateY(102%);opacity:0}}
.rest li{display:grid;grid-template-columns:2rem minmax(0,1fr) auto;gap:.8rem;padding:.45rem 0;font-size:1.3rem;border-top:1px solid var(--line);break-inside:avoid}.rest li:first-child{border:0}.rest small{color:var(--soft);font-size:1rem;margin-left:.5rem}
.rest:has(li:nth-child(4)){columns:2;column-gap:2rem}.rest:has(li:nth-child(4)) li{font-size:1.1rem}.rest:has(li:nth-child(4)) small{display:none}
.awards{grid-column:1/-1;display:grid;grid-auto-flow:column;grid-auto-columns:minmax(0,1fr);gap:2.2rem;border-top:1px solid var(--line);padding-top:1.3rem}
.awards li{animation:show .7s both;animation-delay:calc(4.4s + var(--i)*.4s)}.awards h3{font-size:1.3rem;line-height:1.2;margin-bottom:.35rem}.awards b{font-size:1.4rem;line-height:1.2}.awards p{font-size:1.1rem;line-height:1.3;margin-top:.15rem}
#sky{position:fixed;inset:0;width:100%;height:100%;pointer-events:none;z-index:-1}

#panel{position:fixed;inset:0 0 0 auto;width:min(30rem,100vw);background:var(--paper);color:var(--black);z-index:8;overflow-y:auto;padding:1.4rem 1.5rem 2rem;font-size:max(15px,1rem);box-shadow:0 0 0 100vmax #000000b3}
#panel h2{font-size:1.35rem;margin:1.5rem 0 .6rem}#panel h2:first-child{margin-top:0}
#panel button,#panel select,#panel input[type=text]{min-height:44px;padding:0 .8rem;background:var(--mist);border:0;font-weight:600}
#panel input[type=text],#panel select{width:100%}
#panel button.on{background:var(--gold)}
#gl{display:grid;gap:.5rem;margin-top:1rem}#gl button{text-align:left;padding:.6rem .9rem}#gl span{display:block;font-weight:500;font-size:.92rem;line-height:1.3}
#panel .t{display:grid;grid-template-columns:minmax(0,1fr) auto auto auto auto;gap:.4rem;margin-bottom:.4rem}
#panel .row{display:flex;gap:.5rem;flex-wrap:wrap;margin-top:.5rem}
#panel label{display:block;margin:.7rem 0 .3rem;font-weight:700}
#panel .chk{display:flex;gap:.6rem;align-items:flex-start;font-weight:500}#panel .chk input{width:22px;height:22px;flex:none;accent-color:var(--black);margin:0}
#panel .hint{font-size:.95rem;color:#5f5644}
#panel .qr{width:11rem;height:11rem;margin-top:.6rem}
#panel #x{position:sticky;top:0;float:right}

@media (max-height:480px) and (min-width:761px){   /* a phone on its side */
  #top{min-height:0;padding-top:.8rem}#corner{display:none}#stage{padding-top:.8rem;padding-bottom:.6rem}
  .score{gap:.6rem}.score>div{display:flex;align-items:baseline;gap:1.4rem}.score h1{flex:none;font-size:1.6rem}#gw{margin:0;min-height:0}.over{gap:.8rem}.over h1{font-size:1.6rem}.over .dial,.over.two .dial{width:min(100%,24vh);margin-bottom:.5rem}.over small{display:none}.over b{font-size:1.1rem;margin:0 0 .2rem}.over span{font-size:.95rem}
  .q{grid-template:minmax(0,1fr) auto/minmax(0,1fr) 30vh;gap:.4rem 2rem}.q .meta{font-size:1rem;margin-bottom:.2rem}.q .qt,.haspic .qt{font-size:1.3rem}.q aside{font-size:1rem}.q aside p{margin-top:.2rem}
  .opts,.haspic .opts{grid-template-columns:1fr 1fr;gap:.2rem 1.6rem;margin-top:.5rem}.opts li,.haspic .opts li{font-size:1.15rem;grid-template-columns:1.8rem 1fr}.type{margin-top:.5rem;font-size:1.1rem}.haspic{gap:0 1.4rem}.haspic .pic{height:38vh}
  .q .chips,.q .chips:has(li:nth-child(8)){gap:.1rem 1.1rem}.q .chips li,.q .chips:has(li:nth-child(8)) li{font-size:.95rem}
  .board li{font-size:clamp(1rem,calc(var(--h)*.36),1.35rem)}
}
@media (max-width:760px){
  html{font-size:15px}body{overflow:auto;height:auto;min-height:100%}
  #top{min-height:0;flex-wrap:wrap;gap:.4rem 1rem;padding:1rem 1.2rem 0}#bar #bBack{margin:0}#corner{display:none}
  #stage{padding:1.2rem;overflow:visible}
  .lobby,.intro,.rev,.final,.q{grid-template:none;height:auto;gap:1.4rem}.house,.over{height:auto}.over ol{grid-template-columns:1fr;gap:1.1rem}.over li{display:grid;grid-template-columns:4.4rem 1fr;gap:1.1rem;align-items:center}.over .dial,.over.two .dial{width:100%;margin:0}.over b{font-size:1.35rem;margin:0 0 .15rem}.over small{display:none}.over h1{font-size:1.65rem}.house .rules li{grid-template-columns:2.6rem 1fr;font-size:1.25rem}.house .rules i{font-size:1.8rem}
  .pod{height:20rem;flex:none}.awards{grid-auto-flow:row}#panel .t{grid-template-columns:repeat(4,auto) 1fr;margin-bottom:.9rem}#panel .t input{grid-column:1/-1}#panel .t .hint{align-self:center;text-align:right}
  .lobby .face{width:min(78vw,340px);margin:auto}.lobby .art{display:none}.side .art{flex:none;height:9rem}.intro>div:first-child{width:50vw;margin:auto}
  .q aside{width:44vw;margin:auto;order:-1}.opts{grid-template-columns:1fr}.haspic{display:block}.haspic .pic,.rev .pic{height:auto;width:100%;margin-bottom:1rem}
  #here{flex-basis:100%}#title{display:none}.track{flex-wrap:wrap;gap:.3rem}.track div{width:100%}
  .marks button{height:3.6rem;font-size:1rem}.board li{grid-template-columns:1.8rem minmax(0,1fr) 2.2rem 2.6rem;gap:.5rem;font-size:1rem}.board .nm{width:100%}.board .fill{inset:auto 0 0;height:4px}.board{height:calc(var(--h)*var(--n));--h:3rem}
  #bar{position:sticky;bottom:0;flex-wrap:wrap;padding:.7rem}#say{flex-basis:100%;order:-1}#say:empty{display:none}#bar .go{flex:1 0 auto;min-height:3.6rem;padding:0 1rem}
  .idle #bar button:not(.go){opacity:1}
}
</style></head><body>
<header id="top"><div id="here"><b id="title"></b><span id="where"></span><div id="track"></div></div><span id="mid"></span>
<div id="corner"><span>Phone died? Scan and type<br>your team name again<br><b id="curl"></b></span><span id="cqr"></span></div></header>
<div id="link" role="status" hidden>Connection to the quiz lost. Reconnecting…</div>
<main id="stage"></main>
<footer id="bar">
<button id="bBack" type="button">Back</button><button id="bPause" type="button">Pause</button><button id="bMore" type="button">+15 s</button><button id="bEnd" type="button">End quiz</button>
<span id="say" aria-live="polite"></span>
<button id="bGold" type="button">Golden Nonsense</button><button id="bPanel" type="button">Teams and settings</button><button id="bNext" type="button" class="go">Start</button></footer>
<aside id="panel" hidden aria-label="Teams and settings"></aside>
<script>/* qrcode-generator, (c) Kazuhiko Arase, MIT licence */
var qrcode=(function(){var P=function(x,w){var g=236,l=17,n=x,s=O[w],t=null,r=0,h=null,i=[],v={},_=function(a,f){r=n*4+17,t=(function(e){for(var u=new Array(e),o=0;o<e;o+=1){u[o]=new Array(e);for(var d=0;d<e;d+=1)u[o][d]=null}return u})(r),B(0,0),B(r-7,0),B(0,r-7),E(),T(),m(a,f),n>=7&&N(a),h==null&&(h=nr(n,s,i)),U(h,f)},B=function(a,f){for(var e=-1;e<=7;e+=1)if(!(a+e<=-1||r<=a+e))for(var u=-1;u<=7;u+=1)f+u<=-1||r<=f+u||(0<=e&&e<=6&&(u==0||u==6)||0<=u&&u<=6&&(e==0||e==6)||2<=e&&e<=4&&2<=u&&u<=4?t[a+e][f+u]=!0:t[a+e][f+u]=!1)},y=function(){for(var a=0,f=0,e=0;e<8;e+=1){_(!0,e);var u=k.getLostPoint(v);(e==0||a>u)&&(a=u,f=e)}return f},T=function(){for(var a=8;a<r-8;a+=1)t[a][6]==null&&(t[a][6]=a%2==0);for(var f=8;f<r-8;f+=1)t[6][f]==null&&(t[6][f]=f%2==0)},E=function(){for(var a=k.getPatternPosition(n),f=0;f<a.length;f+=1)for(var e=0;e<a.length;e+=1){var u=a[f],o=a[e];if(t[u][o]==null)for(var d=-2;d<=2;d+=1)for(var c=-2;c<=2;c+=1)d==-2||d==2||c==-2||c==2||d==0&&c==0?t[u+d][o+c]=!0:t[u+d][o+c]=!1}},N=function(a){for(var f=k.getBCHTypeNumber(n),e=0;e<18;e+=1){var u=!a&&(f>>e&1)==1;t[Math.floor(e/3)][e%3+r-8-3]=u}for(var e=0;e<18;e+=1){var u=!a&&(f>>e&1)==1;t[e%3+r-8-3][Math.floor(e/3)]=u}},m=function(a,f){for(var e=s<<3|f,u=k.getBCHTypeInfo(e),o=0;o<15;o+=1){var d=!a&&(u>>o&1)==1;o<6?t[o][8]=d:o<8?t[o+1][8]=d:t[r-15+o][8]=d}for(var o=0;o<15;o+=1){var d=!a&&(u>>o&1)==1;o<8?t[8][r-o-1]=d:o<9?t[8][15-o-1+1]=d:t[8][15-o-1]=d}t[r-8][8]=!a},U=function(a,f){for(var e=-1,u=r-1,o=7,d=0,c=k.getMaskFunction(f),p=r-1;p>0;p-=2)for(p==6&&(p-=1);;){for(var b=0;b<2;b+=1)if(t[u][p-b]==null){var C=!1;d<a.length&&(C=(a[d]>>>o&1)==1);var A=c(u,p-b);A&&(C=!C),t[u][p-b]=C,o-=1,o==-1&&(d+=1,o=7)}if(u+=e,u<0||r<=u){u-=e,e=-e;break}}},H=function(a,f){for(var e=0,u=0,o=0,d=new Array(f.length),c=new Array(f.length),p=0;p<f.length;p+=1){var b=f[p].dataCount,C=f[p].totalCount-b;u=Math.max(u,b),o=Math.max(o,C),d[p]=new Array(b);for(var A=0;A<d[p].length;A+=1)d[p][A]=255&a.getBuffer()[A+e];e+=b;var R=k.getErrorCorrectPolynomial(C),I=K(d[p],R.getLength()-1),S=I.mod(R);c[p]=new Array(R.getLength()-1);for(var A=0;A<c[p].length;A+=1){var X=A+S.getLength()-c[p].length;c[p][A]=X>=0?S.getAt(X):0}}for(var Z=0,A=0;A<f.length;A+=1)Z+=f[A].totalCount;for(var J=new Array(Z),Q=0,A=0;A<u;A+=1)for(var p=0;p<f.length;p+=1)A<d[p].length&&(J[Q]=d[p][A],Q+=1);for(var A=0;A<o;A+=1)for(var p=0;p<f.length;p+=1)A<c[p].length&&(J[Q]=c[p][A],Q+=1);return J},nr=function(a,f,e){for(var u=Y.getRSBlocks(a,f),o=G(),d=0;d<e.length;d+=1){var c=e[d];o.put(c.getMode(),4),o.put(c.getLength(),k.getLengthInBits(c.getMode(),a)),c.write(o)}for(var p=0,d=0;d<u.length;d+=1)p+=u[d].dataCount;if(o.getLengthInBits()>p*8)throw"code length overflow. ("+o.getLengthInBits()+">"+p*8+")";for(o.getLengthInBits()+4<=p*8&&o.put(0,4);o.getLengthInBits()%8!=0;)o.putBit(!1);for(;!(o.getLengthInBits()>=p*8||(o.put(g,8),o.getLengthInBits()>=p*8));)o.put(l,8);return H(o,u)};v.addData=function(a,f){f=f||"Byte";var e=null;switch(f){case"Numeric":e=$(a);break;case"Alphanumeric":e=W(a);break;case"Byte":e=V(a);break;case"Kanji":e=q(a);break;default:throw"mode:"+f}i.push(e),h=null},v.isDark=function(a,f){if(a<0||r<=a||f<0||r<=f)throw a+","+f;return t[a][f]},v.getModuleCount=function(){return r},v.make=function(){if(n<1){for(var a=1;a<40;a++){for(var f=Y.getRSBlocks(a,s),e=G(),u=0;u<i.length;u++){var o=i[u];e.put(o.getMode(),4),e.put(o.getLength(),k.getLengthInBits(o.getMode(),a)),o.write(e)}for(var d=0,u=0;u<f.length;u++)d+=f[u].dataCount;if(e.getLengthInBits()<=d*8)break}n=a}_(!1,y())},v.createTableTag=function(a,f){a=a||2,f=typeof f=="undefined"?a*4:f;var e="";e+='<table style="',e+=" border-width: 0px; border-style: none;",e+=" border-collapse: collapse;",e+=" padding: 0px; margin: "+f+"px;",e+='">',e+="<tbody>";for(var u=0;u<v.getModuleCount();u+=1){e+="<tr>";for(var o=0;o<v.getModuleCount();o+=1)e+='<td style="',e+=" border-width: 0px; border-style: none;",e+=" border-collapse: collapse;",e+=" padding: 0px; margin: 0px;",e+=" width: "+a+"px;",e+=" height: "+a+"px;",e+=" background-color: ",e+=v.isDark(u,o)?"#000000":"#ffffff",e+=";",e+='"/>';e+="</tr>"}return e+="</tbody>",e+="</table>",e},v.createSvgTag=function(a,f,e,u){var o={};typeof arguments[0]=="object"&&(o=arguments[0],a=o.cellSize,f=o.margin,e=o.alt,u=o.title),a=a||2,f=typeof f=="undefined"?a*4:f,e=typeof e=="string"?{text:e}:e||{},e.text=e.text||null,e.id=e.text?e.id||"qrcode-description":null,u=typeof u=="string"?{text:u}:u||{},u.text=u.text||null,u.id=u.text?u.id||"qrcode-title":null;var d=v.getModuleCount()*a+f*2,c,p,b,C,A="",R;for(R="l"+a+",0 0,"+a+" -"+a+",0 0,-"+a+"z ",A+='<svg version="1.1" xmlns="http://www.w3.org/2000/svg"',A+=o.scalable?"":' width="'+d+'px" height="'+d+'px"',A+=' viewBox="0 0 '+d+" "+d+'" ',A+=' preserveAspectRatio="xMinYMin meet"',A+=u.text||e.text?' role="img" aria-labelledby="'+F([u.id,e.id].join(" ").trim())+'"':"",A+=">",A+=u.text?'<title id="'+F(u.id)+'">'+F(u.text)+"</title>":"",A+=e.text?'<description id="'+F(e.id)+'">'+F(e.text)+"</description>":"",A+='<rect width="100%" height="100%" fill="white" cx="0" cy="0"/>',A+='<path d="',b=0;b<v.getModuleCount();b+=1)for(C=b*a+f,c=0;c<v.getModuleCount();c+=1)v.isDark(b,c)&&(p=c*a+f,A+="M"+p+","+C+R);return A+='" stroke="transparent" fill="black"/>',A+="</svg>",A},v.createDataURL=function(a,f){a=a||2,f=typeof f=="undefined"?a*4:f;var e=v.getModuleCount()*a+f*2,u=f,o=e-f;return er(e,e,function(d,c){if(u<=d&&d<o&&u<=c&&c<o){var p=Math.floor((d-u)/a),b=Math.floor((c-u)/a);return v.isDark(b,p)?0:1}else return 1})},v.createImgTag=function(a,f,e){a=a||2,f=typeof f=="undefined"?a*4:f;var u=v.getModuleCount()*a+f*2,o="";return o+="<img",o+=' src="',o+=v.createDataURL(a,f),o+='"',o+=' width="',o+=u,o+='"',o+=' height="',o+=u,o+='"',e&&(o+=' alt="',o+=F(e),o+='"'),o+="/>",o};var F=function(a){for(var f="",e=0;e<a.length;e+=1){var u=a.charAt(e);switch(u){case"<":f+="&lt;";break;case">":f+="&gt;";break;case"&":f+="&amp;";break;case'"':f+="&quot;";break;default:f+=u;break}}return f},ar=function(a){var f=1;a=typeof a=="undefined"?f*2:a;var e=v.getModuleCount()*f+a*2,u=a,o=e-a,d,c,p,b,C,A={"\u2588\u2588":"\u2588","\u2588 ":"\u2580"," \u2588":"\u2584","  ":" "},R={"\u2588\u2588":"\u2580","\u2588 ":"\u2580"," \u2588":" ","  ":" "},I="";for(d=0;d<e;d+=2){for(p=Math.floor((d-u)/f),b=Math.floor((d+1-u)/f),c=0;c<e;c+=1)C="\u2588",u<=c&&c<o&&u<=d&&d<o&&v.isDark(p,Math.floor((c-u)/f))&&(C=" "),u<=c&&c<o&&u<=d+1&&d+1<o&&v.isDark(b,Math.floor((c-u)/f))?C+=" ":C+="\u2588",I+=a<1&&d+1>=o?R[C]:A[C];I+=`
`}return e%2&&a>0?I.substring(0,I.length-e-1)+Array(e+1).join("\u2580"):I.substring(0,I.length-1)};return v.createASCII=function(a,f){if(a=a||1,a<2)return ar(f);a-=1,f=typeof f=="undefined"?a*2:f;var e=v.getModuleCount()*a+f*2,u=f,o=e-f,d,c,p,b,C=Array(a+1).join("\u2588\u2588"),A=Array(a+1).join("  "),R="",I="";for(d=0;d<e;d+=1){for(p=Math.floor((d-u)/a),I="",c=0;c<e;c+=1)b=1,u<=c&&c<o&&u<=d&&d<o&&v.isDark(p,Math.floor((c-u)/a))&&(b=0),I+=b?C:A;for(p=0;p<a;p+=1)R+=I+`
`}return R.substring(0,R.length-1)},v.renderTo2dContext=function(a,f){f=f||2;for(var e=v.getModuleCount(),u=0;u<e;u++)for(var o=0;o<e;o++)a.fillStyle=v.isDark(u,o)?"black":"white",a.fillRect(o*f,u*f,f,f)},v};P.stringToBytesFuncs={default:function(x){for(var w=[],g=0;g<x.length;g+=1){var l=x.charCodeAt(g);w.push(l&255)}return w}},P.stringToBytes=P.stringToBytesFuncs.default,P.createStringToBytes=function(x,w){var g=(function(){for(var n=rr(x),s=function(){var T=n.read();if(T==-1)throw"eof";return T},t=0,r={};;){var h=n.read();if(h==-1)break;var i=s(),v=s(),_=s(),B=String.fromCharCode(h<<8|i),y=v<<8|_;r[B]=y,t+=1}if(t!=w)throw t+" != "+w;return r})(),l=63;return function(n){for(var s=[],t=0;t<n.length;t+=1){var r=n.charCodeAt(t);if(r<128)s.push(r);else{var h=g[n.charAt(t)];typeof h=="number"?(h&255)==h?s.push(h):(s.push(h>>>8),s.push(h&255)):s.push(l)}}return s}};var D={MODE_NUMBER:1,MODE_ALPHA_NUM:2,MODE_8BIT_BYTE:4,MODE_KANJI:8},O={L:1,M:0,Q:3,H:2},L={PATTERN000:0,PATTERN001:1,PATTERN010:2,PATTERN011:3,PATTERN100:4,PATTERN101:5,PATTERN110:6,PATTERN111:7},k=(function(){var x=[[],[6,18],[6,22],[6,26],[6,30],[6,34],[6,22,38],[6,24,42],[6,26,46],[6,28,50],[6,30,54],[6,32,58],[6,34,62],[6,26,46,66],[6,26,48,70],[6,26,50,74],[6,30,54,78],[6,30,56,82],[6,30,58,86],[6,34,62,90],[6,28,50,72,94],[6,26,50,74,98],[6,30,54,78,102],[6,28,54,80,106],[6,32,58,84,110],[6,30,58,86,114],[6,34,62,90,118],[6,26,50,74,98,122],[6,30,54,78,102,126],[6,26,52,78,104,130],[6,30,56,82,108,134],[6,34,60,86,112,138],[6,30,58,86,114,142],[6,34,62,90,118,146],[6,30,54,78,102,126,150],[6,24,50,76,102,128,154],[6,28,54,80,106,132,158],[6,32,58,84,110,136,162],[6,26,54,82,110,138,166],[6,30,58,86,114,142,170]],w=1335,g=7973,l=21522,n={},s=function(t){for(var r=0;t!=0;)r+=1,t>>>=1;return r};return n.getBCHTypeInfo=function(t){for(var r=t<<10;s(r)-s(w)>=0;)r^=w<<s(r)-s(w);return(t<<10|r)^l},n.getBCHTypeNumber=function(t){for(var r=t<<12;s(r)-s(g)>=0;)r^=g<<s(r)-s(g);return t<<12|r},n.getPatternPosition=function(t){return x[t-1]},n.getMaskFunction=function(t){switch(t){case L.PATTERN000:return function(r,h){return(r+h)%2==0};case L.PATTERN001:return function(r,h){return r%2==0};case L.PATTERN010:return function(r,h){return h%3==0};case L.PATTERN011:return function(r,h){return(r+h)%3==0};case L.PATTERN100:return function(r,h){return(Math.floor(r/2)+Math.floor(h/3))%2==0};case L.PATTERN101:return function(r,h){return r*h%2+r*h%3==0};case L.PATTERN110:return function(r,h){return(r*h%2+r*h%3)%2==0};case L.PATTERN111:return function(r,h){return(r*h%3+(r+h)%2)%2==0};default:throw"bad maskPattern:"+t}},n.getErrorCorrectPolynomial=function(t){for(var r=K([1],0),h=0;h<t;h+=1)r=r.multiply(K([1,M.gexp(h)],0));return r},n.getLengthInBits=function(t,r){if(1<=r&&r<10)switch(t){case D.MODE_NUMBER:return 10;case D.MODE_ALPHA_NUM:return 9;case D.MODE_8BIT_BYTE:return 8;case D.MODE_KANJI:return 8;default:throw"mode:"+t}else if(r<27)switch(t){case D.MODE_NUMBER:return 12;case D.MODE_ALPHA_NUM:return 11;case D.MODE_8BIT_BYTE:return 16;case D.MODE_KANJI:return 10;default:throw"mode:"+t}else if(r<41)switch(t){case D.MODE_NUMBER:return 14;case D.MODE_ALPHA_NUM:return 13;case D.MODE_8BIT_BYTE:return 16;case D.MODE_KANJI:return 12;default:throw"mode:"+t}else throw"type:"+r},n.getLostPoint=function(t){for(var r=t.getModuleCount(),h=0,i=0;i<r;i+=1)for(var v=0;v<r;v+=1){for(var _=0,B=t.isDark(i,v),y=-1;y<=1;y+=1)if(!(i+y<0||r<=i+y))for(var T=-1;T<=1;T+=1)v+T<0||r<=v+T||y==0&&T==0||B==t.isDark(i+y,v+T)&&(_+=1);_>5&&(h+=3+_-5)}for(var i=0;i<r-1;i+=1)for(var v=0;v<r-1;v+=1){var E=0;t.isDark(i,v)&&(E+=1),t.isDark(i+1,v)&&(E+=1),t.isDark(i,v+1)&&(E+=1),t.isDark(i+1,v+1)&&(E+=1),(E==0||E==4)&&(h+=3)}for(var i=0;i<r;i+=1)for(var v=0;v<r-6;v+=1)t.isDark(i,v)&&!t.isDark(i,v+1)&&t.isDark(i,v+2)&&t.isDark(i,v+3)&&t.isDark(i,v+4)&&!t.isDark(i,v+5)&&t.isDark(i,v+6)&&(h+=40);for(var v=0;v<r;v+=1)for(var i=0;i<r-6;i+=1)t.isDark(i,v)&&!t.isDark(i+1,v)&&t.isDark(i+2,v)&&t.isDark(i+3,v)&&t.isDark(i+4,v)&&!t.isDark(i+5,v)&&t.isDark(i+6,v)&&(h+=40);for(var N=0,v=0;v<r;v+=1)for(var i=0;i<r;i+=1)t.isDark(i,v)&&(N+=1);var m=Math.abs(100*N/r/r-50)/5;return h+=m*10,h},n})(),M=(function(){for(var x=new Array(256),w=new Array(256),g=0;g<8;g+=1)x[g]=1<<g;for(var g=8;g<256;g+=1)x[g]=x[g-4]^x[g-5]^x[g-6]^x[g-8];for(var g=0;g<255;g+=1)w[x[g]]=g;var l={};return l.glog=function(n){if(n<1)throw"glog("+n+")";return w[n]},l.gexp=function(n){for(;n<0;)n+=255;for(;n>=256;)n-=255;return x[n]},l})();function K(x,w){if(typeof x.length=="undefined")throw x.length+"/"+w;var g=(function(){for(var n=0;n<x.length&&x[n]==0;)n+=1;for(var s=new Array(x.length-n+w),t=0;t<x.length-n;t+=1)s[t]=x[t+n];return s})(),l={};return l.getAt=function(n){return g[n]},l.getLength=function(){return g.length},l.multiply=function(n){for(var s=new Array(l.getLength()+n.getLength()-1),t=0;t<l.getLength();t+=1)for(var r=0;r<n.getLength();r+=1)s[t+r]^=M.gexp(M.glog(l.getAt(t))+M.glog(n.getAt(r)));return K(s,0)},l.mod=function(n){if(l.getLength()-n.getLength()<0)return l;for(var s=M.glog(l.getAt(0))-M.glog(n.getAt(0)),t=new Array(l.getLength()),r=0;r<l.getLength();r+=1)t[r]=l.getAt(r);for(var r=0;r<n.getLength();r+=1)t[r]^=M.gexp(M.glog(n.getAt(r))+s);return K(t,0).mod(n)},l}var Y=(function(){var x=[[1,26,19],[1,26,16],[1,26,13],[1,26,9],[1,44,34],[1,44,28],[1,44,22],[1,44,16],[1,70,55],[1,70,44],[2,35,17],[2,35,13],[1,100,80],[2,50,32],[2,50,24],[4,25,9],[1,134,108],[2,67,43],[2,33,15,2,34,16],[2,33,11,2,34,12],[2,86,68],[4,43,27],[4,43,19],[4,43,15],[2,98,78],[4,49,31],[2,32,14,4,33,15],[4,39,13,1,40,14],[2,121,97],[2,60,38,2,61,39],[4,40,18,2,41,19],[4,40,14,2,41,15],[2,146,116],[3,58,36,2,59,37],[4,36,16,4,37,17],[4,36,12,4,37,13],[2,86,68,2,87,69],[4,69,43,1,70,44],[6,43,19,2,44,20],[6,43,15,2,44,16],[4,101,81],[1,80,50,4,81,51],[4,50,22,4,51,23],[3,36,12,8,37,13],[2,116,92,2,117,93],[6,58,36,2,59,37],[4,46,20,6,47,21],[7,42,14,4,43,15],[4,133,107],[8,59,37,1,60,38],[8,44,20,4,45,21],[12,33,11,4,34,12],[3,145,115,1,146,116],[4,64,40,5,65,41],[11,36,16,5,37,17],[11,36,12,5,37,13],[5,109,87,1,110,88],[5,65,41,5,66,42],[5,54,24,7,55,25],[11,36,12,7,37,13],[5,122,98,1,123,99],[7,73,45,3,74,46],[15,43,19,2,44,20],[3,45,15,13,46,16],[1,135,107,5,136,108],[10,74,46,1,75,47],[1,50,22,15,51,23],[2,42,14,17,43,15],[5,150,120,1,151,121],[9,69,43,4,70,44],[17,50,22,1,51,23],[2,42,14,19,43,15],[3,141,113,4,142,114],[3,70,44,11,71,45],[17,47,21,4,48,22],[9,39,13,16,40,14],[3,135,107,5,136,108],[3,67,41,13,68,42],[15,54,24,5,55,25],[15,43,15,10,44,16],[4,144,116,4,145,117],[17,68,42],[17,50,22,6,51,23],[19,46,16,6,47,17],[2,139,111,7,140,112],[17,74,46],[7,54,24,16,55,25],[34,37,13],[4,151,121,5,152,122],[4,75,47,14,76,48],[11,54,24,14,55,25],[16,45,15,14,46,16],[6,147,117,4,148,118],[6,73,45,14,74,46],[11,54,24,16,55,25],[30,46,16,2,47,17],[8,132,106,4,133,107],[8,75,47,13,76,48],[7,54,24,22,55,25],[22,45,15,13,46,16],[10,142,114,2,143,115],[19,74,46,4,75,47],[28,50,22,6,51,23],[33,46,16,4,47,17],[8,152,122,4,153,123],[22,73,45,3,74,46],[8,53,23,26,54,24],[12,45,15,28,46,16],[3,147,117,10,148,118],[3,73,45,23,74,46],[4,54,24,31,55,25],[11,45,15,31,46,16],[7,146,116,7,147,117],[21,73,45,7,74,46],[1,53,23,37,54,24],[19,45,15,26,46,16],[5,145,115,10,146,116],[19,75,47,10,76,48],[15,54,24,25,55,25],[23,45,15,25,46,16],[13,145,115,3,146,116],[2,74,46,29,75,47],[42,54,24,1,55,25],[23,45,15,28,46,16],[17,145,115],[10,74,46,23,75,47],[10,54,24,35,55,25],[19,45,15,35,46,16],[17,145,115,1,146,116],[14,74,46,21,75,47],[29,54,24,19,55,25],[11,45,15,46,46,16],[13,145,115,6,146,116],[14,74,46,23,75,47],[44,54,24,7,55,25],[59,46,16,1,47,17],[12,151,121,7,152,122],[12,75,47,26,76,48],[39,54,24,14,55,25],[22,45,15,41,46,16],[6,151,121,14,152,122],[6,75,47,34,76,48],[46,54,24,10,55,25],[2,45,15,64,46,16],[17,152,122,4,153,123],[29,74,46,14,75,47],[49,54,24,10,55,25],[24,45,15,46,46,16],[4,152,122,18,153,123],[13,74,46,32,75,47],[48,54,24,14,55,25],[42,45,15,32,46,16],[20,147,117,4,148,118],[40,75,47,7,76,48],[43,54,24,22,55,25],[10,45,15,67,46,16],[19,148,118,6,149,119],[18,75,47,31,76,48],[34,54,24,34,55,25],[20,45,15,61,46,16]],w=function(n,s){var t={};return t.totalCount=n,t.dataCount=s,t},g={},l=function(n,s){switch(s){case O.L:return x[(n-1)*4+0];case O.M:return x[(n-1)*4+1];case O.Q:return x[(n-1)*4+2];case O.H:return x[(n-1)*4+3];default:return}};return g.getRSBlocks=function(n,s){var t=l(n,s);if(typeof t=="undefined")throw"bad rs block @ typeNumber:"+n+"/errorCorrectionLevel:"+s;for(var r=t.length/3,h=[],i=0;i<r;i+=1)for(var v=t[i*3+0],_=t[i*3+1],B=t[i*3+2],y=0;y<v;y+=1)h.push(w(_,B));return h},g})(),G=function(){var x=[],w=0,g={};return g.getBuffer=function(){return x},g.getAt=function(l){var n=Math.floor(l/8);return(x[n]>>>7-l%8&1)==1},g.put=function(l,n){for(var s=0;s<n;s+=1)g.putBit((l>>>n-s-1&1)==1)},g.getLengthInBits=function(){return w},g.putBit=function(l){var n=Math.floor(w/8);x.length<=n&&x.push(0),l&&(x[n]|=128>>>w%8),w+=1},g},$=function(x){var w=D.MODE_NUMBER,g=x,l={};l.getMode=function(){return w},l.getLength=function(t){return g.length},l.write=function(t){for(var r=g,h=0;h+2<r.length;)t.put(n(r.substring(h,h+3)),10),h+=3;h<r.length&&(r.length-h==1?t.put(n(r.substring(h,h+1)),4):r.length-h==2&&t.put(n(r.substring(h,h+2)),7))};var n=function(t){for(var r=0,h=0;h<t.length;h+=1)r=r*10+s(t.charAt(h));return r},s=function(t){if("0"<=t&&t<="9")return t.charCodeAt(0)-48;throw"illegal char :"+t};return l},W=function(x){var w=D.MODE_ALPHA_NUM,g=x,l={};l.getMode=function(){return w},l.getLength=function(s){return g.length},l.write=function(s){for(var t=g,r=0;r+1<t.length;)s.put(n(t.charAt(r))*45+n(t.charAt(r+1)),11),r+=2;r<t.length&&s.put(n(t.charAt(r)),6)};var n=function(s){if("0"<=s&&s<="9")return s.charCodeAt(0)-48;if("A"<=s&&s<="Z")return s.charCodeAt(0)-65+10;switch(s){case" ":return 36;case"$":return 37;case"%":return 38;case"*":return 39;case"+":return 40;case"-":return 41;case".":return 42;case"/":return 43;case":":return 44;default:throw"illegal char :"+s}};return l},V=function(x){var w=D.MODE_8BIT_BYTE,g=x,l=P.stringToBytes(x),n={};return n.getMode=function(){return w},n.getLength=function(s){return l.length},n.write=function(s){for(var t=0;t<l.length;t+=1)s.put(l[t],8)},n},q=function(x){var w=D.MODE_KANJI,g=x,l=P.stringToBytesFuncs.SJIS;if(!l)throw"sjis not supported.";(function(t,r){var h=l(t);if(h.length!=2||(h[0]<<8|h[1])!=r)throw"sjis not supported."})("\u53CB",38726);var n=l(x),s={};return s.getMode=function(){return w},s.getLength=function(t){return~~(n.length/2)},s.write=function(t){for(var r=n,h=0;h+1<r.length;){var i=(255&r[h])<<8|255&r[h+1];if(33088<=i&&i<=40956)i-=33088;else if(57408<=i&&i<=60351)i-=49472;else throw"illegal char at "+(h+1)+"/"+i;i=(i>>>8&255)*192+(i&255),t.put(i,13),h+=2}if(h<r.length)throw"illegal char at "+(h+1)},s},j=function(){var x=[],w={};return w.writeByte=function(g){x.push(g&255)},w.writeShort=function(g){w.writeByte(g),w.writeByte(g>>>8)},w.writeBytes=function(g,l,n){l=l||0,n=n||g.length;for(var s=0;s<n;s+=1)w.writeByte(g[s+l])},w.writeString=function(g){for(var l=0;l<g.length;l+=1)w.writeByte(g.charCodeAt(l))},w.toByteArray=function(){return x},w.toString=function(){var g="";g+="[";for(var l=0;l<x.length;l+=1)l>0&&(g+=","),g+=x[l];return g+="]",g},w},z=function(){var x=0,w=0,g=0,l="",n={},s=function(r){l+=String.fromCharCode(t(r&63))},t=function(r){if(!(r<0)){if(r<26)return 65+r;if(r<52)return 97+(r-26);if(r<62)return 48+(r-52);if(r==62)return 43;if(r==63)return 47}throw"n:"+r};return n.writeByte=function(r){for(x=x<<8|r&255,w+=8,g+=1;w>=6;)s(x>>>w-6),w-=6},n.flush=function(){if(w>0&&(s(x<<6-w),x=0,w=0),g%3!=0)for(var r=3-g%3,h=0;h<r;h+=1)l+="="},n.toString=function(){return l},n},rr=function(x){var w=x,g=0,l=0,n=0,s={};s.read=function(){for(;n<8;){if(g>=w.length){if(n==0)return-1;throw"unexpected end of file./"+n}var r=w.charAt(g);if(g+=1,r=="=")return n=0,-1;if(r.match(/^\s$/))continue;l=l<<6|t(r.charCodeAt(0)),n+=6}var h=l>>>n-8&255;return n-=8,h};var t=function(r){if(65<=r&&r<=90)return r-65;if(97<=r&&r<=122)return r-97+26;if(48<=r&&r<=57)return r-48+52;if(r==43)return 62;if(r==47)return 63;throw"c:"+r};return s},tr=function(x,w){var g=x,l=w,n=new Array(x*w),s={};s.setPixel=function(i,v,_){n[v*g+i]=_},s.write=function(i){i.writeString("GIF87a"),i.writeShort(g),i.writeShort(l),i.writeByte(128),i.writeByte(0),i.writeByte(0),i.writeByte(0),i.writeByte(0),i.writeByte(0),i.writeByte(255),i.writeByte(255),i.writeByte(255),i.writeString(","),i.writeShort(0),i.writeShort(0),i.writeShort(g),i.writeShort(l),i.writeByte(0);var v=2,_=r(v);i.writeByte(v);for(var B=0;_.length-B>255;)i.writeByte(255),i.writeBytes(_,B,255),B+=255;i.writeByte(_.length-B),i.writeBytes(_,B,_.length-B),i.writeByte(0),i.writeString(";")};var t=function(i){var v=i,_=0,B=0,y={};return y.write=function(T,E){if(T>>>E)throw"length over";for(;_+E>=8;)v.writeByte(255&(T<<_|B)),E-=8-_,T>>>=8-_,B=0,_=0;B=T<<_|B,_=_+E},y.flush=function(){_>0&&v.writeByte(B)},y},r=function(i){for(var v=1<<i,_=(1<<i)+1,B=i+1,y=h(),T=0;T<v;T+=1)y.add(String.fromCharCode(T));y.add(String.fromCharCode(v)),y.add(String.fromCharCode(_));var E=j(),N=t(E);N.write(v,B);var m=0,U=String.fromCharCode(n[m]);for(m+=1;m<n.length;){var H=String.fromCharCode(n[m]);m+=1,y.contains(U+H)?U=U+H:(N.write(y.indexOf(U),B),y.size()<4095&&(y.size()==1<<B&&(B+=1),y.add(U+H)),U=H)}return N.write(y.indexOf(U),B),N.write(_,B),N.flush(),E.toByteArray()},h=function(){var i={},v=0,_={};return _.add=function(B){if(_.contains(B))throw"dup key:"+B;i[B]=v,v+=1},_.size=function(){return v},_.indexOf=function(B){return i[B]},_.contains=function(B){return typeof i[B]!="undefined"},_};return s},er=function(x,w,g){for(var l=tr(x,w),n=0;n<w;n+=1)for(var s=0;s<x;s+=1)l.setPixel(s,n,g(s,n));var t=j();l.write(t);for(var r=z(),h=t.toByteArray(),i=0;i<h.length;i+=1)r.writeByte(h[i]);return r.flush(),"data:image/gif;base64,"+r};return P})();(function(){qrcode.stringToBytesFuncs["UTF-8"]=function(P){function D(O){for(var L=[],k=0;k<O.length;k++){var M=O.charCodeAt(k);M<128?L.push(M):M<2048?L.push(192|M>>6,128|M&63):M<55296||M>=57344?L.push(224|M>>12,128|M>>6&63,128|M&63):(k++,M=65536+((M&1023)<<10|O.charCodeAt(k)&1023),L.push(240|M>>18,128|M>>12&63,128|M>>6&63,128|M&63))}return L}return D(P)}})(),(function(P){typeof define=="function"&&define.amd?define([],P):typeof exports=="object"&&(module.exports=P())})(function(){return qrcode});</script>
<script>
{
/*COMMON_JS*/
const K=new URLSearchParams(location.search).get('k'),stage=$('stage');
const keep={get(k){try{return JSON.parse(localStorage.getItem('pq-'+k))}catch(e){return null}},set(k,v){try{localStorage.setItem('pq-'+k,JSON.stringify(v))}catch(e){}}};
keep.set('code',K);history.replaceState(null,'','/host');   /* keep the code off the big screen */
let built='',qrFor='',flash=0;
const say=(t,bad)=>{$('say').textContent=t||'';$('say').className=bad?'bad':'';clearTimeout(flash);if(t)flash=setTimeout(()=>say(''),bad?7000:4000)};
const cmd=(c,x)=>post('/api/host',{k:K,cmd:c,...x}).then(d=>{if(d.msg)say(d.msg);return d}).catch(e=>say(/fetch|load|network/i.test(e.message)?'No answer from the quiz program.':e.message,true));
function qr(text){
  if(!text)return'';
  const q=qrcode(0,'M');q.addData(text);q.make();
  const n=q.getModuleCount(),b=3;let d='';
  for(let y=0;y<n;y++)for(let x=0;x<n;x++)if(q.isDark(y,x))d+=`M${x+b} ${y+b}h1v1h-1z`;
  return `<svg class="qr" viewBox="0 0 ${n+2*b} ${n+2*b}" shape-rendering="crispEdges" role="img" aria-label="QR code to join"><path fill="#f7f0e1" d="M0 0h${n+2*b}v${n+2*b}H0z"/><path fill="#0a0908" d="${d}"/></svg>`;
}
const bare=u=>u.replace(/^https?:\/\//,'').replace(/\/$/,'');
const long=t=>Math.min(1.6,Math.max(0,(t.length-45)/70)).toFixed(2);
const pts=n=>plural(+num(n),'point');
const tick='<svg viewBox="0 0 24 24" aria-label="right"><path d="M4 13l5 5L20 6"/></svg>',cross='<svg viewBox="0 0 24 24" aria-label="wrong"><path d="M6 6l12 12M18 6L6 18"/></svg>';

/* ---------- sound: a pling when a team answers, a tick in the last five seconds, a bell when it closes ---------- */
let ac=null,lastTick=99,heard=null;
const wakeAudio=()=>{try{ac=ac||new (window.AudioContext||webkitAudioContext)();if(ac.state==='suspended')ac.resume()}catch(e){}};
addEventListener('pointerdown',wakeAudio);addEventListener('keydown',wakeAudio);
function beep(f,len,vol,type,when=0){
  if(!ac||ac.state!=='running'||!S.settings.sound)return;
  const t=ac.currentTime+when,o=ac.createOscillator(),g=ac.createGain();
  o.type=type||'sine';o.frequency.value=f;g.gain.setValueAtTime(vol,t);g.gain.exponentialRampToValueAtTime(.0001,t+len);
  o.connect(g).connect(ac.destination);o.start(t);o.stop(t+len);
}
const bell=(when=0)=>[523,1046,1390].forEach((f,i)=>beep(f,1.6-i*.4,.22-i*.05,'sine',when));
const pling=()=>[1319,1760].forEach((f,i)=>beep(f,.5,.18,'triangle',i*.09));
const cheer=()=>[392,523,659,784,1046].forEach((f,i)=>beep(f,.7,.16,'triangle',i*.11));

/* ---------- screens ---------- */
const face=u=>`<div class="face"><svg class="dial" viewBox="0 0 200 200" aria-hidden="true">${rim}${ticks(84,90)}</svg>${qr(u)}</div>`;
/* A bead per team on the rim, where the hand was when they answered: the team's colour, with the order inside. Close ones slide apart so each stays readable. */
function beads(T,nr,fresh){
  const B=T.filter(t=>nr[t.id]).sort((a,b)=>a.at-b.at||nr[a.id]-nr[b.id]),A=[];
  B.forEach((t,i)=>A.push(Math.max(t.at*360,i?A[i-1]+11:5)));
  for(let i=A.length-1,top=355;i>=0;i--,top-=11)A[i]=Math.min(A[i],top);
  return B.map((t,i)=>`<g transform="translate(${at(A[i],97.5)})"><g class="${fresh.includes(t.id)?'new':''}"><circle r="10.5" fill="#0a0908"/><circle r="8" fill="${ring(t)?'#0a0908':hue(t)}" stroke="${hue(t)}" stroke-width="2"/><text y=".8" font-size="11" fill="${ring(t)?hue(t):'#0a0908'}">${nr[t.id]}</text></g></g>`).join('');
}
const screens={
  lobby(){stage.innerHTML=`<div class="lobby"><div id="lf"></div><div>${treats}<h1>${esc(S.title)}</h1><p class="how">Scan with your phone and type your team name. Same name means same team.</p><p class="url" id="lu"></p><ul class="chips" id="chips"></ul></div></div>`},
  rules(){stage.innerHTML='<div class="house"><h1>House rules</h1>'+rulesList+'</div>'},
  overview(){const two=S.rounds>6;stage.innerHTML=`<div class="over${two?' two':''}" style="--n:${two?Math.ceil(S.rounds/2):S.rounds}"><h1>${toMidnight()}</h1><ol>${roundList()}</ol></div>`},
  intro(){stage.innerHTML=`<div class="intro"><div>${hourClock(12-(S.rounds-1-S.round))}</div><div><p class="meta">Round ${S.round+1} of ${S.rounds}</p><h1 style="--n:${S.roundName.length}">${esc(S.roundName)}</h1><p style="margin-top:1.4rem">${plural(S.count,'question')}${S.points!=null?', '+pts(S.points)+' each':''}</p>${S.note?`<p class="soft">${esc(S.note)}</p>`:''}</div></div>`},
  q(){
    const q=S.q;lastTick=99;heard=null;
    stage.innerHTML=`<div class="q"><div class="${q.image?'haspic':''}" style="--long:${long(q.text)}">${pic(q)}<div><p class="meta">${S.round==='tb'?'Tie-break':`Question ${S.index+1} of ${S.count}`}${q.points?', '+pts(q.points):''}</p><h1 class="qt">${esc(q.text)}</h1>${
      q.kind==='mc'?`<ol class="opts" style="--n:${Math.max(...q.options.map(o=>o.length))}">${q.options.map((o,i)=>`<li><i>${letter(i)}</i><span>${esc(o)}</span></li>`).join('')}</ol>`
      :`<p class="type">${q.kind==='number'?'Closest wins. Type a number on your phone'+(q.unit?', in '+esc(q.unit):'')+'.':'Type your answer on your phone.'}</p>`}</div></div>
      <aside id="side">${dial()}<p id="qs"></p></aside><ul class="chips" id="chips"></ul></div>`;
  },
  reveal(){stage.innerHTML=`<div class="rev" id="rev"><div style="--long:${long(S.q.text)}"><p class="meta">${S.round==='tb'?'Tie-break':`Answer ${S.index+1} of ${S.count}`}</p>${pic(S.q)}<h1>${esc(S.q.text)}</h1><div class="ans"><p>Answer${S.q.kind==='mc'?' '+letter(S.answerIndex):''}</p><div class="big" style="--n:${S.answer.length}">${esc(S.answer)}</div></div></div><ul class="marks" id="marks"></ul></div>`;
    setTimeout(()=>{if($('rev'))$('rev').classList.add('still')},2200)},
  scores(){
    const T=S.teams,b4=[...T].sort((a,b)=>a.prev-b.prev||a.name.localeCompare(b.name)),max=Math.max(1,...T.map(t=>Math.max(t.total,t.before)));
    stage.innerHTML=`<div class="score"><div><h1>${S.lastScores?'After the last round':`After round ${S.round+1} of ${S.rounds}`}</h1><p id="gw"></p></div><ul class="board" id="board" style="--n:${T.length}">${T.map(t=>`<li data-t="${t.id}" style="--pos:${b4.indexOf(t)};--w:${Math.max(0,t.before)/max}"><span class="pos">${t.prev}</span><div class="lane"><div class="fill"></div><span class="nm">${esc(t.name)}</span></div><span class="plus">+${num(t.total-t.before)}</span><span class="tot">${num(t.before)}</span></li>`).join('')}</ul></div>`;
    room.observe($('board'));
    const step=S.step;
    setTimeout(()=>{if(S.step===step&&$('board'))settle(true)},1300);
  },
  final(){
    stage.innerHTML=`<div class="final" id="fin"><div class="won"><h1 id="fh"></h1><div class="pod" id="pod"></div></div><div class="side">${toast}<ul class="rest" id="rest"></ul></div><ul class="awards" id="aw"></ul></div>`;
    const step=S.step;setTimeout(()=>{if(S.step===step&&S.phase==='final'){fireworks();cheer()}},3400);
  }
};
function settle(first){
  const T=S.teams,max=Math.max(1,...T.map(t=>t.total));
  $('board').classList.add('go');
  T.forEach((t,i)=>{
    const li=$('board').querySelector(`[data-t="${t.id}"]`);if(!li)return;
    li.style.setProperty('--pos',i);li.style.setProperty('--w',Math.max(0,t.total)/max);
    li.classList.toggle('lead',t.rank===1);li.querySelector('.pos').textContent=t.rank;
    li.querySelector('.plus').textContent='+'+num(t.total-t.before);
    const out=li.querySelector('.tot'),from=first?t.before:t.total,t0=performance.now();
    (function run(){const f=Math.min(1,(performance.now()-t0)/1100);out.textContent=num(Math.round((from+(t.total-from)*f)*(f<1?1:100))/(f<1?1:100));if(f<1)requestAnimationFrame(run)})();
  });
}
const got={};   // pictures fetched in advance
// The lists of teams fill the height that is really there: 100vh is too much in a browser with a toolbar.
const room=new ResizeObserver(all=>all.forEach(e=>e.target.style.setProperty('--room',e.contentRect.height+'px')));
room.observe(stage);
const patch={
  final(){            /* stays correct when you change a score, a bribe or a name afterwards */
    const T=S.teams,top=T.filter(t=>t.rank===1).map(t=>t.name).join(' & '),many=T.filter(t=>t.rank===1).length>1,avg=t=>t.avg==null?'':t.avg.toFixed(1)+' s per answer';
    const parts={fh:esc(top)+(many?' win!':' wins!'),
      pod:[T[1],T[0],T[2]].map((t,i)=>t?`<div class="p${[2,1,3][i]}"><span class="big">${nth(t.rank)}</span><b>${esc(t.name)}</b><span>${pts(t.total)}${t.crown?', won the tie-break':''}</span><span>${avg(t)}</span></div>`:'<span></span>').join(''),
      rest:T.slice(3).map(t=>`<li><b>${t.rank}</b><span>${esc(t.name)}<small>${avg(t)}</small></span><b>${num(t.total)}</b></li>`).join(''),aw:awardList()};
    $('fh').style.setProperty('--n',top.length);
    for(const k in parts)if($(k).dataset.h!==parts[k]){if($(k).dataset.h!=null)$('fin').classList.add('still');$(k).dataset.h=parts[k];$(k).innerHTML=parts[k]}
  },
  lobby(){
    if($('lf').dataset.u!==S.url){$('lf').dataset.u=S.url;$('lf').innerHTML=S.url?face(S.url):'<p class="none">This laptop has no Wi-Fi address yet. Connect it to the same Wi-Fi as the phones, or turn off the VPN. The code appears by itself.</p>';$('lu').textContent=S.url?bare(S.url):''}
    $('chips').classList.toggle('many',S.teams.length>8);
    list($('chips'),t=>`<li>${tag(t)}${esc(t.name)}<small>${plural(t.phones,'phone')}</small></li>`);
  },
  q(){
    const P=players(),ids=P.filter(t=>t.in).map(t=>t.id),n=ids.length,fresh=heard?ids.filter(i=>!heard.includes(i)):[],nr={};
    P.filter(t=>t.at!=null).sort((a,b)=>a.took-b.took||a.at-b.at).forEach((t,i)=>nr[t.id]=i+1);
    list($('chips'),t=>`<li class="${t.in?'in':''}">${tag(t,nr[t.id]||'')}${esc(t.name)}</li>`,P);
    const g=stage.querySelector('.beads'),h=beads(P,nr,[]);if(g.dataset.h!==h){g.dataset.h=h;g.innerHTML=beads(P,nr,fresh)}
    if(fresh.length)pling();heard=ids;
    $('qs').textContent=n===P.length&&n?'Everyone’s in':S.locked?'Time’s up':S.paused?'Paused':n+' of '+plural(P.length,'team')+' in';
  },
  reveal(){
    const T=S.teams.filter(t=>t.ok!=null);$('marks').style.setProperty('--n',T.length+.6);$('marks').style.setProperty('--lines',T.length>8?1:2);
    const html=T.map(t=>`<li><button type="button" class="${t.ok?'ok':''}" title="Click to change this mark"><b>${esc(t.name)}</b><span>${t.given==null?'No answer':esc(t.given)}</span>${t.ok?tick:cross}</button></li>`).join('')+'<li class="tip">Disagree? Click a team to change its mark.</li>';
    if($('marks').dataset.h!==html){$('marks').dataset.h=html;$('marks').innerHTML=html;
      [...$('marks').querySelectorAll('button')].forEach((b,i)=>b.onclick=()=>cmd('mark',{q:S.qkey,team:T[i].id,ok:!T[i].ok}))}
  },
  scores(){
    const g=S.gold,h=g?`Golden Nonsense: “${esc(g.text)}” by <b>${esc(g.name)}</b>, +1`:'';if($('gw').dataset.h!==h){$('gw').dataset.h=h;$('gw').innerHTML=h}
    if($('board').classList.contains('go')){if($('board').children.length!==S.teams.length){built='';render()}else settle()}
  }
};
function list(el,f,T=S.teams){const h=T.map(f).join('');if(el.dataset.h!==h){el.dataset.h=h;el.innerHTML=h}}
function render(){
  (S.pics||[]).forEach(u=>{if(!got[u])(got[u]=new Image()).src=u});
  const key=S.step+S.phase+(S.qkey||''),wasLocked=built===key&&stage.dataset.locked==='1';
  $('title').textContent=S.phase==='lobby'?'':S.title;document.title=S.title;
  $('where').textContent=S.round==null||S.phase==='intro'?'':S.round==='tb'?'Tie-break':`Round ${S.round+1} of ${S.rounds}: ${S.roundName}`;
  const bar=track();if($('track').dataset.h!==bar){$('track').dataset.h=bar;$('track').innerHTML=bar}
  if(qrFor!==S.url){qrFor=S.url;$('cqr').innerHTML=qr(S.url);$('curl').textContent=bare(S.url)}
  $('corner').hidden=S.phase==='lobby'||S.phase==='final'||!S.url;$('top').classList.toggle('bare',S.phase==='lobby');
  if(built!==key){built=key;$('sky')&&$('sky').remove();screens[S.phase]()}
  (patch[S.phase]||(()=>{}))();
  if(S.phase==='q'&&S.locked&&!wasLocked)bell(everyoneIn()?.4:0);
  stage.dataset.locked=S.locked?'1':'';
  const inQ=S.phase==='q',open=inQ&&!S.locked;
  $('bNext').textContent=S.phase==='lobby'?'Let the teams in':S.phase==='rules'?'Show the rounds':S.phase==='overview'?'Start the quiz':S.phase==='final'?'Done':S.phase==='intro'?'First question':open?'Lock answers'
    :S.next==='q'?(S.round==='tb'||S.phase==='scores'?'Tie-break':'Next question'):S.next==='reveal'?(inQ?'Show the answers':'Next answer'):S.next==='scores'?'Show the scores':S.next==='intro'?`Start round ${S.round+2}`:'Show the winner';
  $('bNext').disabled=S.phase==='final'||(S.phase==='lobby'&&!S.teams.length);
  $('bBack').disabled=S.step===0;
  $('bPause').hidden=!(open||S.autoAt);$('bPause').textContent=S.paused?'Resume':'Pause';
  $('bMore').hidden=!inQ;$('bMore').textContent=S.locked?'Reopen, 15 s':'+15 s';
  $('bEnd').hidden=S.round==null;$('bGold').hidden=S.phase!=='scores';
  if(!$('panel').hidden){teamsPanel();nonsensePanel()}
}

/* ---------- fireworks: the twelve strokes of the clock fly out, a few times, behind the text ---------- */
function fireworks(){
  if(matchMedia('(prefers-reduced-motion:reduce),(max-width:760px)').matches)return;
  const c=document.createElement('canvas');c.id='sky';document.body.append(c);
  const x=c.getContext('2d'),d=devicePixelRatio||1,W=c.width=innerWidth*d,H=c.height=innerHeight*d;
  const shots=[[.8,.36,.27,0],[.62,.2,.15,.9],[.93,.44,.14,1.5],[.69,.36,.17,2.4,'#c8202f'],[.86,.28,.27,3.3]],t0=performance.now();
  const out=t=>1-(1-Math.max(0,Math.min(1,t)))**3;
  x.lineCap='round';
  (function f(){
    if(!c.isConnected)return;const now=(performance.now()-t0)/1000;x.clearRect(0,0,W,H);
    shots.forEach(([px,py,size,start,colour])=>{
      const t=(now-start)/1.9;if(t<=0||t>=1)return;
      for(let i=0;i<24;i++){
        const R=size*H*(i%2?.62:1),a=i*Math.PI/12,r1=R*out(t*1.25-.25),r2=R*out(t*1.25),w=size*H*.045*(1-t);if(r2-r1<w)continue;
        x.strokeStyle=i%2?'#f7f0e1':colour||'#e2b655';x.lineWidth=w;
        x.beginPath();x.moveTo(px*W+Math.sin(a)*r1,py*H-Math.cos(a)*r1);x.lineTo(px*W+Math.sin(a)*r2,py*H-Math.cos(a)*r2);x.stroke();
      }
    });
    if(now<5.4)requestAnimationFrame(f);else c.remove();
  })();
}

/* ---------- teams and settings ---------- */
function openPanel(){
  const s=S.settings,p=$('panel');p.hidden=false;
  p.innerHTML=`<button id="x" type="button">Close</button><h2>Teams</h2><div id="pt"></div><p class="hint">Edit a name and press Enter to rename. + and − correct a score. Bribe is worth 1 point, once per team. Press it again to take it back.</p>
  <h2>Pace</h2><label for="secs">Time per question</label><select id="secs">${[15,20,30,45,60,90,0].map(n=>`<option value="${n}" ${n===s.seconds?'selected':''}>${n?n+' seconds':'No time limit'}</option>`).join('')}</select>
  <label class="chk"><input type="checkbox" id="auto" ${s.auto?'checked':''}><span><b>Autopilot.</b> Questions and answers move on by themselves. It always stops at the scores until you press the gold button.</span></label>
  <label class="chk"><input type="checkbox" id="snd" ${s.sound?'checked':''}><span>Sound on this screen</span></label>
  <h2>Questions</h2><p class="hint">Now loaded: ${S.dummy?'dummy questions, ':''}${plural(S.rounds,'round')}, ${plural(S.questions,'question')}. Load a questions.json file before the quiz starts.</p><div class="row"><button id="lq" type="button">Load questions</button><input id="lf2" type="file" accept=".json,application/json" hidden></div><p id="lm" class="hint" aria-live="polite"></p>
  <div ${S.hosted?'hidden':''}><h2>Address in the QR code</h2><select id="addr"><option value="">Automatic</option>${S.addrs.map(a=>`<option value="http://${esc(a[1])}:${S.port}">${esc(a[1])} (${esc(a[0])})</option>`).join('')}${s.url&&!S.addrs.some(a=>s.url===`http://${a[1]}:${S.port}`)?`<option selected value="${esc(s.url)}">${esc(s.url)}</option>`:''}<option value="?">Type another address…</option></select>
  <input id="own" type="text" placeholder="For example 192.168.1.20:${S.port}" aria-label="Address" hidden style="margin-top:.5rem"></div>
  <h2>Run it from your phone</h2><p class="hint">Opens this control screen on your own phone. Keep the code away from the players.</p><div class="row"><button id="rm" type="button">Show the code</button></div><div id="rq"></div>
  <h2>Start over</h2><div class="row"><button id="r1" type="button">Keep teams, clear scores</button><button id="r2" type="button">Clear everything</button></div>`;
  if([...$('addr').options].some(o=>o.value===s.url))$('addr').value=s.url;
  $('x').onclick=closePanel;
  $('secs').onchange=e=>cmd('settings',{seconds:+e.target.value});
  $('auto').onchange=e=>cmd('settings',{auto:e.target.checked});
  $('snd').onchange=e=>cmd('settings',{sound:e.target.checked});
  $('addr').onchange=e=>{const o=e.target.value==='?';$('own').hidden=!o;if(o)$('own').focus();else cmd('settings',{url:e.target.value})};
  $('own').onchange=e=>cmd('settings',{url:e.target.value.trim()});
  $('lq').onclick=()=>$('lf2').click();
  $('lf2').onchange=async e=>{const f=e.target.files[0];if(!f)return;e.target.value='';
    try{const quiz=JSON.parse(await f.text());const d=await post('/api/host',{k:K,cmd:'load',quiz});$('lm').textContent=d.msg;$('lm').previousElementSibling.previousElementSibling.hidden=true}
    catch(x){$('lm').textContent=x instanceof SyntaxError?'That file is not valid JSON: '+x.message:x.message}};
  $('rm').onclick=()=>{$('rq').innerHTML=S.url?qr(S.url+'/host?k='+encodeURIComponent(K)):'No Wi-Fi address yet.'};
  sure($('r1'),()=>cmd('restart').then(closePanel));sure($('r2'),()=>cmd('restart',{clear:true}).then(closePanel));
  delete $('pt').dataset.h;teamsPanel();$('x').focus();
}
/* the funniest wrong answer of the round */
function openNonsense(){
  const p=$('panel');p.hidden=false;
  p.innerHTML='<button id="x" type="button">Close</button><h2>Golden Nonsense</h2><p class="hint">Pick the funniest wrong answer of this round. It earns 1 point. Press it again to take it back.</p><div id="gl"></div>';
  $('x').onclick=closePanel;nonsensePanel();$('x').focus();
}
function nonsensePanel(){
  const el=$('gl');if(!el)return;if(S.phase!=='scores')return closePanel();
  const g=S.gold||{},h=JSON.stringify([S.wrong,g.q,g.team]);if(el.dataset.h===h)return;el.dataset.h=h;
  el.innerHTML=S.wrong.length?S.wrong.map(w=>`<button type="button" class="${w.q===g.q&&w.team===g.team?'on':''}" aria-pressed="${w.q===g.q&&w.team===g.team}">“${esc(w.text)}”<span>${esc(w.name)}. ${esc(w.question)}</span></button>`).join(''):'<p>No wrong answers this round.</p>';
  [...el.querySelectorAll('button')].forEach((b,i)=>{const w=S.wrong[i];b.onclick=()=>cmd('gold',{q:w.q,team:w.team})});
}
const closePanel=()=>{$('panel').hidden=true;$('panel').innerHTML=''};
function sure(b,f){const t=b.textContent;let on=0;b.onclick=()=>{if(on){clearTimeout(on);on=0;b.textContent=t;f()}else{b.textContent='Sure? Press again';on=setTimeout(()=>{on=0;b.textContent=t},4000)}}}
function teamsPanel(){
  const el=$('pt');if(!el||(el.contains(document.activeElement)&&document.activeElement.tagName==='INPUT'))return;
  const T=S.teams,h=JSON.stringify(T.map(t=>[t.id,t.name,t.total,t.bribed]));if(el.dataset.h===h)return;el.dataset.h=h;
  el.innerHTML=T.length?T.map(t=>`<div class="t"><input type="text" maxlength="28" value="${esc(t.name)}" aria-label="Team name"><button type="button" aria-label="Minus one point">−</button><button type="button" aria-label="Plus one point">+</button><button type="button" class="${t.bribed?'on':''}" aria-pressed="${t.bribed}">Bribe</button><button type="button">Remove</button><span class="hint">${pts(t.total)}</span></div>`).join(''):'<p>No teams yet.</p>';
  [...el.querySelectorAll('.t')].forEach((r,i)=>{const t=T[i].id,b=r.querySelectorAll('button'),n=r.querySelector('input');
    n.onkeydown=e=>{if(e.key==='Enter')n.blur()};n.onchange=()=>cmd('rename',{team:t,name:n.value});
    b[0].onclick=()=>cmd('adjust',{team:t,by:-1});b[1].onclick=()=>cmd('adjust',{team:t,by:1});b[2].onclick=()=>cmd('bribe',{team:t});sure(b[3],()=>cmd('remove',{team:t}))});
}

/* ---------- controls ---------- */
const next=()=>{if(S&&!$('bNext').disabled)cmd('next',{step:S.step})},back=()=>{if(S)cmd('back',{step:S.step})};
$('bNext').onclick=e=>{e.currentTarget.blur();next()};$('bBack').onclick=e=>{e.currentTarget.blur();back()};$('bPause').onclick=()=>cmd('pause');$('bMore').onclick=()=>cmd('more');
$('bGold').onclick=()=>$('panel').hidden?S&&openNonsense():closePanel();sure($('bEnd'),()=>{if(S)cmd('finish',{step:S.step})});
$('bPanel').onclick=()=>$('panel').hidden?S&&openPanel():closePanel();
addEventListener('keydown',e=>{
  if(!$('panel').hidden){if(e.key==='Escape')closePanel();return}
  if(e.metaKey||e.ctrlKey||e.altKey||e.repeat)return;
  const k=e.key;
  if(k===' '||k==='ArrowRight'||k==='PageDown'||(k==='Enter'&&e.target===document.body)){e.preventDefault();next()}
  else if(k==='ArrowLeft'||k==='PageUp'){e.preventDefault();back()}
  else if(k==='p'&&!$('bPause').hidden)cmd('pause');
  else if(k==='f'){document.fullscreenElement?document.exitFullscreen():document.documentElement.requestFullscreen&&document.documentElement.requestFullscreen().catch(()=>{})}
});
let idle=0;const move=()=>{document.body.classList.remove('idle');clearTimeout(idle);idle=setTimeout(()=>document.body.classList.add('idle'),3500)};
addEventListener('pointermove',move);move();

setInterval(()=>{
  if(!S)return;
  if(S.phase==='q'&&$('side')){
    const l=timeLeft(),c=l==null?'':String(Math.ceil(l));
    setDial(stage.querySelector('.q .dial'),l??1,l==null?1:S.secs,S.locked?'0':S.paused?'II':c);
    const last=!S.locked&&!S.paused&&l!=null&&l>0&&l<=5;$('side').classList.toggle('last',last);
    if(last&&+c<lastTick){lastTick=+c;beep(+c===1?880:660,.09,.13,'square')}
    if(l>5)lastTick=99;
  }
  /* on New Year's Eve itself, count down to midnight */
  const d=new Date();let t='';
  if(d.getMonth()===11&&d.getDate()===31){const s=Math.ceil((new Date(d.getFullYear()+1,0,1)-d)/1000),h=s/3600|0,m=s%3600/60|0;t=(h?h+' h '+m+' min':m?m+' min '+s%60+' s':s+' s')+' to midnight'}
  else if(d.getMonth()===0&&d.getDate()===1&&d.getHours()<4)t='Happy '+d.getFullYear()+'!';
  if($('mid').textContent!==t)$('mid').textContent=t;
},100);
/* On a web host, this screen holds a copy of the game. If the host restarts and forgets it, hand it back. */
let restoring=false;
function guard(d){
  const b=keep.get('backup');
  if(d.blank&&b&&b.boot!==d.boot&&b.at>d.restored){
    const old=d.now-b.at>6*3600;    /* yesterday's test: keep the questions, not the teams */
    if(!old||!b.game.quiz.dummy){
      if(!restoring){restoring=true;post('/api/host',{k:K,cmd:'restore',at:b.at,game:old?{quiz:b.game.quiz,settings:b.game.settings,teams:{}}:b.game})
        .then(()=>{keep.set('backup',{...b,boot:d.boot});if(!old)say('The server restarted. Your game is back.')}).catch(()=>{}).finally(()=>restoring=false)}
      return}
  }
  keep.set('backup',{boot:d.boot,at:d.now,game:d.backup});
}
follow('/api/state?k='+encodeURIComponent(K),d=>{if(d.error){location.href='/host?k=';return}if(d.hosted)guard(d);S=d;render()},ok=>$('link').hidden=ok);
}
</script></body></html>'''

LOGIN_HTML = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Quizmaster</title>
<style>
/*COMMON_CSS*/
body{min-height:100vh;display:grid;place-items:center;font-size:18px}
form{display:grid;gap:14px;width:min(420px,calc(100vw - 40px))}
input,button{min-height:58px;padding:0 16px;border:0;font-size:20px;font-weight:700;width:100%}
input{background:var(--paper);color:var(--black)}button{background:var(--gold);color:var(--black)}a{color:#fff}
</style></head><body>
<form action="/host"><h1>Big screen</h1><label for="k">Quizmaster code</label><input id="k" name="k" type="password" autocomplete="off" required><button>Open</button><p id="e" role="alert"></p><p><a href="/">I am a player</a></p></form>
<script>
{
  const tried=new URLSearchParams(location.search).get('k');
  try{
    if(tried){localStorage.removeItem('pq-code');document.getElementById('e').textContent='That code is not right.'}
    else if(tried===null){const c=JSON.parse(localStorage.getItem('pq-code'));if(c)location.replace('/host?k='+encodeURIComponent(c))}
  }catch(e){}
  document.getElementById('k').focus();
}
</script></body></html>'''

# Fonts: Limelight and Josefin Sans (SIL Open Font License)
FONTS = {
    "limelight": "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",
    "josefin": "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",
}


if __name__ == "__main__":
    main()
