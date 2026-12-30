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

SCORING: every right answer counts the same, unless "Speed scoring" is on in "Teams
and settings". Then it works like Kahoot: 1000 points for an instant right answer,
going down to 500 at the end of the clock. A question of 2 points is worth twice that.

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

SPEED = 1000         # what 1 point becomes with speed scoring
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
SHIPPED = None       # the questions the app started with, from questions.json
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
            out.update(image=pic, link=link, zoom=zoom, focus=focus, square=src.get("square") is True, credit=str(src.get("credit", "") or ""))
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


def number(text, small=False):
    """Read 1907, 1.907, 1,907, 39,4 and 42.2 the way people mean them. With small, 2.732 is a price and not 2732."""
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
        thousands = not small and len(tail) == 3 and 1 <= len(head.lstrip("-")) <= 3 and head.lstrip("-") != "0"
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
            "times": {}, "clocks": {}, "spots": {}, "opened": 0, "held": None, "started": None, "gold": {}, "ended": None,
            "own": False,           # questions loaded by hand from the settings panel
            "settings": dict({"seconds": 30, "auto": False, "url": "", "sound": True, "speed": False}, **(keep.get("settings") or {}))}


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


def unit():
    return SPEED if G["settings"]["speed"] else 1


def worth(r, i, team):
    """What a right answer earns this team. Speed scoring is Kahoot's sum: 1 - (response time / question timer) / 2,
    times the points, rounded. Under half a second earns everything, extra time from the quizmaster earns half."""
    q, key = question_at(r, i), qkey(r, i)
    if not G["settings"]["speed"]:
        return q["points"]
    secs = G["clocks"].get(key, G["settings"]["seconds"] if q["seconds"] is None else q["seconds"])
    took = G["times"].get(key, {}).get(team, secs)      # marked right without an answer: as if it came in last
    late = min(1, took / secs) if secs and took >= 0.5 else 0
    return int(q["points"] * SPEED * (1 - late / 2) + 0.5)


def totals(upto):
    """Points per team, counting only answers already shown on screen. Ending early counts every closed question."""
    pts = {t: (d["adj"] + (1 if d.get("bribe") else 0)) * unit() for t, d in G["teams"].items()}
    for s in steps()[:upto + 1]:
        if s[0] == "reveal" and s[1] != "tb":
            for t, ok in correct(s[1], s[2]).items():
                pts[t] += worth(s[1], s[2], t) if ok else 0
        elif s[0] == "scores" and G["gold"].get(str(s[1]), {}).get("team") in pts:
            pts[G["gold"][str(s[1])]["team"]] += unit()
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
    """Every wrong answer of a round, typed ones first: the candidates for "So wrong it's right"."""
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
        give("So Wrong It\u2019s Right", who, "\u201c%s\u201d" % [g["text"] for g in gold if g["team"] in who][-1])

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
        G["secs"] = G["clocks"][qkey(s[1], s[2])] = secs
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
    if s[0] == "q" and not G["locked"]:     # call time; the clock locks after the grace period
        if not G["teams"]:                  # just showing the quiz: no answers to wait for
            return lock_answers()
        now = time.time()
        if not (G["deadline"] and G["deadline"] <= now):
            G.update(deadline=now, left=None, paused=False)
            bump()
        return
    if s[0] == "scores" and at == last_scores():
        G["tb"] = bool(G["quiz"]["tiebreak"]) and len(tied_leaders()) > 1
    if s[0] == "lobby":
        if not any(G["answers"].values()):      # a run without teams beforehand doesn't count as the start
            G["started"] = time.time()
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
           "paused": G["paused"], "left": G["left"], "speed": G["settings"]["speed"], "plan": [len(r["questions"]) for r in rounds]}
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
                            zoom=q["zoom"] if s[0] == "q" else 1, focus=q["focus"], square=q.get("square", False))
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
            out["mine"] = {"raw": given.get(team), "text": show_answer(q, given.get(team)), "ok": marks.get(team),
                           "got": worth(s[1], s[2], team) if marks.get(team) else 0}
        elif s[0] == "reveal":
            out["teams"] = [dict(t, given=show_answer(q, given.get(t["id"])), ok=marks.get(t["id"]),
                                 got=worth(s[1], s[2], t["id"]) if marks.get(t["id"]) else 0) for t in base["teams"]]
    all_steps = steps()
    if s[0] in ("intro", "q"):      # pictures to fetch in advance: the rest of the round for the big screen, only the next one for a phone
        ahead = [question_at(x[1], x[2]) for x in all_steps[G["step"] + 1:] if x[0] == "q" and x[1] == s[1]]
        out["pics"] = [q["image"] for q in (ahead[:1] if team else ahead) if q.get("image")]
    if team:
        out["you"] = team
        return out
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
        G.update({k: old[k] for k in ("quiz", "step", "tb", "answers", "marks", "locked", "times", "clocks", "spots", "started", "gold", "ended", "own")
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
        v = number(v, abs(q["answer"]) < 10)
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
        G["times"].setdefault(qkey(s[1], s[2]), {})[team] = round(max(0, took), 3)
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
    if not old.get("own") and not any((old.get("answers") or {}).values()):
        old["quiz"] = SHIPPED       # nobody has answered yet, so the questions of a newer version win
    late = {} if WIPED["restored"] else dict(G["teams"])
    G["settings"].update({k: v for k, v in old["settings"].items() if k in G["settings"]})
    G.update(quiz=old["quiz"], own=bool(old.get("own")))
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
            return {"ok": True, "msg": ("Bribe accepted, %d point%s for " % (unit(), "" if unit() == 1 else "s") if team.get("bribe") else "Bribe taken back from ") + team["name"] + "."}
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
        for k, kind in (("seconds", int), ("auto", bool), ("url", str), ("sound", bool), ("speed", bool)):
            if k in d:
                G["settings"][k] = kind(d[k])
        if "auto" in d and not G["paused"]:
            plan_auto()
        bump()
    elif cmd == "restart":
        teams = {} if d.get("clear") else {t: {"name": x["name"], "adj": 0} for t, x in G["teams"].items()}
        new = fresh(G["quiz"] if G["own"] else SHIPPED, G)
        new.update(teams=teams, own=G["own"])
        G.clear()
        G.update(new)
        if d.get("clear"):
            PHONES.clear()
        bump()
    elif cmd == "load":
        if s[0] != "lobby":
            raise ValueError("Start over first, then load new questions.")
        G.update(quiz=clean_quiz(d.get("quiz")), own=True)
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
    global PORT, SAVE, ADDRS, SHIPPED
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
    SHIPPED = quiz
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


COMMON_CSS = r'''@font-face{font-family:Franklin;font-weight:400 900;src:url(/font/franklin) format("woff2");font-display:swap}
:root{--black:#0a0908;--paper:#f7f0e1;--mist:#ebe2cd;--soft:#b5aa94;--gold:#e2b655;--red:#c8202f;--line:#e2b65547;color-scheme:light}
*{box-sizing:border-box;min-width:0}
[hidden]{display:none!important}
body{margin:0;background:var(--black);color:var(--paper);font:500 1rem/1.4 Franklin,"Franklin Gothic Medium",Arial,sans-serif;-webkit-text-size-adjust:100%}
h1,h2,h3,.big{font-weight:600;line-height:1.12;margin:0;text-wrap:balance;overflow-wrap:anywhere}
h1,.big,.cheers{font-weight:800;letter-spacing:-.015em}h1,.cheers{color:var(--gold)}
p,ul,ol{margin:0;padding:0;list-style:none}
b{font-weight:700}
button,input,select{font:inherit;color:inherit;border-radius:.3rem}
button{border:0;cursor:pointer;touch-action:manipulation;-webkit-tap-highlight-color:transparent}
button:disabled{opacity:.45;cursor:default}
:focus-visible{outline:3px solid var(--gold);outline-offset:3px}
.dial{display:block;width:100%;height:auto}
.art{display:block}
.rules li{display:grid;align-items:baseline}.rules i{font-style:normal;font-weight:800;color:var(--gold)}
.track{color:var(--soft)}.track div{display:flex;gap:.55rem}.track div>span{display:flex;gap:2px}
.track i{flex:1;height:3px;background:#3d3628}.track i.done{background:#8a7038}.track i.now{background:var(--gold)}
.awards h3{font-weight:800;color:var(--gold)}.awards b{display:block;overflow-wrap:anywhere}.awards p{color:var(--soft);overflow-wrap:anywhere}
.dial text{font-weight:700;text-anchor:middle;dominant-baseline:central}
.tag{flex:none;display:inline-grid;place-items:center;width:1.6em;height:1.6em;border-radius:50%;background:var(--c);border:.17em solid var(--c);color:var(--black);font:700 .7em/1 Franklin,Arial,sans-serif}.tag.ring{background:none;color:var(--c)}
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
  return `<figure class="pic${q.square?' sq':''}${S.phase==='q'?'':' all'}"><img src="${esc(q.image)}" alt="" data-link="${esc(q.link||'')}" style="transform:scale(${z});transform-origin:${at(q.focus[0])}% ${at(q.focus[1])}%" onerror="picFail(this)"><figcaption>${esc(q.credit||'')}</figcaption></figure>`};
const letter=i=>'ABCDEF'[i];
const plural=(n,w)=>n+' '+w+(n===1?'':'s');
const num=n=>Number.isInteger(n)?String(n):String(+n.toFixed(2));
const nth=n=>n+(n%100>10&&n%100<14?'th':['th','st','nd','rd'][n%10]||'th');
let S=null,offset=0;
/* With speed scoring 1 point becomes 1000, and a fast answer earns more of them. */
const unit=()=>S.speed?1000:1,worth=n=>(S.speed?'Up to ':'')+plural(+num(n*unit()),'point');
const speedNote=()=>S.speed?'<div class="soft fast">A right answer is worth up to 1000 points. The faster you answer, the more you score.</div>':'';
const mode=()=>S.speed&&['overview','reveal','scores'].includes(S.phase)?'speed':'';     /* these screens are drawn again when the scoring changes */
// Fetches the pictures of the next questions, one at a time and in order, so they never hold up a click.
// Phones first wait a random moment, so that they don't all ask at once.
const got={};let queue=Promise.resolve();
const ahead=wait=>(S.pics||[]).forEach(u=>{
  if(got[u])return;
  const im=got[u]=new Image();
  queue=queue.then(()=>new Promise(r=>setTimeout(r,Math.random()*wait))).then(()=>{im.src=u;return im.decode()}).catch(()=>{});
});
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
const RULES=['The Quizmaster is always right.','Bribery is legal – if creative.','Sometimes it’s so wrong that it’s right.','No phones.'];
const rulesList='<ol class="rules">'+RULES.map((r,i)=>`<li><i>${i+1}</i><b>${r}</b></li>`).join('')+'</ol>';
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
const roundList=()=>S.list.map((r,i)=>`<li style="--i:${i}">${hourClock(12-(S.rounds-1-i))}<p><i>${i+1}</i><b>${esc(r.name)}</b>${r.points!=null&&r.points!==1?`<span>${worth(r.points)} each</span>`:''}</p></li>`).join('');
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
#track .track{padding:0 18px;font-size:13px}#track p{display:none}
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
.pic{position:relative;overflow:hidden;aspect-ratio:4/3;border-radius:.6rem;background:#0008;margin:0}.pic.sq{aspect-ratio:1}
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
.rank{display:flex;align-items:center;gap:16px}.rank .big{flex:none;font-size:clamp(56px,18vw,80px);line-height:1}.rank .art{height:88px;margin-left:auto}
.cheers{font-size:28px}
.rules{display:grid;gap:18px}.rules li{grid-template-columns:38px 1fr;font-size:21px;line-height:1.3}.rules i{font-size:26px}
.awards{display:grid;gap:20px;border-top:1px solid var(--line);padding-top:22px;margin-top:6px}.awards h3{font-size:21px}.awards b{font-size:19px}.awards .me b{color:var(--gold)}
.table li{display:grid;grid-template-columns:28px 1fr auto auto;gap:10px;align-items:baseline;padding:11px 0;font-size:19px;border-top:1px solid var(--line)}
.table li:first-child{border:0}.table li.me{color:var(--gold);font-weight:700}
.table .g{font-size:14px;opacity:.8}.table .t{font-weight:700;min-width:2ch;text-align:right}
.rounds{display:grid;gap:18px}.rounds li{display:grid;grid-template-columns:58px 1fr;gap:16px;align-items:center}.rounds p{display:grid;grid-template-columns:26px 1fr;align-items:baseline;font-size:20px;line-height:1.2}.rounds i{font-style:normal;font-weight:800;color:var(--gold)}.rounds span{grid-column:2;font-size:17px;margin-top:3px;color:var(--soft)}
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
  <p class="soft">Lost your place? Use the same team name again.</p>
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
  const t=mine(),key=S.step+S.phase+(S.qkey||'')+mode();
  ahead(S.phase==='q'?3000:500);
  $('top').hidden=false;$('tname').innerHTML=tag(t)+esc(t.name);store.set('name',t.name||'');
  $('tinfo').textContent=['lobby','rules','overview'].includes(S.phase)?plural(Math.max(1,t.phones),'phone'):num(t.total)+' pts, '+nth(t.rank);
  $('leave').hidden=S.phase==='q'&&!S.locked;
  if(built!==key){built=key;picked=null;sentDraft='';m.innerHTML='';m.className='';(screens[S.phase])(t);scrollTo(0,0)}
  const bar=track();if($('track').dataset.h!==bar){$('track').dataset.h=bar;$('track').innerHTML=bar}
  if(S.phase==='lobby')$('wn').textContent=t.name;
  if(S.phase==='q')patchQ();
  if(S.phase==='reveal')reveal();
  if(S.phase==='scores'||S.phase==='final')table(t);
}
const screens={
  lobby(t){m.className='mid';m.innerHTML=`<div class="wait">${treats}</div><div><p>Welcome,</p><h1 id="wn"></h1></div><p class="soft">Teammates join with the same team name.</p>`},
  rules(){m.className='mid';m.innerHTML='<h1>House rules</h1>'+rulesList},
  overview(){m.className='mid';m.innerHTML=`<h1>Round overview</h1>${speedNote()}<ol class="rounds">${roundList()}</ol>`},
  intro(){m.className='mid';m.innerHTML=`<div class="clock">${hourClock(12-(S.rounds-1-S.round))}</div><div><p>Round ${S.round+1}</p><h1>${esc(S.roundName)}</h1></div>`},
  q(){
    const q=S.q,play=canPlay();
    m.innerHTML=`<div class="head"><p>${S.round==='tb'?'Tie-break':`Question ${S.index+1} of ${S.count}`}<br><span class="soft">${q.kind==='number'?'Closest wins':q.points&&q.points!==1?worth(q.points):''}</span></p>${dial()}</div>${pic(q)}<h2>${esc(q.text)}</h2><div id="ans" class="stack"></div><div id="say" class="stack" aria-live="polite"></div>`;
    if(!play){$('ans').innerHTML='<p class="ours">This one is between the tied teams. Cheer for someone.</p>';return}
    if(q.kind==='mc'){
      $('ans').className='opts';
      $('ans').innerHTML=q.options.map((o,i)=>`<button type="button" class="opt"><i>${letter(i)}</i><span>${esc(o)}</span></button>`).join('');
      [...$('ans').children].forEach((b,i)=>b.onclick=()=>{picked=i;patchQ();send(i)});
    }else{
      $('ans').innerHTML=`<form id="af"><input id="ai" ${q.kind==='number'?'inputmode="decimal"':'autocapitalize="sentences"'} autocomplete="off" autocorrect="off" spellcheck="false" enterkeyhint="send" maxlength="80" aria-label="Your answer" placeholder="${q.kind==='number'?'Type a number'+(q.unit?' ('+esc(q.unit)+')':''):'Type your answer'}"><button class="go">Send</button></form>`;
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
    :S.q.kind==='mc'?`<p class="soft">${done?'Answer in. You can still change it'+(S.speed?', but a later answer scores less.':'.'):'One answer for the whole team.'}</p>`
    :done?`<div class="ours"><p>Team answer</p><b>${esc(a.text)}</b><p class="soft">Send again to change it.${S.speed?' A later answer scores less.':''}</p></div>`
    :'<p class="soft">One answer for the whole team.</p>';
  if($('say').dataset.h!==html){$('say').dataset.h=html;$('say').innerHTML=html}
}
function reveal(){
  const a=S.mine||{},play=canPlay(),ok=a.ok,html=`${pic(S.q)}<h2>${esc(S.q.text)}</h2><div class="card"><p>Answer</p><div class="big">${esc(S.answer)}</div></div>`+
  (play?`<div class="card ${ok?'yes':''}"><p>${a.raw!=null?'Your team said':'Your team did not answer'}</p>${a.raw!=null?`<div class="big">${esc(a.text)}</div>`:''}<p><b>${S.round==='tb'?(ok?'Closest. You win.':'Not the closest.'):ok?'+'+pts(+num(a.got)):S.q.kind==='number'&&a.raw!=null?'Not the closest':'No points'}</b></p></div>`:'');
  if(m.dataset.h!==html||!m.firstChild){m.dataset.h=html;m.innerHTML=html}
}
function table(t){
  const fin=S.phase==='final',top=S.teams.filter(x=>x.rank===1),win=t.rank===1;
  m.innerHTML=(fin?`<div><h1>${win?(top.length>1?'Shared first place!':'You won!'):esc(top.map(x=>x.name).join(' & '))+(top.length>1?' win':' wins')}</h1></div>`:`<p>After round ${S.round+1}</p>`)+
  `<div class="rank"><span class="big">${nth(t.rank)}</span><span><b>${pts(num(t.total)==='1'?1:+num(t.total))}</b>${fin?'':`<br><span class="soft">+${num(t.total-t.before)} this round</span>`}</span>${fin?win?toast:oliebollen:''}</div>
  <ul class="table">${S.teams.map(x=>`<li class="${x.id===S.you?'me':''}"><span>${x.rank}</span><span>${esc(x.name)}</span><span class="g">${fin?x.avg==null?'':x.avg.toFixed(1)+' s avg':'+'+num(x.total-x.before)}</span><span class="t">${num(x.total)}</span></li>`).join('')}</ul>${fin?`<ul class="awards">${awardList()}</ul><p class="cheers">Happy New Year!</p>`:(S.gold?`<p>So wrong it’s right: “${esc(S.gold.text)}” by <b>${esc(S.gold.name)}</b>, +${unit()}</p>`:'')}`;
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
#top.bare{min-height:0;padding-bottom:0}#here{flex:1;display:grid;gap:.45rem}#where{font-size:1.25rem;color:var(--soft)}#where:empty{display:none}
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
.intro h1{font-size:clamp(2.4rem,calc((6.4 - max(0,var(--n) - 24)*.075)*var(--u)),7.4rem)}.intro p{font-size:1.6rem}.intro .meta{margin-bottom:.8rem}
.soft{color:var(--soft)}

.house{height:100%;display:grid;align-content:center;gap:min(2.8rem,5.4vh)}.house h1,.over h1{font-size:min(5rem,8.4vh)}
.house .rules{display:grid;gap:min(1.9rem,3.6vh)}.house .rules li{grid-template-columns:1.6em 1fr;font-size:min(2.6rem,5vh);line-height:1.2}.house .rules i{font-size:1.2em;line-height:1}

.over{height:100%;display:grid;align-content:center;gap:min(3rem,5.4vh)}
.over ol{display:grid;grid-template-columns:repeat(var(--n),minmax(0,1fr));gap:2.4rem clamp(1.4rem,3.4vw,4.4rem)}
.over .fast{font-size:1.6rem;margin-top:max(-1.6rem,-3vh)}.over li{animation:show .6s both;animation-delay:calc(.3s + var(--i)*.35s)}.over .dial{width:min(100%,32vh);margin-bottom:1.5rem}.over.two .dial{width:min(100%,15vh);margin-bottom:.8rem}
.over i{display:block;font-style:normal;font-weight:800;font-size:2.1rem;line-height:1.12;margin-bottom:.2rem;color:var(--gold)}.over b{display:block;font-size:2.1rem;line-height:1.12;margin:0 0 .5rem;text-wrap:balance}.over span{display:block;text-wrap:balance;font-size:1.35rem;color:var(--soft)}

.q{height:100%;display:grid;grid-template:minmax(0,1fr) auto/minmax(0,1fr) min(24vw,38vh);gap:1.6rem 3rem}
.qt,.rev h1{font-weight:600;color:inherit}
.qt{font-size:clamp(1.8rem,calc((5.2 - var(--long,0)*1.75)*var(--u)),6rem)}
.opts{display:grid;grid-template-columns:1fr 1fr;--s:clamp(0,calc((var(--n) - 18)/18),1);gap:calc(1.6rem - var(--s)*.9rem) 2.4rem;margin-top:calc(3rem - var(--s)*1.6rem)}
.opts li{display:grid;grid-template-columns:3.4rem 1fr;align-items:baseline;font-size:calc(2.5rem - var(--s)*1.1rem);font-weight:600;line-height:1.2}
.opts i{font-style:normal;color:var(--gold)}
.type{margin-top:2rem;font-size:1.6rem}
.pic{position:relative;overflow:hidden;aspect-ratio:4/3;border-radius:.6rem;background:#0008;margin:0}.pic.sq{aspect-ratio:1}
.pic img{display:block;width:100%;height:100%;object-fit:cover}.pic.all img{object-fit:contain}
.pic figcaption{position:absolute;right:0;bottom:0;padding:.2em .6em;background:#000a;font-size:.8rem;border-radius:.6rem 0 0 0}.pic figcaption:empty{display:none}
.pic.gone::after{content:"The picture did not load. Check the internet connection.";position:absolute;inset:0;display:grid;place-items:center;text-align:center;padding:1rem}
.haspic{display:grid;grid-template-columns:auto minmax(0,1fr);gap:0 3rem;align-items:center;--long:1.6!important}
.haspic .pic{height:min(40vh,25.5vw)}.haspic .sq{height:min(48vh,27vw)}.haspic .qt{font-size:clamp(1.5rem,calc(2.25*var(--u)),2.8rem);line-height:1.15}
.haspic .opts{grid-template-columns:1fr;gap:.7rem;margin-top:1.4rem}.haspic .opts li{font-size:clamp(1.3rem,calc(1.75*var(--u)),2rem)}
.rev .pic{height:min(35vh,34vw);max-width:100%;margin-bottom:1.4rem;animation:show .5s both}.rev .pic~h1{font-size:clamp(1.3rem,calc(1.9*var(--u)),2.2rem)}.rev .pic~.ans{margin-top:1.2rem}.rev .pic~.ans .big{font-size:clamp(1.8rem,calc(4.2*var(--u)),4.6rem)}
.q aside{align-self:center;text-align:center;font-size:1.3rem;font-weight:700}.q aside p{margin-top:1rem;min-height:1.4em}
.q .chips{grid-column:1/-1}
.last .dial{animation:beat 1s infinite}@keyframes beat{0%{transform:scale(1.05)}40%{transform:none}}

.rev{height:100%;display:grid;grid-template-columns:minmax(0,1.05fr) minmax(0,1fr);gap:3rem;align-items:center}
.rev h1{font-size:clamp(1.5rem,calc((3 - var(--long,0)*.8)*var(--u)),3.5rem);font-weight:500;line-height:1.15}
.ans{margin-top:2.4rem;font-size:1.25rem;animation:show .5s .5s both}
.ans i{font-style:normal;color:var(--paper);margin-right:.25em}.ans .big{font-size:clamp(2.2rem,calc((5.6 - max(0,var(--n) - 14)*.08)*var(--u)),6.4rem);color:var(--gold)}
@keyframes show{from{opacity:0}}
.marks{display:grid;align-content:center;max-height:100%}
.marks button{width:100%;display:grid;grid-template-columns:minmax(0,1.15fr) minmax(0,1fr) 2.2rem;gap:1rem;align-items:center;text-align:left;background:none;border-radius:0;border-top:1px solid var(--line);padding:0;color:var(--soft);height:min(4.6rem,calc((var(--room,60vh) - 2rem)/var(--n)));font-size:min(1.5rem,calc((var(--room,60vh) - 2rem)/var(--n)*.36));animation:show .4s 1.3s both}
.marks li:first-child button{border:0}
.marks b,.marks span{overflow:hidden;display:-webkit-box;-webkit-box-orient:vertical;-webkit-line-clamp:var(--lines,2);line-height:1.15;overflow-wrap:anywhere}
.marks .ok{color:var(--gold)}.marks.speed button{grid-template-columns:minmax(0,1.15fr) minmax(0,1fr) 3.6em}.marks.speed svg,.marks .got{justify-self:end}
.marks svg{width:1.8rem;height:1.8rem;fill:none;stroke:currentColor;stroke-width:4;stroke-linecap:round;stroke-linejoin:round}
.still *{animation:none!important}

.score{height:100%;display:grid;grid-template-rows:auto minmax(0,1fr);gap:1.4rem}
.score h1{font-size:clamp(2rem,calc(3.8*var(--u)),4.4rem)}
#gw{min-height:1.8rem;margin-top:.5rem;font-size:1.25rem;color:var(--soft)}#gw b{color:var(--paper)}
.board{position:relative;overflow:hidden auto;--nm:34%;--h:max(1.5rem,min(6.2rem,calc(var(--room,50vh)/var(--n))))}
.board li{position:absolute;left:0;right:0;height:calc(var(--h)*.87);display:grid;grid-template-columns:2rem minmax(0,1fr) 4rem 5rem;align-items:center;gap:1rem;transform:translateY(calc(var(--h)*var(--pos)));font-size:clamp(1rem,calc(var(--h)*.36),2.2rem)}
.board.go li{transition:transform 1.1s cubic-bezier(.5,0,.2,1)}
.board.speed{--nm:43%}.board.speed li{grid-template-columns:2rem minmax(0,1fr) 3.8em 4.6em}
.board .pos{color:var(--soft)}
.board .lane{height:100%;position:relative;display:flex;align-items:center}
.board .fill{position:absolute;inset:18% 0 18% calc(var(--nm) + 2%);background:#7d6632;transform-origin:left;transform:scaleX(var(--w));transition:transform 1.4s cubic-bezier(.3,0,.2,1)}
.board .nm{width:var(--nm);font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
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
  .over .fast{font-size:1rem;margin:0}.house h1,.over h1{font-size:1.6rem}.house,.over{gap:.8rem}.house .rules li{font-size:1.25rem}.over i{font-size:1.1rem;margin:0}
  .score{gap:.6rem}.score>div{display:flex;align-items:baseline;gap:1.4rem}.score h1{flex:none;font-size:1.6rem}#gw{margin:0;min-height:0}.over .dial,.over.two .dial{width:min(100%,24vh);margin-bottom:.5rem}.over b{font-size:1.1rem;margin:0 0 .2rem}.over span{font-size:.95rem}
  .q{grid-template:minmax(0,1fr) auto/minmax(0,1fr) 30vh;gap:.4rem 2rem}.q .qt,.haspic .qt{font-size:1.3rem}.q aside{font-size:1rem}.q aside p{margin-top:.2rem}
  .opts,.haspic .opts{grid-template-columns:1fr 1fr;gap:.2rem 1.6rem;margin-top:.5rem}.opts li,.haspic .opts li{font-size:1.15rem;grid-template-columns:1.8rem 1fr}.type{margin-top:.5rem;font-size:1.1rem}.haspic{gap:0 1.4rem}.haspic .pic{height:38vh}
  .q .chips,.q .chips:has(li:nth-child(8)){gap:.1rem 1.1rem}.q .chips li,.q .chips:has(li:nth-child(8)) li{font-size:.95rem}
  .board li{font-size:clamp(1rem,calc(var(--h)*.36),1.35rem)}
}
@media (max-width:760px){
  html{font-size:15px}body{overflow:auto;height:auto;min-height:100%}
  #top{min-height:0;flex-wrap:wrap;gap:.4rem 1rem;padding:1rem 1.2rem 0}#bar #bBack{margin:0}#corner{display:none}
  #stage{padding:1.2rem;overflow:visible}
  .lobby,.intro,.rev,.final,.q{grid-template:none;height:auto;gap:1.4rem}.house,.over{height:auto}.over ol{grid-template-columns:1fr;gap:1.1rem}.over li{display:grid;grid-template-columns:4.4rem 1fr;gap:1.1rem;align-items:center}.over .dial,.over.two .dial{width:100%;margin:0}.over p{display:grid;grid-template-columns:1.8rem 1fr;align-items:baseline}.over i,.over b{font-size:1.35rem;margin:0}.over span{grid-column:2;font-size:1.1rem}.over .fast{font-size:1.1rem;margin:0}.house h1,.over h1{font-size:2.4rem}.house,.over{gap:1.6rem}.house .rules{gap:1.2rem}.house .rules li{font-size:1.35rem}
  .pod{height:20rem;flex:none}.awards{grid-auto-flow:row}#panel .t{grid-template-columns:repeat(4,auto) 1fr;margin-bottom:.9rem}#panel .t input{grid-column:1/-1}#panel .t .hint{align-self:center;text-align:right}
  .lobby .face{width:min(78vw,340px);margin:auto}.lobby .art{display:none}.side .art{flex:none;height:9rem}.intro>div:first-child{width:50vw;margin:auto}
  .q aside{width:44vw;margin:auto;order:-1}.opts{grid-template-columns:1fr}.haspic{display:block}.haspic .pic,.rev .pic{height:auto;width:100%;margin-bottom:1rem}.haspic .sq,.rev .sq{width:75%}
  #here{flex-basis:100%}.track{flex-wrap:wrap;gap:.3rem}.track div{width:100%}
  .marks button{height:3.6rem;font-size:1rem}.board li{grid-template-columns:1.8rem minmax(0,1fr) 2.2rem 2.6rem;gap:.5rem;font-size:1rem}.board .nm{width:100%}.board .fill{inset:auto 0 0;height:4px}.board{height:calc(var(--h)*var(--n));--h:3rem}
  #bar{position:sticky;bottom:0;flex-wrap:wrap;padding:.7rem}#say{flex-basis:100%;order:-1}#say:empty{display:none}#bar .go{flex:1 0 auto;min-height:3.6rem;padding:0 1rem}
  .idle #bar button:not(.go){opacity:1}
}
</style></head><body>
<header id="top"><div id="here"><span id="where"></span><div id="track"></div></div><span id="mid"></span>
<div id="corner"><b id="curl"></b><span id="cqr"></span></div></header>
<div id="link" role="status" hidden>Connection to the quiz lost. Reconnecting…</div>
<main id="stage"></main>
<footer id="bar">
<button id="bBack" type="button">Back</button><button id="bPause" type="button">Pause</button><button id="bMore" type="button">+15 s</button><button id="bEnd" type="button">End quiz</button>
<span id="say" aria-live="polite"></span>
<button id="bGold" type="button">So wrong it’s right</button><button id="bPanel" type="button">Teams and settings</button><button id="bNext" type="button" class="go">Start</button></footer>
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
  lobby(){stage.innerHTML=`<div class="lobby"><div id="lf"></div><div>${treats}<h1>${esc(S.title)}</h1><p class="how">Scan and type your team name.</p><p class="url" id="lu"></p><ul class="chips" id="chips"></ul></div></div>`},
  rules(){stage.innerHTML='<div class="house"><h1>House rules</h1>'+rulesList+'</div>'},
  overview(){const two=S.rounds>6;stage.innerHTML=`<div class="over${two?' two':''}" style="--n:${two?Math.ceil(S.rounds/2):S.rounds}"><h1>Round overview</h1>${speedNote()}<ol>${roundList()}</ol></div>`},
  intro(){stage.innerHTML=`<div class="intro"><div>${hourClock(12-(S.rounds-1-S.round))}</div><div><p class="meta">Round ${S.round+1}</p><h1 style="--n:${S.roundName.length}">${esc(S.roundName)}</h1></div></div>`},
  q(){
    const q=S.q;lastTick=99;heard=null;
    stage.innerHTML=`<div class="q"><div class="${q.image?'haspic':''}" style="--long:${long(q.text)}">${pic(q)}<div><h1 class="qt">${esc(q.text)}</h1>${
      q.kind==='mc'?`<ol class="opts" style="--n:${Math.max(...q.options.map(o=>o.length))}">${q.options.map((o,i)=>`<li><i>${letter(i)}</i><span>${esc(o)}</span></li>`).join('')}</ol>`
      :`<p class="type">${q.kind==='number'?'Closest wins.':'Type your answer.'}</p>`}</div></div>
      <aside id="side">${dial()}<p id="qs"></p></aside><ul class="chips" id="chips"></ul></div>`;
  },
  reveal(){stage.innerHTML=`<div class="rev" id="rev"><div style="--long:${long(S.q.text)}">${pic(S.q)}<h1>${esc(S.q.text)}</h1><div class="ans"><div class="big" style="--n:${S.answer.length}">${S.q.kind==='mc'?`<i>${letter(S.answerIndex)}</i> `:''}${esc(S.answer)}</div></div></div><ul class="marks ${mode()}" id="marks"></ul></div>`;
    setTimeout(()=>{if($('rev'))$('rev').classList.add('still')},2200)},
  scores(){
    const T=S.teams,b4=[...T].sort((a,b)=>a.prev-b.prev||a.name.localeCompare(b.name)),max=Math.max(1,...T.map(t=>Math.max(t.total,t.before)));
    stage.innerHTML=`<div class="score"><div><h1>${S.lastScores?'After the last round':`After round ${S.round+1}`}</h1><p id="gw"></p></div><ul class="board ${mode()}" id="board" style="--n:${T.length}">${T.map(t=>`<li data-t="${t.id}" style="--pos:${b4.indexOf(t)};--w:${Math.max(0,t.before)/max}"><span class="pos">${t.prev}</span><div class="lane"><div class="fill"></div><span class="nm">${esc(t.name)}</span></div><span class="plus">+${num(t.total-t.before)}</span><span class="tot">${num(t.before)}</span></li>`).join('')}</ul></div>`;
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
// The lists of teams fill the height that is really there: 100vh is too much in a browser with a toolbar.
const room=new ResizeObserver(all=>all.forEach(e=>e.target.style.setProperty('--room',e.contentRect.height+'px')));
room.observe(stage);
const patch={
  final(){            /* stays correct when you change a score, a bribe or a name afterwards */
    const T=S.teams,top=T.filter(t=>t.rank===1).map(t=>t.name).join(' & '),many=T.filter(t=>t.rank===1).length>1,avg=t=>t.avg==null?'':t.avg.toFixed(1)+' s per answer';
    const parts={fh:T.length?esc(top)+(many?' win!':' wins!'):'No teams yet',
      pod:[T[1],T[0],T[2]].map((t,i)=>t?`<div class="p${[2,1,3][i]}"><span class="big">${nth(t.rank)}</span><b>${esc(t.name)}</b><span>${pts(t.total)}${t.crown?', won the tie-break':''}</span><span>${avg(t)}</span></div>`:'<span></span>').join(''),
      rest:T.slice(3).map(t=>`<li><b>${t.rank}</b><span>${esc(t.name)}<small>${avg(t)}</small></span><b>${num(t.total)}</b></li>`).join(''),aw:awardList()};
    $('fh').style.setProperty('--n',top.length);
    for(const k in parts)if($(k).dataset.h!==parts[k]){if($(k).dataset.h!=null)$('fin').classList.add('still');$(k).dataset.h=parts[k];$(k).innerHTML=parts[k]}
  },
  lobby(){
    if($('lf').dataset.u!==S.url){$('lf').dataset.u=S.url;$('lf').innerHTML=S.url?face(S.url):'<p class="none">This laptop has no Wi-Fi address yet. Connect it to the same Wi-Fi as the phones, or turn off the VPN. The code appears by itself.</p>';$('lu').textContent=S.url?bare(S.url):''}
    $('chips').classList.toggle('many',S.teams.length>8);
    list($('chips'),t=>`<li>${tag(t)}${esc(t.name)}${t.phones===1?'':`<small>${plural(t.phones,'phone')}</small>`}</li>`);
  },
  q(){
    const P=players(),ids=P.filter(t=>t.in).map(t=>t.id),n=ids.length,fresh=heard?ids.filter(i=>!heard.includes(i)):[],nr={};
    P.filter(t=>t.at!=null).sort((a,b)=>a.took-b.took||a.at-b.at).forEach((t,i)=>nr[t.id]=i+1);
    list($('chips'),t=>`<li class="${t.in?'in':''}">${tag(t,nr[t.id]||'')}${esc(t.name)}</li>`,P);
    const g=stage.querySelector('.beads'),h=beads(P,nr,[]);if(g.dataset.h!==h){g.dataset.h=h;g.innerHTML=beads(P,nr,fresh)}
    if(fresh.length)pling();heard=ids;
    $('qs').textContent=n===P.length&&n?'Everyone’s in':S.locked||(S.deadline&&timeLeft()===0)?'Time’s up':S.paused?'Paused':'';
  },
  reveal(){
    const T=S.teams.filter(t=>t.ok!=null);$('marks').style.setProperty('--n',T.length);$('marks').style.setProperty('--lines',T.length>8?1:2);
    const html=T.map(t=>`<li><button type="button" class="${t.ok?'ok':''}" title="Click to change this mark"><b>${esc(t.name)}</b><span>${t.given==null?'No answer':esc(t.given)}</span>${!t.ok?cross:S.speed?`<b class="got">+${num(t.got)}</b>`:tick}</button></li>`).join('');
    if($('marks').dataset.h!==html){$('marks').dataset.h=html;$('marks').innerHTML=html;
      [...$('marks').querySelectorAll('button')].forEach((b,i)=>b.onclick=()=>cmd('mark',{q:S.qkey,team:T[i].id,ok:!T[i].ok}))}
  },
  scores(){
    const g=S.gold,h=g?`So wrong it’s right: “${esc(g.text)}” by <b>${esc(g.name)}</b>, +${unit()}`:'';if($('gw').dataset.h!==h){$('gw').dataset.h=h;$('gw').innerHTML=h}
    if($('board').classList.contains('go')){if($('board').children.length!==S.teams.length){built='';render()}else settle()}
  }
};
function list(el,f,T=S.teams){const h=T.map(f).join('');if(el.dataset.h!==h){el.dataset.h=h;el.innerHTML=h}}
function render(){
  ahead(0);
  const key=S.step+S.phase+(S.qkey||'')+mode(),wasLocked=built===key&&stage.dataset.locked==='1';
  document.title=S.title;
  $('where').textContent=S.round==null||S.phase==='intro'||S.phase==='scores'?'':S.round==='tb'?'Tie-break':S.roundName;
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
  $('bNext').disabled=S.phase==='final';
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
  p.innerHTML=`<button id="x" type="button">Close</button><h2>Teams</h2><div id="pt"></div><p class="hint">Edit a name and press Enter to rename. + and − correct a score by <span class="u"></span>. Bribe is worth <span class="u"></span>, once per team. Press it again to take it back. On the answer screen, click a team to change its mark.</p>
  <h2>Scoring</h2><label class="chk"><input type="checkbox" id="spd"><span><b>Speed scoring.</b> Fast answers earn more, like Kahoot: a right answer is worth 1000 points right away and 500 when the time is up. When this is off, every right answer counts the same. Switching recalculates all scores.</span></label>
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
  $('spd').onchange=e=>cmd('settings',{speed:e.target.checked});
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
  p.innerHTML='<button id="x" type="button">Close</button><h2>So wrong it’s right</h2><p class="hint">Pick the funniest wrong answer of this round. It earns <span class="u"></span>. Press it again to take it back.</p><div id="gl"></div>';
  $('x').onclick=closePanel;nonsensePanel();$('x').focus();
}
function units(){document.querySelectorAll('#panel .u').forEach(e=>e.textContent=pts(unit()));if($('spd'))$('spd').checked=S.speed}
function nonsensePanel(){
  units();
  const el=$('gl');if(!el)return;if(S.phase!=='scores')return closePanel();
  const g=S.gold||{},h=JSON.stringify([S.wrong,g.q,g.team]);if(el.dataset.h===h)return;el.dataset.h=h;
  el.innerHTML=S.wrong.length?S.wrong.map(w=>`<button type="button" class="${w.q===g.q&&w.team===g.team?'on':''}" aria-pressed="${w.q===g.q&&w.team===g.team}">“${esc(w.text)}”<span>${esc(w.name)}. ${esc(w.question)}</span></button>`).join(''):'<p>No wrong answers this round.</p>';
  [...el.querySelectorAll('button')].forEach((b,i)=>{const w=S.wrong[i];b.onclick=()=>cmd('gold',{q:w.q,team:w.team})});
}
const closePanel=()=>{$('panel').hidden=true;$('panel').innerHTML=''};
function sure(b,f){const t=b.textContent;let on=0;b.onclick=()=>{if(on){clearTimeout(on);on=0;b.textContent=t;f()}else{b.textContent='Sure? Press again';on=setTimeout(()=>{on=0;b.textContent=t},4000)}}}
function teamsPanel(){
  units();
  const el=$('pt');if(!el||(el.contains(document.activeElement)&&document.activeElement.tagName==='INPUT'))return;
  const T=S.teams,h=JSON.stringify([S.speed,T.map(t=>[t.id,t.name,t.total,t.bribed])]);if(el.dataset.h===h)return;el.dataset.h=h;
  el.innerHTML=T.length?T.map(t=>`<div class="t"><input type="text" maxlength="28" value="${esc(t.name)}" aria-label="Team name"><button type="button" aria-label="Minus ${pts(unit())}">−</button><button type="button" aria-label="Plus ${pts(unit())}">+</button><button type="button" class="${t.bribed?'on':''}" aria-pressed="${t.bribed}">Bribe</button><button type="button">Remove</button><span class="hint">${pts(t.total)}</span></div>`).join(''):'<p>No teams yet.</p>';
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
      if(!restoring){restoring=true;post('/api/host',{k:K,cmd:'restore',at:b.at,game:old?{quiz:b.game.quiz,own:b.game.own,settings:b.game.settings,teams:{}}:b.game})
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

# Font: Libre Franklin (SIL Open Font License)
FONTS = {
    "franklin": "d09GMgABAAAAAHJsABQAAAAA7fwAAHH6AAEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGoNVG9JOHIUsP0hWQVKDOAZgP1NUQVSBOCcyAIUcL2wRCAqBuniBlUELhA4AMIGabAE2AiQDiBgEIAWGIgeIEgwHG9rXFWxXG3qzIlEs3TjWZNukB91xWFKnFJoNpmHjAB/muUH2/zlJZchMQZNQANim/pEMsgoNcjb0VKbGJFdmJjcy85xrjOy87ht3O9MdzOF2bbhPKRLkIcTw9NJ+nrDAwatkKzCa6phGWzhgQp9AetuGiO9oLvS0Cx9PBxH8SQwbl0+t3/XvP7iSoOr0wlWeLbDyLpJ1Oz7ies0qMHY9RNWodd4jmrPZu8vlcgkQQhALSUggeAgUAgQRC1qj1KF8xSlWwyoOr5Sn/0VqjmhFhdbBv48O4Gml0FysXelVSQqnSeVV6+Buu8lHvPb2nR/kvUSo+iW/7pl99zMhReMxAmSUFB4lUBqJVFkfEbQGOrsXYCygqiMERSrkiiwrgXTjagQ7ZveDePafpE2RVdtOfv6AdvcJr/kWH3mYVDADbet7jEJSQVpAJARUbLTn6TibUQz7s05Rp7+3H7fNiKly+tz6SvcXkXX309Qep7N2HBNb+kNjGiT6IE5cwP/nPfv/PUfAwNUwatqArVMwddomFe66j/6Vv+A/yHPO8zVDQK7lJvfAoKpIAesXpk4k0xKlG+21tCSAAIHweJx8ZxDafKbBAbwH+8/vjzr3QR/zB2BbMtOlg3eEFZXo5tA2Yfj3rNKMF9LfHtmZk/wF5sWFmKbtKE0KDqQFrcMDsQuc43N8juNxHMdxPI5ieB9mFuDMJ3RHuFlLdmZWAsSAIKUFAifaNumZILV77bm8ich9Ou1XrfWuW/jEXBnCOqTuA9mt1M7shMAAFD5QHCDbuZzqS171uvCOhUo3oGFFimVHST6uLiegpHO+qEzTAlYAC2CvABVSu2R0VCqNSg8TpQkMHzJ24wfr2odJ4nFKger8r2lK9fWy3itu3+4spSldgLkN35kwctFV3b/1pjSdXGB8I9fUwm4CUII7oa0gT1BwGAngASyAkfz/qr6uuCom6UrkWOeDrmRsHj8qjUpdfZDSJtlnT5kyjAQIWAQgfoEif0ywRIQr8OsDJcWU9H9MuurLVWmtPlC/gPopIGWdkK5MbeXszuplysmebW9tzJRhXTJW3//pK/3OWICFBeECNBmwr6+eMsaiJcyy5Nm1YVEIoflFPUUFsD86zV/F1TYlW6bklzaMSR9X6enJAgnOGON/wPlq51oHXwbDL61vZZhK6cv4h+1DX/7SXs8ASu5xUQ5BoMUKltm9v05/81/8d5LOfbskiIhIEJ+d87fmTOvkPD5Xeq6FYLzNhEEIMwhhvOV9P2PN96nk/3f82yXdzkgJ34gZY2QXO139PcxZSaA6T+thK9F73c/sWNNKGa4m2VdXU8GKCIEuWHb/HYDgSgHwAFoDoLNpwjBPnIOMAQyy2hYAIAQ8UkgAQQc7Ba5gJMhU7GqkTuVRSqkVni7Aiiz4d/QhrDFh00msS8Z2nNmFCyv5cYAwh0hylBInG+b5NnCWOV5qYXG51eAJ3rMTIz0dXJ9+42E/4xEYN3YiMhEEKIw8oAcJAEIARovwGfnZaSQl9bikw/5rXwNYDwMgAMCFU94JFiq1zVSEK/4cnf+oUx1CAXEs6Zbr1Zu243p+EDM11TggSaXNRNJyXCaLrUDRLMcLWVGSc0oem1Kl0er07QaT2QJabQ6nyx9AsWA4Eo1nc4VipbPaMzYbJtdbQ8BBwAcCQABoKgsQTn/DekF222q9DKz7ZzY0kCEAwCSBYP/W9lWg7L6Pugaae1AJeA8sPKWBxW4kATDEFGIWJrxjmPPrDlPt5ps1PLhIXAgNg+bI0YNmN8JB9Gcq6cx5EELPf0ywS1QTTQInvxO+t7L2xirykXePqc/SPfcB4h3BPjJGjHvPF584nwN6aaQ17AoAgo92Bmh7ACCeGyE+oE8FiDvoKY7HhmCA1hLTGN80VnqIg+1XtvQmueYNykOBD5mhuPe9Bq1cgTt9IrPUVyu5s7KRHV3yEOKaErgU5ZEkSCGlOAQjg/wQi1gv9K+eREHiwXzC4VFkk7gtXYWAOqY/9wGWUafTcKMznIPA3skHO2MjaDMkoeApTId+M/6PAEj3a2EhvrkADOHuPpKamZW+snwzP5EWzIxZ7kuy+IuYZ8zgjM/9uXqya52jUzXbZ9PkTnZZkz5xEzJe46xmJMMfAh9soU97uxfb2ONqXN2dLW5el3VBZ1TdCM31q6Li8krda6T3WJ/malpz2q0NqU5FtmKfl2XJTGpiEhRVaqyILILwQ6ARa076nMZzbfesh63xV7e7yVy9rrJMN0I/ldor0UiuAL26PYSLG3xowwAUt0xZccuX9dS71JaWQY8JAKLY7KLeKn2zH/a6WMta0YnRsJa38lGrsp7RtBYti36JimUKD84C+RzmQ3lrojG5M4lkXG/gzfdDj58AhB3sNnXvbEbSgZTDosE5NDnN3bmVjVXMyVbM13JTub3tSSHlTZX7wftbsG19qjjty7a4LYuvuf/rudilIVuffTrCal/TO0WrswoL2qZina/yWsdUbo1NEHbx1j9A08Gc7xdoxA6O3Eabt7asazntXiMY5Q21ZxXgoHYVIevl4KJWIOjNq5e28uEa7ItQz+w7hWS37uEMpHTGrG8VilWK1rQUXCtLxUrIpohZJYC92Xfxlg9Aw3IubnKvq/gwKHQCkpBJRLNb888aa7uK1uFYB1lYxaqJvKl5O+UbYaXKjLdKgXJsdxyEJl7NbiIx4p275CeeLirbHaRtnVX1SGyfgxnNGiMvB+c2eyl835j1VBwy9gcvPe9i33pRxbX1qnWdTl1uPeHN0rPINZJYPTNKBHObNWozri5s9riYtxNI9/gBSKkH8cGkUjnKurNuvs8l36mPBrIcupr2WXcpH+qqePpICYysKnh97faRPWH885jpdFcA4BZaROKhV/imuaS0MbrvH5LcLBSaU4vOOwlNnSJcqmN0tGyY5K2Ue4/GS62VocymdXoXDVZN07+hK7chSNWUJERkU5tFGPDbk94KuCROAbyY0Yxmwx9ubtpc8XwrBD4ALPBgAXsyDYe4yPOujICcEkzldG1M1bD42yIUUUaP9L4hkow3PpiFzJX5yGAJASABAGHkTtYbRvC4PeZa2s+NdYoYvWU+QWqnl+YKWchdWqf0J99MPfF6MzH8cjM/bOkHltyzh3DwqIoUZ9VR85KckEiv2EcS/tGIm0GDjnvfTjg5vMbdsHVNnovsMk01xiBVKlS2Fse8dCsG/d56DFy++6zjUKzIeb6vv9sgj2U8oRRpHiePVi3jPrI0pYTuh43O8d0HIoO+toYeSVvPn43XAbQLu8wbPe1+2Fo0meU5nEOLLpytD4ycPSXjKFfEaA0RQCvh7Lw7wvV0iLT/TPZw1Imw1esg1HMho7Nk/8RU8JtJF+SSEhZ2bmGHuV4LQ50FSmfMpHqadTwYeNPapm/BI5q0FEVUx5g20yExIDuJ+NF9rTklX/qPObCGHaJleaXAj4SkHsXomE96/3aJZLL1xl81AkPBNvwAGrb2OwQADmR+Xo62Dl6c7uFijrS/jJ+zwU9JbND41hnQ99cErX/owjk4DL0544xFLOOSy72ovxnWV4P0r8JMfXuuU8/HbiLt7exxIFHD4HzVD8YTsZReFqmS2kPqyo2BfPfcNyXLoRJJc895Xub7zXJtW4ZV4d1l87FRB4v0LaUd11mTs1TZ4rvWPbE9kCEapjcHqS61fB8voX6PLP1PAdqCv4+pQEV7sL1j+cz50caSYlcup/VQrT5veuzr94RqyBbR5mjXS/gYkMS0CBAV28uyUrRsFdbtKiUfUAtZgqcj7/KO8mPzlWIq6EnNzC+PtSG2jvseu1HWkKUO+5EqOc1Y8CZobCdwS777tlBR6xlhKbjaunaaH19u4hvvePernm55UbQ+oTq3aPelG9X+2uV1nuc017DG90zrdJJ8Noi1wrV4VhqENZhq92U0DItbYhiB0tLX570PBNsRpUoO7Mz3LUS5vTBi68+SW1gxUuT31UWxcMOnoRybuLA/PE3S17N7pnYlI4xi3Vp+iu81avjR/l1zmjDOSZlaR/LvhXeMBOsxJj1pZS8n45b6VNZMmTFekpUTaan0Pf5+1o6Si1TNG41XsVdiu5kYzFkYoras5YAu74JOcvU4h9GeIB/Vx61nr/SwJKAhy4LSvWe/bCit39ttGjYlLGyBNqN1H5aY5B+d+/e6eueKhvGYvTtS6alFRvHL1rfOnja4/DfI/WHqqewnNxWLD3F2+UasyCNfU5yu6VfSGudGOp35ZBvH73xkElpr3xsXaZj69l22JbKYWRmqv3hXYafBS7UaGnYHJ2G4xg9b+pjv6SPTL0SuNX2pN2ext2cOa9b9CODtlxHKL2PLbiKF9VEfwaZbFbF5X05ybDsCpE9zfJbXj8b39932Zfh97tW2H+x3RmiOUGlz7/hZZl0tYWRh3RgDhDGJL9g+AaVlT7vJ4wZbTiPQ4Ndv8Lt1civoO2q9g/EDGMkkzJabWAJOHfdAMNOTWQdGo+Qv6gtEnNrRqtSzTWtFfHEB5Jl9hv1LY0J8fOOLtWogpnYxshw8vb39j90tWCYS+fSMcuKR0HrQ27qft9HGjANsi8taBxGH47Ncv8GQAhguRBeACcHkxBeEElPWp58XsBVILESGU5JOAV1qgpeCKLtnUt78dg+rk+ouF6R7zGXTPeemWYkgBcBeoAMzkHAgy3dh3CEUBpazMfpdCBsHTgN/YV26rEf/WgPGWEwkMyWCKiecreBsA5VgnB0j9szmENYm54w0hUVcmM81LKbkRoN7WJcHP0T+YZwAIXhBwrgsluBFwjhRzBT96zgxSqiSVPCkqMJJ06PONCPw5ojl5jHDfG62gBtkhVtkm0OxhBWWMtuysNJyK5qsEs4VhYIDfKdAvQamjpoYwE4MNcMGWtlAOxu4yEKXRahCZgbjiBY4CJjHWrZLB4HPErqODzUSErAe66YUZBFnZgoW0IclaOJ2fJH40cTjLBA9maBBq6MgHO7EJ0o8bG52ElFCI2jSBA9atEGHemFis2ao4q6TiPAkYpcQESSIf68QwhcAAIYlesXZiCEMkW7SpEUbTJJVTZJfMgD8IL8xjWlFoIqqoqGBhny3IifRqAJaBIt53rqREv3o/wpLDPIpb51XwP00X6+z7LS4SffzfMONyzeR5OOY8u2VPdtZjPnJiYjabZg964+RmLe9r9SgcLtWrUD6X87+AIL3F3JJ8N2fky6Dg3J6Lfjg8ooO7YaKmxANOHGuxVFYaEpMwY63o5FNLjJEdyb0euyq0/ahRfoJECgI1uU54NsWBAzwcKyDl2qzcYy1XZE2IaRVG9d3ZeGgRRywp16THSrGnrfScAgPso9kZsOyUrsATybTebzbH4S6/3RMyenTOPX0c3y0eKok7O0CJYBb0EOWVE9ImhlyHMYzIqicMgBDUqlOrdni0kJjKQ2rJ7rlJLeiqBCLXxOuGIFIQdV1ysi4ZiW3kYVarLU/IZvEkVjxlDiTuJOPFRSGAABtrLKxm8gwoDWx/uB9KlMh6NEeZGHzNINBVI3SVLLOxKQeEbXonA56cN16D7J9e5w7mGAnErY0D6n1sHQ3pNf729lMJrVeSsZcp7nehoRaA0YvCztIrsj+A/EEySg1gtc9izKVuE1HAWb2wGmUdwvEE08K+ALQutiMww8bTqdIqkHy6E690bhzJ6gQ7dm9RyTw+RXyHQ3Mg2YLKOJooTyWSIipA0lLVKbVOvVam+3tCRByejwF5kI8Wx+KfIOyTZ4ONUPvgIFK4dYjn1x9ipUqU67Sn/5S46A6Rxx3SruR7Oj2JJMCAAIbPnx/+Mu3SZBZlAbvso92rOO6WMfHpVq92aKs2+sPhqOTtBPO/tvN8pLHHwgqkWgsmUqr+VK5VtcbbW/tl080kmEkgD2RZAAI//v00Y2A8aIfLABz7RfmAzz0AhGFBwm3kaGLOwFAvM7wFoBeBQCwZekGQAiHIBQMAB8NQAJ79HO+MQEA8x9KlidoQPiEbCmFKOg3adVuXdoUyAQM1hQuC95BgJ8eC4G2A9jhyRMz0WC4ZhaWPH/27DVzcGF+Lr6BD6AiGwCSKJXpO1I+ukwUAhd95w3QfkMIRnfKQELO7g0luJ6IYhEAE0fhc+L/0kSL3/e8CBEEHLjJc8xkIeRofBpzMU/zvAgncBZu/iAhPBFekVgpK+UkTapJHWkibBCJc6kcOWMAITl3VQ4XHYjLhTDgA6eOuCzREn9MVamdjtEPTRYTwrt64qRYi9Xoh6gJYPwTf3JgAoDXz6MEaL1/D+RufPDldUC8AKT6yAgAQK/5K8Hx6IVUfkoNZxZe1gMOu+GUF3647aYmzU56q845tU47MeYn3T4m5ZaZmsumQQufrounmDgeITNCYrBdmT0HclO4cKXkrs0Z7b7xG8Z58Pde2hCVku5BuV5Vl269asZcVm6Qpob8gkUvpr+tHvBEq6/+ccQzrzz32lN3jbknz1O+uB8MHvrsbzUmfHfH8eBQLd/Tqvxlv2NIGAKFgYmFQweXNh5jBgwZ0SRiwZyEjNR7lpw5UnDixsZCfiqefPn4QIUkxcQllOR1KIjoMahPv2EDPjXLnGkzZi0btUJrdhiIgB4/XXJZhy4XdUIAuDAIHwvV+LwwzP+Maz7XZVBYH6r3Mmk4HAUz4DmYCX9Ts+LGQZo9wWFqjg/fIs/lI8RTpknnQT4uwQJqbcb0mBPcBhObAOwdHhGHTf242yFgDzEs0vhK5FCqlNks0UNfXV7YecvKtacxWIb3MECMzpytgRfbOFntDnb8rvBxiBLIgSi2MG+zvkck9w4FYpMhcwc/zYgexmANPMtmI3T5CWEUYa9s6FSJA/SfXHTB4SzYTDIIWiRQmEB1aawhrEmWFBzOg2ATpVABUWEF6bNZuuLk1XL6QBhXUFvFq7gKORMY1REYyUCZErxPx3EYx+uHXDy//28xpX2Uo7K1kpEvYjicxtX6fB7sm6ScxzCTTG65V8a7RkqQEPRcE+MoREO/vdMnwxAK47AOFyC8ia4TMILAh4ss226z4wRBkmovejQ2TaX0CW4dLuC4jNImDpPNw/YYP3wwLe0dlc8zwYKuEczQuTikUDaOo6CQRv8NxyOQDAsMIrMX/14U9BReG4kzy47FzyF2nsWEMeP55z+/MeVfoa4RmXknriB4Mi/9WvtD7gU1bxw5pLfxATBfEvuBIDCYk8Q9UU2VtxlWGadsEND0mWMEVemFBkZG5Foxe7ChmwBB0ft4IJ1J5wS5/kOObyrm3uqoCuBaJ2LvA1MEzxFoiRQvdIF67G9IIvEuIp9ea3xxn/a7m5E7ecTOfeObOifimP8NU2o7NSWqhnRJEI3sEdakT9cKDUzy4yEjHATPkw15sKXP7E6mKF7xgehZBAgQvXCuYr8oX0HGCeDDbJ4+uE+rhuAutlE2gkyHZKzr9iDiuDqY80m+o6e1epgENkpns6QfXsj541zU3AsMmhxGdUkZtiM/D+KC1bhkFYi4kOH+PcUVJHWNRAPDwEdqro5pTUnxgaIpeVUDVqoqfKW4w2WgtzRCyHr5Abk3c4vGfIWXF2z5nFaBLHHMM0DixdtQtrv0zyxzPPvz4qxHCsvLFbBfbqLhdtY8i0tftAxtZjPBA4V1J/oK7Tg3BJcDs5CMZEmoU0M8nACMlntTELve7PtqzcNlKvWxigv2haRKQ3qgXTOH/nOOLDqDGBzClB34NtvzqYXDUN8LH/gX2GtSihyROWx2V3YvzN8ZiPyHrBD5C6ClFSKz1yEbUlLw6lzUUkGBmnCtLRTMh/gKvyx17kwmRicetmbrRWoeKdqfmp49GTWVv1aGrKLXES4mHCbNkSQcRAd4Bo+o0r9/SK48VeDIdG5GoKdJ43eBYOwyoOw93WYNROEmBRJsQ/CHVQDyOa1VjkPSJj93V/NAiHvvYNcbIIJ9NqmSwbQNjIv2M1rKicSzyOMHNYZ3jfQi6q4NJKT2t76o1AJQYkrH0n3hqY7UcF6ENPfyDa1AveD7fqI+V7AZVNSqArXHmos0sG3tSK+Crbi215z/84Yd8mdAZveueh3Hn8axtttpHrrkzxs0h7bJeFbYY+lsnjhccV5DKFANgfvZxb7aC1JqUoFoh397nicSlS1pYDjyIHJvDwdBW6IJ0V/t0B/u88Q/yZNxD0yXskTRKmkjbww0CzJsNI7LDJ6XTpuifiA9Cjwc5mGBM2axqXsQdDfQSlA6d9j0IBlNrp9KPU9aNh9w6B+FilIxs/ZL24R2W4Gs6fVHQab3oWFr/1qK1Ek4Re51Zd6RGoRmQ1nC6+ew630DWjOiK2T2a6vHcojDfLjsodb2A0YA7h1QLiDcKq/1YHfijqS/FV6GIRIjpiQzfeF1IwqpyrfLgTMcfk1V2NMHW0qtLiERj2wAN1nb8xNR2dFTeaZTb6WYfCBfgzL/nFa9HLStllVApjWgvmE0U2qWn1bWELYCT7he3pBcdQxK3BByo8vEIXauENXjpIuCRmSkhv2rnIjZwg4gXK8RyDFBwFzG7q3+Zyh0SD1PKBK70N9CTnaz1w6BPwO2vLb+6DFQ25XU64wa70a2brSV1RaJRDlSUfbv3HjoEu00k1v9OdbKGe6opScNP42Q0NTJvUfs+EVnEpsYEIdyuCpukDCsGJIRfIWkUMdbQJIruQfBR1vHz1wJf1+eeBgwJNQKI8mXRkpnth51DL/tBSPQ7C/50C5YDIMRn11l7q1WS0sP1bqTj4yn62XPuHPVS0PnAUJ0enNl4kGTNR9DN+4qtRco1PdA0a+/AGYKAxFcLsOPaUraxb/ptgFVTMjQBr+EPgrS59Q9RrljhXc0DQUpLEWOe4FiGCxGf9tys3rScaJMdN0W3PpYSG0q+ONjvGEU2aUUWFplFO6/LwSCotIPyyu1+LISQq1SDYC2hg2lsn6cnGDqJDx9IxBmFCBWb8AJ+sBPkHn4AKDosnp8gmpZoBunw/yXqTPJ/p9QgpbPaUcNh8i0TqXReDAJcpJjpKwhJV5ST96XwDjvEjUVQktprXtRJnIM1NIJREmkqVRrTfM6PhABonLY1M5oCsnoSlFyjKZ8PmzxukyPOLMQ5NfudQlcXHjv/P0f9Mg53jKYRWM97R0NFdrQVJNEuWoQGT6WOVK4QgmuGhjckzloX+nYsl9Grm2rbSC/pmrIBVAkwzrl/yNacz7YhyHWcj+5ilBtATQkt9yJeK7scL3DTZkxbDDiNYzBSdYmqD223dyWtW6LbITelRyIbDckUaWEQIN3TzaxcvofERQJjCys37CtIeOctAGoORBgK55YH0DdemIBJ4aNmwgMB45o3rbynldfg8mBXU2CoXqw0R5200BkYEmEanFA8O/psxFuVN1Edausm2fdIntr8LrtLcNbo5xq9UWMM5lAOshHrUTRB1qsqVePHyknHcQ/BqRqd6pYUk9CX4Y1WYHR7UZ8A7Kxjm3HJl86KbO6Fw2EwCYMmocVw4AmckAdWGkQef7ZbCnt37r3CLW5hbqt1xuvjnLq1lQr1Ydx5ZvZxc21aF8jwyhd9+AXOq4b4BZSGHYYIaOicliQmpbAsNmuB1xv7MDUzzcwbswZzWcG15Iy8jC579XfdXr8Dy6arRTKv3TXJ/5Eom2BRSSzmqZEk5emObnItDdN1Jo7bzsxPdF9PT2aRGaORt4JXoqIhQuRdZb13KU9lcLj1Vfn688AiEijwIAS14FLlPziHt++4I9EDA34eoGJZLRzFLyTXLVSo1dqzYnCaLO4VSaj14HL/JkhzLFHwty48WwZXGKZBMXQHhVP6V6feUylW1IfHl528+FhQw8z6yJdPVXzbe59jUlikoKnEt5LuiZTR0woKT6keeVRCVT0LYgQUWd9tgj6gBAhWvLNx7Q9iWjeO7drhw5XyMA7nxnAhkRU4NyPYaL7F5rnWRPALwZZbP+R2VL/plYHc2ysE80icFQq0eswVn9K5rjgqSAKYSTWsFYfWmubL6Sw8vlypZ/UeIUXZ9Fo6qu11tydzVjeUcv+azaL/YFK9KPC4jm99MyoT4FuHKrM2lzGycy/I7W/c5hwba5k33tTExo7Gfzs9QWx7zlQ/hTZbiG3EeYPu43zo/wzImTkss6uKSTw925T68Fje0spvEGcWwLMjbfr5Z7mmnQsn613FCYcDo160pQ+gVH8GVv4/E6Mq+Tz5vMiXGg+Y8FDzT7AvSwMohomkA8etNnsCImV7UOqT+ooEI8fiBYOWXiM8KXNdYzr3JTPNp638BSIsoc5wq8YZbT3z0TbR2t1zSmQ9ke1+iTW+AT1OcnJRcOVHp7UZyNjTHyKKna/Kn2I+6F4EUP2iIkCo+kHACBWZwpCprfl/HTQtnFz604r0PoN9orUKDCYP7K67KcXQa115EuFQuJRsEOJhvABM+Yv7jkHiPoueo0jFM9unYYnjmvw1l4oktEEkwOlvitUh4NyK0cgye6BbRtyxIsYNMjM0K9nIGfnQlM/DQ4JNBer0r+okuUbhpqMAPFDnaGLPSAmFhh1Gwr8GGoiD5oPv1gdbcKHV/cmY3JFIXHSpG9O6aW8OJtbJy4g8tP/2XBWXX5eSmlGRpLXV1cfnml9g3Skzp3dVUmcWSgP+Wngpp5NKXE0oM4RBbibHk8fRkD71Tjqhl3R4S7dbUO1WfX4eppoPxTZBpVG5TDZUiSEXxxeToip4alU5MGa++Mz1yuMnRd0rNn62g5O61fYC5V3mF/InXPmhCXsagdVb7Bn7hrsFA70mDON/xxrhU+MqenCVSz2owdSYAVjjbbiHaUtjqpN1m/a5r8wBfnCuAPb2DWHQ9o9jHQOlylOhBMJYbDjDgwe0P4o1Qo+CK0wcKfUGl+9BmF0q1GjwnyEleASxTqmSMxCePw1lhrSyJJ8yO2mcozjw396ILXJZUbtHxGKb0w7cFpwIz0R45DIZFP2xSoFX5XfeVGR9SnDNd9jJWFmbjG/GxPDI/oIpIFtP6IW7eoIoejBlqONncXM1xmtDxMapzC0drOZY3VnJ2a2tfGhHS7Dnx+7FVAREZcvFQ5TytZIfCk/RMrq4Zu9R+jGuhg29D6hjrmbWumRx+9xMqecuFdNMccvGqrIQwVOVPQHGv9fsR34PjOiRah6l55ULlJOE8y8kENKBUIlBNG/JIZxpUYqtfqCb6nqCEUt+WRvhPolNvIhvGpCfG79gYEeP1IMMM2UzkbDZgsTQ2cP7Dr5jOXKQjDvcUaGxP7D9awRWly7Rh5uuHHQmFuKj1xCo8pasOWqsSQO2wwhG8GFsCQn2L3TpeTG7ScOXrX9xM70SFyYZpi5LXjjxIkTEDw+/fD0/rcsIT+7qkt+ofP9KPy9ZO6eyU6t/8GXIHeCvbEfXvPGhZ+59vLbFi96B8Xk+1a9Yca7D95/lQXUrt8LEr9X/vpEG0XoK1ET8u32ahvmltWpCwTSu2Nfubc0egAnqeuVl7F6T6M2UJ3K6IwaleitndsxpJexKC87tBI6tLopehQ/Gqq+aThe7iDwzloLSNh3cqSstWanM47zx6ftF06nc+6S1o7xU/IM1bwPxNwn/FZW+JaigQ6tFlsjVitvFCUO4LpsMq1UuoARvhxUm9LTlTpUUjOVLLIYE6hCwxVCsPM/0PSLNpK+CCnoLcUk2yLOfEz7KEaX44+njN9nKi25MEaT7VJvxBYJrkcYLquxU3pru85aoX3ndR4b+JpztSTPAWG49Qq6L3EYQsXIO0zObYzz3VLXjG7DD/nsvsQltMeg8jQE+rzJvzibzhtGFc8vVwEbuDU4sT+Nq6FgTf5lCGfz9dDEHFuZoJlg0YFR/XJkgLwrKTny9weXNq8eWQrvJi5Rkm2UVxxejBzctCV6dG+5t3dPOXJ4y6bIob2lXu7mrdcfObb90KbNOw4fPbzz4Gag/mHQWhg8zs9NPXQITRm6ox1W2lzryFZHv5RZnWzATXDSOBUvjRb2YCMIfVS9/oKvA/Gth47+EqCPs509j3Rs3rzpuiOA34n2Q132DPaqxrajFTqebmV7QhHfpQZUMJrRl970q9jtSkru/hefPVxwbZ7FshQul9ERR7sWtck7qKweJdttq52g3p+1osGqiZ+84MiAMHgDjZquxZ2rFtLdof6bE5hPk+i/NC780qlI3pIwU4V1oOaOpcBI2TuamOwCIi/cGjm8t9Tba2JTF7fuy1wb1XeQEnvNkgcRJj4jDzVFy8xmLHy2fDcrfW9H7NDWH2t3XLdpEyBHD247vmXLb6PDgFpN9ZPaRP9xGSf9DUoLNzZ1niJ4JShj2z26ur3GdEinybaeVfknd2IiUkh1xrpO1suKErewgSUvdZn8+eF0nPkjgh2wJIsjXX6vqzjZnrRXeRHrm7B2+OAiNbplNsqxdU5iWVFm4/D5zoQ7Ob4Sv6s0agiZEuyA7j6ZHtYBgkHA/iWxArzA80K+FtQ1+LFQ0PoaRX/tBCtOZK0bpuCOwqTNOlv+rF62af13O9xfC1X17SX0DxY1K9Uf0JwgRR7ppfENJVv730lihL4e/u1li0s//6GicsyDfa6r/PmP1o0la+St+/CYcefhmfwU3peZozrcebo2Rnvv+bgAUWiWkAE51iu3QlIVgnfQCHXvN/242Qb+rdfz4yhM6/mihEM+HMux50eEKL3Pg3QpYSTnzledcnL11wkgcILUU/3uXDlT1hKWJ1rYJjPVny9XuFB8Mbd6cniifvGLNStKyTM/0Q0WDouuWbdRp4MYCkSvGHIg8A6ezcT5ZcRo4wG8jQuC93drHJlqCoNskSldjryl3PFwitmsbDwI54wCuUW6lU4I/h/2RpwdGkPKNkJuoAsNbCusUR/KTlbIl8xrzV0mdI46vcow77bbH2T3AQ/HGsdsuShcjcp0MCo88jIssfSitqaP5gks3oyG8mm+nF0rqtF0ORWML5bXaDvIA7uLSscT5qyxHfp/E3vpRG/o+xRXFy+6vn5rvjscqnkdS8W6bcwjb/rDXoahnuYd471qQmelANk//4bqPbGXPIgryq+pwZD3o3xJAyHqCjBHaIkXgvKl+V+WXR9cjwqtqd5Y+6bE9pVzJ6GgaKQMZyluwnJu1DhiKY0OLoLgeH6ia1unvRt8GVAbG8Lc9f4wug0tXaXSFni7XJYNkYhlQ9XlhXJmfLVTOo2qBM94LpcETwbdG3M5z+bJcBh4wmhhKDefv7KIiszImMu7VCm6t01FYvagfGAvVvdDUL5UL9mmsM2rGkm10dXlhCaTGWutYobMCYM+IAKAyomUc2UKS0UnUM9SKu1eHQ8GrWXF/7OlIUR3sHeocrqC33Jx6fSN/ziSugtobrDhmAtGnR2K2xSKTstiuufklh/euipuqOZH4Fqnx+ns8sI1vx8e6fK4gIGqw9pfdTk8ZdMxhY90uiM09GKqzRSdxLwbsxXfpik0HBnx2ZcL5KJ5Dpfhzl318+XEsZ0dsAut+PUDIJBM4ivcJzpMMN+LlC/1+5Z2JvJ5he8kxOYzUp4oWaShGzarXaRKpYjDGV+7fjeREAsvlCy/fbMz+YuwXRut6CJOpPH0OG/82SvkTflAnzuxJTu3sDkVVjz/5YFrHQYt9U882Zxjo3uVPsbsdGUIxNh7sFnsgjP/YfzDy2V8Xl8WzaaLqM9b8GX6r/yBNydV4JflA919Dq+25WNgWFavepmW0sWusHrrzYqYXC6wrU5loAk7TnUGAvJbP996Fo2VYTvZzEg6IqT/M1pGaTjG5hTEROpLxPPxxIMO2E6F51PBdpSc5hV+4o6tZludzkg9FR7PyJhJOEsYq2O/s61pSgcMebfJUTnctgOyJB1bd+/Lq/k5tcznyw5QhVJsuPIYnfAe83WeMfVDnqleBjOWcO3eKfMO2i9jFn1dPDw5vM8ADngUfyr8ezfVn58IZg2ns1zbxFnnjrOONbBd0L0xm/dsngrHYhOhKRbWumfjZCjW6qu4TOORiHlDp9vrrbotGyJhA/kh2AfInWjBNfsv+uGL/avPlov/jVTmOwxh7rV8RyzmJx6fifKRye4HpmPReM1vWy1QttLHWbxJtt6q3eYpGxW5jengOwPXvj2JRtneitM8HolYxjvdHk/VDW6JsKlfdXlvf91ZsVl6vDOAatcZXynADmA5WWca7spXsYAIRmouz2Jn0bVtQyQOxcS55Y66ezd9F/vrSU1P5QdY1jpSMoNgQn+FiGDLE3WmqN67+y2y36SvtMlNeaHjaute0+mMc7IiMDoWsm/uyFvXRrGYI8A3Le+vV8LlVKkbVTZYQmeByyA8mk6AE2Wn01TWfAwM8014stBs4UVbC19el0eEB5Ps4Wyt3DqJ/n1yTu1gVmNHOuxm7vTZe/XV63obONCldMbmvdvxjPJyehZXnIKxdYYo93KxeOajmjjOhhCl0YKWFDbfkOkZBt7ZvoXkMOsHd0BzTCwTe0684eZxW59bfnxPr9kOxQtKUJpovmCt8nf50OR/4kgO9RhvC4qqK4xWuer/1PAFj4r0LzqC5XypUamslO8FOYPINwI+E4F3FhMdCb4BuPkHRWw78UdRhtgNDm6+Ge7HxPM4MkcRy4l8ohUk5MWaSirzYsE85nxX7FdjqMcO7GaxMvrtMAvLjQ+LMrUpptCh+oq/6WLrKUjUBXypTYq85/51NSXtySOJCGMGh+D2xwZ3GQsTJWbYhz5X/OT/SLuFsTXymFvUDP+gm0nLRLsln0MIfp2jH9fOag88wbQQC9RJfyH1a3c/zhwkOuxddm+KVFHVS9+HydG17ytoOWotfOgXmBLc9gtDSezALveq18bHL3uNESAVENzbfoCowT1/A6WXhCKqJS5xVW1D560s3PsBS0VJ4xBcd49ju7v2TqaCmMEe95PihTfJi9tAR7jg46Qe5NYybSRUIC1oEVKORkbILSVqH1EaAtyZNX9zI17r1c06q5kQIQddfD6uO8shhm/QyzPWNPmxYxText3iRz3ywBpAIKtZNY7+bXyj0t70zp+NFn2i50/8Ywd48Yc8qFekYIssOTGgJahnLLAihZvkdkfCgxiv3eFFPG4cQK5q6zGGe1XrAzuCBxdzsVhRgV2/fVC9Hu6THG3AC149Ifjc5VXreb1hrxf+IW87f2XZdm5fyAtsm0Oh9lgV6kTtRMcRsafc/Bj7krosOl37saEdZGOpriPGvszOoWQPJHliCAqkJFpRkPHnAGMH9k2BHB25BXLDfWpvKWKUZhPd77/8KMBG2UvJPAR4rQgQKZnbKgjE31Qs0lFthKGN1MyOPOwKlx+7hlh9VBjUpSCHu2/Z0WnMMMJaqYwQNoIg/b2fw83Dt5ztirqQ5LDKVqWJvFAD0/o1johB835eabP3agsQpXEfsP01fZDUodRrTmzQIqf1eqke9bpNqieMHDJ1B07u7XiG+KEXh5gztxRsv5QOrA/kEEZCTK5TMuWSNnTDebnXO6kP9mezkdlN7jSy1t4CEcIAKr65J8A0JMas9j5fwJopK0Bk0GQboqM9i3idX04uazZTFf01r/uArkRnpQPy8XcNpYm85fRKS+y8cweVaGrMAQ94Q8johAPNL5X8162uYce393S3jIjija3M+ptnsyy4FTibh5z2gsVSgE26TN7kBlo+EAMjK0b0XZY9J3yxY4dq9aqQVoyPecJyUfyWgQfc6TCbegkyR5Ni8Wpo2GKv+iym1MY3H2l8WBLSu5HORXMmO2/0lLx2W/ngG7TXf/zeKXd7uyesQZ2tpANjpulN3MW2jw7f+LwsMlDIAwcyFooxhwt95wLpW7ZJjmpi09lhQI/VMeVq96S2ABnDMSFYGM2bKUh3XLfYzyRGHVYm7K9NBrILJa89enxLT7VxfTna1CzMFgRpWwlK5ywOW7GgOlzps1mTE3jgnjEK68bzOd1YDDJuFOiczes2xGDjY+7o0OxcfMTp0v/errmZ+LALeNWQyD2AZxR4HBZzfhwKF8oQkm3E7AU6S4DoIN0AxCbsUPMP55qNJDTIt6H8PltxH4S7p2QkSumdNYMg/9fc3ftkEuJ3Bm3EJAQQlxObgP1O0On/UQ1LoxblYz2D+NWLj5undKQK7UFes2O478CsZz+TBsJOg3L9C5mTBDbiuElpu171MyR7eplBqmwJ9NyCAJdCGo44i8AmmoW0D5GLtB/gq5Y8ngleleLHEfyamFs3/1iuY8F/iRWjgzPSa4Pxa8HJmbKqVUH+MVBhiCQVFk2S/x+dUL5XZv5kQh9OxV1a+qhE8+40iOt6AsMJ+x2iLdiL9wy7XnmOiy9/DSDJD/JCGwaLKva6zNrLPtPG4imXXo1gch0Ut6rHEindZNblpH1YGWNM76k2Zv/EIVUIC1ra3QEHkJpLBAswYt4V4Kqs1kclV/rXm0vjV4KRYZrgyIgke/C+zf+y58Uv6vbMnfam1tGJxZMFxClXRZfIuzz3gUi1hkl1PCjkbg+mWmLND638UGB4DD7qDbEa5bGxPtbNb6MyYwj0A5fRRvt88g7ySl/RQfr7V4unBCBRp72+tva0J3WReNrZrkaCci0UsalGk0nNZMblpH5YHWnt27Oh0f8dZ6pCGGYxeAJW4IEe5blV2N2qH9yaG27F727dk78UvZtbeuIO3mPzn/aXQXvz5qxxfdoWfvTF+zpZYgoqVWCNmInhWk9TolNIZtlI4Kd0c84GJUWdqJtoMqUn7cL7oYg6+rsXxvsV7uqNIpCmRS9iZ3fklJwHDUxCN6gGVIxRWmdnX6XuNqOmaT08YU7jWxkBH2VUQKUCZiWxjjrFGJUL2ET0C/t5o5QQ++MRjQR62qGsw6rLekO+kC5vJ0S8INXUkWVPxItp45ZAZzyhSvBOvxsn6gQ+IxHyV8Kif77mRXp3kLPr3m7emBeb5p3bsBj7LPnN6xZIZyKhjvMvPULnWYCtR5bK1AFQTYOdLefj1SksCT71fs2MHfEAHMQvBRjcFSCcHcfFStuKJaTdUuioskVKoN2NCrRz14DdqWvr9gBhHZW2UbbgYxuvYRDLm0gRAM6SeFhaMDPwO7yGD+2FWdqSF87qjHiVqp9X3ZAVlrKodFehedYlpqxbfF1yUY60DrHxuVBkTA9iw0PTiloU6MD4FFz6AetuRmolRFRPahwi9eG/u/7re27KOt72n/q/7flZPfwL/Yf3HNvNvok9BN05nXjosrr1tXdddpSIELyFZrry8+qHFw7darOfe3tCFMG4HwAK1bPFWnVLUYrJMd/7KkzSkIpFO1pfn1vBvrQM4FJs4U7evN+krRTMk0j7dz/O/FKz99jZWeKqky4+R/dVcLdShyrTUnrD/+jkft22o0VKpALBjhMRw5fA+WXAZzs7Mnu+bc3e0faV2/mFBvt1MuyI4KvunCM7+ombnXxsr+Yz8/G7OboUyqNI134bA+avIstDO1xisZCM6UR0YHGp1IHKNtcB+18BY56qDrwiLXZxAXmqWFyZfKgE62JCNTZmmYpNElcV8hbRANEMw5u9iJ+NDntZVFAZgawRrH0wOL8n335w2SVRk+f35O0DZZd8qKm6i3ubWfc/D9jcwXB9nLyjDpZCp97EEOKTPPTmjtuc4YO3DOCakVBoxplOhKRRcs9qqOR+gUwyrlI7HTx4OKBYe3CAq3E1sVx7QLD8VzmwyR6P0IUKd28mKIyZROyA3asJmbt6hjOjBu1L5Rzr4zNn+pL9mxTDafdqIQkuFgM2xQX9FGytwLRW+dPKjDVgHit4bdrXAEDhpwFZlOnaJ3OjYvXHyl5/Ep4oY+NiOLPNUR007YgjuqVi1044Sf/C3+t3jD0QHkenpX5TSKv4Uh/asJ8XAgr1H0k7YMDZa4xL2xGjShHpQMOiQVLvPe8HCesbdWNmcfOac8jCHvzxkTpYlkGtMIRI4yxpg7bkfF2Zz82od4Nk+PaUyds3O15yB4bS5vOolZ4oorGC+YrZoTahGhmqFhWOjzHODAwYcwXIGgYtwf7yTec+G+53GvRoXGmG+nXmkbrWQ5/AgS4iOjHOc4guYGClEPE3y36c9632mPusDnCshqYvJxI5Dizxw5dROuXbOZnNO+t+BIds6zCCP3Mx5HQlTe1iSjM/oHwCDulNSPD918Ya22pPZaRWd7dtNx13plnIzgkhTTsaNal5w292KhIiX8ZsfSt790lHY2GY/UmE+9O60EjS81RYCFzOij7KNW/UdUom4zowNlbI0S+JMeCAPmVslNCOrhp7K9ZNqaRBejtXTWgQ6emENyVTak9FdhfEjQ5W3tAyGLgbu6YsXCP1zQ+kM9AdRBvQy5TDbpD1mvzAu1xHwWrsQxBTf8FuB1p46KTfP4GihTqJVJkJJCNN+FG5u2qBqj6fYqqg2yNu39wWT7aMc42s4Y6YwDGKEmBr4D7nnytjXTApFP1FJDgjp6L7WS+YTWHZjXdwOuczmeA1CeuAdsscRuQ1ivNqnILEOXdT4lFlbwu4/GJ3+uGriAwP75pDR9DBBjLOOVDFdFTtjK24mHFACIFt+bFdhWFKvd7Epu3as65fCR4CHe/DofO7FZeDsPNV72dMBclVNPHLVuJMXmerX6IwGPMTIeA5qT924g6+GN0H1MGL/ZUwl5k5iYQdj69bD1m0brvDRXDgkvR728Q1+4nh0Oq+C46urqyUKo98YCTAvTI6uLK2emT/6v7gkFfMt12+EHy3VgICx74LWl/GFQr/34sU3ykVgcSxZ5exTIuAr5inlsvUnavyne9/aA4OoLUGdEpXDR5iN29JkRXYDw5fvL23u3PxT8c6d6gKxygiUPdeGpEUbYqAyW7N94KPEEI+iQc8i1WcIMSry8yVlaV+0BLaktX8ikCkcfrSa/alXKqY+U8O7aQWaeHmPsGZiPHAwq11FvuQRd/clMuGhZOSwbOpBmxR7t/RkupXn1b95vf1q0lwSGsXchj90h3Xy2JnUo7zZycc582nSoqXtrfgsVE2yf41ydY3POr0BhaK1W0ZLXBnvsRYlFzfy0Wwo7PQxSe3FhNhOVKecJ5MO+H/r4v2aF5l1kV58b1MX+mGeWXTrIq1PSK5wWDD6D3QSlxDjALRRZJcurXUwUqcuirHwyujI1KdLVcZYhZ6IDQNSL/J8X1zWt9YKPl+vBgKg14cifZHX5mWGbyZSi/tF6ze7tI9nwz0z+/Lqi9/5Qexrbhyr9juu67Y0QvFWrEgI1VYcFpnhU50dsZ1exeKzx/bvNIZhAD72djpnpy/a9UYr77zQNhrN9ACv+a7w8KLSPPXeLf5tj5GyctdD5k5x+xECiDsmjlrcA9Vlz3STh22ZsMtTsQAw06F7Vqk5sVjkbHoZ2KwSGKvpTV0PqexufBhwPNJZfqLl11+zSErNXtj6cVOW9E7c8d40t+/hSSsQZXFrNfw373xXb6q9EzNschgyoEfb7DIqX3dhDp06IHjBvfOnnHh+oiG1g5rPeA3Y0vveiLM3ur+rMqg/OSi+1fney5xoQ4sam+RAZez5AMmbV84rO2ZcDNgDjFpeixV0wf31pfZm503Tm2OZrLBmlu9Lo61wuL8uvpcVrVdEgfBktx2lfTMYwIyj/RM5bnmOcJX7n6WpESyIELaRKuS2l7lz/CeW8b6ysp9Us2p04TZsz6KnaOG/3quUO9Cz+vNAWZaza7B/zJwq+SGEeJuH2ABUg0xXJPGFikurS8PZO5qtII1jPgQRsz8bUKjcr2WwyEE2B2EfrndJk9vYVoI7GSjvkJnfbHe+MibfMFTR4/xgKtv5nEgDpfAaCdOe4fPc3/dyt56rsWHNUMw7K+/02Mnutl0x+NoljXHBEjXSqj6GxWAL/DnCHCp6eCLOM7oBY062zEb93lCyjyfqXgj2VxaI+I0MPK9KkLV3cPkE6VUdSnGktjIMGJf5+fIzBuco0SyKEKaq1VFsbsKuFUPCti6Py2EQzy/C9bYkttaDUr9RIPJ42Wb8PCyfg6y54RqrH2PVjkepdxJ0GikvWOxWHk/whDZmTCwXSAATP0euk/MQffMAXfNnuBmnxfmkN7hYXfA3jUaBQBatn+3AnPADbPHxHCfx1bfAkLpA5Q+HJU+2FYYA+NW7NA91M0BfWZPxKN9xipAr5LjmZLjkZKDUnK8tUoLjlsPLBaB3iC5tB872uNIZae7pD875HdDYXgfAoZHnbUhzt37mzngj9EeNyu7OEixV0j9310ZBr4a6Flh6D2/0PerTS+Iq4Ga1n2gmwP2mz3umn0ahodV2Wx0b4A5oGC0x7HKLspayzPIo1dVjVfjASKXI5NFYBkxJ4vpY51aliPUu0o9u2eTevjPTFkor7Tt2APv4a253rtvhVpLwx3Snm3zzrx323zat6hWq5VazWCtbg+T47HSDjsN0kGGbyqWm1o8Sh8pGuX0KXrQh34MYAjD+A+j3v/b936s1zs+dW7fW91gfGrHNwAA/T+gYM6w82SA1t8PAjgD7PFe2Z3LedWlBt51hKipjuWllyXl4nG9gpnOb+2CC9CSPY/Oo5WeRx6eezp5tDzSyCEv/6O2ltcQFrbzfV0cMA8OF8BynsN0ANhFe5T8ZH/PUGPr7utbVzPMfIZy2gL9TB9hO0aG2Lrxvj0EYICI3QbgpyQAWkBNFft2OzjcOmlp9LNnrEgOePUO1PT+Pv8z4lVXuwi27pvsw2w6pl5k6Lq7MQLYx/vhN/deNwDob/htqHQKe0h+4ABzFDuK9WKVXFKjA7ClwJim4M4aV1p3PAA7kwxDotiWP5BP95SMONlaaJ7unaWmqAi0pk7dQnQ3UF+iutwR6YPT1cpDXFpdyUzhpWHmof1q59k/sTRIYndhTc5wHoOiG1g6BCAACALYNkkAAGwHADRPgVKKeoyYsuSV6BluvLle8IfDxhExLcwtRTmctlzJnTwJL/mRVHwaX8TP5J3yWflL8HdIABM8WAbr4BZ4p32ci8fiXf1z3EpFqtFY6qEFdAY9tEq4YkCcJCrFflErjolzos1Fcjt5njwgX/vRaiu1k9pLHaRKVKM21xvr7fRBukTv0JV6v67Vt8O3UdmMzL3MS8x68170TvRJ9E30S6GJd8aPi19OeGJaYsvElUmN5GByl+Q+yUOSZcmdyVPJoZ7RWmNtbe1snWcdsI5Y56y2nKeyJjtqGWw5r+UVXU8foR+jjzK0jEXGA4z3zEavydzLPMf8yXKyqqzLWC9bCekxrUOt17U+ZnPYFfYa+172OIfB4XMUHCMH5rg4CCfCSXNKnF7OLGedU8t5wPmgjZgd3TbedqTtbNsdrow7wF3mnsrdyf2X28i9w/2MR8xXeDXeCd5N3g98Bp/Pr/GP82/zfxGoBBXBouAswa+Ck0Ij4XXCJyKbaJPoYXGLWC8OizPiAfEO8RWJRnKpZEjaLb1Rekb6RPqdjC6zysqyVdmFskuyz+UMOSgflN8jfyP/XVFf7VBgippiu+KQol2Bm9K4R3pDHUlDpNFStXSadLY0W7pcmiv9Q1rjY3uAQgJigOZCBt7+s33DChBQpvpLPgiIfaeJag+l2E8DSkHvv5DV9Z2fVUq2ZWrflaR+r6E9UWs3XpwVxCu1DnyBiwzByoyK6vmU7+WnD3s7xbB3lgummK4ojU0Pvs9626aFUAIwtdti+03zu1i2CbYptvfYNLY+zwI4uWkaK0EttYKjQbhbHd7O1rixZ1QeV8fG41wy/ypwchCOGMCDRz6FK0JOE65pkdA5EXsEdzSRaqvU/OjiYnMb8Mmfi68d1A4T6vTHMRildaPrxg2dFiE2e8eeK4HiU/UCckkMoHxt7IFcHpt1Iw+wRt9UQdoHwBpdeqFVJNgevO3gLKplc7lsI4soay98+IcHh/QdqSGAFVdEIwBqm8vWu89uvrrDCIgxnSfofo+LZK0W04gFQprIC0JrhgNmxfla6MYuXkPd/muZ4Wg3jcjkc1pU8qlHsXyY2RoG9pq6+9ysC/nqpTDLndcOw0BJ3S323pnvtbviR0YMJYbD1PWgw/fcHT8ngLXHG+I0z3bKxe1sY+0RtZiZA6WN34mUL6awLL44xmfJRaW0NWKmtoEcZELoeP7VFSc0UPZAZ7CYKegWVdPbPeHgH88cNPnKE9ou4UkMt/04ow5CMF7WpyncSy/ToNh06Jdr5Jm/m5oHy6zsCWFyZxijwkNz6mGCJRk16D+kNeoMSSCJhKcKGWXtlKvv1k2333sJsRYja4LeFS8oW6CFXtAvILdkBQTSLfEHi+0veG0eduPoyDwtk+OpW1ith/Aw5PrLxScb6no4t+ZAJa5tKukt84EgvQrqVrGe93tYj+zd7H0zPYuT4SKmvhyI+SRoA6UbBf2Ui/6uUTm2cWrfTaOrL9anFs/6QtKbqEOJwcR8oceqxptp05SVAxL17ecFPjG61Nrz61Kj6+Xoqe+3DxvsroAHutokwJX9h3aLcS85hrSR2JaNQBGYeVwsyuB/z6xraQrWbj2fLLQ+Y1MJiR+HiAP0COnyV+Bqu5M3eoHKhro3Sq1IllLKGHMJIVofBXo/yT7tRLHY/ut3bfTSZaeT76VzEen7mRYC0FZPfvmAW0KFqDdha31RSvXAZ5/x5rEYlW231IUQTBV0IYVS6jeLnAO1PYatE3EsavCWULWGZZvP9rQngCDyXBhsNHoml4+5Vqj24qyRLYT1w39igJEVJuhJNHpk0dbDFkeO9fsEAIpgN0S4+GmYrE+/AYZ/SfWGUb/623ymatO9GpG9f1vfu/OXt/dw/I3HXdQX/ekIBhmcZLwaPkddzdTq9++RN5dzS6iQjB9hnMuAhoSUIlQnVDfNj1QUGsBhbQZjrbd2YGQwx1rU414cF/RZqOU4wIrxyEsVWS3yKejBS3gdbxnX3mr4vbqnwMRNTcks8ItdHUn8kht/LqgdKi2+0r35EnQGFqWGGRQmmYnDJ45094fB0Q6RdconycDMnJIKNWU+ygspPZyuIFUqfwv0RMsPJhG92rz7fpJ/iRcCIvqb4uDuz3Oa8Y37TXRAUY9hb3+EEi9nzN2M779DGGj4RJowBXFmoh/Xi+vEDQLPKnTgSZRCoEFDodA3RFwmGHgesXAQ+fe/ZQOHphiowvVFZh/QW/t9BDkoLwVSLBtfrM/tdq6wbN9yo6caOzu8DnUs9CPLdpenACW4clI2nE4lvZFkM4wcZ+WZ9G4QlWzZr7r1QqVVdIcn4RDqZxvhxZ/u685AGWLxyulk18eBqJxw66t8aaCXuUVIjRcDIMXM1HUORnhlurnDMYj4lVbUnY1NcrnFbZQ0W31jWxD7ltEvnzA14ti/rkVzu9J43oc92hDuhUmDt/UgxnavzPYRPo7/uZakqaVDCmIwtfF9l5whfyKT68Nyjd4/xR5I7rYXUHfeX9civv7jVrEoQ29qih1XtgfQL9N1C7wAsW/zerGHpHLupEjIw/V1PRnbwGQ/0D/kwuN/8mTz2rbP2fL63z/NgB703EpuUAq50JDskj/DviWx7As6mgix2Z97rGbYdwGmPQPp/EIuGeYt3LJKfZJWLj/CF69d2nYJ6jb/bFToafRKMElFkgC9yHq1QAS27fjf3UubPxTXzf5gFiCnMv9Cf7xSWOsUf7zVC1X8JCtiTjsSbob6kqL43MfyJ2rRqI0emPc/zw8c3i/bVoJWeJtE9sQscROw4Xh9OBgHy5qWyxyAPmRpexZEJsmJbNhkXsz8HnpFevhfZcK8JQvnFNKRr51lxvHOZZBMmNPs+f7ZROvDXqunLn7z0MUHD94Hso+bAWsepeqoU755QvOF8klfiMbPcFFZCurrmGH/ZKWCv/OcXn760U1FKWH97PDWXtt8AAaA4k/Xpl3pfNdcqcQMtww4huY+NMdwrlWL3+oKJcK2NFwHFfphFTwyl8ok0n4JjIBDZG8dUtFO/gIbGBzkiWDLOmqWC4qsp9lHh/weJV/TJadPhfNIjvVFmkngbFWEaauWkx5kmKhiwWUG942dsIN/GWh/r0NrPy2pxUXNFjoc1RLqbO/BHsrIOdQQM03q5ADPWeIx/jUWzjfl17r/6HpIuLDWK/mRL/vdwCpP7CwImjINTZ6FvfWxo5p6wSl6cwmm1sd8G8VmxMayrBphQfmOgg/2KqF2I3VvgMii7u0GVj7B2s6e9oPl/lfgUY/hpnXUF3o5pDi3G0zhfbyJJbMLq98LqZNKbaNdT79kqu+u2sYNLfUFUx7z5jQDBBUTS21vmqGfT4F8EwYkJXVjjCCJx5wYngTvYrgiHPUxf/y6uqrF9XgCWtYlWOvAIjfMTHTiOnBtuBSuMQslbcnqMMHxk1scxvde8LJRS/3DdmzjAMvOAQVtX5R5WRe8H2u1skgL7qeAoOHib25ibjYeqKD8N5PpKA5SJAlFvBA+RnMYvjEObFErFojUJrVLkxB+Uj53UEG3L2RgLZ+vqcgvoVB5jsNYfkAmLl7eJ3NzUlPedFy9u7pJvKGYUQaCavCS1ZPiSngbr7YhYEpioDMo9SI94QnHfSto3kYy+UNKbRBdMxoOnp3fAodQC7tCqwgwW0+sGmO3U/1sj9gcrDIY0YRwC+8IvzzK/x3Cx/gGP4DLIqhT6brGc9DFuERMmbtj+ZDWm9Qby/RnqGr0GtlYJeCQyvUq1A7L+MJmfPivq21dFBBhHyBvuVLfxIFDZjabiXsfklgRpKnmAS5V4isPZXguxnn3sLqSLQb1OhXkjfRnaP7Joo07aLNHa2OzRIByt5hGNUUDz6/QjW6awnGeVxNxUTFOSlJpcZL92BIJaijIAcS57nF6BtSKlQQPdX54DE1b6D+W7XE2hw17voEXpeGx0Yh1xi2hAfVcXTKZbdpH1Dm2LsZenqNBp9jmgUIR+e/l+jb2HbcOU9Wk/yGJFzlgHokmupp7/hrJE0FkSTjifwcH3VHCrKqMfK90//6legNWXXPLdk7Ng9Tt8L9PEqHDvCSn6V44PI3px0nb267blPjUbGqaAjliRri2tUIU1R5OrfUQbQa2z7Icm3noncUG3y9quqY9WT98wNQWdH2vkV9+f2+AAtbZnTIeIbBz0WoXQZivw+9iiNPUr7XxRkPtOH483bXq9iAO+4dHvSTpxC0l8wOMv5Ks5w7RzaG9Wp8GKzyGBaUJG/skhuoDrEUpJRBnGisWolgg2VTqdByq4Epmz3jkYl0je+uiGOx3de0Se8dRX/bACul9Q1wl5xB+SauJ4C9WlcpoTQx6OiM3+hQBOh6vn6gVHq9PZ1seD4SEtLoQ5h7zlcgogmGbw2qvnPkRIajCgUkoDVl6685bEaKZkMNeU2hB2XKmmw05g4EJGv/43hCI1TvPF07s1ntHQpRbUK30EC9d52W8UjJNS3S2ipEgiZypNcRBzoJF40jMzP7bacE6Qsz5jrCTLXj0P3MAWyoRVckkkKsydNFcg4svrzTj8u+fnx+L8fE8ZG++39hs1huHkoqmJplrMyYRvCm3vTTjWQIkvBcSjxu+mYOXZ1A80dvEmRJxAPkjZx9w54Oqa/pBjKMLB41SqVJdBwCKqTpDsWNqEELyTwivpYONxkMyukKUcq8F3GFJy3MBYHP6irhLMiyvvqlVkjMwH+oCGgsg8XrPGNomEQdA/cHtOqbEjhx0J9G2Cj7XyxlfbX0KCqmXLoRUOIJlNHdDszAIS7KmEq1JbzQLJvCTaw+487zV4h1eguCFvmHZbvVMQLpeMRsDo0tX12j1Lz0a2b+RA+SJjOFFM/v9PbNdP75SMrv6JGD1uNz2Xj+oMtNs6sjjaQP2tE1FohpQX34s7KFYnS81sNCpD48QPJg07ZF9ffz+vYbM9E3GnfB0LOEMeWUNIDIrsFQxCjcsM6zlSEcvzVpWyXXl3oF+ef/4C2IOHKoPIJbk+qr2YcFVRQb+/u5lHwaC5Q5JHPFYNplrbA24AWXvCSMziCm2oGp5mcmQiwVlRWpkkul8z0iLGUIQASIcbjXEUAzDep9EajRyM75TWX4t54r/XW9RFpoGsYn6Hs8k8IZwzXi/Cz38TXWw3ihlIjIbsN15LWp2haKRq7YZuAcJHouMn2DTPJwkCUUwReSc9oNgfFa8kS0+ofn0jx2eyfwlWir0d9xgUL+xFArefw5RU4e/yrxLJ25Fm7CzaxmfVmhLKC6LA4IF0KI18y/GRV0ZToBqoeUs28tsizwcBC6jXFq1IEZ9gpBkW2AdJj3ALBb9/8ZCpX89twCPenTg5GIQjAG10eoPC/IqKF8nAoy0kc8HxelMC1MkhDCjoXFpLZ/8fbuUf6ulypfXq3FiRtkiri3/lolt3yiPhN7JpbqGg5GGmiFeAB8ho4lGifQlJ/zuC1a9gNY6bb3/pTt5CTZ2MEBjUQM7MCEil1bT4b93OoMB/duchsfqWKa4/wIUaMP3kFDApr+JupGNxRXeqyjBoMstcaRAwHHPzdoh7dZuK+YLxQLUzys7wYlF11jbuP3wLUjUnNVnrT1hxINJglByUstqeaYIrNN+okNYKNtYyJfLfv/wtc2nf6ynghAi3HE65JdcWGcg6FktTvZvQTyIJcW4vb4vqH/gdayBIOO2g6MxgRgzkOCVKAeCyW8BAgnuhJQTh+PK9Y0tgYshBFjQFDEEmh0d3sgEa7WHZLR7iPCta/Vz+BQUXOhzls30rIaZLhxLobF4tGt9I9IjY4KewTliLRA8oEYFCMGV91NIaPem2jP+gRS9GQCmXixBQGHC3M7uQEFiqlkde17tObZ2gwJp6nWfZMbl+6OFfqf7yKvbjS8v3Sk2+4/Xjsv6R4NKpj5UmMRQvK9Ds+9BQgizC8qdMMTC12aPzdt/tTlvWmfvGeG9l+X7/d7LUH0GxYgDKGCqjTujoYXF4jCp6rYhu9nu8SrbUW9LLXjCx41fvvaoUMXV+sMmdZDwrjd86frYYfOOJPHTLEgB2Vr09HqQmw0UENjdxVEfua4hc2LKGDfrGp39MzILY36h+SeJZWfFbIwUq1xVYfVr26XNE2kyzeO+jCY5Z6vE2ohIHKFCbUzMbOORxxELgkqVRx/3XT7buMRbwyqYp9fbYwp68//nhvgC/ngbQjFEgBW2u3CcklTHuYi1+Gqhe8ili9yOVv7PQss9ht1Q8bXsL6M4MlMvCWNwi6yDaq5nedkcx9g5j7VrC7WRt3UrmjZDVDr/niuogZ8XLVI3sulCNrdV0HlVMvYpWuOjzkjDImkJiiPgeiYu7m525FUY2nTzQnfXpBs2rMA7H+gHebQWQb+N7R3iCp/hwk7abDrbjGnevZDlwytqasc+hjWXLcsXBMvI0RuvrDqyABlezn85TsZEKpuOQ2/EeTkVNktRvBtNmmrV0vBQr8+P38A3QSvLN3BybDpr4eaVRrXlikGbEVehEzo2Z2SECSAxxEqHE+oEoKWMg7vaDZWgkFTj6QEKAPV4dT4yvetId28B2ZwELalk4DJHNdQ4qFO+T/rmxW6H0X84RQ2BuKkCMbwY+5IuDtrSos3q779eFCkSwWYdm8XCgsR5fXJzOzReeIZPD4hj2ZQ0U8SyrO6xF4J8zJmYPTD3W9/hLLHdgqjGjRZ+2TRNhogakxSrsyqGoesKs1nNZT5xmjm4sVPpE8MMWuEYADLQVdUTa9hF4VvpUweNVXFVttHQuRgHqdO0+w/KLnqOErZhb+0JSG09shHxg1BD05Pzn7ChHZ+QZZ7Hv3V1SDTa2SlWO31a/VW9ReY2cMlTp6vkra9hUfWIrxV36nuuq0ravFRcPd2q1xgkWgSCKpZtiecFYIwtMuD50wOPaYELys7nDMkrR0EGlLSs7PUdPb03aUn/1I6LLDlRLw/TU2k5vUUr3XG9MeWctW3jLaz3Yo7KHCHy9Gt6C5R0z7lmjAJNMslgOPHKXEielKlo51leeJuV9A8DCx4XNa19IYo5Y3Ny9hZSbwysM0JZkpmBA/h0fMRPaClh+WWPoXl/ogBXPUBm11cewluv5FniyoJvp20t/sfxnqXYs6sxIOmYG1s7u2+wRnJANB7CgYLB0fFS+AENNlGtP38+4p1PbVK5OofxSQcu9fzTk+pTU2qa5iu5DDoYwDQd35qg2C0HFez7tVbVjn3css0MRiePe158ZDybQgCvXBrFzm1BB+G5gnJKqqQp0mTEd2NpIhtwP+6VfUFUt6w/k+ejN1vG4RsD0tgfLETqdMh1vTwI79stuWldafNji9hmExi04z69/siMGiqe7UCN54opTa2z8LFzsq1LnaNxk0Lb5d+E9ADsIdneD2wFlEdp9oWcBHGhTEKjEK4tAnpN2N+AAn2wdjoVzgSWCliVnXyuqfBCtpcggAKSu9PQUiqzKlX4iGc5nk7Wt1LA/7+0JmVze08XDYBH+REOEZ3DgipwhhK16BVSjiBJJNWSlFVuqSrHrmF49SBCltX7DVQy2GxadByvtRZVB36GuJQC0ZAoatQmGUTxGg2jymBL2FPISADGWTQsWwqRhUQCMXMWC9hZ5APxmECbE1/cEHGBCazuRQFzL83ebT1odq86nTN/83h66UunzGWAOa8eQscJQBoPIpRkBZtuCgOXNkI3ZqMDAkZ4eq0ev67yVdCy57QiUMm8ZtLzXzvjxdXA6jsjVnNw3f9dkTam4+nwBXV1r3IkTo1+Xs87GROmT0zEg2w8H3hHcOIkpDi/CyBxRygByjDmRV4RhrbC6XCpdoiay8YCT+iylpJadcQDTew0fOqM4iU8dy5cHwWW1vWtZ0zJHbVZElDFXYLUNjd41ihRpxR4wuxpaWovL59OZHdulZbAUHSP2GFQUY9CuGM8aDI1WD02pBQH4sBW0vBTUaG9drV3YsGtneFwMBgasytlQ6dXOE3S3Y9NOEHEFkqrLxDaddp08kHHRJZm3hxDkGhNd2WQje6nUN9TE0ZYd2jiBzAkSSz2fSmD87faDMVw5vBmq9tqNXS5WieXmy+kMpnWV1ulal3aGrcf0Gqa3WoyWg4oGhZY408RgnfZmAgEsPIZhpR1eTMyM//narVWKyQ5OygCf77zd5Ff8i0Pa2lGk9YHm9DmK42yymk/NR5LLfhL843JoxfxsdnQ1jpLbSWWBxtdDgy33+90bO1UryeRSKtFbnHqD4YbGVsILxBYSvzQ/rLbbsrblfu1fJs9GT5eCUrMw6ooSkrEG9htYc/6z1PmSItWlLcdnG23RJibWLi+Cfcr7cG4gwCYXd5tN4T4L292H3TupKnZrLeWsZH+0nLCnhXikaFUqa6qifC/aDAUZnxr2glYSKIogOnhG8ODI3YiM0UGDoVvvcTRNvdZzSGWo6x9RWQGLO8caiO9by/g6rl4lW89HvKazZXm2Oj9aa9E6VH5OdtYXbfMICxNpBLIwNCaRm3ED2+kWhCMGZtn5vMY/A3I730q6AzEvQckDfsCiaGzZnX/ZAcHGQ0tbPB3tqmaCRp0er0aLlipmwDsPJ7dNHayZq09t3udTvvSaHnvzqfN2mmtUUsPV7f9vXlvlDmMd9oPCjPgDcSCE2anwoGEYu3gSJ9kh884cPdD63d1QKbXk8luLnj8MP7ujW+G7OArc81D0ztPSc/iwDWP5waTAKfUBRkDO8R42EyjRWTlx8wQMAAISpStbicK+1YZVuA28qFKsXD4JrccHy+Vt3O92iEJ09gbBHLlVqhv0e5wxCs/yeTUBLIA/PyeR/G1qb0zNzdErMOy4/gyIbhWqSm7eCWb0Owm+qAdNTCQk3ZK1/iWgDXPIdRpPSwYy+dRAND7qzptnSjsuXqzXu+riKJZThq7CVhC4hDajyOtliZk0Kn/mzWVmw6xk+Ii8DEEtB/sgVRFLFAUEGsD1ewGk2pagXQLoZUQOhFQwDcEJhRopdhe1PUZmya7Y53LouZDiKaMaKM39kI6Ws7TYNUYYgftXE4/SLb3IW+Q+3HEPponj3JqLH7ogKW+OrNbMe15TJX3ja3IDWYb/Eeuq5mLRbsgj1DEthpUfR9LjkN9mqXkqjiQCHdWa+/rI0C/GFaIMfHz9BSpMu5nBa2Ei7Lh9tqAMLfmtTTdjmW+GuzAs5dqJG1n7x+CAqyp7H7nuMo+2rgPH8t7RcxxlgZzftW3Z5WqVUnYRBWyjrCiDJPlgN+1naTZomXo6ndwUTV0bTOKUxTEmMUBRPytxvY2vGAewDKMG+wW7LAoej1hdI4TRDlcoTI83cZ8Ll84dWzFWnxPsZK9RGgZdY9vHjnQ0P/T0GBaP8IDq37zth8ZDHxqLmjivSYnmv2EKRsd9gvJsi8W+RQtW8sX9X+fD4dexBJgucsOo2iaqvJ0r9Ho9wZz+IJoN1rhXC+IwQnbUO3XFOumQPxQ14pHUdDutls1Z8krO67nIZ+XhOGHV1po2LbpeYWHcOSjNaP9KUrQrQNFmqMUvLwjNosGYFmarZ9EEo2pSYJVbtrhXu8BCLLe/lbXNHvBKWHZUH9ItupGBymxMPj2e4a94sNJ9wGCYcwKHy01cSHu9sexdb6/Ucnla2t4QUgqany/IlUUAQvicEKALnjozWPG/u2nBEm3A81Glb0Uc0pRdnDrCs+UbLPAc3J9GlAUeYsANJLL5NKiehj4os8VDRIDb2amCkSDBxbfG2Az/FXxIdfsRfQRM8FWvTVwGDLoSygnC2PFlhA1xvEZyeCFrWmeDEYSWNhBRsdnM+agLQGkPDuaRxzUzSMiiTayGUcrr14xNM28teROsxVthINr06k6UtQCC7kSvRqpDoc4oW4Suv5ibwCKugjm2QMk94ODOWTdEIGtz4H2Oqi9DHJIJJJydxJt1UQJ/3JEDBCg7+Vtx6mbktWFsNPiducwSeJY3ayY3GRYmhZ9C9ZaVsBcREzECMJNzCpHpRFSR3PK7knl8tc6fRiOX/FhAMIriigS8gdN1jDASyczPO2j2NMQGuyNFSU/ygXU8w2DO2iBpO6RJ7L2iVWg3sr17dC3lwDYfXD7/wAYT+o2xxlLesjs+8R9/XyI7L/tSIq3Ph4DWIAuw4tXZp6TJO+8JCzyVItOmE052wFMlDkeILPGqlCsVkhTdXuFI6MgnVojWF4BnpcabYMWjiBqwxBE7tc2AQCG8hzkfqd45WtwnRB+OcldH5/wxVZ2pzxpLLdgr6ailXZz5NgBLrhbY3Cvnw40Rq1gNMuAVy9brmxjm7fYIxUdPgG+c3CPGHCyo04vm68E8eyIL3hZ+FNi9F+brhLfmpsnnavlDVtTcrnW9s8qJdjuYZFv9LNalBURkJZvAGo8nQ61lOIMZwiwiKcn/X/umJ/9SrJZrZZL/bKeL+imF2w22I/SYLtnHunX8qYzVFaumy9Skg3E7IzsmATixVbmc4Kl1sYR8saz5ZyrXZ/LhL+gfRQV19CIEabqDvYxdufDHlN51m+p17PUaimewdeAK1VdF4ukte+V+6S7VRZBJKUeKR0UKEiBEhkFGbRzURQ9PyNCftr6XCEhxLFGZTVexrTvp/Koka1M+LLH65Gdt7GdCUG7VlIkxk1G/bNixS4OBAVpqXH0XWoZUKOxAWkeTnbM8fxHZWrK+Mj25QK+mHJguF7gehkrJtUZWWyOz9+ejjej9kaxR4xMolSVklYRCQM8yGH+jINMPmfHCmT4Ts0AmZESYmtbhoj7BPi4qlNwWQA2veydy60GRHWPkLFKAQ8/XYucqMq3NCCcFg8Ggj6aOJVMiWWJD9tLg8zW3X6v1ewOb8QAQSLCtT0eUGZBERkN+A8rE9O56SAWw1W6Ss+mQFwTP2sWlJX1VosLC4oaXT/erNFZrU5v/QG/DEhAxy7N3HgZTkoGuNdiMJu1ain1lDnQEhG4RpUf/WumRRJw5Eok1UFQsCLx9bS5VNizbHGsOadEwTDwLzkqJCXXJl++77vqGDAopr9LsnG8tBKokN3GotuJlo3tsajahLWHblteJQRbHYBRzpXKNrSFJ3fwHPAsrPNfxdesJleDkO+YQWG1xYgk3I6QKHWXxvxDcHHri8B4PM/XOo1kgRdETn9S/WT+ygCTlVWtVruNsy93nHJZNqeWExXiWV0M1TvQVHi06TNbVqvV6/3hi23bsoRg4LQElTiMewFVcBb57XxJpVKtdqmLplkocAEocG44dhIEH3UEQeSo/3LDIdHmdt1BmY8BCIaDiWsKQgQqJIk3qZh/SzE8AE8pG0bFSUVVTYZfCKp+vSE9DP2Q8Q5R7OclKSgQYopMcBNA3um8OBJ2OwHb+49ho0uKJSMCejYaz0VUPbOdfoBgEoh7u6/7i5NotJ8KsgzPVWe0wi1mAhX49AFzjikhwuAyE4LEN0CacR3tG9U1MaZpWZZycq7ssGneYUtfDBuspRJScSaG7qNFpJtLR4BVS7ZW1tjVMpJMx6mUMmQBAVkShbRw7mBvdEgqpzdNqzMRohuwQ7SC7CREzEpnGSxqFI4MTDnDC+lpTRNKvgrgYuEeLhMfnmCztr+t5brDhdV57XD1tVKpDE3gNE1XtMi8xa5akVI/FAX30bEnoAXonLeXxSw52gMpqhrUF34+AkiCnkwba17KTwUqsL7PiDDv1uK2XBSMRn4YWHZZCTrYYWE553UhiQVg45UuIgXFPWRnopiRiYHKR5PyFE9W2/6nD1xiKjjz/h0tdrJsS3hbfRGU9HSdAJHsSXJM0/18omLUZJbHPSF1yyn74SGVajmlStlpNgYoEBzfQaMsudLsmrtx87M24rk0OH5OHAGS6NX+9+QlEc58Wl+VYIJggy1ylVYo5YuFdEbxxrSEC8KE6MUboyFbX2U0sOBXMF6RVW20V2N2ur1+ljtDdevpSxEJGpylaceBAgKqhbgVrUbgEYApj6XofWIEjmuSF8hbdWdR0FpcIK017KSI5xSO7GDtwXqac1QwomCgp27Gm9fMbzT5FJT+RDGcN5Vr1Qu7CPhQs+1ERnWmKwbjSSJEhN6owB9S3yrWE/XGZgDLu9O8eNWQD2Vd+xj8Pag31jdL1UuNdpcW6U6ztmSYS9BxWj1IBLVFlGGQzuqtxd7rxBsjIgr2Z6Gqx3qPly8WAflPIPN4rb4BEPExihOu6NIhDLk3hn5DzSsojSUWNB+u20sK1lcAKxXz1CwqWyTBSu+dx2CRB8mPOdSk24zarX9cirMcoB0fEgq2HtXbuUDdCYzraVYUiSfBmO+4uoe33KpLO4HBmtdotYqm+wbTKlVMOjQFGCpFMI+PDwrtuIrtLAPPdhdtBEkMBnaeDVVU1thMDFiLrvqboLIfCQjhTRKymFEsN1zHjU0FAdpZmFodEGTFPXhYfMbsG6on4mh1rxrVE6bijAyaiUVD0zVgIgg0y5gQu4J/Xc8WRiaaHL6AOidAmiu/UnC+gzRUq8XrTl95vTj7S6tVIG9pafLvXr56POi54ELNrrqk62ztULV9dVbbHWrVaDQT8UsMiSzqzuRdKvCLqrZEdT91YkjB9S6EDsf8od5hRx2Zl/GaJQ6eEfD5giMcDkPdPXOXvltjD//37CPcPEsXsn7+8lZSjt2YJCR51Dua95TurmVwMXldUBVQ8sNgvaOCsiRFGxhgACRedpiYpqUbtm34ZhzvD1SWZBlLyEW2/qObffMO+4AEy3Dc3W2+WhIKDbl8zy7Nf1KJpyOstNu9+x5/MTFNb28sJGQ+ZjO6ZMp05g2EqdISo4ua+pm9pIY6kQn6jPrwRniuSK365juXnOdQr8S7I4l4lsDrqHSyW1GLeo5mj/I6w1jPgzm+J8nam6udkQ1GuRLB4axjYxgsXRoUJBfWSlPdrUHX/d6UOXUT2bYmB2ma1ruZbvcI79HIeEsIUDbRzRIOyCwO3PGah6ScjG+5IjmcHVkpEoNmuDRLiNpkI9uOtIzdCADHhchsDRcVRalVmt38s1yxIS3ttVv1llbUpP7AycSqRLdUIX2mzjT1hYZC7E/PgdzJEtUrz4HAQWNXS1wUIFJX4AUa+X47O7SAWkUuJpNoJQDsSYbKlW0qEPp5Ofoh9Hc+um27koPBwKpuTXiXC4Gas3xK3prliUGrUukPqGIexlmpXVLVMKyCJRkyFtRUCCbi0PfVBBuN373ZIgEiJiAh6AhCEpgIHLPsOlfkLKcfaHI9YGxGOqPErCjwodAMuXskkUAWQ3Tr1ul5LgmGJmgZcgwS3FqL8pCDcNX1fUKAJERwUTABoedaOybPeUkZRjf2hwVBYJdFWI3Z5kPo5kEM7dwaRoCVZW1hrqqyDwbwKt7QVzbqE6IyBjV4ogda++E02uzfOuxRbhIFHFa5Qcu0lwGk2gxdpNa+dDNYX06N+P6/9rJApDgwru4GY3gdr2CZknfY1+S5Ez53cXf3+JmTHkf5LR6UsxEYQo5DHKSXHSGoDnHWee0A9fbohKoCjyev1nZ2Jcxe1fl/r4cjX8D2UowCzcxG2yZ2NjJtytV9BPAEvYYa//Y5Ga2HE0X/eGuKjzqAU/sFMLZBXi0UisUWfsGIL4MDHmYA9307peQc/JGDVTv7DOfWi0vW/j4rneTdcnl5H05ti4dLkpvxWANzhMxuW9CbRaQmcw54j4/uIeU+FviptrXydAf2yLPxXNZswaJKxaccTi0fduSZFObVxV2kywsCx+7C75RjOu3OMgYGTvKG1T6QpiSBHyOAtG/o9LoDW99vdZvjEXV5QLXcSbtRi2NtHciFDiepdjES9lt3gIApH1zn+ZjfFxzBCVXVA5thtZ3LWaZ1UizKsRwngLIc65W9V5xYnkvHwUhOUAyO5x+TUyLGl350nYMRhFnFYhksy0G4FvQYXk4aXt9t5qMHTTQ77LnbVmkjFsn2G51m3yG+nwdhyMc8fawQK1heFOKjGUraQ5gnEMZ5zqYgbHiOLozJPcPodj/Oer1HWcl9bRfKxgFCYDkKMzNGCw3gN1PGHPlUQuL8NxB6zRR2diVkzWW0eDeGIVN6Qa18v5zLMLF+rE+MHc8O12mW3lEaH7VquYkCRs+1vX+xziFXqpTK52jW7fVSznft0mua7IlRnlKcWMjma/jl0JpquVT6g55CLQYKYgaLsaFdoR6CP85ozyp4dUuzLGrN5tkEeGRpJ8H6Ocu1hl1uD28YoUDBN9fgF89Rhes0bqp4Yq5N2oDfcYlkMGDMTLx0m6/DgNgcHmaXxhD+2IFcqfv6JUBBy8TJXDo54pcWvVJbFMdjK07lcrKc/pqiABDN/XQbRSWUAl0VAOg3SXY0RYRl27KXu2zeIprRY8Iq9NIB5f6g19zup2DWJOkCHY7Qfi6dKZ+r07DMQkQIw0NPRdbQrp2VkYWj09NQ083JcVqpRE6CwB+vVC4dEDmkT8eLpk97G1RddPZfU2CzLhTz2XjcYnLoNIr0dQjrVqtCW2vezJI1TzQnMMBdA81r2apb67Ryqn/OJFF/pYEDTiFSHD+LFqaeSTRrmthZGSAwovmpqtWDEakeRvlLcz65G2j39ZjVy18PS5wwGwWUrR3t2y2foF8fLnWwGKiDQ6ylCHM/DMeP1yxosCzHab6WFQkCOj+fLxSaqJcVjNXpXgS4c6QlVtuOdzIfOWZZcZzxeGSZgIdpZk2ngyAk/5pGo17XHqnQb24OQnWez2dxXwD1cO11RADVu5R3cqk117NnVntn5dTki/qsUzSd00vplZoBeJT9k+/ZMRBamAODORZIjLXfa0Y8t15owo5uHSINbA9CxCPY52beFpTjdPEFXQ8rIcTcettwx/TfttiOJWsqEhueHA460wC5azM8XIEVjUazidKvqFQcJ/f4M7wg5NsP8wKOgwNQlrPfe8x47sS6ZDJ8UDgbwZC0K/J+vGBfJf4+grdGCJOdJiJvq+vCC/VLKY/TX3u1PT6DOSkikK+EU4SCYA9OKa3evHZw5crAi4rfPen0pLId/Zfo9dYhIrGxIRBJDxErCgnn05Bg5KbkQnLSedO/25lsthU5pSi5HLGlKKrqeTsdwnPc5rtsPCYEUKmHssgZXFnZyU/xvCBY36qf7YtVnHri+aA755KgWxDRzfyFAYvbqhYtu2RKEkUuOTPDrLX73WbN7gynUrFSKcHH6uDSCn6EEgitXC6bOxlCFpa/KLPPt+DO2zKpMBToMtJRPpjMUgXqI4oxLYggJJX6VKAoaMYZs34Sbr4+q48Et8yphYHredujEagfRFGDfDmxIR+L5brdXzZy36PzgSgrGsnGitNPdpVUnZCrPKQAL8El1Te6R+2KovUcLM05jGyghc4c6g5m8iEKHgyFa9NsjdgpJ0jHwYdbwX1QunEgupwG0EPsTWo5IDdP7ehweKmMIutVBCNcTyJYhtoNAMVLiewZ1pR2SsZUBgEzlmwBnmrSpqYPDDy2D3MOeOiREkOFmqx1FQQxlfDMznOW6GlXZWt9pkdTwF+NXu9LVvP7MRXixV0OrpKbrIE8fokElqCdAz71Lgce8rKISwbKrXzAPD/JGDUlBYIuUsyaAwXjX4XVKmW6QnMzzAeCHxdEcGWr5mgKTyDRph87u4H/rWK3Uak9m+yEoTxkVu+IDJYQoxmC27XzWvHJmoZcU11yAi8KwLv1RCdJYesHMy5sR9ZxBoOVLzE6PQyolagfd0dX/bK5FM9Tg24UQsndcZKT8KLs8QhspHjrKanbO0empwkMeSfBcSLZwtEfOUUPs3mg6Akqb+AKZ1SvBWE0CamPpo2Go4dvePHNR2rWQ46DkHDp8kFlpA4woAEZ1M7HIVEZB24a2BWWdaJWJYTYyzqXjmJ6uV6N0Ri+XisXdIFnFb0+xySqtTbZklOU2FbYOf82/FnNh7dcI7WKuUKb5flcPCUvLE9NtVIkuhqVRzE4MsV1EpeU3eznt0FuvofZI9BXpX93Cr37CNbxm1m7UVVgedHsO4TNRi0v4f2havigR04grcBM7JfohikpPKVojqMkd4ThxMnLGpUAcLZDqvZ+p2pXWu4CzawlqUZcj0gr+iUTMg1EGlG6UF0jMKSH4YxwSSwIJmr0NG8q5N3DU8Efm3iDSNYJ1Aiy3ikxBwQtL52oSNhKGQvHGwmitavV/aYtUKAIeWFLV6s/9SpvKHGTmhQVbuRpKQYO+5eNo9RqtawwqxMYS3xwPO8ZeO9wNdu51x3uqJVCanQs8gU2CcDV0AVcyv4PQFni0ASJUEIRmEVHW/Yde91Wo6ShwFe0mld0enRSdSNwqPd0VRrrEs92sBcF0ftS8PYCwEHcl48vih9W/Y9z+CcA4P5F/zsQALydZipnFyGIm7MWAEgYAAAE/nicyli84/0Lb6g5+DxGs7DXLGkjzseW0YFTG1ryZ4gC3cKSO2/eTOYhWHrKhgcsCQ/ABRo8rDrZhn2rocLVkcN+HTjmYaJynegs6owMeD2POCf9a5/tBTibg6nNzGvk4ziPcVy7F6fm7cchJZcPlhFypEY15TF01RAluIV2Vn0evnBMFrwGIa8PXd6jFr+kpiZUOUMw+iZb/h/pGGn8aaMwUx/wvmeMnDdaS2qMLlLUvhThRiyuZNpXPUOYNghR5sCrB/GYyUM4tEBS3CfGMIN0dbvxMUbjNPZtWHT2Is/fKNt5dE7jWg/c+guW5gC3EFU3Ed1wTN1FaNnYN1WYxgZmCuBnG4ay6mYHJtmNlo14AbMLxUBzmQ1N/+i/IR3pmMYSDMlBm05ccg8Pz0GDywCTT1O5wG6h7vq6N/dJIposBrKMINDALhaEJxhh0xYthGaUJs5YR7imeMc0X4ZoDsSE+GEDSFouLeA6tdwlT6bsWbzuxkfjAMLU4DX+FjDBMUvJ+lrM8MPa98iqhzIvsB9eiCtCPJYizG3ivDyxHObXSsAStfYtwSLw7/KSuu7VJNJQP5gJpzlavE0wIOBKYWNMRcsFeOc5ytt6m1GELwDoBhRwbh4N3UlFm8lyCh0uFCgnBtCe+2JEcZvUiaWQqRoKCKBZUIwpmUGqDkb+up88fJGawUoD7VkQRiwSEMZoxiWMczc2n5DDDEbehkkSzUdqclEso1zJ3Cb8EiwgjAHfjDAONPU8YmYKMY71h4VJ4HIPM4GiCFPAIwyzgKYHdD+tsKuzjzNjyoBpMYtT5KRxQ1AYMCeErNak+aShZp7GhrvWYeTQ2DiFFAxLSy4lXRs15iPW6lErGFs2TysbAX/MDZGzFrg4SDlujphWGwrTFiPFB3PBCGMlP2/UTxs0b3LYnzNlQjUxzTABStq8BXgXTcLpoCI/rLqI9hAqJStw9v0gnx+1VND8efXCknWPRMHyTKyZz7tBQkF+LCh469nwkWKetBkbdpShnve1VJsyk+6BS8gqzM81Lk5eMsho1i3NM+aMGaOMjZR7/wtMk9kNE1oYrLvKN1fxLkSzAEDiSjC4JMNxs5ywnZSFTGqfycz2pKuusWLNhq3rbrjpVtcOX31Hc4Buu2Oul+1wxFFOvnPu9GFz9z0wz2vcuPOg8pWnAGBiZRtMm3KlQGEzIr4SYhaV5FyXCl9x0uuWWbYSHJZLhegq4psyZ1Xemk022+gq69wk3ncSFJUckKRiq+0K5XcqcU/fOG9qGIhETGjVdvh2TKfzikLXD/96NWYSCrEQjdiIgzSQJtJCXLXlqSNfXfXU10BDjTSm0aAhw+nTVAF4zBQqQpsWUwL1CH8Tq9ZhMw0kHu+I4TruBD/1OKbp5+PjUV1OOuW0M2rVadaCgWaOpdgmZUqVWx9zJUz3hQ2aMCNlo72xQFOPXmcJiZjZpcZMgVhCRaaV1tpoq532OijXUYVOOrOVv9M99sITT71Mk/TEJtDsNfMjyyO0rcZNzgxNFvIJym7bj5tByE7YsLJGGtN948n4JO39deLfcOpJ1B22H/me2XWPEaXuwrXiiUw7py0xXbfVcp4Dd9lqNX4GX8JV/HK8hM8Hbr/VtMCff9uqPAj/eOBBgPhXAfhUAB54iH8SQPgqAA8C8GlctqIZdf7tB/ugvQPmBNgnnZBB2RfelRw647J4HZ2EBQrkixUbJZ+zl0y8JPx47iJosXITogHI7Fhsp/0HZLlrzalB2uq1x/hUnJwE//bbnkGAtutWk8MzJ8GNW+4wM3HpX1UTJlnAhnU7LJ77V1WcBu3RAIhis9A7cZMEiFsA",
}


if __name__ == "__main__":
    main()
