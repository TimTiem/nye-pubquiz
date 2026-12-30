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
"""
import argparse
import base64
import copy
import difflib
import functools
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
            "settings": keep.get("settings") or {"seconds": 30, "auto": False, "url": "", "sound": True}}


def steps():
    out = [("lobby",)]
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
    q, given = question_at(r, i), G["answers"].get(qkey(r, i), {})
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
    res.update({t: ok for t, ok in G["marks"].get(qkey(r, i), {}).items() if t in res})
    return res


def totals(upto):
    """Points per team, counting only answers already shown on screen."""
    pts = {t: d["adj"] for t, d in G["teams"].items()}
    for s in steps()[:upto + 1]:
        if s[0] == "reveal" and s[1] != "tb":
            worth = question_at(s[1], s[2])["points"]
            for t, ok in correct(s[1], s[2]).items():
                pts[t] += worth if ok else 0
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
             "rank": rank[t], "prev": prev[t], "crown": bool(crown.get(t))}
            for t, d in G["teams"].items()]
    return rows if s[0] == "lobby" else sorted(rows, key=lambda x: (x["rank"], x["name"].casefold()))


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


def enter(step):
    G["step"] = step
    s = here()
    G.update(locked=False, paused=False, hurried=False, left=None, deadline=None, autoAt=None, secs=0)
    if s[0] == "q":
        secs = question_at(s[1], s[2])["seconds"]
        secs = G["settings"]["seconds"] if secs is None else secs
        G["secs"] = secs
        G["deadline"] = time.time() + secs if secs else None
    plan_auto()
    bump()


def plan_auto():
    """Autopilot runs a round by itself and always stops at the scoreboard."""
    s = here()
    G["autoAt"] = None
    if G["settings"]["auto"]:
        wait = {"intro": 8, "reveal": 9}.get(s[0]) or (3 if s[0] == "q" and G["locked"] else None)
        G["autoAt"] = time.time() + wait if wait else None


def lock_answers():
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
                    given = G["answers"].get(qkey(s[1], s[2]), {})
                    need = tied_leaders() if s[1] == "tb" else list(G["teams"])
                    if G["settings"]["auto"] and not G["hurried"] and need and all(t in given for t in need):
                        G["hurried"] = True
                        G["deadline"] = min(G["deadline"] or now + 5, now + 5)
                        bump()
                    if G["deadline"] and now >= G["deadline"] + GRACE:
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


def shared():
    """Everything the screens have in common. Worked out once per change, however many phones ask."""
    if CACHE["v"] == VERSION:
        return CACHE["base"]
    s = here()
    rounds = G["quiz"]["rounds"]
    out = {"v": "%s.%d" % (BOOT, VERSION), "phase": s[0], "step": G["step"],
           "title": G["quiz"]["title"], "rounds": len(rounds), "teams": standings(),
           "paused": G["paused"], "left": G["left"]}
    if len(s) > 1:
        r = s[1]
        out["round"] = r
        out["roundName"] = "Tie-break" if r == "tb" else rounds[r]["name"]
        out["note"] = "" if r == "tb" else rounds[r]["note"]
        out["count"] = 1 if r == "tb" else len(rounds[r]["questions"])
    if s[0] == "intro":
        pts = {q["points"] for q in rounds[s[1]]["questions"]}
        out["points"] = pts.pop() if len(pts) == 1 else None
    marks = {}
    if s[0] in ("q", "reveal"):
        q, key = question_at(s[1], s[2]), qkey(s[1], s[2])
        given = G["answers"].get(key, {})
        out.update(index=s[2], qkey=key, playing=tied_leaders() if s[1] == "tb" else None,
                   q={"text": q["q"], "kind": q["kind"], "points": q["points"],
                      "options": q.get("options"), "unit": q.get("unit", "")})
        if s[0] == "q":
            out.update(deadline=G["deadline"], secs=G["secs"], locked=G["locked"], hurried=G["hurried"])
            for t in out["teams"]:
                t["in"] = t["id"] in given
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
    out.update(settings=G["settings"], url=join_url(), addrs=ADDRS, port=PORT, hosted=HOSTED,
               next=all_steps[G["step"] + 1][0] if G["step"] + 1 < len(all_steps) else None,
               lastScores=s[0] == "scores" and G["step"] == last_scores(), autoAt=G["autoAt"],
               dummy=G["quiz"].get("dummy", False), questions=sum(len(r["questions"]) for r in G["quiz"]["rounds"]))
    if HOSTED:
        out.update(boot=BOOT, blank=WIPED["blank"] and not WIPED["touched"], restored=WIPED["restored"],
                   backup={k: v for k, v in G.items() if k != "key"})
    return out


def resume(old):
    """Pick a saved game up where it stopped. A running question restarts its clock, paused."""
    G["teams"] = old["teams"]
    if old.get("step"):
        G.update({k: old[k] for k in ("quiz", "step", "tb", "answers", "marks", "locked")})
        G.update(deadline=None, left=None, paused=False, autoAt=None, hurried=False)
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
    given[team] = v
    bump()
    save()          # on disk before the phone hears "answer in"
    return {"ok": True}


def restore(d):
    """The web host restarted and forgot everything: the big screen hands the game back."""
    at, old = float(d.get("at") or 0), d.get("game")
    if not HOSTED or not WIPED["blank"] or WIPED["touched"] or at <= WIPED["restored"] or not isinstance(old, dict):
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
            enter(G["step"] - 1)
    elif cmd == "pause":
        if G["paused"]:
            G["paused"] = False
            if G["left"] is not None:
                G["deadline"], G["left"] = time.time() + G["left"], None
            if G["autoAt"]:
                G["autoAt"] = time.time() + 4
        else:
            G["paused"] = True
            if s[0] == "q" and G["deadline"] and not G["locked"]:
                G["left"], G["deadline"] = max(1, G["deadline"] - time.time()), None
        bump()
    elif cmd == "more":
        if s[0] == "q":
            G["hurried"] = True
            if G["locked"]:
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
    elif cmd == "remove":
        G["teams"].pop(d.get("team"), None)
        for book in (G["answers"], G["marks"]):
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
        teams = {} if d.get("clear") else {t: dict(x, adj=0) for t, x in G["teams"].items()}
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
            self.send_header("Content-Type", kind + ("; charset=utf-8" if "font" not in kind else ""))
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
        if u.path == "/api/ping":
            return self.send({"app": "pubquiz"})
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


COMMON_CSS = r'''@font-face{font-family:Jost;font-weight:400 700;src:url(/font/jost) format("woff2");font-display:swap}
:root{--night:#14215e;--lift:#25357f;--ink:#0b1440;--paper:#fff;--mist:#e6eafa;--soft:#b7c1ea;--gold:#ffcf4a;--line:#ffffff2e;color-scheme:light}
*{box-sizing:border-box;min-width:0}
[hidden]{display:none!important}
body{margin:0;background:var(--night);color:var(--paper);font:500 1rem/1.4 Jost,"Avenir Next",Futura,system-ui,sans-serif;-webkit-text-size-adjust:100%}
h1,h2,h3,.big{font-weight:600;line-height:1.08;letter-spacing:-.01em;margin:0;text-wrap:balance;overflow-wrap:anywhere}
p,ul,ol{margin:0;padding:0;list-style:none}
b{font-weight:700}
button,input,select{font:inherit;color:inherit;border-radius:.6rem}
button{border:0;cursor:pointer;touch-action:manipulation;-webkit-tap-highlight-color:transparent}
button:disabled{opacity:.45;cursor:default}
:focus-visible{outline:3px solid var(--gold);outline-offset:3px}
.dial{display:block;width:100%;height:auto}
.dial text{font-weight:600;text-anchor:middle;dominant-baseline:central}
@media (prefers-reduced-motion:reduce){*,*::before,*::after{animation:none!important;transition:none!important}}'''

COMMON_JS = r'''const $=i=>document.getElementById(i);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const letter=i=>'ABCDEF'[i];
const plural=(n,w)=>n+' '+w+(n===1?'':'s');
const num=n=>Number.isInteger(n)?String(n):String(+n.toFixed(2));
const nth=n=>n+(n%100>10&&n%100<14?'th':['th','st','nd','rd'][n%10]||'th');
let S=null,offset=0;
const now=()=>Date.now()/1000+offset;

/* A clock face. As a timer, the hand sweeps towards 12 and the gold part is the time left. */
const at=(a,r)=>{const t=(a-90)*Math.PI/180;return (100+r*Math.cos(t)).toFixed(2)+' '+(100+r*Math.sin(t)).toFixed(2)};
const wedge=(a,b,r)=>b-a>=359.9?`M100 ${100-r}A${r} ${r} 0 1 1 99.99 ${100-r}Z`:`M100 100L${at(a,r)}A${r} ${r} 0 ${b-a>180?1:0} 1 ${at(b,r)}Z`;
const ticks=(r1,r2)=>Array.from({length:12},(_,i)=>`<path d="M${at(i*30,i?r1:r1-5)}L${at(i*30,r2)}" stroke="#0b1440" stroke-width="${i?3:7}" stroke-linecap="round"/>`).join('');
const dial=cls=>`<svg class="dial ${cls||''}" viewBox="0 0 200 200" role="img" aria-label="Time left"><circle cx="100" cy="100" r="99" fill="#fff"/><path class="w" fill="#ffcf4a"/>${ticks(84,92)}<path class="h" stroke="#0b1440" stroke-width="7" stroke-linecap="round"/><circle cx="100" cy="100" r="36" fill="#0b1440"/><text class="n" x="100" y="99" font-size="34" fill="#fff"></text></svg>`;
function setDial(el,left,total,text){
  if(!el)return;
  const f=total?Math.max(0,Math.min(1,left/total)):0,a=360*(1-f);
  el.querySelector('.w').setAttribute('d',f>0?wedge(a,360,78):'M0 0');
  el.querySelector('.h').setAttribute('d',`M100 100L${at(a,74)}`);
  const n=el.querySelector('.n');if(n.textContent!==text)n.textContent=text;
}
const hourClock=h=>`<svg class="dial" viewBox="0 0 200 200" aria-hidden="true"><circle cx="100" cy="100" r="99" fill="#fff"/><path d="${wedge(h%12*30,360,78)}" fill="#ffcf4a"/>${ticks(84,92)}<path d="M100 100L${at(h%12*30,52)}" stroke="#0b1440" stroke-width="11" stroke-linecap="round"/><path d="M100 100L100 24" stroke="#0b1440" stroke-width="6" stroke-linecap="round"/><circle cx="100" cy="100" r="9" fill="#0b1440"/></svg>`;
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
<meta name="theme-color" content="#14215e"><title>Pub quiz</title>
<style>
/*COMMON_CSS*/
html,body{height:100%}
body{display:flex;flex-direction:column;min-height:100dvh;font-size:17px;padding:env(safe-area-inset-top) env(safe-area-inset-right) env(safe-area-inset-bottom) env(safe-area-inset-left)}
#top{display:flex;align-items:center;gap:12px;padding:12px 18px;border-bottom:1px solid var(--line)}
#top div{flex:1}#top b{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
#top span{font-size:14px;color:var(--soft)}
#top button{background:none;text-decoration:underline;padding:12px 0 12px 12px;font-size:14px;color:var(--soft)}
#link{background:var(--ink);text-align:center;padding:10px;font-weight:700}
main{flex:1;display:flex;flex-direction:column;gap:18px;padding:22px 18px 28px;width:100%;max-width:560px;margin:0 auto}
main.mid{justify-content:center}
h1{font-size:clamp(34px,10.5vw,50px)}h2{font-size:clamp(24px,6.8vw,31px);line-height:1.18}
.soft{color:var(--soft)}
form{display:grid;gap:12px}
label{font-weight:700}
input{width:100%;min-height:58px;padding:0 16px;border:0;background:var(--paper);color:var(--ink);font-size:20px;font-weight:700}
input::placeholder{color:#5c6796;font-weight:500}
.go{min-height:58px;background:var(--gold);color:var(--ink);font-weight:700;font-size:19px;padding:0 18px}
.plain{min-height:52px;background:var(--lift);font-weight:700;padding:8px 16px}
.stack{display:grid;gap:10px}
.err{background:var(--ink);border-radius:.6rem;padding:12px 14px}
.head{display:grid;grid-template-columns:1fr 84px;gap:14px;align-items:center}
.opts{display:grid;gap:12px}
.opt{display:grid;grid-template-columns:44px 1fr;align-items:center;gap:12px;width:100%;min-height:66px;padding:10px 14px;background:var(--paper);color:var(--ink);text-align:left;font-weight:700;font-size:19px;line-height:1.25}
.opt i{font-style:normal;font-size:22px;text-align:center}
.opt.on{background:var(--gold)}
.opt:disabled{opacity:1}.opt:disabled:not(.on){background:var(--soft)}
.ours b{display:block;font-size:26px;line-height:1.25;overflow-wrap:anywhere}
.card .big{font-size:clamp(32px,9.5vw,44px);margin:2px 0 4px;overflow-wrap:anywhere}
.card+.card{color:var(--soft)}.card+.card.yes{background:var(--gold);color:var(--ink);border-radius:.6rem;padding:14px 18px}
.rank{display:flex;align-items:baseline;gap:14px}.rank .big{font-size:clamp(64px,22vw,96px);line-height:1}
.table li{display:grid;grid-template-columns:28px 1fr auto auto;gap:10px;align-items:baseline;padding:11px 0;font-size:19px;border-top:1px solid var(--line)}
.table li:first-child{border:0}.table li.me{color:var(--gold);font-weight:700}
.table .g{font-size:14px;opacity:.8}.table .t{font-weight:700;min-width:2ch;text-align:right}
.clock{width:min(52vw,210px);margin:0 auto}
</style></head><body>
<div id="top" hidden><div><b id="tname"></b><span id="tinfo"></span></div><button id="leave" type="button">Switch team</button></div>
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
  built='join';S=null;$('top').hidden=true;$('link').hidden=true;m.className='mid';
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
  $('top').hidden=false;$('tname').textContent=t.name;store.set('name',t.name||'');
  $('tinfo').textContent=(S.phase==='lobby'?'':num(t.total)+' pts, '+nth(t.rank)+' · ')+plural(Math.max(1,t.phones),'phone');
  $('leave').hidden=S.phase==='q'&&!S.locked;
  if(built!==key){built=key;picked=null;sentDraft='';m.innerHTML='';m.className='';(screens[S.phase])(t);scrollTo(0,0)}
  if(S.phase==='q')patchQ();
  if(S.phase==='reveal')reveal();
  if(S.phase==='scores'||S.phase==='final')table(t);
}
const screens={
  lobby(t){m.className='mid';m.innerHTML=`<div class="clock">${hourClock(11)}</div><h1>You’re in.</h1><p>Get your teammates to join with the same name: <b>${esc(t.name)}</b></p><p class="soft">The first question shows up here by itself.</p>`},
  intro(){m.className='mid';m.innerHTML=`<div class="clock">${hourClock(12-(S.rounds-1-S.round))}</div><div><p>Round ${S.round+1} of ${S.rounds}</p><h1>${esc(S.roundName)}</h1></div><p>${plural(S.count,'question')}${S.points!=null?', '+pts(S.points)+' each':''}.</p>${S.note?`<p class="soft">${esc(S.note)}</p>`:''}`},
  q(){
    const q=S.q,play=canPlay();
    m.innerHTML=`<div class="head"><p>${S.round==='tb'?'Tie-break':`Question ${S.index+1} of ${S.count}`}<br><span class="soft">${q.kind==='number'?'Closest wins':q.points?pts(q.points):''}</span></p>${dial()}</div><h2>${esc(q.text)}</h2><div id="ans" class="stack"></div><div id="say" class="stack" aria-live="polite"></div>`;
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
  const html=S.locked?`<div class="ours"><p>${done?'Time’s up. Your team said':'Time’s up. No answer from your team.'}</p>${done?`<b>${esc(a.text)}</b>`:''}</div>`
    :S.q.kind==='mc'?`<p class="soft">${done?'Answer in. Anyone in your team can still change it.':'One tap counts for the whole team.'}</p>`
    :done?`<div class="ours"><p>Team answer</p><b>${esc(a.text)}</b><p class="soft">Send again to change it.</p></div>`
    :'<p class="soft">One answer for the whole team.</p>';
  if($('say').dataset.h!==html){$('say').dataset.h=html;$('say').innerHTML=html}
}
function reveal(){
  const a=S.mine||{},play=canPlay(),ok=a.ok,html=`<p>${S.round==='tb'?'Tie-break':`Question ${S.index+1} of ${S.count}`}</p><h2>${esc(S.q.text)}</h2><div class="card"><p>Answer</p><div class="big">${esc(S.answer)}</div></div>`+
  (play?`<div class="card ${ok?'yes':''}"><p>${a.raw!=null?'Your team said':'Your team did not answer'}</p>${a.raw!=null?`<div class="big">${esc(a.text)}</div>`:''}<p><b>${S.round==='tb'?(ok?'Closest. You win.':'Not the closest.'):ok?'+'+pts(S.q.points):S.q.kind==='number'&&a.raw!=null?'Not the closest':'No points'}</b></p></div>`:'');
  if(m.dataset.h!==html||!m.firstChild){m.dataset.h=html;m.innerHTML=html}
}
function table(t){
  const fin=S.phase==='final',top=S.teams.filter(x=>x.rank===1),win=t.rank===1;
  m.innerHTML=(fin?`<div><p>Final result</p><h1>${win?(top.length>1?'Shared first place!':'You won!'):esc(top.map(x=>x.name).join(' & '))+(top.length>1?' win':' wins')}</h1></div>`:`<p>After round ${S.round+1} of ${S.rounds}</p>`)+
  `<div class="rank"><span class="big">${nth(t.rank)}</span><span><b>${pts(num(t.total)==='1'?1:+num(t.total))}</b>${fin?'':`<br><span class="soft">+${num(t.total-t.before)} this round</span>`}</span></div>
  <ul class="table">${S.teams.map(x=>`<li class="${x.id===S.you?'me':''}"><span>${x.rank}</span><span>${esc(x.name)}</span><span class="g">${fin?'':'+'+num(x.total-x.before)}</span><span class="t">${num(x.total)}</span></li>`).join('')}</ul>${fin?'<p>Happy New Year!</p>':'<p class="soft">Next round starts when the quizmaster is ready.</p>'}`;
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
<meta name="theme-color" content="#14215e"><title>Pub quiz, big screen</title>
<style>
/*COMMON_CSS*/
html{font-size:clamp(14px,.62vw + 1.02vh,34px)}
html,body{height:100%}
:root{--u:min(1vw,1.78vh)}
body{display:grid;grid-template-rows:auto minmax(0,1fr) auto;overflow:hidden}
#top{display:flex;align-items:center;gap:1.6rem;padding:1.2rem 2.6rem 0;min-height:5.6rem}
#top.bare{min-height:0;padding-bottom:0}#top>b,#where{font-size:1.25rem}#top>b:has(+#where:not(:empty)){display:none}#where{color:var(--soft);flex:1}#mid{font-weight:700}
#corner{display:flex;align-items:center;gap:.9rem;text-align:right;font-size:.88rem;line-height:1.35}
#corner .qr{width:5.2rem;height:5.2rem}
.qr{background:#fff;display:block}
#link{position:fixed;inset:0 0 auto;z-index:9;background:var(--ink);text-align:center;padding:.8rem;font-weight:700}
#stage{padding:2rem 2.6rem;overflow:hidden;position:relative}
#bar{display:flex;align-items:center;gap:.7rem;padding:.7rem 2.6rem 1rem;background:var(--night);transition:opacity .4s}
#bar button{min-height:2.9rem;padding:0 1.1rem;background:none;font-weight:600}#bar #bBack{margin-left:-1.1rem}
#bar .go,#panel .go{background:var(--gold);color:var(--ink)}
#bar .go{font-size:1.15rem;padding:0 1.6rem}
#say{flex:1;color:var(--soft)}#say.bad{color:var(--gold);font-weight:700}
.idle #bar button:not(.go){opacity:.35}

.lobby{height:100%;display:grid;grid-template-columns:min(46vw,calc(100vh - 13rem)) minmax(0,1fr);gap:3.4rem;align-items:center}
.face{position:relative;aspect-ratio:1;width:100%}
.face .qr{position:absolute;inset:22%;width:56%;height:56%}
.lobby h1{font-size:clamp(2.8rem,calc(6*var(--u)),6.6rem)}
.lobby .how{font-size:1.35rem;margin:1.1rem 0 .3rem;max-width:34ch}
.lobby .url{font-size:1.6rem;font-weight:700;overflow-wrap:anywhere}
.lobby .none{background:var(--ink);padding:1rem;border-radius:.6rem;font-size:1.2rem}
.chips{display:flex;flex-wrap:wrap;gap:.5rem 2.2rem}
.chips li{font-weight:600;font-size:1.45rem}
.chips li small{font-weight:500;font-size:1rem;color:var(--soft);margin-left:.5rem}
.q .chips li{color:#8795d0}.q .chips li.in{color:var(--gold)}
.lobby .chips{margin-top:2.2rem}.lobby .many{gap:.3rem 1.6rem;margin-top:1.4rem}.lobby .many li{font-size:1.15rem}.lobby .many small{font-size:.85rem}

.intro{height:100%;display:grid;grid-template-columns:min(40vw,calc(100vh - 14rem)) minmax(0,1fr);gap:4rem;align-items:center}
.intro h1{font-size:clamp(2.4rem,calc((7.4 - max(0,var(--n) - 24)*.09)*var(--u)),8rem)}.intro p{font-size:1.6rem}.intro .meta{margin-bottom:.8rem}.intro .soft{margin-top:1rem}
.soft{color:var(--soft)}

.q{height:100%;display:grid;grid-template:minmax(0,1fr) auto/minmax(0,1fr) min(24vw,38vh);gap:1.6rem 3rem}
.q .meta{font-size:1.25rem;margin-bottom:.8rem}
.qt{font-size:clamp(1.8rem,calc((5.2 - var(--long,0)*1.75)*var(--u)),6rem)}
.opts{display:grid;grid-template-columns:1fr 1fr;gap:1.6rem 2.4rem;margin-top:3rem}
.opts li{display:grid;grid-template-columns:3.4rem 1fr;align-items:baseline;font-size:clamp(1.55rem,calc(2.5rem - max(0,var(--n) - 18)*.05rem),2.5rem);font-weight:600;line-height:1.2}
.opts i{font-style:normal;color:var(--gold)}
.type{margin-top:2rem;font-size:1.6rem}
.q aside{align-self:center;text-align:center;font-size:1.3rem;font-weight:700}.q aside p{margin-top:1rem}
.q .chips{grid-column:1/-1}
.last .dial{animation:beat 1s infinite}@keyframes beat{0%{transform:scale(1.05)}40%{transform:none}}

.rev{height:100%;display:grid;grid-template-columns:minmax(0,1.05fr) minmax(0,1fr);gap:3rem;align-items:center}
.rev .meta{font-size:1.25rem;margin-bottom:.8rem}
.rev h1{font-size:clamp(1.5rem,calc((3 - var(--long,0)*.8)*var(--u)),3.5rem);font-weight:500;line-height:1.15}
.ans{margin-top:2.4rem;font-size:1.25rem;animation:show .5s .5s both}
.ans .big{font-size:clamp(2.2rem,calc((6.4 - max(0,var(--n) - 14)*.09)*var(--u)),7rem);color:var(--gold)}
@keyframes show{from{opacity:0}}
.marks{display:grid;align-content:center;max-height:100%}
.marks button{width:100%;display:grid;grid-template-columns:minmax(0,1.15fr) minmax(0,1fr) 2.2rem;gap:1rem;align-items:center;text-align:left;background:none;border-radius:0;border-top:1px solid var(--line);padding:0;color:var(--soft);height:min(4.6rem,calc((100vh - 17rem)/var(--n)));font-size:min(1.5rem,calc((100vh - 17rem)/var(--n)*.36));animation:show .4s 1.3s both}
.marks li:first-child button{border:0}
.marks b,.marks span{overflow:hidden;display:-webkit-box;-webkit-box-orient:vertical;-webkit-line-clamp:var(--lines,2);line-height:1.15;overflow-wrap:anywhere}
.marks .ok{color:var(--gold)}
.marks svg{width:1.8rem;height:1.8rem;fill:none;stroke:currentColor;stroke-width:4;stroke-linecap:round;stroke-linejoin:round}
.tip{font-size:1rem;color:var(--soft);margin-top:.9rem}
.still *{animation:none!important}

.score{height:100%;display:grid;grid-template-rows:auto minmax(0,1fr);gap:1.4rem}
.score h1{font-size:clamp(2.2rem,calc(4.4*var(--u)),4.8rem)}
.board{position:relative;--h:min(6.4rem,calc((100vh - 21rem)/var(--n)))}
.board li{position:absolute;left:0;right:0;height:calc(var(--h)*.87);display:grid;grid-template-columns:2rem minmax(0,1fr) 4rem 5rem;align-items:center;gap:1rem;transform:translateY(calc(var(--h)*var(--pos)));transition:transform 1.1s cubic-bezier(.5,0,.2,1);font-size:clamp(1rem,calc(var(--h)*.36),2.2rem)}
.board .pos{color:var(--soft)}
.board .lane{height:100%;position:relative;display:flex;align-items:center}
.board .fill{position:absolute;inset:18% 0 18% 36%;background:var(--paper);transform-origin:left;transform:scaleX(var(--w));transition:transform 1.4s cubic-bezier(.3,0,.2,1)}
.board .nm{width:34%;font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.board .lead .fill{background:var(--gold)}.board .lead .nm,.board .lead .tot{color:var(--gold)}
.board .plus{color:var(--soft);opacity:0;transition:opacity .4s;text-align:right}.board.go .plus{opacity:1}
.board .tot{font-weight:600;font-size:1.45em;text-align:right}

.final{height:100%;display:grid;grid-template-columns:minmax(0,1.5fr) minmax(0,1fr);gap:3rem;align-items:end}
.final.solo{grid-template-columns:minmax(0,1fr)}
.final h1{font-size:clamp(1.9rem,calc((6 - max(0,var(--n) - 24)*.06)*var(--u)),6.6rem);margin-bottom:2rem;animation:show .6s 3.4s both}
.pod{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:1rem;align-items:end;height:min(46vh,28rem)}
.pod div{background:var(--paper);color:var(--ink);padding:1.1rem .8rem;text-align:center;display:flex;flex-direction:column;gap:.2rem;transform-origin:bottom;animation:rise .7s both cubic-bezier(.2,.8,.3,1);overflow:hidden}
.pod .p1{height:100%;background:var(--gold);animation-delay:2.8s}.pod .p2{height:74%;animation-delay:1.6s}.pod .p3{height:54%;animation-delay:.5s}
.pod .big{font-size:clamp(2rem,3.4vw,3.8rem)}.pod b{font-size:1.4rem;line-height:1.2;overflow-wrap:anywhere}
@keyframes rise{from{transform:translateY(102%);opacity:0}}
.rest li{display:grid;grid-template-columns:2.6rem minmax(0,1fr) auto;gap:.8rem;padding:.6rem 0;font-size:1.4rem;border-top:1px solid var(--line)}.rest li:first-child{border:0}
#sky{position:fixed;inset:0;width:100%;height:100%;pointer-events:none;z-index:-1}

#panel{position:fixed;inset:0 0 0 auto;width:min(30rem,100vw);background:var(--paper);color:var(--ink);z-index:8;overflow-y:auto;padding:1.4rem 1.5rem 2rem;font-size:max(15px,1rem);box-shadow:0 0 0 100vmax #0b1440b3}
#panel h2{font-size:1.35rem;margin:1.5rem 0 .6rem}#panel h2:first-child{margin-top:0}
#panel button,#panel select,#panel input[type=text]{min-height:44px;padding:0 .8rem;background:var(--mist);border:0;font-weight:600}
#panel input[type=text],#panel select{width:100%}
#panel .t{display:grid;grid-template-columns:minmax(0,1fr) auto auto auto;gap:.4rem;margin-bottom:.4rem}
#panel .row{display:flex;gap:.5rem;flex-wrap:wrap;margin-top:.5rem}
#panel label{display:block;margin:.7rem 0 .3rem;font-weight:700}
#panel .chk{display:flex;gap:.6rem;align-items:flex-start;font-weight:500}#panel .chk input{width:22px;height:22px;flex:none;accent-color:var(--night);margin:0}
#panel .hint{font-size:.95rem;color:#4b5788}
#panel .qr{width:11rem;height:11rem;margin-top:.6rem}
#panel #x{position:sticky;top:0;float:right}

@media (max-width:760px){
  html{font-size:15px}body{overflow:auto;height:auto;min-height:100%}
  #top{min-height:0;flex-wrap:wrap;gap:.4rem 1rem;padding:1rem 1.2rem 0}#bar #bBack{margin:0}#corner{display:none}
  #stage{padding:1.2rem;overflow:visible}
  .lobby,.intro,.rev,.final,.q{grid-template:none;height:auto;gap:1.4rem}
  .lobby .face{width:min(78vw,340px);margin:auto}.intro>div:first-child{width:50vw;margin:auto}
  .q aside{width:44vw;margin:auto;order:-1}.opts{grid-template-columns:1fr}
  #top>b{display:none}#where{flex-basis:100%}
  .marks button{height:3.6rem;font-size:1rem}.board li{grid-template-columns:1.8rem minmax(0,1fr) 2.2rem 2.6rem;gap:.5rem;font-size:1rem}.board .nm{width:100%}.board .fill{inset:auto 0 0;height:4px}.board{height:calc(var(--h)*var(--n));--h:4rem}
  #bar{position:sticky;bottom:0;flex-wrap:wrap;padding:.7rem}#say{flex-basis:100%;order:-1}#say:empty{display:none}#bar .go{flex:1;min-height:3.6rem}
  .idle #bar button:not(.go){opacity:1}
}
</style></head><body>
<header id="top"><b id="title"></b><span id="where"></span><span id="mid"></span>
<div id="corner"><span>Phone died? Scan and type<br>your team name again<br><b id="curl"></b></span><span id="cqr"></span></div></header>
<div id="link" role="status" hidden>Connection to the quiz lost. Reconnecting…</div>
<main id="stage"></main>
<footer id="bar">
<button id="bBack" type="button">Back</button><button id="bPause" type="button">Pause</button><button id="bMore" type="button">+15 s</button>
<span id="say" aria-live="polite"></span>
<button id="bPanel" type="button">Teams and settings</button><button id="bNext" type="button" class="go">Start</button></footer>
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
  return `<svg class="qr" viewBox="0 0 ${n+2*b} ${n+2*b}" shape-rendering="crispEdges" role="img" aria-label="QR code to join"><path fill="#fff" d="M0 0h${n+2*b}v${n+2*b}H0z"/><path fill="#0b1440" d="${d}"/></svg>`;
}
const bare=u=>u.replace(/^https?:\/\//,'').replace(/\/$/,'');
const long=t=>Math.min(1.6,Math.max(0,(t.length-45)/70)).toFixed(2);
const pts=n=>plural(+num(n),'point');
const tick='<svg viewBox="0 0 24 24" aria-label="right"><path d="M4 13l5 5L20 6"/></svg>',cross='<svg viewBox="0 0 24 24" aria-label="wrong"><path d="M6 6l12 12M18 6L6 18"/></svg>';

/* ---------- sound: a tick in the last five seconds, a bell when time is up ---------- */
let ac=null,lastTick=99;
const wakeAudio=()=>{try{ac=ac||new (window.AudioContext||webkitAudioContext)();if(ac.state==='suspended')ac.resume()}catch(e){}};
addEventListener('pointerdown',wakeAudio);addEventListener('keydown',wakeAudio);
function beep(f,len,vol,type,when=0){
  if(!ac||ac.state!=='running'||!S.settings.sound)return;
  const t=ac.currentTime+when,o=ac.createOscillator(),g=ac.createGain();
  o.type=type||'sine';o.frequency.value=f;g.gain.setValueAtTime(vol,t);g.gain.exponentialRampToValueAtTime(.0001,t+len);
  o.connect(g).connect(ac.destination);o.start(t);o.stop(t+len);
}
const bell=()=>[523,1046,1390].forEach((f,i)=>beep(f,1.6-i*.4,.22-i*.05));
const cheer=()=>[392,523,659,784,1046].forEach((f,i)=>beep(f,.7,.16,'triangle',i*.11));

/* ---------- screens ---------- */
const face=u=>`<div class="face"><svg class="dial" viewBox="0 0 200 200" aria-hidden="true"><circle cx="100" cy="100" r="99" fill="#fff"/>${ticks(86,94)}</svg>${qr(u)}</div>`;
const screens={
  lobby(){stage.innerHTML=`<div class="lobby"><div id="lf"></div><div><h1>${esc(S.title)}</h1><p class="how">Scan with your phone and type your team name. Same name means same team.</p><p class="url" id="lu"></p><ul class="chips" id="chips"></ul></div></div>`},
  intro(){stage.innerHTML=`<div class="intro"><div>${hourClock(12-(S.rounds-1-S.round))}</div><div><p class="meta">Round ${S.round+1} of ${S.rounds}</p><h1 style="--n:${S.roundName.length}">${esc(S.roundName)}</h1><p style="margin-top:1.4rem">${plural(S.count,'question')}${S.points!=null?', '+pts(S.points)+' each':''}</p>${S.note?`<p class="soft">${esc(S.note)}</p>`:''}</div></div>`},
  q(){
    const q=S.q;lastTick=99;
    stage.innerHTML=`<div class="q"><div style="--long:${long(q.text)}"><p class="meta">${S.round==='tb'?'Tie-break':`Question ${S.index+1} of ${S.count}`}${q.points?', '+pts(q.points):''}</p><h1 class="qt">${esc(q.text)}</h1>${
      q.kind==='mc'?`<ol class="opts" style="--n:${Math.max(...q.options.map(o=>o.length))}">${q.options.map((o,i)=>`<li><i>${letter(i)}</i><span>${esc(o)}</span></li>`).join('')}</ol>`
      :`<p class="type">${q.kind==='number'?'Closest wins. Type a number on your phone'+(q.unit?', in '+esc(q.unit):'')+'.':'Type your answer on your phone.'}</p>`}</div>
      <aside id="side">${dial()}<p id="qs"></p></aside><ul class="chips" id="chips"></ul></div>`;
  },
  reveal(){stage.innerHTML=`<div class="rev" id="rev"><div style="--long:${long(S.q.text)}"><p class="meta">${S.round==='tb'?'Tie-break':`Answer ${S.index+1} of ${S.count}`}</p><h1>${esc(S.q.text)}</h1><div class="ans"><p>Answer${S.q.kind==='mc'?' '+letter(S.answerIndex):''}</p><div class="big" style="--n:${S.answer.length}">${esc(S.answer)}</div></div></div><ul class="marks" id="marks"></ul></div>`;
    setTimeout(()=>{if($('rev'))$('rev').classList.add('still')},2200)},
  scores(){
    const T=S.teams,b4=[...T].sort((a,b)=>a.prev-b.prev||a.name.localeCompare(b.name)),max=Math.max(1,...T.map(t=>Math.max(t.total,t.before)));
    stage.innerHTML=`<div class="score"><h1>${S.lastScores?'After the last round':`After round ${S.round+1} of ${S.rounds}`}</h1><ul class="board" id="board" style="--n:${T.length}">${T.map(t=>`<li data-t="${t.id}" style="--pos:${b4.indexOf(t)};--w:${Math.max(0,t.before)/max}"><span class="pos">${t.prev}</span><div class="lane"><div class="fill"></div><span class="nm">${esc(t.name)}</span></div><span class="plus">+${num(t.total-t.before)}</span><span class="tot">${num(t.before)}</span></li>`).join('')}</ul></div>`;
    const step=S.step;
    setTimeout(()=>{if(S.step===step&&$('board'))settle(true)},1300);
  },
  final(){
    const T=S.teams,top=T.filter(t=>t.rank===1),pod=[T[1],T[0],T[2]],rest=T.slice(3);
    stage.innerHTML=`<div class="final ${rest.length?'':'solo'}"><div><h1 style="--n:${top.map(t=>t.name).join(' & ').length}">${esc(top.map(t=>t.name).join(' & '))} ${top.length>1?'win':'wins'}!</h1><div class="pod">${pod.map((t,i)=>t?`<div class="p${[2,1,3][i]}"><span class="big">${nth(t.rank)}</span><b>${esc(t.name)}</b><span>${pts(t.total)}${t.crown?', won the tie-break':''}</span></div>`:'<span></span>').join('')}</div></div>${rest.length?`<ul class="rest">${rest.map(t=>`<li><b>${t.rank}</b><span>${esc(t.name)}</span><b>${num(t.total)}</b></li>`).join('')}</ul>`:''}</div>`;
    const step=S.step;setTimeout(()=>{if(S.step===step){fireworks();cheer()}},3400);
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
const patch={
  lobby(){
    if($('lf').dataset.u!==S.url){$('lf').dataset.u=S.url;$('lf').innerHTML=S.url?face(S.url):'<p class="none">This laptop has no Wi-Fi address yet. Connect it to the same Wi-Fi as the phones, or turn off the VPN. The code appears by itself.</p>';$('lu').textContent=S.url?bare(S.url):''}
    $('chips').classList.toggle('many',S.teams.length>8);
    list($('chips'),t=>`<li>${esc(t.name)}<small>${plural(t.phones,'phone')}</small></li>`);
  },
  q(){
    const P=S.teams.filter(t=>!S.playing||S.playing.includes(t.id)),n=P.filter(t=>t.in).length;
    list($('chips'),t=>`<li class="${t.in?'in':''}">${esc(t.name)}</li>`,P);
    $('qs').textContent=S.locked?'Time’s up':S.paused?'Paused':n===P.length&&n?'Everyone’s in':n+' of '+plural(P.length,'team')+' in';
  },
  reveal(){
    const T=S.teams.filter(t=>t.ok!=null);$('marks').style.setProperty('--n',T.length+.6);$('marks').style.setProperty('--lines',T.length>8?1:2);
    const html=T.map(t=>`<li><button type="button" class="${t.ok?'ok':''}" title="Click to change this mark"><b>${esc(t.name)}</b><span>${t.given==null?'No answer':esc(t.given)}</span>${t.ok?tick:cross}</button></li>`).join('')+'<li class="tip">Disagree? Click a team to change its mark.</li>';
    if($('marks').dataset.h!==html){$('marks').dataset.h=html;$('marks').innerHTML=html;
      [...$('marks').querySelectorAll('button')].forEach((b,i)=>b.onclick=()=>cmd('mark',{q:S.qkey,team:T[i].id,ok:!T[i].ok}))}
  },
  scores(){
    if($('board').classList.contains('go')){if($('board').children.length!==S.teams.length){built='';render()}else settle()}
  }
};
function list(el,f,T=S.teams){const h=T.map(f).join('');if(el.dataset.h!==h){el.dataset.h=h;el.innerHTML=h}}
function render(){
  const key=S.step+S.phase+(S.qkey||''),wasLocked=built===key&&stage.dataset.locked==='1';
  $('title').textContent=S.phase==='lobby'?'':S.title;document.title=S.title;
  $('where').textContent=S.phase==='lobby'||S.phase==='intro'||S.phase==='final'?'':S.round==='tb'?'Tie-break':`Round ${S.round+1} of ${S.rounds}: ${S.roundName}`;
  if(qrFor!==S.url){qrFor=S.url;$('cqr').innerHTML=qr(S.url);$('curl').textContent=bare(S.url)}
  $('corner').hidden=S.phase==='lobby'||S.phase==='final'||!S.url;$('top').classList.toggle('bare',S.phase==='lobby');
  if(built!==key){built=key;$('sky')&&$('sky').remove();screens[S.phase]()}
  (patch[S.phase]||(()=>{}))();
  if(S.phase==='q'&&S.locked&&!wasLocked)bell();
  stage.dataset.locked=S.locked?'1':'';
  const inQ=S.phase==='q',open=inQ&&!S.locked;
  $('bNext').textContent=S.phase==='lobby'?'Start the quiz':S.phase==='final'?'Done':S.phase==='intro'?'First question':open?'Lock answers'
    :S.next==='q'?(S.round==='tb'||S.phase==='scores'?'Tie-break':'Next question'):S.next==='reveal'?(inQ?'Show the answers':'Next answer'):S.next==='scores'?'Show the scores':S.next==='intro'?`Start round ${S.round+2}`:'Show the winner';
  $('bNext').disabled=S.phase==='final'||(S.phase==='lobby'&&!S.teams.length);
  $('bBack').disabled=S.step===0;
  $('bPause').hidden=!(open||S.autoAt);$('bPause').textContent=S.paused?'Resume':'Pause';
  $('bMore').hidden=!inQ;$('bMore').textContent=S.locked?'Reopen, 15 s':'+15 s';
  if(!$('panel').hidden)teamsPanel();
}

/* ---------- fireworks: the twelve strokes of the clock fly out, a few times, behind the text ---------- */
function fireworks(){
  if(matchMedia('(prefers-reduced-motion:reduce),(max-width:760px)').matches)return;
  const c=document.createElement('canvas');c.id='sky';document.body.append(c);
  const x=c.getContext('2d'),d=devicePixelRatio||1,W=c.width=innerWidth*d,H=c.height=innerHeight*d;
  const shots=[[.8,.36,.27,0],[.62,.2,.15,.9],[.93,.44,.14,1.5],[.69,.36,.17,2.4],[.86,.28,.27,3.3]],t0=performance.now();
  const out=t=>1-(1-Math.max(0,Math.min(1,t)))**3;
  x.lineCap='round';
  (function f(){
    if(!c.isConnected)return;const now=(performance.now()-t0)/1000;x.clearRect(0,0,W,H);
    shots.forEach(([px,py,size,start])=>{
      const t=(now-start)/1.9;if(t<=0||t>=1)return;
      for(let i=0;i<24;i++){
        const R=size*H*(i%2?.62:1),a=i*Math.PI/12,r1=R*out(t*1.25-.25),r2=R*out(t*1.25),w=size*H*.045*(1-t);if(r2-r1<w)continue;
        x.strokeStyle=i%2?'#fff':'#ffcf4a';x.lineWidth=w;
        x.beginPath();x.moveTo(px*W+Math.sin(a)*r1,py*H-Math.cos(a)*r1);x.lineTo(px*W+Math.sin(a)*r2,py*H-Math.cos(a)*r2);x.stroke();
      }
    });
    if(now<5.4)requestAnimationFrame(f);else c.remove();
  })();
}

/* ---------- teams and settings ---------- */
function openPanel(){
  const s=S.settings,p=$('panel');p.hidden=false;
  p.innerHTML=`<button id="x" type="button">Close</button><h2>Teams</h2><div id="pt"></div><p class="hint">Edit a name and press Enter to rename. + and − correct a score.</p>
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
const closePanel=()=>{$('panel').hidden=true;$('panel').innerHTML=''};
function sure(b,f){const t=b.textContent;let on=0;b.onclick=()=>{if(on){clearTimeout(on);on=0;b.textContent=t;f()}else{b.textContent='Sure? Press again';on=setTimeout(()=>{on=0;b.textContent=t},4000)}}}
function teamsPanel(){
  const el=$('pt');if(!el||(el.contains(document.activeElement)&&document.activeElement.tagName==='INPUT'))return;
  const T=S.teams,h=JSON.stringify(T.map(t=>[t.id,t.name,t.total]));if(el.dataset.h===h)return;el.dataset.h=h;
  el.innerHTML=T.length?T.map(t=>`<div class="t"><input type="text" maxlength="28" value="${esc(t.name)}" aria-label="Team name"><button type="button" aria-label="Minus one point">−</button><button type="button" aria-label="Plus one point">+</button><button type="button">Remove</button><span class="hint">${pts(t.total)}</span></div>`).join(''):'<p>No teams yet.</p>';
  [...el.querySelectorAll('.t')].forEach((r,i)=>{const t=T[i].id,b=r.querySelectorAll('button'),n=r.querySelector('input');
    n.onkeydown=e=>{if(e.key==='Enter')n.blur()};n.onchange=()=>cmd('rename',{team:t,name:n.value});
    b[0].onclick=()=>cmd('adjust',{team:t,by:-1});b[1].onclick=()=>cmd('adjust',{team:t,by:1});sure(b[2],()=>cmd('remove',{team:t}))});
}

/* ---------- controls ---------- */
const next=()=>{if(S&&!$('bNext').disabled)cmd('next',{step:S.step})},back=()=>{if(S)cmd('back',{step:S.step})};
$('bNext').onclick=e=>{e.currentTarget.blur();next()};$('bBack').onclick=e=>{e.currentTarget.blur();back()};$('bPause').onclick=()=>cmd('pause');$('bMore').onclick=()=>cmd('more');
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
input{background:#fff;color:var(--ink)}button{background:var(--gold);color:var(--ink)}a{color:#fff}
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

# Font: Jost (SIL Open Font License)
FONTS = {
    "jost": "d09GMgABAAAAAGfQABQAAAAA3iAAAGdhAAEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGhYbiTwcVD9IVkFShj4GYD9TVEFUgTgnLgCEbi9+EQgKgaAo+y4Lg1IAMIHlWAE2AiQDhyAEIAWIfAeFNQwHG3XIFUw39cXcDvjk8d+GRlGWZnUkwpStYmT/f09Ohgz0wTZVrQc5IGciqGpMJBYWwqQJQduuMTLXGkYmap0IXDtojLMj7WrIiYDIortpDRsXEs0qlJohQZAsU+1zQrxI2qgi9U2TudR/mtHx/djfS2Lhr4fEagl66N9a6i51X7Uu9hsU78aav8YZ4E5iiPQJT+Rf/52qvj13wAcr/NqNwAjMHMldf2bBCEBkon/Cqf47kuSTZNmyAk5S12UcUDrC7BOxpCTdPgK1Q84g65YC2YllOMs6STdEc9Y0hGIBCgkJUaKyUaIkIclGbJEgwTQE0aN15Lzt0avYSfW/9NToGW2P+rUnXHtUDM5LRanNP22rGWAEBgRjDDbGSlY3udBbcRUjAgN3xahkK4sN3O654N4ep5uzYX2DAXgefu3Xheg+kRLxTKalf3iDtUBoYrLrFZ0PndYPtnEcpThx2OJs1tntvt6TfffyyzXfe8+/1fzSCtaVWrfUbC5uuGAb2aYYARYCUVQYECOJkWAMDGABPsqpzWi1K7EhUi2lwCQfvu/1vsdnVafMgbJTdsJGuYnjlJj55/+Pfvvc17D8D1yYSCts+cTNIIFMQmnmcSRpPnxu1htRZcQy0FTwkh/S35RUQjNJaZAPNLSTSiowTKjO+HEPZ5PDdc921ZPJGCvG+O7//zrtf1OE0BHiqBxVxEEgQMIgwDIYF9kYF5w+pfu29kppmOS9/n2/X+lfpdTb6lRnlm/x3DyP03ESEnNlV/MAs69PpVSIHMLhh1IftOAc8QBDIWL08ccwFtx+R1I7Ndr85EIZVtxn9nKq9C7N2wJgTebed1oap2nf09gLiF97d1kAlDRO1FZlp5sjXop/k78S4ALB4Noi08mBEEkNKl30RXc7820n4n9fNqvrfyUhEvUoomibGlvsDBGfsdkm7pJajHH2uu7462eiSlciqQKURUErKbnEqT8FaiUluoeCBAqEPK02Tmac0Tj/KTQ9CeNSJmLpsWutv+/huueOOc3xvObmD8fbnte+9k7LmyfUUqqq7RCKwapWFkipF+FuohiETavKRUhOZb6QkS5QIWvuXED/uhA0/Gqx1X/GZjxCsL+HtY22rn5kTd8HxjtfXOucpU4tImCIISThjsAw9V82v3c5YO3EPDu/NSy7lxOxDgJQBDIKEsZx/IUAeVZTQG1Juy+Bd2Ch4oAHBaCsyDugNOOAtZftLAXvkJGSW329stt7eRh8ijhN4mZQGO7+2O+pW2ClZ/x5ndijgwHBnHTpdBSPxP6SW4pHfPwSvEEmM4JAwn/HjHrycPomVAHP8xkmvQNYHQRAC/4iJTWhbhbBfD+ZkE6Ig5D4IqVoFWBnRkeV4sEszDCAnwB6x8FC+PTc6nusjIOAKriB53mL6FEj8PxtTP+dnLdG/JJ3++iEMi4GE6DU7haowEmMfVQYVuBJZRNMPDkNAt3fqYzscE5hXPhF8lQowQzFcnlrYEG+WhT7Q6dy/qqYGaBGvUAdQSF6KITa74gIpxniXDbjXXFVgj6z2J8uKNEfVIXGJjEUoJhYr6UHxDA+otBxxbAejKFTEp1CEruA+exGInsxnzOIpt/GcA4Qw7n78VwsEMyKwIgAIx7Xl4LGC0jBvAyg8XLAvAI0XkkWo2LsCjF5E0w2b1aKydvA5j2g8V4T5n3qIczSiGlFKhF+7yzGEGDwT3JYtzHcDiTwGGKZv40Fs40DlsE1dWEJHiRg8IBiHMlMIJFljOWMRbEOxIAmaYIkRtSSmMgTi+IiDpiLQeeyCTeUZ415NpYsSNaID8qjEQeUrkbCihQzsizeLshUAIEHPKVzgwxlEOYgwGY/mNxALn+UQYZikAvKVoQo9VD0Bl1u5TfSitnHXmZKY8BKrz7Y4On7lQmY7MTIanBw9qMUoNFMPr1s4WTazPj2KhIKpZLxSdRxtGptUVAfStOElbR46eka/Ka02iQ6inFUSXGnTPVv20lFAJlf8FjoR1h0OLgcbUL7rgUiqSlLQjAJ9x7JYisnAqvhrrjkkfEe86ZE2z6u/ChdwxMCziExcKZwENsXjrATvbw2u/F7Y4t9USqEqZ4z0MQFCLnMciHGNZ3aVyxJZy6AbpkZQJZYYIjNjABcDXiE2owkgkQgLuUNiW39QTHbCyqD9vjCh0dQqSCkaL5QIMGYSnAMVMGox67+WCMcjSrP9BOvKDUCmqTMQiFKruJMaMBS7whoargB/y0w6DiE3DdZp/+s5T/p3X1PHpvdBtzJjriDb41mnsaKsGRduFEBEKHtLHwMCJqEP4MeHT7Gve9gI0Tk3z3uEvY5EL9u4tQEZaVyoHLC1f/vPeKBvR444sHFHc+/z3MuN7934lN/EnP4w5+7zlNe5XXe5Blv8S6/kBQPs4IunXj1o5IuMcmS3DyVowc3tX2Hc9CEVpmUFcQfu43/sauNnbf//q9X/f2SxgWTf298+MmLn9cez6/69/XT6FLXRRwAiAHMXGLmqFv258POFlV15sy480i22MFbI245l9PAZx1nSepoG1QelOhQay4apqdqCSC23p1a9sSscBw1APu0bAVy+72eA6HUGdqhpf83Dpyr/ygA595g12d1HYgBjQU3wAAtsogw1OEjlyvLDL75WrWMcj4eOjEtl3hZitTpohRJx6tA7mWOW6u9zIBrU0mVSya1Qa0af7UvK+jOpSXvyypuIFtbz0YDqL0XgASnIoXwv16/fNd6bqYRCIrPVUH8yjmnGk8ffJONUQ52gNJitERCd9Vo3fVH1go6NB5AiW10ljMYX8HyHzSvRedxicsObOkkOo3OpHPperr96DvF48x0ZsZTJUCJOoje9uTlB6gGxD14Q8+kU9bWZd6cFrD9txTxg/5vzZme7Kj/av9VP1QACD78vrjmYu+H9R+6f7utLJ4fY3OPBYBtvJZbi5xXIA15kW9K4S8O2OuF3W74n+12OO2uj21xxhXnnPfYUcd9WU8O5JjYFDWXTAa81ig6S5M17eITEGoQf7YKSioa21y1yztb/MXIJoBEkHBdZlkUJBrJ9RzZ5efIJZNXu8WrH03Fyux23R4EFH/10s9+8atv3XTeJQud9NSMy8656pD11vvTj/Y74KJ16p2ywUabKNvg/2JhUOAMGBxK0qQjyEREokXHxMLGwXWEjoSUDERNr4uvHGYWYv4qBAoWIlSYaDFixamUIk26DJmkHui10CL55EpUK/W7fgcdctRhRxwDA1ShQHgS4HmpGTKRrXQNUUAiH9dtLgbgyWhLsVUy095anM/V0laC9iui7SXJuT7TUfIL7q3bWSrgBqq7SoOG3h1yc4zavsiXgCAvCvKh0PG8avDqoAFOh0IQUECAL6IwQ8stFBvYUvYm8lMcTHGVswl/iclFCI2eGYVYhBRHrrw1YqsSr02UqABVogRQnDgHxKCQ8FJwYltkUaxAJaWEbouBNgY9lwhU7DaySYKZhD0qHwEVHVWgJOaaAsW0U3oSLccM/HT3TTJCREXKttHbfxqGBhkcncsq2y5dj8lBDe8sNyKFRo0BhIiK+Dl6ROiXPCRJMFlMbiR22iZMuVrPPNVkP6Dpoj7AD0RUpGwb9YNq1zU6szuga+IhdMJI/VuJfXOKXCwxgjpOBqaIJEAbfsucgaIBG1GhIa5IP0D+L88tfdC31A6B6D1aBVJApGyL2lk0ZaDRwUx/20Fz4BRjmaSgil5FHa/iVNd1RfZ7AV0LyyivdTvm9I3utbpTPPM8ff9PJ/KyI39VA8Ngaj/RJO1Yy7SqZti1cQqddBKzTRNFQNBpEsbv/CYoDchRNoUXS7waRVp6cIJMuUcdPT+jRMiSF/bTnQviOec/ujFpTmYe7l+6vwLwxF9XW304oyeYFbc2O3nwYbpUuKP6QB0aUC+253xapBhgQX25/vIN/Pkr5ymI2ojh2Z1Bxv2MguoUAvPc0v6v8dH5shnsm5UYHWWm+B37AIBk8cRtnJ7bpSjXCef+FuztvDdKrTrFKx05mRQMZlCjs3AyXxhDP3U6YActWFrkyqiHJ1Ryjzp+/qRESE7o0bGfJCw13j0e1ozvGTCBxedz6MrQTJwBW58FT5thKwyNWdLERjmkMTDMTRGLHIQQGOk6otR8sfcW94YhyFPiZK2jSxknLx8LvIHG3dLhZihm5hWk4z8pf+db/wruZpYjORuE08yIIqkWCr+VOxm/9x2We5SfF91TIiQnxviJTh5bM/FETPlqiAiVXFazhPqNO7rrZ+djgQ5jJBLceJBpinCWRG+AyCfvx5cbXs5D4A9tT/ZgMfVZVHlyb16sH72S3qTto0H1JtIyVjL5IVg2wK0vZgGBMzop2Nhn9VyVGxuUrOAH+0moobmZvDDGf8lM3yyTofNjboSHXWTf0PiGFgb0NSVCEg01TtQBO2bT0qWjGMvQNFtVhHV9zm/GH3cavGl//HnuH5P8XX84YKuDtkKbX02zLyGEN3NgxqprJvn8q7u5EJxRiM1MmrmwJu4+9xnUp8rxMxSqnZXsYcD356Wb/MPLuIp4lY8QoFel1YTmnIm+hmakiQYlfScc+8tmEx2SL0ma8JWfmmy3azwVc/28JEtHUilLEpTHpN1xdxYD9HO/rXAlfr3GW3n1XUvFtCjRJFAxnVRbVebbj6ieGEWaf/7VA+Y6b6e9cvwLxH07OeWHw2tWlVwlUdypKggNmFnqByqXDS63pWmiLqVSNHERU+mZsIv9iNmrGYKiMjj28Zaf2WHQf+9Gy2+IW0qxQ9FtP4QIB2WNRFnSlNa1OjSsnXz5lZrS6UKaLNGvac1LdxQoKECxvyrfilP9MpoB/4pSqlUXNN8gyK34U+Q0jXvCIoyR1Db/wE3b6rpcuQ3WMbLk6cuHeGyve3PqR/FUKO3Q3LqDorHPqntfSK3G5UU10XF56zHJGA8oyjAufGAiLPiSnjdHBnmKl7vfrGwM8qyoKc91UkG9XTV9T3c5OlvZIQ/4/tfv2lDXFs90V5svVNXXS+8z3pv1rWavasg0uivHVHej6kqvadvJ8KOO8Jwnemeje7L9G/AZTXgfZ+njgB+QE9kHnoluNtqBsL6oRzRDuiOa7wnFpUCSqMiLjF0VdeIXraNHfPLD85SX16Btt1m2/tIm3Z3izQ7+3r3hwmroYaYfvMJk1HuY27d7GHaS4o4lTBx5tKkFFzvNF/Ju21ou3kGi9Ltmk3Mp8HLvt+HXru2HQ+017M6OrZdCZihhg9+0brR+iSTTSn6h2beft9Xe2YTEywfvTActx/KTRj8y5V+tSO6OLMn7EHnRUEym8VQpo5n29lxjskSkrCUW74TqS5ajbIWMVJHXuqnHXHU+nJFySqZy2hpYIms5COW4wnEX+HWdNeYZJTCgyLAP+c5HtBjS3zZ7lDBkfWW61KKg1rWhWDNYEZdwqYZFY6NgimVcTG/aUPOqxwGb7mmyG0otpWimot58f5O+WDlNZMocVIiO5zwMRLSxZFSQUyXO5Q+B654OzQROe2iLsYL8l6CpcF1z8Vh3ungmnJaPS3RpQtOR2DYbt0NUDZS1hZvm654qVqpJ6m9Q6Tvu08J2Y0ZD65DbBE7cl/b+uDl4p2aGS+d0ngxsTtfdUZks6Gs32brATciLzN7ax5TXYktkRtHtG/eKv/SCRP4SRYnJN2RhQGgHOHXLR4L0Vi8TAwbo7d2kk8Wj7JBiIXqifYLL0jzNmQ+aQeYBHvde/PMn/vNjZFBIKLqcGC1ii076u418wYTdaprsG+gsvfMROM2EGW/GNSbTEhMgTTKZ04oLoEmYK1qqrZGcYRotIeLuXAnjPhtmHWtlt7Q3edwE4da8Q3c5SzrD30DGQfunCT9KdfEb4Y/b0v7UsUbdiE6Dd/ITZOAz++hkwHb/I4UynpgnFgk0dnpn1q0vJFNqtfDTfNAn9PN9yfcqMFGMGRf1G2CBJi6MQNolHVdDXkEGnnfOC3nB6zlH6qxnl+YcGdlbOyaWu4z6QXLa3bpypSL5pEifuyW5pw5LA+6aerqwn5lkw+uaMOp06JER7prJMibLcYxLpGcJac9tk/1Le7TUvUrOYr2ouHis3kUVxsEPdWQFsX/xminEq8pGG5qMYQgWh+FlIMpdCn22ik9vEj/y1hSpsXnP4efZiiJZmdTbkfBX5b0sJC6wRryTO6T41LkyLB8L+nrwnbB3G0+2pK/f5/++b0fO3x/18/fmB+/ebZxu7vXn1M3eh1hjiVb+dClLwHwsmUwPg++//a5Nb9iTbsekOumK2qydvHe6WpvqO9X0RjiGEz3algVGlCe/61mYhqk2Ua/7SUlaW9DMS3ca2mTgsMi71HJ15VWO5BVFl4W6KEUQAI7OhSyWDblZbO+Xw7TDMH67eCoGWlVdTwcBadeOtH/trWiq685Jf2A+SGLzDjGYRXJvX24YS74U/6oY1HM1SaXom3b5Q6f51FZppAxzgKjqTsOXbeJgb+oUfr7ogL2ovXmkleX39Q2B77wS2xyDWl5RFl0WntWszz7laMSdDtiMb/S6bDb8plQI6S10iCTild0Dbe2gSxV2kMrOHW3Jia3zO7P58Nbqd/DPC1TpqZ3salva0Nian26qeDKb9oVueqqUnid/bQTd9Bj50Udncq0HYObUOjc1PmYzwJzDqFgGSlUeURTcV1dlPiplYWBbp0SfknPWFDsaXARuMmgKEfhPEiO2W+K9SopJ0uloPRFY1Hln7aYGNZsf9hN7Gmar7OenN6Gq6U4XOPXOSRr9eMPxDds8nHujHp4trmZyHNg+d1slYdvKZiaE9V8nUpY9vj8fR5hfTCauv9T1+x97UnBv1P6XiT9wyze7040HeML19pRPY0nqBP6Tn4v3SM2QzPB4M5Ltw4qJD7HYh8R/Zg7WdnWZy1lKh9yo9JVzzJ/s+8beIs4JOyCWwyIOZSiXyJYwOwfz6KKoPUsS4VapHRoF43E/qwsMVuS7Fvc5HIp8ok26vPOzJo7fvVxVVa0eDgTUw1XVy1VufxPns87lNmk+UeHoc7iWrL/eH5x6Yc8cN47UlZ7eR8JGpwj2AQrlzhlKrAJpqFhUTgcIju0L7Vs61vhGcenrkUgmhd+4K7TLUMN22Dk1JhMEMqmGdT+wogapoYh+zX7ELyXcGOMonTKVymOcTN+eEu8Y0Lp0d9qOsZ7d3jUiGr48qkN0zTJEFosw69P/epHr/DyfpvL0O+Alefnw4hLOg/TlxH12ssjayrD6BlVV1arhQCATyLS4D1mqDzWIhtwOsLzgInLx/xFoIqFwQsGD35n6eMO5Dds+OUVTbt5kfg0lwhjLaxa1FH8dTwDtKVMJ+Kfdmn2eUNIksi7iAhJrqN8ruI9ckx8ikIcClMGK3YauiKlH6rS9zQi2FXxw+sqmBleeDhWeJ8yRe2EI1IwlpIkuhMZF7iwvlCk8b7AiaF/S7/T5n3EWLcgJGb+vH9nSgI91VfM6NaDhBSmCaohM5Dd98PBADV2X/vvfdJ+swOnf/1WPyYLW2k9FMlnrL7uvl3B1diOr1ViWBD4nOGIvtFgthVb7CDI6LYqcyqOVU1HIebIIuvnLRaL2tgw4VjJbEnlQMlVLZKBnRGLPioqKo8ONePH348jPNkmbC6mGdEIfeT/TLYUYdsuFLw/AwpNUpkYnGOk67BKgDbmFQp2hTKrMU0Fs6+uPNi+DmZ/LIJtJK7SygiAh+klrqPUT5GvgGZtU0Ytni1kaTebO0otVk6FJl7/Y69WNcE16JPHliP8LkqQyxT+UbM6q/tezO7hUPFvdb0xTq4IA8M0XP3KOcr5EVaWfP5XVaOnhN9m7Y+tRr6Lqj/iutNfvZe9m159rP+EDx8Y+sX1sq/rzFUlI+udqQNy1ufg4dMZxKp8ZLe+I/o28f93B6VNiRHxmy7tjVevW0dfVIDVx5FJkoqGpsH13QKvFXrFHX1hPlsrs+kLuC/c2vXhPLr1TIxI7JSISRe7TS3BKXkBZiAcDoQGDvyTzTUM1B4Y5dSZTDuOAaziGHWllSLJvQF5erhwIBPT9o6J8hdyXAtpXE3tieEI3jidrXpqLV4QqEZtMZHUxhVwf2S1+yOa+y6GOP5f0355QBzOj+PsnhhnxSI4jdI0lzFn7X+nzlE0OvtiBJ3yjlM+Is0tYSlgjjDrpMshPvya+IWL9xqdvR27saUQY3J0szywWoKtzitOpiTI1adeng4kSN2nQ+v7P8jhp69klbimmJi3MWZ19ezlpi1m5TzegnIQ6DNIED0x7TS2NOrOuSAe1eD1QtJAZOXJNUcStFrphjohly1G3Wk2SxRIFeV4SaJ+G+B5YIOFY8Hc21i8poclsUVNOFHbktIZlk4WzpH7D3fdvSY4EFvJ93qi1i3WmsCQbBoNgTnI8pmiTLkcf0kFRjxdqKZY+Z/kLMLUgHrXQ7eQIKV4pdP7Ue8T2tOp1Fv5LTr5MZuUxvBo002XhSnmvJgniCtmPPfaXUClxbmWkWmu3Nxq0UZdTE601gtCpl2Ix893q5hqd1VApM4Q2kwnJDm1rrSnHGKT01lr4f663MyVWDsutporarQw+v31GqWS/Ju2Tcm0aeU3SJwVaPwhL+aSsZ3dOoYj/dOEd9c544y6IrJFBMl64M8uR/QzSyvjckooZBV8bdOFGuU3fpLa2BMeRcb3YZWOwJFamllEaI67XI6n3vs4fpxI+Vs4/z0lCJsI0coMwD4JcckFhNomx38+SJwDPSxQNSfnlGHIMlB5d0hOzya58SvfPJqICrbz3kkRZzw699Q4d00v4pxc0i659Jk/Qt3aIrK+/eh8n/JTmVMQjT+ibrGkLVgN0nSSye80TX08l17fkQZ4iH//5g+8YOiZiFcikTuHi+3YxJJqGbcgxJJO9bo4h2WPIXKdAF2uFBYXVbomdF3H58DL3+1gQEWw9OlMY95QWhZ2QXy7dLWfPMnW6+GlmTmcr295iKqIDzoka9uzWjDhyoSrJJKnQVO2GhaqQib48jYrl70QHShtjU2OiofX1E4Kb6PWXTdwAt2Z3+AOpeffdMDWKjJ78vkS1d00h/zq6A9Nlmqwg87zcI7Kmv0Okn+LOvjOpNNxWULFq5gjLTZc6i4JGQZ2VvWLRp2PpBDWRPSi4f0a3EDgcO/F/Av6z303tvXvRILczKVeVAJ2vfz+2bmtFWsHWjzMRZn6oxiW18ZtV8vaRQfc4jbG02/x6pi9bNDG/0NqSIGC/69ltvvTYZ19MXWui4UG7F6CPTlwbCrwcuAeEe8TPBZf6u4XAfLRtG5Lw6+f//2+4/101fCXTbxb4/Gh4dV3Mq01V77+8jBKeZ5NZm+V1tFO3L+5njgSwogHKwFZvQvfDeI0XhJIEDqqdCvPZ3YWvFS9OIxbFJJQI1NLc/CyNvV6mKdDU5gG/jPQWlya7zcjqyCS0UigvVe2rfJFC3f4vDeuLu5aEPWEBPyZ4ayzPJ54o0tqc7Xp3LfZ/TKmVy3Qr8wdQmHhYFSk3mAQu0hA2sQnR2aFSSllrzq+JeBkWgkUyB0GgL+bLnZCpyp0HK65wxcf1rAvvvRzbjPLG59rNGz6Us5wWnliwPUkwPy59SS7ISoBbTMYozM8olIad9XVdTzt/Dme2XWy7Ka2Hy4zlenVDLmyMRk12nxQW8Nyy3GFDMt7ECDZ8TGihtROdu1yb6bmk/bxbgw1TfyJ/ZiW5bM8H0HdzpABb9708XXOFLnu1wkfZ/Tz1sERxWslGik2YvwJri34ty4qrzGFSpjFD0zRXkpycXnx7GLEZj8l4w8NMRzGDc4zNicti4xgL6VtJFNdQn5yI/T7tff77DDQv66NDAGtT2WxKJZ0qtS132yO3l32cyTzOnpQHH9OPb9jm4QED/eMNine7gMpbdt3tOVBS6a0EmnLiOeKP0ksuHyytMBEaJR4Lny+4/yAnw/TZvi/gHyl4C40R647ecr8/k1Iacf9fAAjKt0qqQz/MGgDuGmI+f/klZURDJzrKC7h6V2OOutMbUjN8Fr6EnsEiEygo0AweJdsbZLo8uUJaUKQ06kqkirzsPKnNKGf9080giiAFk7rFXCPTFhtUXLddWpKhzGZu+2CAzr33Hp9/jsUoEmTB6/OoALsywzuS9tdBnj3pg9A+FkiahtWRSoOR5Fsl/SLe6ynr1ba0MCQwj++EILbTwVNwHXT7YyfUlJtbybMoi6k2A6cUDE3LlukCkoJ/iP3HbiC4Ra6caNRgs7cYFOiCsvJXexgiZlBb+DsdUF8G86OlgbG/QTBdQLZIYIJIlFXJ4BEoFEiRLDsbUpaCGBj7xXQGZT+DcUlEo4kuRQQCunNPgCaToe5JrABiesYDxK9IqOPBRzjc1iss1pVWrig6u3vd2SjY96u8+6HtFbQY7LboAelO0cpuRBIsFy6nqNKwCB4pEo3k6GoK1VyfLXrnloT0e0PyaFlarwzrudc93TYsA9jp2ykOMTlyq/UEePZ0wg+ify01l4JnBVtXF23hRUuC99Lq0WPom58hm2rLyW3Kt0ZYIJPIh7599oWX/qJTtvZLRXeYNokS4vJJsfOwxFYHWDUjOEanik02jSrXKJdThqn02zQcVEBOu6P1mNXCoVyCgEH+YC2JOcpmT9JU9NgTIDIWN2aNG1tVEv0f4g6bRVKU+Nm+9ef3z29R7s74M/j17E9soMB859KjW/ZLTA5f+DXZBZ+7nX0boCcOeQ8Bx0SJt2ThX/NeA5ifMYYOzYOBFTupodOr7JQ9WDHgKjtA88RS0xgSZKvTq+qQ1iQ+laoTfPRdg/eTPz/xNoCFa/Zfjx+uw72BZ8FG/COM4ifdqiZj42rdT/LkR7uNMAv/JvYtBtod+E2AE/wWqAYywOog9hWCTyFZHnujyFj8+gUKzNMjrMYt2fP5CynfpayyzvKgWesA7tCC4V0fqc+Zlb9ZNVe8e8eobadXc0keBajOACZHzHU5hTIIFhZRLOE6LUh2ieNPIWKSJ0KmlHpIRG8phRzxcp7x5ZblfD/mbW8ABsfkouxSkWWGDk6z+1fDdHbdNGgbgwY8lXfGjNgt/UFYK8gOojZ8Sfn672YHBUzNfTQyrCOov/cqWgRNFn3meLo2QbVr8aZlkZ3vtOqynszISn36yl1ZnzCuaG8BKnka1Nuzrq0Ytb7twZnSBvfmYOmu6ZHwvktnJcIvGFA3hr1lbA9pXndi1cRt+bNBOP1Zgm23uBI4JDGSsO8Z5/d3V2kN5ToJ3TsayJIZkPaz2ACLFcdlGc7eDemQVRNBhNrqVWV62u5O6B3UKiLVb9cYsSAfsQxIGRsZC1XNwJa5AsB8W9qfnj9B3WfXPdfH+Y+kBySYRSlyMrGhiaIuLyUKRrxcORe+yob8UmmFg090VYqERZC+YmtunXf92rxoUTP9CD+lFqcO9lrMz+Q5RH1IcbccNlcITE5aWGFm+y6lLsAUYuanovkzXtaDOIv6OxrlTBOjLNfI6wqW9auRwpcNDRHNanB+RXBFddfoTxVM7jkBJeQgMS3wCv3idfNoVrHBUtQo1dk65FV5BY09k5CvNA8uEUB8K7WJy1W/eP19drjSTBTyYI9IrfBxRA4Zt4MJ1Ln3X+LZCRyOjfIplxppn1y494+TRFxJmMjinD3exWEqNmB4XTHZyQvSH+Cw0bijn1g59T4/U8i58H2vxzmsQEPEDEn/GZJodpuXyu0/8O/1SxAYiJRMIchK/hsuDhfDm2dymuSmSthhqio3B5Wz4iKLtd48A8vkNDI9cezv0N/AMTHuHQdWrSccn3p8MjQJnty4sEiFOOPDt5HbYGHGB582av+e0Ni/7wGWldNe8IIDsYveQB5PBfUxT4OvHrn5FtG2Zd5Df7frymEQV3wzXghzunIev5RHn1KdcvzwXaBUbPRsRO9Cbfdsbzlll/yst4fEOl2ZWO2DIKat8vjmZR5OgoS108MX5XKUjqBTWOoK1UA6uEIOhQ0Qw155Ye82N/MkN2sRh89DCgGBs9Gy8dNv69VXQVssv9Fjp954a2gXTX0rr36/ALld3mYvvhWmUImOx26ewlAuUYWMAuPFKRNFzPLYAqiDSJT6uXozAeYzGV8eYbG4tEIa/f5fScC+W1EOyivmWhX0nte05eXzKipyUOdxNFa1tRkSbn8gZkx7py/Z5r1Xe/t/xq6SFSlmXgIpG+9Ad0anoKmVKfnqZdVOS9HjBqwHJ7C2qZBq0XAg4t/xfHmxwJOR3vC4yFLtVC8HT4ratiN7H/D3PkDA6vczSLGkfeTkz879c++TRPId/nfPp8ZTMwJoLnV+phafHKgOrl+MyyrVfb9rQbIQiNb9ecRc10myafbZR9pZ1nV2Q6SCxc342RHWtSpvF6ogrTP3FPsNhXvm8B2n1XH2TvTXsg5kdq5VyPm3MAKx2M4os22ckeors7XV5hxtTWH00pmNtrJ35D3ZItu8Ecgm6cwvaJdYrZkUMk1nO+RrcgOa4erqYZXPP6QKEkbAImT9vmEIA8rrR06YN5wY/mW3cndrkUDA42VJkaTIlGfT61+7pqITU+EHZ60La0SaMP9CWg35oVDQnnlShb3z8B0rHzXR0MoHtzskqty2rxT9YnyOIW8aVsnPX9hu/RrnfwPnNdqO6F29Lvc1b/nnzrJi6Yqt7oBzkssHrSufSy4nPc/xY4e5q2pX7fKTXu79cU7bmrp69ffZ6KkX1izKgvSPFCH32nV7jIQ+pe5T1WcK/Ms3PKVjmW2Z5278340/0p+cvXHOF964KXIeeJdtDoS88Y/DtuK/X/zItsdTu9t/q4Jf2dvx19YU8gs7V8V0Rk/Gu3gyPoB/Bj+CH8UfJMwjeAn1hF7CQcK9zIrMNzP/IqqIQ8Q5UgPpE3IMWUHeQn6HfJ6SScmnrKHcoiZTFdRS6kLqDuptWjptW1ZF1g/0FHopvZl+lWFhRBnLGK8wDjEmmRhmNXMJ8zDLwWpnTbCFbAv7MsfCWc95nzPH7eBu4t7g+Xm1/Bh+Bb+P/5kgUxAU7BAyhUqhTVggrBMuE24VfiA8JKKKukVfisvEHeKV4jfE74uPiWfE9yXpEr7EJKmSDEo+lfwm+UfKkPqlW6QHpP/JvLJR2VeyI7LTsj9kj6FP5VYFTiFS+BVtimHFOsU7iutKnFKoNCkRZZ1ys/ItlVi1SHVZbVZ3q/erz2j0moCmRtOv+UgzrnmQzc2uy96nTdTC2k6F+n/45xfQZ2CAxRrz2ARQ+f4V8iKcnCjd/XHi8j23cvstJuf8fjzJmhacDoL/Fkg4VQgln2jvcGQljl8DID6Ta2BddQYDnGLR5cy1k7ysrvOB7+P6lkTEIITZgtJY4+6T3My8sDlyRNXOX/YmEEDpSdYzVylEEH01QvxVLqEX4umr9BNSzQDDC2Gf8b+bkMQAM0G0DtW+f+7Qe1nGSLLPJXfZm4dR7h2I0J+KwG9NkWQPE313JP0YUkC6jlqn8q+iabUc3Nz+WvZOGalqMV/sjtCgVCCjt+UzDWI9CPkacaRilTLU+1dg/azvVdxqd0CUvONQGut1W7WySxCnFvVM/zdpCW4Bqy0sfKyUjeaLpZZ0kgGIg5x1eIzJ68LkEsedha2iOwb9iHge1BfkgfTO06F1vCvYWLQjv6csDy9I4Dmz4a2tNg/LH9x7nehVn4SN8ut3gFz7bnQR8bjWNsWelQ6KF62TofSM/Qvmvu30Cu4dAQ+02wij6UZk4v1bPdc0+U5qtYSQ9kvBq62WOdV1F4By1M3s0aurTxeMq+GqvhUPow5a3ftWnG1xsoZ4TPEyEVOgRKCGnTS4DulQxjTv5rn1DG5Q4hiUrc02xIbD2dMxLlwgSNKRuGBQMsekLYHjwTbJRJrhDlMzNZ0bzQCjDXiRxIUW3kLXYmcJOB/lWEwoUwC7OIfiG9PhKhviw8+XYE7w97Kis3lB15kanHOdaV9knkZf1sLFFyyKMmuS2gEVImU+02fiqCMpx4X+h/P6iORsmuitWKlgDY0GpiAIoucp/jPXpdBO1BYQTSm6iKbUijrJ+yS3nuAm1t2lTt9g5rnMa1RQhDHG2I/qG9LMKZuNQ9WBfTXJ6FpYcd1qEOSSCcVOaG50q65bCV8GPFMVQAUQ+Lxf/+1VUbN60w4LlZhcg0naEzX9xu/9+VRz7wGFgbo3cxkQ9Oljv09bxXZjLS6nZw3ZcnDRcH6erF9ORalf14TD+VQ7RAyfnt99JOVzwojB3ZGnX523PLFsCi5vujdRunZXfX5bU74c7Hhyesv91m+Oc5PjthGj+/uJ1Xzqp9ux3al0WVI75JwpMPCG3715zv+7JUmpCGrqwWqaZAwthUwmNxwGCJbroUhicxgGM9tLbBUCug/y2u0UXcww7Iziv7kcPinyOKI5Gcz4aHKCSPWB0UDfiKTxSg/0DVds4xZJMENm2zgDYWgz7pbR/My/Sv8vKv8h7diCLAW78U79aZD0VVSdHfTCNDStVbCCaYhasRV0++HBT1cGv4FfRHJdB2cj2f4kPms5ond9u4gR34fonnv8fGuGVCVDeO7UHv1lQpIA4Ah/7Kyt4nqFTaupxuWlS53PZLleYV97NP6in9rRw1EtE0UIPF8qvoK7PJWQJnjbSrywB53P3rvU+hESBAbrL8vDw1tPwrEA1V7qcBrineUtk1u2zZo4psTh2yJo6C2IT85QBMwzImWvXo5XFbiCccyOF4hmcfHSlDa3QaWAh3gtrEafrd2tNB+F+Vd+dAcpjy8wkfat+Cbs/mcCcSiFC75z3k6slpF6eM1Bx6qubjsnTlvKnKa5Qhk0d7vNGsaTAPyuqEdvxVeEnbSBb8+5Xr4xpXFWXFY4GyXbURTKgs/xhdZIMLgsApaL9RRRDj/Azc8lIkExq7J/GF13w92kKu+D9/lD1HJzfO1pYwEC+OhJrOl4vd7nEss2YLzRxH1NYgcBm8BdiyvervR/z1lHp+sfY5KG+HDqLS9bHNblE9iucR0A4yF/z4DKFhLak10BXAdQxwcwB0ud8+4sb31j3pVUgshxlkWA+3cY8RMwkKES3DgOAFaR1P2+v9sfUUlNQI/POkw/iKiKLh+DlTa1jfD23TNvW1/EsjSWyDg/9S38dDT2wqmsiC0RwmCjBl6FyWKxEp53kf39lX1r/fqLr6gdp1IX/sXXP3Tc03Rg2wpQqIWJ+9z5fFWEsOHVavJd575ZGbXaV5zzWYkjpJzY3AJCXN69kJ+ScBuIg6M1B+IictCMaukYurAYPlyMARF56GXwjeJf0rQYK40/Fzxi6Px74wC2Lq0URJCUZAaTYU0V1++VoaQVy+UjKlofJjsJgAVMW4Bl7B/Zu4L6SS/O6SevW1XwkO/kfBX0aliRiHhpAuiw4XGvCrSfFLmiICuTJJjwheDL/welAbgGhTQvTEgu+4GpyM4D/DzTu4Bgf4bep4DP/4OzzEKUQP7w5cdJE1lNr4FwUuLZSYIHmBc7SO7dvIHJEyMBAVi0ccViyd7FcYBXLp/jlYcZbFo5uj+/d57xYSZpcfHdxbHlGoRA2Mdxj1Uh/Nam6urP0ehBwuHu/iKZPJlMHxxE9iPdsTKBz0f4sT0GxXjprAkw5qzt4UN2IJk/x7+/KmVFIaOTSJYondAlpKu5tMAFMhRsGbn++y2BiJhVLr9o9EaTmtHSLQoCIiFereyYY3rX9LoR6PGxHllTUR3LbnfRrCrQdFqxxCyHn34+wHLxnLA2DWqXK/jxGhieAJaAYQgQAj0LCIVxZDVbXNhiAr8Fc3JQ7XxcWPFaAU0wrpbaSxGBvcAxFTajsNPnAwaWNgtrfQSuXDnyUImD0CUNnMSgWzbvsC2dVkiE9HrXcidLgT301ncILRL80Hy1nbkGfk1Ad32H0IJlwml/sehXtmFaOE0YvFheeph+YGQJB6mQtc91sOOHH1i/C9d3mFxI+sJX2523Hr3qzPGNaX2HFZe00KEp+nr3u+p3m2JAZeN4sZhM0iQXotO4Tek5tuo7q3dxStdk60HpfPjwbPIVVq92/jOIHFy0uD3h++GurnNBldqayHNJIvbrOyu9i7cEhjBzSN3tjEU3pc6W6AJPoAW66r3GbG2SeCsDp4FJ07LA+bujXNEBl1f1nWG3PDZirKVwUxTXDz+udpbR2TXRs9PB6Y9U2P9tq9SqK5cR6vaqvjPGUx+CN4h0s9x3YETtW3IoAmGECzRamdLIgHVLhCWIx9nTYXReMHUemQ0B+uEFXfExsrdf1C8DHAlSOpZ2V1LyROtiK7zbYhGOuug/B8QkiHuz5CB2v2SWD9hQ7dPL8K2+A8z9PGXygxSfiLnXuDu8PFMm15Uaod7CyjktzVeowef0ifMbmNRA9AmDk5BJdsPhjufiiAEZOoD81srAVwhPdyGpfjbJMVcOXmzplvbSwVtyMCjk1cKj3y3wM4P+3i5Rv8ACZWlmltBDgiWdLj2LEhQHc78rCYWQmWHVFa2z9nh2Exs2c2+iQ6U6ikIYvFJ2ia4xtrNDqp+j6D97EzJEbX5CEbTM0Xl4EgZ+lSpF/oiNxPlYNrYcAdf1RqbkRpcga7U+E66Sgc5a5YBHSni1BDgTPl0SNKwglLUaRlnToFbpFNtbwqO9LtZBH2CoZrFadXIWVkLZ0Mc9XWbl4CeDYnOju1RTIEe8VWxgDV1sYutEIYyvHyC+VjgAwZL25oISLXDGTcu2lmV7pxlaWN+SMGJpHreDnBbBhmZ6pjIzS8lnwLNnUx5AeEAhw6hwGD/g4sStP6+WRFR1gYNM0gzVqL8Y6n0qzRyM7KAc6EVg2R8p+IYuh+Wm6DAH6V6OhYUq0gFndF4USNqiWk8gAXSQBUTXE8JnQFojdpVOK2BXLd+JttMz7QIrr0WsRXsLUgww+XO+ACWFvLnAsPCFFp4oCvwKvjPIETthqXC7lmCFZkB1PcZtK8tKV2vxrSu0dzkwvEbH5F84+/X2XVrl+ocXzuGCH7ikRhH4gng98jaaOvK063iFIVebY+LKaqJbtgivMIrrRfDLL67gag08ThK/0/EU3Coxa3TSsTyOy9Of5u54ueHN/fnru7ujn7NX+jEVErVHaTOPQWtlcayOTubDDytuue0TSdPK3l2s6OuvKJfHYApWZ8wurKiagA7d5sVpA5sBn0kYBSwuqBr8+yuBEzSY6H1AjqGAj3FxSdVgevdDIPkjFmI9xx+exSSmwWYE++hZATYHHo5eCGMZ0b4bvLbJtv95oFGBFbjdc2Hom3dUFv/jw7v+pRiEBzj01TB/Pwq/W4BbATNZPZLPbeI54bxAw+MOh1QM+2GnLvlYRGDbjdy3V9T2VKYIokPnbgP1l1MjeyoBTqMLy8uuw8HDeoRyUP+mgbrd+b6EACCr9s2motCpaieioV25TX7C4iNEnapyIlQDEGBg7XDsnav8LfOpH14AfgzsuC5XsvNFh7/4/Bc2wSEd6gD/TpYv91Fucwi8hPn1AEVgTHfCi39LS61XhaxP2Fl+UvOhD0roLVx9osyI3Id7Nr5d/WTEBEZkVu68pk55+mzGVk1ehct8l/u0xhfDu/900nyBW5t/2xVcRemrhv1iMAcF3CqMuzvzLkCDqgy9nSxxcA/h/NWm8PXJPr03xY20JuyOPQME8Sj1RoOnA7z5o8Y7BttKeK6l+kXpsZ8coPZHlEwynaC3RWIkHZYil6qPKzXtT8D05U9Q3vcAzgUFD5jnHXWeb7kEW8MNO9o9KI4bABcBlFAlWAsBkgpwVviuzFKIv4DlLO8NFGxr1sWatWDQpW4/AMtTRtoDVMcakuExquRpcO4JquCS2yMwosRaIqImdr8sgKVXQFMKLbZ05JrwQIT/k8ERmv574+V8066uDM/uBm2pqAf87Qc+4B+RWWt7VREKxLrqdDQc4fvUiBVhtCxrB1HYc+eEpcyxxAwpYJ8+uWbz9u2r9AwoDuweCGVxzW62Wk3D7lJEt6mDkf4PHwfhjmOkQwjXbfsMNbOgWwMyqNbS0/CSNHbe9YWVSyNposmXST8JLP7W4eGHwq5q4qW3rUZLLKf6npEAenmAdBpOlttpwhXFs6E4aXa6QnVimRtsvgAvdXay9tbsaME0pVSgvpYAIxq25cfgxWp0URKFSSVPGkYlMk2zwEJ4tFRqYRXxf3e3Nji5fDnll4CLGTWbJr+hIrAoCJYOhIq0n6cNbOLNFOOD5WFmMKVqBpYsZkO6TSwUEDpYRjRJTBmOH9+vyJyIWbUJ5rcQJ5KbMwTUQpRfo8f4C0Iujl7Vvc8mMjFcKgM6ScfJ1A3ZuWxO4iqCb2ht7AoUnABjJNQ4q3oX8/Z6xjUd3Tfl3FQkCDJi2twz0RoOo6sI1MmXJnjUk0qWmA2hXjmo44qfCm9vXFP2a/dI4iVbNcfwEjh46u7Bs2XqepXKi/v6dRVfUjUZqIGyR/dKU3Ql2s83YyTZO9FJ7xcGV4bfbV6DX8/d/sB0hWELby82YNgJmx7d/S5nAeoGghCSY0FT9ci0dR1qsDvKlCcC6tlbDHuLofUgn9LJUUlowlQO+luMWzUNjejVMIyeYczfa/tVx1IJI93EWtHfb7eBPIatB2Iz/xiljgrbT5l3RNBP1mXWCdJM6DVsura3Qq59ouchPjQy61MuuxPCu0qj4L7c8tPDImQbXm2hGsx9VWxyp+/XjIM6YvKt6Nu03VqdsfZOOqZ0uA0KCKseE+tKIwu/9ez/agRbr+F4pIVXCJ1Pqvw1iBgGC/uFJFnlAGYiPdIY9IOTC3p6d6eBKqixnzvcqqoRx6O1HmKNWppo0ZKXLAEEg1iv/Ok/L5dTdaNiOBIAK4au5h5wyFm9GOW8pGixPvQcKKtCgwroCAHHCiIwgh8PQWE3XWCrB4FeeTxYWq///pzapzNm6lLNB0/vUz/7zGBocJERTuEoOiGAD2ggQj8eoVyYOO+isLAJ6GSxuVPPBfA7LECpcmKLMSTQWTbT0upsChqzjUCiM9YVQ4DxuWKuy/DjPallnc8oLPXT3+cD88/YrFnnjmmEM4ipOboBRUEIrQVdZyixw4E25iLpmf0lvByhOpOpGSEQGQy0/UAZrrx+fv28Wppl7kDtTFvpWD6YPe3X2v3VS3G5U3kdkRrNG/TnCVNtLUflGkOdnSnFClHIq4dPkykOb6N9bIeFdYxmv/0KjyaUB1ewvdtmxr4nWBjqeuckwos1grYxuMZQJzEnibQphYLAM/pyC7B0KZ7HzZtHzYE5BYiXhJYXXssxiGauQkEMVnJA0YFQotIyzAIDzHS3kghJiACjGNeBwRZjOAF32wDsBAPaYtA6Vycu3d9/LlNRdGLkcG4NTFP5PneIcBTwNwYzWwZDri1o+wyDwcDRorEuBKbPudgStSmCBEgINZcdLZgPKfFOTQyFdtJ2V3MXkayslg4UwzKxKu6CwbkFAsN+vzcF5q+Cwi4eZQUv+nrwUqKVZXPSlGzoJJUviPohTpLpEeKBCeclLwWDXGEnzLCvPkBIdGi8MXx/nmGGwJlJWa7gwe+x3ryaVMleblY2nuDBlG6B49onaeC2YjoNRDoFatAigRxI3tp+0jDilsMiEbX/rw8DZyAlJx8qOZmOJYRC29tpu0v99e5B8zR3C4b9zMxhCUE4kJheXucwRoGLmqD+zweFX27jb3r8aO7iPUkaiHmZHTfr/Yw9jEk5Am4a0ee2hrykihsMiw5Cpfw+OUXVNzLsUooWGRJTJg75lMv0qJRr9ISXEQCc5z+S1J6W6ndMPmThxWi+2rhNqjuLhiOBNt3GDZec4fuQB+mPrlD5o4wPvB6V9iyoPlofm7BUtLIivB497bZnwelYuITF0P3o6jOPlFFcPWBHtcvLrjamfNzdesT8GOHtr7HM+m8qFCXCeoy2N2sxi8ONwcAU4pbc7JGA2RyD8+Po0olTJ2FmDYAQYZlqEnT9XBcTZAua5EgH4PkMNxvbgd6xo5Zv3jSmx3OUNx8TLXtBUMZAs6CdSsHpv3oYSYLkAnvFLaY27U/kECj2WiUxJTCGOdDV66ozXBEikXJ0TSdD1LxaYblL2bdEMG5+AvlL1BXRPq/OsBx5p1DeeHHzRlIPVH/HR/Ol1feODhexNyvxMWKLpdpuNwq8QcKoYCHCSwnJMKYnYC5lQZTt8KXwIt4hdbh7gTV3n2ILPEGoG5qDnIRsUpaVQi7X5w4RoU13fgJcfQHHeJbytwzMuTB2Uu/d+y1c/311jzksqdpzKz7KN8ANJzIMm8C0gAI1YVYJgB3Yszzni3LsFrkTssN0V7GgNEnY3yMgFuT2Yer+CCFR290U4xGElM0WFsm+1s+vIp6u9JxNg0+aeyHzjwOjVJm5n/9FHSgtQZ431pUr5CFp7XL4hr/Znljo+/5X72OfIpWJ4X5Hr6sPxGE2ASwjVihn35p4y/pt7FB8ItJGQw3nbXR++WzylVOHfupsCPMUg83efAxYhn/MUH5q/6Wm5ka/sPr3DLrQDfd/tmTbBlA+Oua5rLaHJXOoz5wutlywwFXlwHpaJODEeHEZsVt0l6e4rkIS/HkBQaDZdruUWAz+mdKR/WeX06lDQdgLyDOPTer8ziKcnZCw/wpiLMjFFhn/7ASvBwItsfzsfaUHynuc7Tegj+Xmn4HflEsercb4fJu7/YtCP3BLGqwY4GHf7udXJJ6u9ErYw3fdpU14ecPGfibwelFDXgU+WOi8Wv15Tbw98edLmuGqLWcknp9PGrqIu2Rz2PB4ttygqYoN1LcFeFj6Ef3Wb6G4V7wgFEJZ75vVe1qDoB10UhISGyXJddM6qlOj38aCc0IBZr4HBxAoJwPhfaK8gMTWxxh344Brzvn7v0JdG5pqlkZZzkylh0ytV1Xv3ZsjJp6SphDNxzrPa4Do7d0SahCEqJV5hMvhNB0uJloq7K7kEwZ1uocI5PhsKcj8GmVyboqwuJwP8WyAf3Ifo7zNc7XHSf0LOxVmGCfKKl2jDDtnM0MLyKfIvVfpqAKQCVmN83k2Li/RyuWe4gKsIIdqSZ6HBq5USmqpa2kXMnMv4unZyNjv8+Pm+Fzu/MVf2NXqEt2yLFqxR8JusdFYvLQu4MO5kmMRbPiWB1NOHIbyR0sdJfunX8c6AsqyuiQ982yvb8RpCbbUA6YPkVRwwUEU3WvTMP4Zr87W4QQDjRxojXR3W/V7InNNMR8QX0nKPQNAUbpUc1ubigNEr6sl5T+V8xEXHRMUrsq40QfLqBBQ2w9cygXGkDDGgDx7uacbA9+ZT+Q1EAcnFPn4fBV5sGe6CgW736+f5JlrBhW0zLlDAFQo2e5xP2pRs569aXE14RTRwbkioOXauOFZPoQPX+KJNcEZxT7+uzz6Pp23dL1thj1WV+pUf7pjfnCBncxLPUfXp+vZ1z6wr3oDBnlPfRCkHuvyCA7G00grT37oy9e7u52drfrSfXUMEWakcVNLUUZSHGOVnXQDKx4w/qrKR7ysT4Eqe7Zn7MyxTzNZ8PusSgNb6zlxfLkG5qKax3dlvPjPk9ONp8egN8zfzeXu2W5GM7ZQBkUL9PGVWrhDAC0zxWyTWsPMnDkZ6pU+HTPB3Xu0XQPzarWe431VYSN7M5aFxNXkQxwUSBU39N2PnaWo3VSybS011hEwcaGOCfsA7T/XXHi0hiAjpBVNqgN+FQhGHTQy0Hc/lkNBUzgmAxvhmM1hYHc/VkRgelK/FfHg+AUwXa0Q8tH2XlLiM+j0SYiRBWISGLD+k404kdxsTRg6/wHnarlsZ3QKyGZVtR+96mzNV4qFI58d3b99Y3JNxCCFbG8wdy7ZturlLFhOQ8VEhK8fVzTxddWhrS4RhOnMdHM0/KwmRXmWfDyXJsGQkeaiVS4WZcdbWBVWtu61BjlfMa5bFUIwS9VtceMKO/Znw25u0BQTVhydLmQKZbvE0IslnXh9FyOd3u1LM7FEwOlca0GGeZ3u/xsvEXFPgVGSH6u+pYsxhYruP2xyQXiyGZ2uVlHFGlj5lm5Ryo+1jIRJyG8eP8j8Jw+ul0Ca1//TApbrNTlVRJe3ifJC/uhODTnK2UgjkC3BObKHxS2rIrbMuoe0QAaJEK+3Gz2sGG5bgAOqlELS5qycxzQAZsEcPRepPFcjZxdrtRuosVV2Yx2vsykRxp1VhoSgjSt9A7odtUxoQJ6AxHjWb8e67vyEdvWJUTCoQ00O6ArTqlnGTe4FnbkclGk7fgY94QWqm89Pjaw3YJ72C9YjbxtT77h0HS/XGvTtGfTGivEjxeuyiusFSIbsGbQwM8yPpXeeNKcjXR2urWZTi9exVr9YpWS55OcBeQaVlBXs1rqXiiImNrxaTner9oVkfdxecc5OLSVjvK4hthFvIo4YwdYUzh1huBGx5HIBXz9ZBxIHTN2dDdTeeIEziw8dMzDyBmlKyowaAC/P84dK9YA6CpMBuB3kH5VJkGD+H7Ec6ydvbzhydscUgL3rORreQ1HAuID+RG0X8tFTG2wsUD0OqiboPy+nPxeOA4mhB0gkiN4fUwR0AFEhmf6addZzDtbRfGRAqgoDWESm3tPjb403llX7xSNA/D4eS/nwatWDzbg632X9ORy8qUl6PL3yG2kEhsC5MRvwmKkXyL7Apke7UaI4ZVLJhz+KkEq19kC4e3wFdw+BxwFskO0mOnSTu78ofXM1/fAdy5mnS2dv32qw/qnnPcysW4cDiGSBV+uyNStCv+FVG6we73fMU7TznI9voezJ2OxLrPcDLEFQyF23ipAbL7hSyF1iogrWsytOCdFLAg4S2U4CN7HNUDZSmNvYZezrPpwVU7xj4WDLgT3ivlRrBiscF6sDQ/q/nZ2oBO0+FVHa6cYGGFWMr3f2eDJ8a+uW0g6fA+AtFg0TveiVGnXXIho2GAWqFQdDxgx1JB6Plvs6E58nQPWxMGw313clPh+b22L8YJEOFA6VWb2LbFwFU9X5OIAe5C61VuwiwfRAqq1kMtlf+WXZX1AEiSW2wPJiuIAk/XpRtmfaNo1WVpfhPb7v0I2iK4tCgYH+6KiST/P5FpNU8E/5/W4vJ7eHqdu5vzHXlZBR3aWZil2qr1/QLvHWxpdLbTWEk9B3pv123TBsuQ4GIHtrIyWMFMeJ/Qzh0hQ6ckaRKh0hgR2tWk5TceFHRmIKa1xE7WqIh+6ejvCUG5rRm+XleobWOQeL+b/K+sR+Wzq7H6aD+qHaP0vHI8smURAOxC+RpdZbC+Mn6ab5Z3oZnyRo4oal6JWFW0fWwGlSWKHcBanToQHvp/t6qSTaR63WnMTK/PH6Yqe1pU8RTNDhTZ1wYFRFyOnMqY5K6x7NlHQl1gu73cWgRiYMVzbNbOB46jO3J5gIZ1xvz9PFlU0yG3SR9QpNfr5Uba8LEsIlk5AHqGBkrNXLgrBxTfJ6yivNahjXq20nmE7XEAoMK5i3c5v5mvMVKnq8BDEKtmyxkk1BhWImc2VyVzAlHetYsQmYwYi+Nch11YahShG65HQH0VipYGjFu/fAKA5iE42GvLcqrJwrNZ3CPZKnx48ZE0DwR1Ed0YjfOVhC09Nq1dBKmPEbop/Cv+47odPcdRSoxoV+sBHBbmLWdmzt9Cu0Eg/Mt/8v03Tb/ZXN1SMqGGFX/f5HXGFDMV9+V1qaffErT7z/S3zUHKBQrhaa0bYYtGzxNL2Zq1RA3jZxTq/tDWlgnr6s05RNcPfZV1afH1eYAQcjzAxnjFbbdO742Cn5xGkbMb2BzoJDVaMZbrARIHCukZK/z/r9Lu4iL7HluL1n2T4zCMYcQTcQxylwI7BZHMjrgLCTGExuGx7sxUZIEHyvEmvTkzs8CCxgN3QCtiyknX2NC3vAIznuCwa3TJb8MALnzpDmStgj8tOSzsfPEuaEKAqC6nrutvnLFvfbDKKSNpwuuUVMpTbOxs+/XR+O1nCNs7oWPwdf9jkzuLKicPgGRGho7+XMyF5s4m82JyJbVbSx5VXpS6aW/hAOw6CQTxSLfg8/5RQ+c2gEf3d352F1jFCI+AK/uHER6L8cKnEGeEpOocJ0PBq+5Nw0JPGXFU6VysVQeBX7KlB5nkob2Mt81vwYuiWsE4Hp855ujpocgSSIC5CeLnVTyKjoJjlKsSDD1LcRBuPHTzcHccwYWlCb2yyKhybFCMQKtux3OGmaBCbfEfRpieiCYeKM8DNAJTfuhXRut6IrKV/5TMgFqXk4HsomuWaXYVZEA2UOt6RpTAJ2+6aOHFIMVo+zlkQMsmkdsYbF5JOytCWT86PJVZKoF5jtnFGHCf1b8159oW1SyvfgU9kJW+hUKs2igBCpShs2X6SdT1Sr6fyd5TPTHK5eETKQjQI9yuWI4/vYbBtxAiE+SG1UESDLg5CjmIzHDnqZyLRbR72r51I+dVBrbDXotgOUI36CF4g+Z+PBdF7O5Qu5XHKzoeFyXs1k04dCJmO407rPlhhxvv5C3/81gVEcHTs4rfiu680F4SXLiqy03HKlWnF1Dk275FHUkFCFGKZive9E3YrfSkl/UhJRbP1X6HhvAR3cq/gg8nG9W/CsO+yDW097t2LaXJA/f3Dgc4kZ26IUX+S4UyVqu7uPdQ5CmGDONaOjh0Z/wHOqOp3mUrrh6WJ1eGxrrZCBcCEyvMpNu5GUghoZ4xzIssZxJRXZncRoCWnxoPJOaajuwUYSrs2u94ZI/A4HY1okUOaY1gGNBiJDG3QOQsoNK5oXKgWJLyRaiMAGKYTbhcrC9SJ3VTjMWArKUN7N+CATBnyLvFAtycFjNrh0xnMWrvkVIESSDgPHYYwlVKdBqw1yavTLwiQQMF27LtqtrQLJoJchWRL8Ptm8LrcgcQAQQ2SZOJuXr51M9vzrxusMi6Rkvd6V8repwmWdGiVHyFR6DLfxZWXGNktwrpNZ3Wx+6LlDHhFU27FZ/i829dD/5n8iZUmItubLfdKppKDvc8fUSMtgM7LiFGxaW36vF/0b0VMVohgXOjAaebZ6WDJ9KisVckmFAzm0u0sSWwRBSA4w9u/CtWOnua7qOSwFEYkNq+42OXMCBaHh7mqaIih3gfnMVEKMMzSr4Vt8FhfVTG7rEPotwzFtR+1ud5VrY4m1cKG/x6cFh+gH42CXQW0tadHiE4xv3kyEm5YY15dIzu29V4Lky6Hd7YXE4855ufy5We2BNuw49XpLc+HfrQF6stq9L6ab5/lgvZeSvoqpJhnGhOY6shxXUQ6hXh8lxehpXVcKRdFCLlnTAC4414fwbF52C785DJc/UPyg4RMVNTAvIJRPqmygI0gT9Lqy6j73c818SDZfDAarycf5Y/IPNDMIgxTLm3ddiDbXrGt9hx93PHylWOfoU3K4WMxPE67nNpEmg56fy9qjBlLupfjGG01ovYkVBRg4DQzMltPA7d+o44QZqrsyPz3ENMdpNO0xggYWgucMOW1Q5LnLQ/UMTgmAloerALd3Gk7d+fxy330aWkoJOzP06i+W8XQk/O3MA7ej3+mwDzFCfrzy39KdSkeVC/DJGS5wq8C1gijAug+U+DvfW7VkOxB6ANdxhClAUXyDOYXAGBXPQ1VgGiTtLGJ0p0Lhj8Xlki025JSgnYGZWL6YmxVWrCLnVvZFq0NPZkkB3gxdThft9NK+BdXGzenggW2IgDmcNFb2msGVIqeXm/5Fv9dM9KjwHjGLbsHaaqrdqfICD0wGsOxlBz9HTNYLJPRuEPrQ/yTHLtBMOhNDMrAa9vP6jOlaSo4VC7IDypgIxf5dOAEJjKwWDwvSEDZVFMdE0VOaFFiAmPRB5wdCh4jIUkGB7Fg6KoRDANLRYgnbCnBKWc5QYMPMo+FAGE8J05A52Dt1UxVMGPrF6TaxA47tVgRebQsBgnpu+yNW1rqlxoMWY8aUeY6+cpXw0vTfXXuzTGRmvDvoHXE/eUReWhnIeTeTVhgPchfE6fXx8iJxdzkcqNOPuPLDsTt3tGbhwK1aG5wywspYID6InUaU2T5uMzDqHAlJe7ENVhnzHqecqTJ9qIzXDC6s/C02Jl79hwiUwwFreUF9VMrvr8IpFfDQK7x6cCBJgLiAzjLLtXO9fmVxUNbSwDBgqp2tvBYT+n2eSEjr5LZL0NdaW7rKZASJdGl6tRk8CVZSp0VJsZPWzPP8+r7CdlU8JBdu62DhfHQn2sbsKRJu13IaL3g/eegcGppIuJkjVS5VHaMW81Jcx3DuSQgFgyQ6rkQg1hNyoiAkpk1+QE5lI/qQZy0yME2AwBtcMWMbQY880IsE6l3PW37Rnvm3hwxv9ZlBfQQkw54R64Ep+Fp2DkhD7ASYAz4yKBdPpgBMQSQ4Wv6O6c73fCaScnA6B60W6Pq/8uWC5TqmrT6F00EDz1/wJK4Lvs4CTes+HPuuyWoEj/Q1++h0qXTzZn+Lo5w1TqgPZngwV7u8KKecLopUqafWqhaCbnGcZueXB46aw2WBqs0zS9A18pummKZhNYFsJ3UnmfzkLdlqWgDWLu40pPZM2QHFaCFxiOdv3LiQFx8fSdIRGTPXP1YeMtLjYZhVyASbum73nKqmt1LG8EJ0hVJsPGCJ2qmrX/jUynDKXVfBOI6IJiD3Uwz8PvtX4Uet66kG/tM//SBEb+4jmp/nw94fFIuFNlE2Q6JeM9fjFrhAuVqEbaUPO+bwS7qUTPLnubzvVyqIh88+hv5FZTUq65PbyitgFn4GxeQGd8vwzNylZKoruvh/Ea1xTNwLmRfNV13jUbWhhko6ffdSznsh8eknj8OcYTzLZqMqod8Fan7K0QuxkOz1/104Wu5TrWyOmYi0yCY1lRgJktznuPzusv/j9Sv3gKZC8Q5aOGyEPPWBAac75K28OPz93tgTwppD3tKYZd2cSHVFXUV1gRUMnu+kAYBUII0ARVKuNGekH5iZg8vvX9ylnYeq6i4BZPKlZ/eo7W7DfM6wJa/tG3pz0Fq9RgnmbrmnfrNwsWbwkNFd2/PJIzKq2mgr68nEteU9yPGS7pLxcgxxtyUxelsbFV8mAKk+EuoRKfSw2aSnj68f+8acw6hHjRCz/FYqJUtDaJYM3PHNHi3ChFQhG4epxQY1yfzNWy/DSgcm7S7/1Uh3yGmy6N61DeYqDQMQmIDZnz+c+oVXQidEUThC3emxpGl1L+gfAp+PN4M+0uUAAvzhsVnTfu5mXnFACdlNqdT9h6p9bGQUBgyg7felt5lzSLcKZFYxmVOIvGCktBdyzMoLkHWEq5oCpItlGY6PL5ebCiqrxIo6uMmcJftMdHoZTiDEji69Qt2nIlQrE4ckyHKbirYHgZSEscfytZOyV6XM0CDaE0qoeGGlmZnNehmsIPVTlDOi4RnFzBcX6ylZdPwh/XG//1d2SM3CiJEBdz41xqK8NcCLlTPd1rlRw9U55bgzVDzRL8Gpao4E7ojX2xS35sxKMG9m8rgdpYRiTQhzMQa2Uj1bfMOnKZ2b5qJDlDXSZlCpXLa5RElgBsw+k+QeiKXjj7wSOuT/awN2PX0vyHANGA2FkBlJf/KlgN99f/SpSowMacNIP1NrFH/yqmGoGT50nEgdzQ4ZUhEhzUOiXQuUFj9VSJiDhECyRvTy3s4z1yXZAapeI4Msuzcp17oa0qZ8QFQR36WaaZwqo8t2N9Qp4Hg/VhGg78iyRhyQEgNVki2+KNPRXMsp2ooI1MUI4TgFCpXQoffpmzihjp5o4xdxySeS1DuX7+wj+2vnMrals9IHzD7S5NtZco5nVU/06+MtyzEDd6IR7XZuuVid/fm+PUN6PK4k1R9222YekKpPkYGxBGQy/zGpPcCvOGvjGLOTq+Cd8EZ86EEwEU+lR0NZfSV64MMPvOaZPxduPNVVqAVzwRzafjmrrA6N1k7BAmAGMP6x0MeajXT2Bz4QMWErcvzV/isEzZm/W1Gg8zTxA6FxxLTDFJ2Yoty7R0k3wgJuCXfwN2gOSNtXwTXSB8Ze9eerfAp4DFPh7xLTOsQ+RghwBW3N4Qe0L5Xlm8hYr3lTDuzhI0RCpFtfgJY3ddbwiE9Awb+cjmsTym5AT75AHBwV8gMLIJF8IEL6K+QjmjZ/JXzbUn1ziSfEXSPdyfWyjhWMGdkk0RZReWbvA1EtqKkRMiJajF1fwKI9MabTbLE58RUjp1IJ6mr06m4sRqu3oTISNUe/s5gul9eO77wMyNKd3RFde86knQ73qNyIRo2hGiiVNnadC4IoMI+Q6oPlHM8luaaRjru259caSvudDbuTnZBM1Qo26gpXza2ts6fmD9e002sgJFq96Qmh2WvHeCo1XwMHP84veW0DhKL4nRyg2lYbHLPoVPA9iUkxQiIeTYDXaYvn0MDGHeBCqw+lGWIKXfyxE8atdy5ZFslhR81zIsysqNby9Kfcev3GjdjSOYounFeCLLPyNYHguqeB82L80ScEbosZCAWFcHLAM1qv74rOEnZhvSniHA4cJatttQZhT4GSIQi1vDTUFpASpbwGf7678ZiEhmaEyZEUub1bpZODMcBTUatMxJcyXCeBRdf5cL0nrK6hzCy+F3Mg4ixwdbexse6C6XFhiuHdRfOT471hhNcKVgYcfJyhvy116Hjg+f2n1ZhPnuAn3lUXY4lHrK++iEOepZpZRoqtnDJlOG4XSmRTsJgNOrAQIQd9BmbQs8vCH4Dw0jfvpqNoMDiOCMUOjQp7q+ly01DV9NiTo3Y2Vu5tiv5ydoBxb+3qOTnMPzA2jQ09F35sBW7iiJGrlICzA6Q6B2vgMDFY6Jyfkf70kd+IMmC9b6+MJv8l/iDABl4384MSEYakrCAzV/khtQWisXhHjLEL6G0MYA0F4NnL2wISUhRgAtM+u8RfrnrR5P9zyfeO8eBJW0pk5iogDmaZisJuwR4gIBFyIzAHUwq5TWheqvM/rr5Gjtw6E16RQg8zehuKp/kYNc9/BQi3kxTlRlMtXPLbJ1MwdRyg86Ee24e/CsXpq1iaGfsCDtBfBZ/HTO07Ac7wGBmP7ZBzHQ2cJf7hxRowA9NgqilEWBxts/BX6IMNmXU4pB+9RRbe6E/1lfdRgg9EZ4D4JoKl7geB8ZjpfFvGeMr7wJd7yB41d1pRDZhJ0AAe4MVRxPjDiuxMZboR1rXZhMlrN8psdOhkQ01h692uw1aGgNkR8LyrFZ6Pxp/Stt66krBeaCD4KxHs640Z8/7n6/YfvxOPo5efb+7O8efqDpw/BaoH1GCQTR1OafB0XWht1Hh9a2s4N/6a5b2x/wJAwgNCy20/Y55PvieAR3xNSG5L9IId2+xQtxW8gHH0cAZoyE9a4EL6r+GvGSLJ95Hq+4EppxTV4awJz/OZ5s2UrWkSfB/p43r0qeUguO1ocVgrZnvQcYuMu/qBZFhJwXqnSx3OcDIImXxMKWyOMtFTKr0ASYKOdJ+rWNRa9Yl0yka3ggBkEUzveKGkiX5wRVGrLrkjt+dJWNV8Y3v7xOc3n65/jNAzK1eeejrKTAJkfq5V8XeHTzPrD/TlKjSVWLBKHZkWEu3p+3fo2fQYm5o8aZ482/7pJ687KDpHPMyRJxxZc1YID/MIkburL2zg4HJzgSkkEYvnXzjR3bp+9Gi/HzvOUovp40vPBeDi6/U/50NSQuWhQkVwhKYn532LWSFzJXI/BWSUnVtd1pJqlHsoLhbbxKFqJJKEYXdlDZfbZUV5iMS1WMIl1KsA8QsYQtOSV+DZROToTNRhfqBYk/2a5RVP5fZfCOpm+zN1z3E07Weq5eqsgsZ0sX29CniqvdPe0lh1rB9aL/HwvYyeYaFMGIo1evDC8MHI2TGYFQULs2hyJ5uJnbBmMpFo0dbFUm8fOKTx8V3xotN81LhSzqkEJqv5DnAu/EcsTiAxrihdbi+Ss1Gs0B0lqZK8EPJl3OinKTXfAnf0x9VpiEPe0nNBgbElt7OqapqNJEuEQrBcs1gKhWdKQNdWFs4rrKYtUT6H+WfL2Vde2lTb9XSEQp6fOFFG77sXh5luqoVLlFgr4XKzIv7ycXIx+aKdKH+xHvt+wemBKtFzgQ1d6CUneUMBDwf3b2znFOl3nliyMMsLNDDuVlcd/XzBXNiE6/kKg7wRv3sQfEeuD1y+iBawqtwTNNrWjGhc2ewkfyHH3uWn4b8h+LnwV96uH15uwlsdMNN8LS1q/CS2TEtHSh7p+sh0/GE9jwocX+4pkzK/i4RXW2DW51cfZi4jTDkfOK2KWX2/oHezGzizai0LqyDf6g9fYI1itpWNxHMMJfx+MI5p6P7CAZ4jYNWDDj5nsQCUWJ7cjONQeeksjrrM0HxmyLlKTV8QrYZtcQaTKmucVjtPr2dgEgizIRxKguiYH6EahWiQJYQQPOYjKWosjOpF6XK2F3k2VSg3dVCCsAGsZOVMBchpn1DNBmK5ReYEYWqdehU3hge9WPCljwgNUNfzB4wgxTR5qkhxnQOqcVTGdZICq/orXXq/UYXrRBKnCohZIh0ST5UCmmEFi+dOfvm9va3ETuNBSY3yPophf4D55cxBzDPDuI+knUVVF44mhQQfKocwpgGSEgsevo0i7DlrwusaSee0B4IrAxcdLZWgj5JbwiMqAXeMpm399b0wFOaeVqyPOSD7MEl7taxMjF2SQyE5c1eaeT5waMVabZB89q6bopVWb8CqMd/MWMmaXJKgZBliO/IFRjiHKa964EMgzSRQRe7KXKiY1GoDxlolWdBx5kIyiE7NNpZ3k4H0gsq1lXSmVCkhKoCrr49wY/DKE5yyPgeM3TahscSyYACrbAqNfrSJZXTQF0KzEpX2A4ucbyR6ofXffofOWE7v2zopExV2A9HjyB2a5kGI7cp6cHd+l4HB7D6gfnCaCT39TLXkAQLOHKQ/h6ZmyVoyjVuNjNPeJjdQP/h4mGqfhNhGCo+bfSHLBWsUnezEwIoVGRuxKXKwgwrz9BnWbrXt1luifTs3qQmq265TySGz/6No2exQrR9r7EPajlMD19pkt4PwF7jdCot16bT0SHmWa5RqtT4obHV0ZOwZjKPgrqLY1xwtkLOYzOSU49Fgd7pUmU7CT4HZNOnPff6aSk7TN4AI9S+9pJVKug7hUT5YdNrAbdc0VZnpVTUxts+wqO8vO2WM19spcJeEF3nqC5Ok4Y9SzcOSlCuo5SNdqyxGukXDHGvbSkHi4R/D24F4XExOQBTMcBk/AGbDbF6t6Dm/yzjOfcttn/bG3x1Wzwrbo97pdRhnwU3WnEiyinUK5+pp2MmYLfQ/LuG84flAdHjLdwzGXoq3v2Ar4Qcw6Vt4quqxF3hT+P+49hIkkGDVnPsxQTlQvcBwmAFpcSbJX1CnyBNzehv+Fudt0FmGYXNz4ySdntoOGxmwG8g3xSVHvQ3uvzdJnOCKj+NwlHQDIvPzn+A+P46bZSonQ0E02Wv8tzxko3TvaX9vIGrkgLowDUIKhzrOQVS9cKpMlkVwaNYN4+ikDTpE984Qq+EAJ9boIZAVgot4n1iPNJQRzOt39xupMDjGPvJlge37sFbcbqad6u8IYwwQwG+dwrSzh/gSfZX1kM/eD/Z/RoveQvOsD/SjODI3Q96Fs0KcfXjOs+99/bbgX4AtmNTpszvaHZu8+09X76l2wBvIA+A1YINwo9erqHncVpoQ9ddGxgieWsPR37OPbsNbmZUKz0h2qrk5jUbnkqb2qR0LuXXGNbglMMhKruH5waMlnqnboQkaz2C11/5Ty5fOX9o+BYLTkgTrFNggQzPA5SWMrOw70PTOykR4vqQn2+6R9VxjfXzi3PmsTmXIia0DvElPH/pGchBF3DVMXVUzKrYSG9Q9VykzRMABkpwqw3KlUh8T7c62wrV549mIc5W+xfusxOa/LqQoR+5XheO2lFmzGGSNElpv1t6SCSf+sxPCq/O1sbFx5+urKLc4YhYWCOQpD+72RctXx1gW2KMIyul4eH833XGrw5TOTub9IxpGdYBrujNi2zjB0s5AbInUawsSLru68K6xWTjr+KPawEgaYMowioBF5Cfy2ffkZl/Hd2wW3lLffsdF7/pbMkDT/iLDnK2Dh1ddHazcbyGXdIRdDO/fHHNlQ+ItCfe0Qg4Ck6tWd96/m2LjKpmMLsf2Mj+D/76LLnkQvnFFHt+E94PJKNPyyCG82rJmnQpZIBZNWq7xbEKPMZ/e3kpCicV0fH+ReIkSxS6MQWVUVZF+Sw5UnZfopqnJ2DECqsyclqyub+gBM0uy2r5AiHBVG/tjcXo0NxfnVAT9txITyUOB0TB+2I06NEYQ19Y3SF4zJUJa711cMpcICeBOBeuBSmOsWGv0oijU9lHKrtfoOkdSYAmSIsup9syJEp8hEZJCZ70JjzFPPYAtvo8WFvoaXBo1MQE2EVLB3+46gSgrLmiRIiNQbBVIISxEjWvcN5JjZpKT/NOLX+GVwXlgHHb8l5ZRc4x71oR81urm7mw0R/K8lLDnTF/fFZR7NBzZSOHbz03AkOMcAAB4XGDAfNYcWK4Ga3sErlxhNXcdpBpcYFa3HJkmsfgj394Iofw/QRkQv3L6uM/tp8hBDvzY4B/wrualmmnbYSCZBgGpp3KXXcGDti6L6y5ADjR6CEAsxFct1XOdQQxz1kVrrr2ZUDEpkHVhQ2GgjjhX39x9atEZOma84o9k6p6ssY5VDCNUTQhK7PMw2ba+7FeAmc6y9Lwe/h+rN7V6vJOJkKR4dW3Zi/91IpK3UmFjPPPlcXLslOpDOjsC7i95MV77IFiH4M1Jf9rd6nnjWFC9xH7MIweQIDPVuN1ZpNzRZBlTyaQz2hOjyDkLlLN9TAYYwLGWsTirDjWaML7Bv2jq+j7RtTr9UNOf7ORIEOd2uXz07DVyytwstdIJizC+pTuWJM5XVL1mOIqeOGSB2DcYJB9hQPMnf8izuuwoEjv0eEwv6zp8cK3WZETM8mFzdSGfp2lCTPFH1Op/ObgAAXOfD6RYwNYHQUjwt+SZMQEMErV3P2Cq8o3MlS60Na8RQ1FcNQDwwCTUL+ERwJuCIcf2wS7koubdwN0c+pGu94bIwBt+GSBuPBsCgd/nASoUwJjhCzo389G0Mjaso4FgzonwnoYuQUWvE3UJdqrNKCJEYCTrtKMFSWJdrPIxn9lYs3iqVfCwOa2n5nHOWcOI5ZGvree+b6+SPJtvnr/IR7cPgPlfpDBPaH+1UW8xf8EYTjnhjvjnDKbONLY9v0fqF2s16Wb2FF5TwVGhQJwswDOT/OAXCXGjyz0RueV5jj7p06uQzPPykc/+V9Vao8UCeFj+sURoMHylRFu/tBxM2tXPks9iaC1h/GtEnr6k0S2JmRVwLat4Rhd6q1c2tIKCBuR4W1FfhRt6zY5QRaJtWUero+7NHBYWiqaL24E6yw7kze8XBPOPZFXnOO4nIIBmwocqjvxFNSsIBbMH+kgliICKzsKEWRC+yTVuva5Yt/dkoNLTy/OzfXtcBC+1oTBa8iUlg4MxQ5FCKUbnK72jVcnrOIooSprGDtqyBnqvSnOu4jitbfX90OtnaiNWF7rPpuroFLS9ROyetRnf7JX+9L/ggtn8oJS8W71snTgnzZNR4gs5yKU16cem1IYfkl1MZ4s5lNjIh9ARw2gs+a7wjbd84ttvX9825PgJ8BHZMOhan12jxp/CC8lbzOtBcN0ZsUHfPr4V93793zGFUDXTPKrXauO0GtM0fswep6Cg4RDtS6O3b2JIJGMdnyU+vqdzJlkaK9R46oouTXsxKQogtSZFCAhWZGpGUqmR6neVsnh3DzIw5Md789mQZ2NZCqSUch88zMBX2Rliul3Ukl7XZeQbs6dr94c0Ew+hfOIcZzBTROxlACFgwEDn/3PfjWAAd9sjJ3+6ssq2GP8MuvsSAK+8MWqA4L27mYL/2dxBDyTjABkwAAjgWLrJf6EgG70pXg/+shYgM7sXTs8Cedg5yLyLqzYa9sKF0O2mFaehoymjaIpdgQktj/6a6/HLWB0HxpFQWHEyniEe3xo2siAoHt5fbqdI1IMQxrRu/dz7JOo0LloU2zUo1T3I6DqanvIvg3UGfpegNc2S0YM7D03m22BNDKxoSX7cncxVoakpfizL9y0YvzAXQ60g8YF3YTiZTM+QiUXLo3lVVZy/DhvXYXFH5VxfALUjJ1cBhQR5nyVVV7mWLraPBbPyY0LzgvVsGu4aXHg468euYOnOib6HztHBpckYxylJVR5aMrJM2QHsJEMlTIEIMANnmAO/6cHgNMnmwhCkpc7cpLaUSEW/Lw4vi9VPgddiVqcRrqElVl+DK5sCN0wFHGa2TlRIp6qx4IyiKYGpi7CMmUq4IiPpCdCT9CB59FSlYgTyVK1nTTHfbySMF8XgaA9RW7p69FsoVs0u7L4ZfHLhE39gE8QTgERiHfCZQjkkB3bQSt8LzSuzJUQEMeAHThE+Jv+zb8z3qx9huYsgU2bXE6aaRDk8TpWIWnT8Xm62YPuemhNbJYsm9P596VlstkD/dw29/GS91YIOSnIAN0xnqEUYum8tpqi71hI2j7SWMjr4WsZYj2o1Rrv6kCK7++ARBCjKVbWCIRfVOrxerPVwOa4kLbNJcukqDqotUKq2toQhu9ZWcHPV1iTKutpmlJi1LfjmalvRnK1tw/RVbTu6rbUd2J6p7UQRru3CpartRoOv7YGB3/NeiQA7KVUsW4kQVbIVkcsVqlQlj1AyQrlDyN57ITIOdTdaxYXmT7dZRBbD/zxTIG8xc7kOfpCp1dexNcjXFg1pLfdeMWR95BbJv46jBeOJkyx09Z2wY4y2J2S0NhXXP1HCmKUmsDlJ3i3dkV1Nmd/IMj1y49tyZSkeqmfo6SoyQ8dCW6RdGyQRXvtRrdESL4yK+CQ+dglbSlLZ5KD5OmxHqpqByEVzFz85+3kPsMAuU58SremxpQDtDHprb57HtuwMoiJoBQ+M3MusVbUBRmmtSTTyzUhWjrJN5GqmWg4ZdW/M8LIQZEalwUZ1Tppc1YpuQZipV8aNXqVudoP6sQmYNcZa+NK3hRNltXc9MOE9OXI54arngu+oBvcd8cO++4+OOe6Ep/QfmnKNZvnZSae8b5HZVNQ0smlN+sWvmv1Kz8DoHyZrfPaqbz4QoIBcoWJFSgSSKBUkWLkyQxRX6ka4SR01an22/35Gi1EnVoN6jZo1ifPe/q3fqkWbdilSpUlH+kqGxXb5YofvfvOh7XYUI4l4yUjq/z3hnv0/LGSU4iUneSlIUUpSlopUSys9bDh36CK4kImPnMXB4nwWmbIYYcBh/NlF55x320HfUDnsCGPKUlmG5m0MfsDeTmbM9pH6hCWBWQq3vIDHknUu+UldFobdNpYhjmndrtkQnlW25RYgnPG7V6idt9ISy3RGKDPicZ9j+yCrL6FpplAtDU1OFNfVDF2pnO7Xa49bcoyOWZSQSiLaB8CwHKqQVygqlBWqCnWFpiK7QmvqarAxFxWKiLJboZCr0b/LK0+JTTtVWAn5X8x7KkuhVwM=",
}


if __name__ == "__main__":
    main()
