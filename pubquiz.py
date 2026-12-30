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


COMMON_CSS = r'''@font-face{font-family:Dela;src:url(/font/dela) format("woff2");font-display:swap}
@font-face{font-family:Zen;font-weight:500;src:url(/font/zen500) format("woff2");font-display:swap}
@font-face{font-family:Zen;font-weight:700 900;src:url(/font/zen700) format("woff2");font-display:swap}
:root{--red:#cc1e2d;--deep:#a01020;--ink:#26060c;--paper:#fff;--blush:#ffdcd6;--spark:#ffdb2b;color-scheme:light}
*{box-sizing:border-box;min-width:0}
[hidden]{display:none!important}
body{margin:0;background:var(--red);color:var(--paper);font:500 1rem/1.45 Zen,"Avenir Next",system-ui,sans-serif;-webkit-text-size-adjust:100%}
h1,h2,h3,.big{font-family:Dela,"Arial Black",system-ui,sans-serif;font-weight:400;line-height:1.12;margin:0;text-wrap:balance;overflow-wrap:anywhere}
p,ul,ol{margin:0;padding:0;list-style:none}
b{font-weight:700}
button,input,select{font:inherit;color:inherit;border-radius:.6rem}
button{border:0;cursor:pointer;touch-action:manipulation;-webkit-tap-highlight-color:transparent}
button:disabled{opacity:.45;cursor:default}
:focus-visible{outline:3px solid var(--spark);outline-offset:3px}
.dial{display:block;width:100%;height:auto}
.dial text{font-family:Dela,"Arial Black",sans-serif;text-anchor:middle;dominant-baseline:central}
@media (prefers-reduced-motion:reduce){*,*::before,*::after{animation:none!important;transition:none!important}}'''

COMMON_JS = r'''const $=i=>document.getElementById(i);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const letter=i=>'ABCDEF'[i];
const plural=(n,w)=>n+' '+w+(n===1?'':'s');
const num=n=>Number.isInteger(n)?String(n):String(+n.toFixed(2));
const nth=n=>n+(n%100>10&&n%100<14?'th':['th','st','nd','rd'][n%10]||'th');
let S=null,offset=0;
const now=()=>Date.now()/1000+offset;

/* A clock face. As a timer, the hand sweeps towards 12 and the yellow part is the time left. */
const at=(a,r)=>{const t=(a-90)*Math.PI/180;return (100+r*Math.cos(t)).toFixed(2)+' '+(100+r*Math.sin(t)).toFixed(2)};
const wedge=(a,b,r)=>b-a>=359.9?`M100 ${100-r}A${r} ${r} 0 1 1 99.99 ${100-r}Z`:`M100 100L${at(a,r)}A${r} ${r} 0 ${b-a>180?1:0} 1 ${at(b,r)}Z`;
const ticks=(r1,r2)=>Array.from({length:12},(_,i)=>`<path d="M${at(i*30,i?r1:r1-5)}L${at(i*30,r2)}" stroke="#26060c" stroke-width="${i?3:7}" stroke-linecap="round"/>`).join('');
const dial=cls=>`<svg class="dial ${cls||''}" viewBox="0 0 200 200" role="img" aria-label="Time left"><circle cx="100" cy="100" r="99" fill="#fff"/><path class="w" fill="#ffdb2b"/>${ticks(84,92)}<path class="h" stroke="#26060c" stroke-width="7" stroke-linecap="round"/><circle cx="100" cy="100" r="36" fill="#26060c"/><text class="n" x="100" y="99" font-size="34" fill="#fff"></text></svg>`;
function setDial(el,left,total,text){
  if(!el)return;
  const f=total?Math.max(0,Math.min(1,left/total)):0,a=360*(1-f);
  el.querySelector('.w').setAttribute('d',f>0?wedge(a,360,78):'M0 0');
  el.querySelector('.h').setAttribute('d',`M100 100L${at(a,74)}`);
  const n=el.querySelector('.n');if(n.textContent!==text)n.textContent=text;
}
const hourClock=h=>`<svg class="dial" viewBox="0 0 200 200" aria-hidden="true"><circle cx="100" cy="100" r="99" fill="#fff"/><path d="${wedge(h%12*30,360,78)}" fill="#ffdb2b"/>${ticks(84,92)}<path d="M100 100L${at(h%12*30,52)}" stroke="#26060c" stroke-width="11" stroke-linecap="round"/><path d="M100 100L100 24" stroke="#cc1e2d" stroke-width="6" stroke-linecap="round"/><circle cx="100" cy="100" r="9" fill="#26060c"/></svg>`;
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
<meta name="theme-color" content="#cc1e2d"><title>Pub quiz</title>
<style>
/*COMMON_CSS*/
html,body{height:100%}
body{display:flex;flex-direction:column;min-height:100dvh;font-size:17px;padding:env(safe-area-inset-top) env(safe-area-inset-right) env(safe-area-inset-bottom) env(safe-area-inset-left)}
#top{display:flex;align-items:center;gap:12px;padding:12px 18px;background:var(--deep)}
#top div{flex:1}#top b{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
#top span{font-size:14px;color:var(--blush)}
#top button{background:none;text-decoration:underline;padding:12px 0 12px 12px;font-size:14px;color:var(--blush)}
#link{background:var(--ink);text-align:center;padding:10px;font-weight:700}
main{flex:1;display:flex;flex-direction:column;gap:18px;padding:22px 18px 28px;width:100%;max-width:560px;margin:0 auto}
main.mid{justify-content:center}
h1{font-size:clamp(28px,8.5vw,40px)}h2{font-size:clamp(20px,5.6vw,25px);line-height:1.25}
.soft{color:var(--blush)}
form{display:grid;gap:12px}
label{font-weight:700}
input{width:100%;min-height:58px;padding:0 16px;border:0;background:var(--paper);color:var(--ink);font-size:20px;font-weight:700}
input::placeholder{color:#8a5a60;font-weight:500}
.go{min-height:58px;background:var(--spark);color:var(--ink);font-weight:700;font-size:19px;padding:0 18px}
.plain{min-height:52px;background:var(--deep);font-weight:700;padding:8px 16px}
.stack{display:grid;gap:10px}
.err{background:var(--ink);border-radius:.6rem;padding:12px 14px}
.head{display:grid;grid-template-columns:1fr 84px;gap:14px;align-items:center}
.opts{display:grid;gap:12px}
.opt{display:grid;grid-template-columns:44px 1fr;align-items:center;gap:12px;width:100%;min-height:66px;padding:10px 14px;background:var(--paper);color:var(--ink);text-align:left;font-weight:700;font-size:19px;line-height:1.25}
.opt i{font:400 22px Dela,"Arial Black",sans-serif;color:var(--red);text-align:center}
.opt.on{background:var(--spark)}.opt.on i{color:var(--ink)}
.opt:disabled{opacity:1}.opt:disabled:not(.on){background:var(--blush)}
.ours{background:var(--deep);border-radius:.6rem;padding:14px 16px}
.ours b{display:block;font-size:22px;line-height:1.25;overflow-wrap:anywhere}
.card{background:var(--paper);color:var(--ink);border-radius:1rem;padding:18px}
.card p{font-size:15px}.card .big{font-size:clamp(24px,7vw,32px);margin-top:2px}
.card.yes{background:var(--spark)}
.rank{display:flex;align-items:baseline;gap:14px}.rank .big{font-size:clamp(64px,22vw,96px);line-height:1}
.table li{display:grid;grid-template-columns:34px 1fr auto auto;gap:10px;align-items:baseline;padding:11px 14px;border-top:1px solid #ffffff38}
.table li:first-child{border:0}.table li.me{background:var(--paper);color:var(--ink);border-radius:.6rem;font-weight:700}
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
<meta name="theme-color" content="#cc1e2d"><title>Pub quiz, big screen</title>
<style>
/*COMMON_CSS*/
html{font-size:clamp(14px,.62vw + 1.02vh,34px)}
html,body{height:100%}
body{display:grid;grid-template-rows:auto minmax(0,1fr) auto;overflow:hidden}
#top{display:flex;align-items:center;gap:1.6rem;padding:.7rem 1.8rem;background:var(--deep);min-height:5.6rem}
#top.bare{background:none;min-height:0;padding-bottom:0}#top>b{font-size:1.25rem}#where{color:var(--blush);flex:1}#mid{font-weight:700}
#corner{display:flex;align-items:center;gap:.9rem;text-align:right;font-size:.88rem;line-height:1.35}
#corner .qr{width:5.2rem;height:5.2rem}
.qr{background:#fff;display:block}
#link{position:fixed;inset:0 0 auto;z-index:9;background:var(--ink);text-align:center;padding:.8rem;font-weight:700}
#stage{padding:2rem 2.6rem;overflow:hidden;position:relative}
#bar{display:flex;align-items:center;gap:.7rem;padding:.7rem 1.8rem;background:var(--deep);transition:opacity .4s}
#bar button{min-height:2.9rem;padding:0 1.1rem;background:var(--red);font-weight:700}
#bar .go,#panel .go{background:var(--spark);color:var(--ink)}
#bar .go{font-size:1.15rem;padding:0 1.6rem}
#say{flex:1;color:var(--blush)}#say.bad{color:var(--spark);font-weight:700}
.idle #bar button:not(.go){opacity:.35}

.lobby{height:100%;display:grid;grid-template-columns:min(46vw,calc(100vh - 13rem)) minmax(0,1fr);gap:3.4rem;align-items:center}
.face{position:relative;aspect-ratio:1;width:100%}
.face .qr{position:absolute;inset:22%;width:56%;height:56%}
.face .run{transform-origin:100px 100px;animation:run 60s linear infinite}
@keyframes run{to{transform:rotate(360deg)}}
.lobby h1{font-size:clamp(2.2rem,4.3vw,4.6rem)}
.lobby .how{font-size:1.35rem;margin:1.1rem 0 .3rem;max-width:34ch}
.lobby .url{font-size:1.6rem;font-weight:700;overflow-wrap:anywhere}
.lobby .none{background:var(--ink);padding:1rem;border-radius:.6rem;font-size:1.2rem}
.chips{display:flex;flex-wrap:wrap;gap:.7rem}
.chips li{background:var(--deep);padding:.55rem 1rem;border-radius:.6rem;font-weight:700;font-size:1.25rem}
.chips li small{font-weight:500;font-size:.9rem;color:var(--blush);margin-left:.5rem}
.chips li.in{background:var(--spark);color:var(--ink)}
.lobby .chips{margin-top:1.8rem}.lobby .many{gap:.45rem;margin-top:1.1rem}.lobby .many li{font-size:1rem;padding:.35rem .7rem}.lobby .many small{font-size:.8rem}

.intro{height:100%;display:grid;grid-template-columns:min(40vw,calc(100vh - 14rem)) minmax(0,1fr);gap:4rem;align-items:center}
.intro h1{font-size:clamp(2.6rem,6vw,6.4rem)}.intro p{font-size:1.6rem}.intro .meta{margin-bottom:.8rem}.intro .soft{margin-top:1rem}
.soft{color:var(--blush)}

.q{height:100%;display:grid;grid-template:minmax(0,1fr) auto/minmax(0,1fr) min(24vw,38vh);gap:1.6rem 3rem}
.q .meta{font-size:1.25rem;margin-bottom:.8rem}
.qt{font-size:clamp(1.8rem,calc(4.4vw - var(--long,0)*1.5vw),5rem)}
.opts{display:grid;grid-template-columns:1fr 1fr;gap:1rem;margin-top:2rem}
.opts li{background:var(--paper);color:var(--ink);border-radius:.8rem;display:grid;grid-template-columns:3.2rem 1fr;align-items:center;min-height:5.4rem;padding:.6rem 1.2rem .6rem .8rem;font-size:1.75rem;font-weight:700;line-height:1.2}
.opts i{font:400 1.9rem Dela,"Arial Black",sans-serif;color:var(--red);text-align:center}
.type{margin-top:2rem;font-size:1.6rem}
.q aside{align-self:center;text-align:center;font-size:1.3rem;font-weight:700}.q aside p{margin-top:1rem}
.q .chips{grid-column:1/-1}
.last .dial{animation:beat 1s infinite}@keyframes beat{0%{transform:scale(1.05)}40%{transform:none}}

.rev{height:100%;display:grid;grid-template-columns:minmax(0,1.05fr) minmax(0,1fr);gap:3rem;align-items:center}
.rev .meta{font-size:1.25rem;margin-bottom:.8rem}
.rev h1{font-size:clamp(1.5rem,calc(2.9vw - var(--long,0)*.8vw),3.4rem)}
.ans{background:var(--paper);color:var(--ink);border-radius:1rem;padding:1.2rem 1.6rem 1.5rem;margin-top:1.8rem;animation:pop .45s .5s both cubic-bezier(.2,1.4,.5,1)}
.ans .big{font-size:clamp(2.2rem,4.4vw,4.8rem)}
@keyframes pop{from{transform:scale(.7);opacity:0}}
.marks{display:grid;gap:.6rem;align-content:center;max-height:100%}
.marks button{width:100%;display:grid;grid-template-columns:minmax(0,1.15fr) minmax(0,1fr) 2.2rem;gap:1rem;align-items:center;text-align:left;background:var(--deep);padding:0 1.1rem;height:min(4.4rem,calc((100vh - 17rem)/var(--n) - .6rem));font-size:min(1.35rem,calc((100vh - 17rem)/var(--n)*.36));animation:late .4s 1.3s both}
.marks b,.marks span{overflow:hidden;display:-webkit-box;-webkit-box-orient:vertical;-webkit-line-clamp:var(--lines,2);line-height:1.15;overflow-wrap:anywhere}
.marks .ok{background:var(--spark);color:var(--ink)}
.marks svg{width:1.8rem;height:1.8rem;fill:none;stroke:currentColor;stroke-width:4;stroke-linecap:round;stroke-linejoin:round}
@keyframes late{from{opacity:0;transform:translateX(2rem)}}
.tip{font-size:.95rem;color:var(--blush);margin-top:.3rem}
.still *{animation:none!important}

.score{height:100%;display:grid;grid-template-rows:auto minmax(0,1fr);gap:1.4rem}
.score h1{font-size:clamp(2rem,3.8vw,4rem)}
.board{position:relative;--h:min(6.4rem,calc((100vh - 21rem)/var(--n)))}
.board li{position:absolute;left:0;right:0;height:calc(var(--h)*.87);display:grid;grid-template-columns:3.4rem minmax(0,1fr) 5rem 6rem;align-items:center;gap:1rem;transform:translateY(calc(var(--h)*var(--pos)));transition:transform 1.1s cubic-bezier(.5,0,.2,1);font-size:clamp(1rem,calc(var(--h)*.33),2rem)}
.board .pos{font-family:Dela,"Arial Black",sans-serif;text-align:right;font-size:1.25em}
.board .lane{height:100%;border-radius:.6rem;background:var(--deep);position:relative;display:flex;align-items:center;padding:0 1.2rem;overflow:hidden}
.board .fill{position:absolute;inset:0;background:var(--paper);transform-origin:left;transform:scaleX(var(--w));transition:transform 1.4s cubic-bezier(.3,0,.2,1);border-radius:.6rem}
.board .nm{position:relative;font-weight:700;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;background:var(--ink);padding:.15em .6em;border-radius:.4rem}
.board .lead .fill{background:var(--spark)}
.board .plus{font-weight:700;opacity:0;transition:opacity .4s;text-align:right}.board.go .plus{opacity:1}
.board .tot{font-family:Dela,"Arial Black",sans-serif;font-size:1.45em;text-align:right}

.final{height:100%;display:grid;grid-template-columns:minmax(0,1.5fr) minmax(0,1fr);gap:3rem;align-items:end}
.final.solo{grid-template-columns:minmax(0,1fr)}
.final h1{font-size:clamp(2.2rem,4.6vw,5rem);margin-bottom:1.4rem;animation:pop .6s 3.6s both}
.pod{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:1rem;align-items:end;height:min(46vh,28rem)}
.pod div{background:var(--paper);color:var(--ink);border-radius:.9rem .9rem 0 0;padding:1.1rem .8rem;text-align:center;display:flex;flex-direction:column;gap:.2rem;transform-origin:bottom;animation:rise .7s both cubic-bezier(.2,1.1,.4,1);overflow:hidden}
.pod .p1{height:100%;background:var(--spark);animation-delay:2.8s}.pod .p2{height:74%;animation-delay:1.6s}.pod .p3{height:54%;animation-delay:.5s}
.pod .big{font-size:clamp(1.8rem,3vw,3.2rem)}.pod b{font-size:1.4rem;line-height:1.2;overflow-wrap:anywhere}
@keyframes rise{from{transform:translateY(102%);opacity:0}}
.rest li{display:grid;grid-template-columns:2.6rem minmax(0,1fr) auto;gap:.8rem;padding:.6rem 0;font-size:1.3rem;border-top:1px solid #ffffff45}
#conf{position:fixed;inset:0;width:100%;height:100%;pointer-events:none;z-index:5}

#panel{position:fixed;inset:0 0 0 auto;width:min(30rem,100vw);background:var(--paper);color:var(--ink);z-index:8;overflow-y:auto;padding:1.4rem 1.5rem 2rem;font-size:max(15px,1rem);box-shadow:0 0 0 100vmax #26060c99}
#panel h2{font-size:1.35rem;margin:1.5rem 0 .6rem}#panel h2:first-child{margin-top:0}
#panel button,#panel select,#panel input[type=text]{min-height:44px;padding:0 .8rem;background:var(--blush);border:0;font-weight:700}
#panel input[type=text],#panel select{width:100%}
#panel .t{display:grid;grid-template-columns:minmax(0,1fr) auto auto auto;gap:.4rem;margin-bottom:.4rem}
#panel .row{display:flex;gap:.5rem;flex-wrap:wrap;margin-top:.5rem}
#panel label{display:block;margin:.7rem 0 .3rem;font-weight:700}
#panel .chk{display:flex;gap:.6rem;align-items:flex-start;font-weight:500}#panel .chk input{width:22px;height:22px;flex:none;accent-color:var(--red);margin:0}
#panel .hint{font-size:.92rem;color:#6d3a42}
#panel .qr{width:11rem;height:11rem;margin-top:.6rem}
#panel #x{position:sticky;top:0;float:right}

@media (max-width:760px){
  html{font-size:15px}body{overflow:auto;height:auto;min-height:100%}
  #top{min-height:0;flex-wrap:wrap;gap:.4rem 1rem}#corner{display:none}
  #stage{padding:1.2rem;overflow:visible}
  .lobby,.intro,.rev,.final,.q{grid-template:none;height:auto;gap:1.4rem}
  .lobby .face{width:min(78vw,340px);margin:auto}.intro>div:first-child{width:50vw;margin:auto}
  .q aside{width:44vw;margin:auto;order:-1}.opts{grid-template-columns:1fr}
  #top>b{display:none}#where{flex-basis:100%}
  .marks button{height:3.6rem;font-size:1rem}.board li{grid-template-columns:1.8rem minmax(0,1fr) 2.2rem 2.6rem;gap:.5rem;font-size:1rem}.board .lane{padding:0 .5rem}.board{height:calc(var(--h)*var(--n));--h:4rem}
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
  return `<svg class="qr" viewBox="0 0 ${n+2*b} ${n+2*b}" shape-rendering="crispEdges" role="img" aria-label="QR code to join"><path fill="#fff" d="M0 0h${n+2*b}v${n+2*b}H0z"/><path fill="#26060c" d="${d}"/></svg>`;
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
const face=u=>`<div class="face"><svg class="dial" viewBox="0 0 200 200" aria-hidden="true"><circle cx="100" cy="100" r="99" fill="#fff"/>${ticks(86,94)}<circle class="run" cx="100" cy="6" r="4.5" fill="#cc1e2d"/></svg>${qr(u)}</div>`;
const screens={
  lobby(){stage.innerHTML=`<div class="lobby"><div id="lf"></div><div><h1>${esc(S.title)}</h1><p class="how">Scan with your phone and type your team name. Same name means same team.</p><p class="url" id="lu"></p><ul class="chips" id="chips"></ul></div></div>`},
  intro(){stage.innerHTML=`<div class="intro"><div>${hourClock(12-(S.rounds-1-S.round))}</div><div><p class="meta">Round ${S.round+1} of ${S.rounds}</p><h1>${esc(S.roundName)}</h1><p style="margin-top:1.4rem">${plural(S.count,'question')}${S.points!=null?', '+pts(S.points)+' each':''}</p>${S.note?`<p class="soft">${esc(S.note)}</p>`:''}</div></div>`},
  q(){
    const q=S.q;lastTick=99;
    stage.innerHTML=`<div class="q"><div style="--long:${long(q.text)}"><p class="meta">${S.round==='tb'?'Tie-break':`Question ${S.index+1} of ${S.count}`}${q.points?', '+pts(q.points):''}</p><h1 class="qt">${esc(q.text)}</h1>${
      q.kind==='mc'?`<ol class="opts">${q.options.map((o,i)=>`<li><i>${letter(i)}</i><span>${esc(o)}</span></li>`).join('')}</ol>`
      :`<p class="type">${q.kind==='number'?'Closest wins. Type a number on your phone'+(q.unit?', in '+esc(q.unit):'')+'.':'Type your answer on your phone.'}</p>`}</div>
      <aside id="side">${dial()}<p id="qs"></p></aside><ul class="chips" id="chips"></ul></div>`;
  },
  reveal(){stage.innerHTML=`<div class="rev" id="rev"><div style="--long:${long(S.q.text)}"><p class="meta">${S.round==='tb'?'Tie-break':`Answer ${S.index+1} of ${S.count}`}</p><h1>${esc(S.q.text)}</h1><div class="ans"><p>Answer${S.q.kind==='mc'?' '+letter(S.answerIndex):''}</p><div class="big">${esc(S.answer)}</div></div></div><ul class="marks" id="marks"></ul></div>`;
    setTimeout(()=>{if($('rev'))$('rev').classList.add('still')},2200)},
  scores(){
    const T=S.teams,b4=[...T].sort((a,b)=>a.prev-b.prev||a.name.localeCompare(b.name)),max=Math.max(1,...T.map(t=>Math.max(t.total,t.before)));
    stage.innerHTML=`<div class="score"><h1>${S.lastScores?'After the last round':`After round ${S.round+1} of ${S.rounds}`}</h1><ul class="board" id="board" style="--n:${T.length}">${T.map(t=>`<li data-t="${t.id}" style="--pos:${b4.indexOf(t)};--w:${Math.max(0,t.before)/max}"><span class="pos">${t.prev}</span><div class="lane"><div class="fill"></div><span class="nm">${esc(t.name)}</span></div><span class="plus">+${num(t.total-t.before)}</span><span class="tot">${num(t.before)}</span></li>`).join('')}</ul></div>`;
    const step=S.step;
    setTimeout(()=>{if(S.step===step&&$('board'))settle(true)},1300);
  },
  final(){
    const T=S.teams,top=T.filter(t=>t.rank===1),pod=[T[1],T[0],T[2]],rest=T.slice(3);
    stage.innerHTML=`<div class="final ${rest.length?'':'solo'}"><div><h1>${esc(top.map(t=>t.name).join(' & '))} ${top.length>1?'win':'wins'}!</h1><div class="pod">${pod.map((t,i)=>t?`<div class="p${[2,1,3][i]}"><span class="big">${nth(t.rank)}</span><b>${esc(t.name)}</b><span>${pts(t.total)}${t.crown?', won the tie-break':''}</span></div>`:'<span></span>').join('')}</div></div>${rest.length?`<ul class="rest">${rest.map(t=>`<li><b>${t.rank}</b><span>${esc(t.name)}</span><b>${num(t.total)}</b></li>`).join('')}</ul>`:''}</div>`;
    const step=S.step;setTimeout(()=>{if(S.step===step){confetti();cheer()}},3400);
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
  $('where').textContent=S.phase==='lobby'||S.phase==='final'?'':S.round==='tb'?'Tie-break':`Round ${S.round+1} of ${S.rounds}: ${S.roundName}`;
  if(qrFor!==S.url){qrFor=S.url;$('cqr').innerHTML=qr(S.url);$('curl').textContent=bare(S.url)}
  $('corner').hidden=S.phase==='lobby'||!S.url;$('top').classList.toggle('bare',S.phase==='lobby');
  if(built!==key){built=key;$('conf')&&$('conf').remove();screens[S.phase]()}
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

/* ---------- confetti: the red paper left in the street after midnight ---------- */
function confetti(){
  if(matchMedia('(prefers-reduced-motion:reduce)').matches)return;
  const c=document.createElement('canvas');c.id='conf';document.body.append(c);
  const x=c.getContext('2d');c.width=innerWidth;c.height=innerHeight;
  const P=Array.from({length:240},()=>({x:Math.random()*c.width,y:-Math.random()*c.height,r:4+Math.random()*9,s:2+Math.random()*4,a:Math.random()*6,k:['#ffdb2b','#fff','#a01020','#26060c'][Math.random()*4|0]}));
  const t0=performance.now();
  (function f(){
    if(!c.isConnected)return;const t=(performance.now()-t0)/1000;x.clearRect(0,0,c.width,c.height);
    let alive=0;P.forEach(p=>{p.y+=p.s;p.x+=Math.sin(t*2+p.a);if(p.y>c.height+20&&t<9)p.y=-20;if(p.y<c.height+20)alive++;x.save();x.translate(p.x,p.y);x.rotate(p.a+t*p.s);x.fillStyle=p.k;x.fillRect(-p.r,-p.r/3,p.r*2,p.r*.7);x.restore()});
    if(alive)requestAnimationFrame(f);else c.remove();
  })();
}

/* ---------- teams and settings ---------- */
function openPanel(){
  const s=S.settings,p=$('panel');p.hidden=false;
  p.innerHTML=`<button id="x" type="button">Close</button><h2>Teams</h2><div id="pt"></div><p class="hint">Edit a name and press Enter to rename. + and − correct a score.</p>
  <h2>Pace</h2><label for="secs">Time per question</label><select id="secs">${[15,20,30,45,60,90,0].map(n=>`<option value="${n}" ${n===s.seconds?'selected':''}>${n?n+' seconds':'No time limit'}</option>`).join('')}</select>
  <label class="chk"><input type="checkbox" id="auto" ${s.auto?'checked':''}><span><b>Autopilot.</b> Questions and answers move on by themselves. It always stops at the scores until you press the yellow button.</span></label>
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
input{background:#fff;color:var(--ink)}button{background:var(--spark);color:var(--ink)}a{color:#fff}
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

# Fonts: Dela Gothic One and Zen Kaku Gothic New (SIL Open Font License)
FONTS = {
    "dela": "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",
    "zen500": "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",
    "zen700": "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",
}


if __name__ == "__main__":
    main()
