"""BB3-R6b driver: build the scalar-tree pieces restart-proof.

usage: python3 -I drive.py --atlas <atlas-lean checkout> --data <R5 data dir> --state <persistent dir>
                           [--jobs J] [--only ID ...] [--timeout-min 55] [--stop-after-min M]

* Generates every piece's Lean files with gen_tree.py (deterministic; unchanged bytes are not rewritten, so lake's
  traces of finished modules stay valid).
* A piece is DONE when <state>/done/<id>.json exists and records the same source sha256 as the manifest. Done pieces
  are skipped; everything else is (re)built with `lake build <its modules>`. After a restart, run the same command
  again: at most the pieces that were running are lost (each is under an hour; most leaves ~10-15 min).
* A piece starts only when all its deps are DONE, so two concurrent `lake build`s never build the same module.
* --jobs J runs up to J pieces at once. Choose J = floor((free RAM - 2 GiB) / per-piece peak) from the job spec.
* Each piece writes <state>/logs/<id>.log; peak RSS and wall time go into the done marker.
"""
import argparse, hashlib, json, os, resource, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("--atlas", required=True); ap.add_argument("--data", required=True); ap.add_argument("--state", required=True)
ap.add_argument("--jobs", type=int, default=1); ap.add_argument("--only", nargs="*"); ap.add_argument("--timeout-min", type=float, default=55)
ap.add_argument("--stop-after-min", type=float, default=0, help="start no new piece after this many minutes (0 = no limit)")
a = ap.parse_args()
HERE = Path(__file__).resolve().parent
ATLAS, STATE = Path(a.atlas).resolve(), Path(a.state).resolve()
(STATE / "done").mkdir(parents=True, exist_ok=True); (STATE / "logs").mkdir(exist_ok=True)
MAN = STATE / "manifest.json"

def log(*m):
    line = time.strftime("%Y-%m-%dT%H:%M:%S ") + " ".join(map(str, m))
    print(line, flush=True)
    with open(STATE / "driver.log", "a") as f: f.write(line + "\n")

# 1. generate (all pieces; ~1 s per tensor)
t0 = time.time()
subprocess.run([sys.executable, "-I", str(HERE / "gen_tree.py"), a.data, str(ATLAS), str(MAN)], check=True)
man = json.loads(MAN.read_text())
pieces = {p["id"]: p for p in man["pieces"]}
log("generated", len(pieces), "pieces in %.0fs" % (time.time() - t0))

KEY = {}
def key(i):
    """sha256 of the piece's own sources and its deps' keys: a changed checkpoint invalidates every leaf below it."""
    if i not in KEY:
        p = pieces[i]
        KEY[i] = hashlib.sha256(json.dumps([p["sha256"], [key(d) for d in p["deps"]]]).encode()).hexdigest()
    return KEY[i]

def is_done(p):
    f = STATE / "done" / f"{p['id']}.json"
    if not f.exists(): return False
    d = json.loads(f.read_text())
    return d.get("key") == key(p["id"]) and d.get("exit") == 0

def run(p):
    lf = STATE / "logs" / f"{p['id']}.log"
    t = time.time()
    with open(lf, "w") as out:
        try:
            r = subprocess.run(["python3", str(HERE / "rss.py"), "lake", "build", *p["modules"]], cwd=ATLAS, stdout=out,
                               stderr=subprocess.STDOUT, timeout=a.timeout_min * 60)
            code = r.returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    txt = lf.read_text(errors="replace")
    rss = [l for l in txt.splitlines() if l.startswith("RSS_PEAK_GiB=")]
    rec = {"id": p["id"], "key": key(p["id"]), "sha256": p["sha256"], "exit": code, "wall_s": round(time.time() - t), "rss": rss[-1] if rss else None,
           "modules": p["modules"], "finished": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    if code == 0 and ("error:" in txt or "declaration uses 'sorry'" in txt):
        rec["exit"] = "log-has-error"                  # an exit code alone is not the property (CLAUDE.md)
    if rec["exit"] == 0:
        tmp = STATE / "done" / f".{p['id']}.tmp"; tmp.write_text(json.dumps(rec)); os.replace(tmp, STATE / "done" / f"{p['id']}.json")
    else:
        (STATE / "logs" / f"{p['id']}.FAILED.json").write_text(json.dumps(rec))
    return rec

want = set(a.only) if a.only else set(pieces)
todo = [i for i in pieces if i in want and not is_done(pieces[i])]
log("todo", len(todo), "of", len(want), "(done", len(want) - len(todo), ")")
failed, running, start = set(), {}, time.time()
with ThreadPoolExecutor(max_workers=a.jobs) as ex:
    while todo or running:
        stop = a.stop_after_min and (time.time() - start) > a.stop_after_min * 60
        ready = [i for i in todo if all(is_done(pieces[d]) for d in pieces[i]["deps"])] if not stop else []
        blocked = [i for i in todo if any(d in failed for d in pieces[i]["deps"])]
        for i in blocked: todo.remove(i); failed.add(i); log("SKIP", i, "(a dependency failed)")
        while ready and len(running) < a.jobs:
            i = ready.pop(0); todo.remove(i); running[ex.submit(run, pieces[i])] = i; log("START", i)
        if not running:
            if todo and not stop: log("STUCK: nothing ready", todo[:5]); break
            break
        fin, _ = wait(list(running), return_when=FIRST_COMPLETED)
        for f in fin:
            i = running.pop(f); r = f.result()
            log("DONE" if r["exit"] == 0 else "FAIL", i, r["exit"], r["wall_s"], "s", r["rss"])
            if r["exit"] != 0: failed.add(i)
left = [i for i in pieces if i in want and not is_done(pieces[i])]
log("finished: done", len(want) - len(left), "of", len(want), "failed", sorted(failed)[:10])
sys.exit(1 if left else 0)
