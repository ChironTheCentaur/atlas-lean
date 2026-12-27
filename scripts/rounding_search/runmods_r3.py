#!/usr/bin/env python3
"""BB5c R3b: build the generated cover modules with a bounded number of parallel lake builds.

Usage: python3 -I runmods_r3.py REPO MODDIR NS WORKERS LOG
  MODDIR (relative to REPO) holds MODULES.json from mkmods_r3.py; NS is its module prefix.
Order: all Lev modules (one lake call), then Step*_j and Lag*_j (WORKERS at a time, lowest level
first), then the Step*/Lag* assemblers, then Cover. Writes one line per module to LOG:
  name rc seconds peak_used_GB
and stops scheduling after the first failure.
"""
import sys, os, json, subprocess, time, threading

repo, moddir, ns, workers, log = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5]
env = dict(os.environ)
env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env["PATH"]
mods = json.load(open(os.path.join(repo, moddir, "MODULES.json")))["mods"]
peak = [0.0]
stop = [False]


def used_gb():
    m = {}
    for line in open("/proc/meminfo"):
        k, v = line.split(":")
        m[k] = int(v.split()[0])
    return (m["MemTotal"] - m["MemAvailable"]) / 1048576


def sampler():
    while not stop[0]:
        peak[0] = max(peak[0], used_gb())
        time.sleep(2)


threading.Thread(target=sampler, daemon=True).start()
logf = open(log, "a")


def build(names):
    t0 = time.time()
    peak[0] = 0.0
    r = subprocess.run(["lake", "build"] + ["%s.%s" % (ns, n) for n in names], cwd=repo, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    dt = time.time() - t0
    out = r.stdout
    if r.returncode != 0:
        open(log + ".%s.err" % names[0], "w").write(out)
    logf.write("%s %d %.0f %.1f\n" % ("+".join(names) if len(names) < 4 else names[0] + "+...",
                                      r.returncode, dt, peak[0]))
    logf.flush()
    return r.returncode


lev = [m for m in mods if m.startswith("Lev")]
if build(lev) != 0:
    sys.exit(1)
chunks = [m for m in mods if (m.startswith("Step") or m.startswith("Lag")) and "_" in m]
chunks.sort(key=lambda m: (int(m[4:6]) if m.startswith("Step") else int(m[3:5]), m))
failed = [False]
lock = threading.Lock()
queue = list(chunks)


def worker():
    while True:
        with lock:
            if not queue or failed[0]:
                return
            m = queue.pop(0)
        if build([m]) != 0:
            failed[0] = True


ts = [threading.Thread(target=worker) for _ in range(workers)]
for t in ts:
    t.start()
for t in ts:
    t.join()
if failed[0]:
    sys.exit(1)
asm = [m for m in mods if (m.startswith("Step") or m.startswith("Lag")) and "_" not in m]
if build(asm) != 0:
    sys.exit(1)
rc = build(["Cover"])
stop[0] = True
sys.exit(rc)
