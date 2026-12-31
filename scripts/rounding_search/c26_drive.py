#!/usr/bin/env python3
"""Restart-proof driver for the c26 cover modules in MathlibExt (one `lake build` per module).

  python3 -I c26_drive.py REPO LEDGER [--max-jobs N] [--min-free-gb G] [--only LISTFILE]

Modules: every .lean in MathlibExt/Geometry/SpherePackingDimensionFour/RoundingSearch/C26 (692, staged
by stage_c26_lib.sh). Order: from the modules' own imports (a module starts only when every C26 module
it imports is done). A module starts only while fewer than N run and MemAvailable >= G GB (default
N=28, G=18: peak per module is <= 16.1 GB; a module launched < 90 s ago counts as 16 GB). Done = a line {"module", "rc": 0, "sha256"} in LEDGER whose
sha256 equals the module's current bytes AND its .olean exists; such modules are skipped on restart.
A red module stops new launches; the driver waits for the running ones, then exits 1.
"""
import sys, os, re, json, time, hashlib, subprocess, threading
repo, ledger = sys.argv[1], sys.argv[2]
arg = lambda k, d: type(d)(sys.argv[sys.argv.index(k) + 1]) if k in sys.argv else d
MAXJ, MINFREE = arg('--max-jobs', 28), arg('--min-free-gb', 18.0)
REL = 'MathlibExt/Geometry/SpherePackingDimensionFour/RoundingSearch/C26'
NS = REL.replace('/', '.')
SRC = os.path.join(repo, REL); OL = os.path.join(repo, '.lake/build/lib/lean', REL)
LOGS = os.path.join(os.path.dirname(os.path.abspath(ledger)), 'logs'); os.makedirs(LOGS, exist_ok=True)
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
mods = sorted(f[:-5] for f in os.listdir(SRC) if f.endswith('.lean') and not f.startswith('GatePlant'))
if '--only' in sys.argv:
    keep = set(open(sys.argv[sys.argv.index('--only') + 1]).read().split())
    mods = [m for m in mods if m in keep]
deps = {m: {l.split()[-1][len(NS) + 1:] for l in open(os.path.join(SRC, m + '.lean'))
            if re.match(r'\s*(public\s+)?import\s+' + re.escape(NS) + r'\.', l)} for m in mods}
assert all(d <= set(mods) for d in deps.values()), 'a module imports a C26 module outside the list'
done = set()
if os.path.exists(ledger):
    for l in open(ledger):
        r = json.loads(l)
        m = r['module']
        if r['rc'] == 0 and m in deps and r['sha256'] == sha(os.path.join(SRC, m + '.lean')) \
                and os.path.exists(os.path.join(OL, m + '.olean')):
            done.add(m)
print(f'{len(mods)} modules, {len(done)} already done', flush=True)
def free_gb():
    for l in open('/proc/meminfo'):
        if l.startswith('MemAvailable:'): return int(l.split()[1]) / 1048576
running, red, lock = {}, [], threading.Lock()
starts = []   # launch times: a module started < 90 s ago is counted as 16 GB not yet visible in MemAvailable
def rss(pid):
    # VmRSS (kB) of pid and all its descendants (lake + lean)
    try: t = int(open(f'/proc/{pid}/status').read().split('VmRSS:')[1].split()[0])
    except Exception: t = 0
    for c in subprocess.run(['pgrep', '-P', str(pid)], capture_output=True, text=True).stdout.split():
        t += rss(int(c))
    return t
COST = {}   # optional prior seconds per module (C26_COSTS.tsv: PC wall seconds at 81f8a4af7), for longest-first scheduling
if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'C26_COSTS.tsv')):
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'C26_COSTS.tsv')):
        a = l.split()
        if len(a) == 2: COST[a[0]] = float(a[1])
def run(m):
    t0 = time.time(); peak = 0
    with open(os.path.join(LOGS, m + '.log'), 'w') as lg:
        p = subprocess.Popen(['lake', 'build', NS + '.' + m], cwd=repo, stdout=lg, stderr=subprocess.STDOUT)
        while p.poll() is None:
            peak = max(peak, rss(p.pid)); time.sleep(5)
    rec = dict(module=m, rc=p.returncode, sha256=sha(os.path.join(SRC, m + '.lean')),
               wall_s=round(time.time() - t0), peak_mb=peak // 1024, at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
    with lock:
        open(ledger, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
        running.pop(m)
        (done.add(m) if p.returncode == 0 else red.append(m))
while True:
    with lock:
        ready = [m for m in mods if m not in done and m not in running and deps[m] <= done]
        if red and not running: break
        if not red and not ready and not running: break
        young = sum(1 for t in starts if time.time() - t < 90)
        if not red and ready and len(running) < MAXJ and free_gb() - 16 * young >= MINFREE:
            # longest first among the ready ones (COSTS.tsv; unknown = 4000 s)
            m = max(ready, key=lambda x: (COST.get(x, 4000.0), x)); running[m] = threading.Thread(target=run, args=(m,)); running[m].start()
            starts.append(time.time()); continue
        if not running and ready and not red and free_gb() < MINFREE and not starts:
            sys.exit(f'MemAvailable {free_gb():.1f} GB < --min-free-gb {MINFREE}: nothing can start')
    time.sleep(2)
print('RED' if red else ('ALL DONE' if len(done) == len(mods) else 'STOPPED'), red, f'{len(done)}/{len(mods)}', flush=True)
sys.exit(1 if red or len(done) != len(mods) else 0)
