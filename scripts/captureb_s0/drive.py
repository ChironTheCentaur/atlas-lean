#!/usr/bin/env python3
"""Restart-proof driver for the captureB S0 kernel checks (stdlib only; generation needs numpy).

  python3 scripts/captureb_s0/drive.py gen            # write Capture/S0/*.lean, verify against MANIFEST.sha256
  python3 scripts/captureb_s0/drive.py run [--jobs N] [--rows B1,B2,B3]
  python3 scripts/captureb_s0/drive.py status

`run` builds, in phases, QT<row> (q table + leaf check), Mem<i> (member data), Route<i> (routing check),
Val<row>_<i> (value check), then Route (all pieces chained) and Sum<row> (the theorem reynS0<row>), and
finally prints the axioms of reynS0<row>.  Every module is one `lake build` call of at most a few minutes;
after a restart, rerunning `run` resumes where it stopped: a module is skipped when the ledger
S0/.ledger.jsonl has it green under the same key (sha256 of its source, of OrbitS0.lean and of its S0
imports' keys) and its .olean exists; everything else goes to `lake build`, which itself skips modules
whose trace is up to date.  The ledger records, per finished module, the source sha256, the key, the wall
time, the peak RSS (MB, lake + lean) and the exit code.  A failed check stops the run (it is a real red, not a
flake: report it).
"""
import sys, os, json, time, hashlib, subprocess, threading
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
CAP = 'MathlibExt/Geometry/SpherePackingDimensionFour/Capture'
S0 = os.path.join(ROOT, CAP, 'S0'); MOD = CAP.replace('/', '.') + '.S0.'
LEDGER = os.path.join(S0, '.ledger.jsonl'); MAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'MANIFEST.sha256')
NP = 266
STD = ['propext', 'Classical.choice', 'Quot.sound']

def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()

def gen(argv):
    r = subprocess.run([sys.executable, '-I', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gen_s0.py'), ROOT] + argv)
    if r.returncode: sys.exit('generation failed')
    bad = 0; seen = 0
    for line in open(MAN):
        h, f = line.split(); p = os.path.join(ROOT, f); seen += 1
        if not os.path.exists(p) or sha(p) != h: print('MISMATCH', f); bad += 1
    print(f'manifest: {seen - bad}/{seen} files match'); sys.exit(1 if bad else 0)

def rss_of(pid):
    # peak RSS of the process tree (lake + lean children), sampled
    tot = 0
    try:
        out = subprocess.run(['ps', '-o', 'rss=', '-p', str(pid)], capture_output=True, text=True).stdout
        tot = sum(int(x) for x in out.split())
        for c in subprocess.run(['pgrep', '-P', str(pid)], capture_output=True, text=True).stdout.split():
            tot += rss_of(int(c))
    except Exception: pass
    return tot

def green():
    g = {}
    if os.path.exists(LEDGER):
        for line in open(LEDGER):
            r = json.loads(line)
            if r['exit'] == 0 and 'key' in r: g[r['module']] = r['key']
    return g

OLEAN = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean', CAP, 'S0')

def key(m):
    # done key: the module's bytes, OrbitS0.lean's bytes and (recursively) its S0 imports' keys
    src = os.path.join(S0, m + '.lean'); hh = hashlib.sha256(open(src, 'rb').read())
    hh.update(open(os.path.join(ROOT, CAP, 'OrbitS0.lean'), 'rb').read())
    for line in open(src):
        if line.startswith('public import ' + MOD): hh.update(key(line.split()[-1][len(MOD):]).encode())
    return hh.hexdigest()

def build(m, lock, done):
    h = key(m); t0 = time.time(); peak = 0
    if done.get(m) == h and os.path.exists(os.path.join(OLEAN, m + '.olean')):
        return 0   # finished in an earlier run on these bytes (lake re-verifies the traces in the last phase)
    log = open(os.path.join(S0, '.logs', m + '.log'), 'w')
    p = subprocess.Popen(['lake', 'build', MOD + m], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    while p.poll() is None:
        peak = max(peak, rss_of(p.pid)); time.sleep(2)
    rec = dict(module=m, sha256=sha(os.path.join(S0, m + '.lean')), key=h, exit=p.returncode, wall_s=round(time.time() - t0, 1), peak_mb=peak // 1024,
               at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
    with lock:
        open(LEDGER, 'a').write(json.dumps(rec) + '\n')
        print(json.dumps(rec), flush=True)
    return p.returncode

def phase(mods, jobs, lock):
    todo = list(mods); fails = []; done = green()
    def worker():
        while True:
            with lock:
                if not todo or fails: return
                m = todo.pop(0)
            if build(m, lock, done): fails.append(m)
    ts = [threading.Thread(target=worker) for _ in range(jobs)]
    for t in ts: t.start()
    for t in ts: t.join()
    if fails: sys.exit(f'RED: {fails} failed; see {S0}/.logs/<module>.log')

def run(argv):
    jobs = int(argv[argv.index('--jobs') + 1]) if '--jobs' in argv else 1
    rows = argv[argv.index('--rows') + 1].split(',') if '--rows' in argv else ['B1', 'B2', 'B3']
    os.makedirs(os.path.join(S0, '.logs'), exist_ok=True); lock = threading.Lock()
    subprocess.run(['lake', 'build', CAP.replace('/', '.') + '.OrbitS0'], cwd=ROOT, check=True)
    phase([f'QT{r}' for r in rows] + [f'Mem{i:03d}' for i in range(NP)], jobs, lock)
    phase([f'Route{i:03d}' for i in range(NP)], jobs, lock)
    for r in rows: phase([f'Val{r}_{i:03d}' for i in range(NP)], jobs, lock)
    phase(['Route'] + [f'Sum{r}' for r in rows], 1, lock)
    chk = os.path.join(S0, '.axioms.lean')
    open(chk, 'w').write(''.join(f'import {MOD}Sum{r}\n' for r in rows) +
                         ''.join(f'#print axioms D4Packing.Capture.Files.reynS0{r}\n' for r in rows))
    out = subprocess.run(['lake', 'env', 'lean', chk], cwd=ROOT, capture_output=True, text=True)
    txt = out.stdout + out.stderr; print(txt)
    ok = out.returncode == 0 and all(f"'D4Packing.Capture.Files.reynS0{r}' depends on axioms: [{', '.join(STD)}]" in ' '.join(txt.split()) for r in rows)
    print('AXIOMS', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)

def status(argv):
    done = {}
    if os.path.exists(LEDGER):
        for line in open(LEDGER):
            r = json.loads(line); done[r['module']] = r
    ok = sum(1 for r in done.values() if r['exit'] == 0); bad = [m for m, r in done.items() if r['exit']]
    print(f'{ok} modules finished green, {len(bad)} red {bad}, total wall {sum(r["wall_s"] for r in done.values())/3600:.2f} h')

if __name__ == '__main__':
    {'gen': gen, 'run': run, 'status': status}[sys.argv[1]](sys.argv[2:])
