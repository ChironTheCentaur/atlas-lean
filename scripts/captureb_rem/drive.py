#!/usr/bin/env python3
"""Restart-proof driver for the captureB remainder kernel checks (stdlib only; generation needs numpy).

  python3 scripts/captureb_rem/drive.py gen            # write Capture/Rem/*.lean, verify against MANIFEST.sha256
  python3 scripts/captureb_rem/drive.py run [--jobs N] [--rows B1,B2,B3] [--no-final]
  python3 scripts/captureb_rem/drive.py status

Run it AFTER the S0 job (scripts/captureb_s0/drive.py run): `gen` reads Capture/S0/s0_pieces.json, and the
Final<row> modules import S0/Sum<row>.

`run` builds, in phases: RT and Row<row> (the row data, ~4 min each); the literal trees Tree<row>_<i> and
G2Tree<row>_<g>_<c>; the checks Seg<row>_<i> (35 per row, ~1 min each) and G2Seg<row>_<g>_<c> (13 per Gram
term, ~1 min each); Gram<row>_<g> and Check<row> (the certificate from the S0 sum and the final walk as
hypotheses); then Fin<row> (the final walk), Final<row> (checkB<row>) and All (capBOrbitYDataCheck), and
prints their axioms.  Every module is one `lake build` call of a few minutes at most.  After a restart,
rerunning `run` resumes: a module is skipped when the ledger Rem/.ledger.jsonl has it green under the same
key (sha256 of its source, of OrbitRem.lean and OrbitS0.lean, and of its Rem/S0 imports' keys) and its
.olean exists.  The ledger records per module the source sha256, the key, wall time, peak RSS (MB, lake +
lean) and the exit code.  A failed check stops the run: it is a real red, report it.
Memory: a Seg or G2Seg check peaks near 10 GB, so keep --jobs at most (RAM in GB) / 11.
"""
import sys, os, json, time, hashlib, subprocess, threading
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
CAP = 'MathlibExt/Geometry/SpherePackingDimensionFour/Capture'
REM = os.path.join(ROOT, CAP, 'Rem'); S0 = os.path.join(ROOT, CAP, 'S0')
MODR = CAP.replace('/', '.') + '.Rem.'; MODS = CAP.replace('/', '.') + '.S0.'
LEDGER = os.path.join(REM, '.ledger.jsonl'); MAN = os.path.join(HERE, 'MANIFEST.sha256')
STD = ['propext', 'Classical.choice', 'Quot.sound']
OLEAN = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean', CAP, 'Rem')

def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()

def gen(argv):
    for r in ['B1', 'B2', 'B3']:
        x = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'gen_rem.py'), ROOT, r] + argv)
        if x.returncode: sys.exit(f'generation of {r} failed')
    bad = 0; seen = 0
    for line in open(MAN):
        h, f = line.split(); p = os.path.join(ROOT, f); seen += 1
        if not os.path.exists(p) or sha(p) != h: print('MISMATCH', f); bad += 1
    print(f'manifest: {seen - bad}/{seen} files match'); sys.exit(1 if bad else 0)

def rss_of(pid):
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

def key(path):
    hh = hashlib.sha256(open(path, 'rb').read())
    for f in ('OrbitRem.lean', 'OrbitS0.lean'): hh.update(open(os.path.join(ROOT, CAP, f), 'rb').read())
    for line in open(path):
        if line.startswith('public import ' + MODR): hh.update(key(os.path.join(REM, line.split()[-1][len(MODR):] + '.lean')).encode())
        elif line.startswith('public import ' + MODS): hh.update(key(os.path.join(S0, line.split()[-1][len(MODS):] + '.lean')).encode())
    return hh.hexdigest()

def build(m, lock, done):
    src = os.path.join(REM, m + '.lean'); h = key(src); t0 = time.time(); peak = 0
    if done.get(m) == h and os.path.exists(os.path.join(OLEAN, m + '.olean')): return 0
    log = open(os.path.join(REM, '.logs', m + '.log'), 'w')
    p = subprocess.Popen(['lake', 'build', MODR + m], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    while p.poll() is None:
        peak = max(peak, rss_of(p.pid)); time.sleep(2)
    rec = dict(module=m, sha256=sha(src), key=h, exit=p.returncode, wall_s=round(time.time() - t0, 1), peak_mb=peak // 1024,
               at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
    with lock:
        open(LEDGER, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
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
    if fails: sys.exit(f'RED: {fails} failed; see {REM}/.logs/<module>.log')

def mods(prefix):
    return sorted(f[:-5] for f in os.listdir(REM) if f.startswith(prefix) and f.endswith('.lean'))

def run(argv):
    jobs = int(argv[argv.index('--jobs') + 1]) if '--jobs' in argv else 1
    rows = argv[argv.index('--rows') + 1].split(',') if '--rows' in argv else ['B1', 'B2', 'B3']
    os.makedirs(os.path.join(REM, '.logs'), exist_ok=True); lock = threading.Lock()
    subprocess.run(['lake', 'build', CAP.replace('/', '.') + '.OrbitRem'], cwd=ROOT, check=True)
    phase(['RT'] + [f'Row{r}' for r in rows], 1, lock)
    for r in rows:
        phase(mods(f'Tree{r}_') + mods(f'G2Tree{r}_'), jobs, lock)
        phase(mods(f'Seg{r}_') + mods(f'G2Seg{r}_'), jobs, lock)
        phase(mods(f'Gram{r}_') + [f'Check{r}'], 1, lock)
    if '--no-final' in argv: print('stopped before the final walk (--no-final)'); return
    phase([f'Fin{r}' for r in rows] + [f'Final{r}' for r in rows] + (['All'] if len(rows) == 3 else []), 1, lock)
    chk = os.path.join(REM, '.axioms.lean')
    names = [f'checkB{r}' for r in rows] + (['capBOrbitYDataCheck'] if len(rows) == 3 else [])
    open(chk, 'w').write(''.join(f'import {MODR}Final{r}\n' for r in rows) + (f'import {MODR}All\n' if len(rows) == 3 else '') +
                         ''.join(f'#print axioms D4Packing.Capture.Files.{n}\n' for n in names))
    out = subprocess.run(['lake', 'env', 'lean', chk], cwd=ROOT, capture_output=True, text=True)
    txt = out.stdout + out.stderr; print(txt)
    ok = out.returncode == 0 and all(f"'D4Packing.Capture.Files.{n}' depends on axioms: [{', '.join(STD)}]" in ' '.join(txt.split()) for n in names)
    print('AXIOMS', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)

def status(argv):
    done = {}
    if os.path.exists(LEDGER):
        for line in open(LEDGER):
            r = json.loads(line); done[r['module']] = r
    ok = sum(1 for r in done.values() if r['exit'] == 0); bad = [m for m, r in done.items() if r['exit']]
    tot = len([f for f in os.listdir(REM) if f.endswith('.lean')]) if os.path.isdir(REM) else 0
    print(f'{ok}/{tot} modules finished green, {len(bad)} red {bad}, total wall {sum(r["wall_s"] for r in done.values())/3600:.2f} h')

if __name__ == '__main__':
    {'gen': gen, 'run': run, 'status': status}[sys.argv[1]](sys.argv[2:])
