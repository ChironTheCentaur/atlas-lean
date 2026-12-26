#!/usr/bin/env python3
"""Restart-proof driver: u*v pair charts for the ladder box files' pair rows (one row = one piece).

Usage (atlas-lean root, after `lake build MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel`):
    python3 -I scripts/jaswal_ladder/uv/driver_uv.py DEP RUNS [N m ...]      default: the 8 box files
Per row: export the deposit's own pair row (export_ladder_rows.py), generate the module
(uv_charts.py --round 64, plus the per-row options in OPTS), build it with `lake env lean`, and
check that `charts0` depends on the standard axioms only. Each record goes to RUNS/uv/state.jsonl
(append + fsync) with the json sha256, the module sha256 and the deposit file sha256; a row whose
last record is ok on the same module sha is skipped, so a restart loses at most the row in flight.
Built modules are copied to RUNS/uv/modules/. Prints UV_DRIVER_DONE ok=K fail=F.
"""
import sys, os, json, hashlib, subprocess, time, shutil
ROOT = os.getcwd()
HERE = os.path.join(ROOT, 'scripts/jaswal_ladder/uv')
DEST = os.path.join(ROOT, 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/UV')
NS = 'D4Packing.CasePairs.Ladder.UV'
BOX = [(22, 6), (22, 7), (22, 8), (22, 9), (23, 5), (23, 6), (23, 7), (23, 8)]
OPTS = {'N22m8_p01': ['--scale', '100', '--fmax', '10'], 'N22m9_p00': ['--scale', '100', '--fmax', '10']}
ONLY = os.environ.get('UV_ONLY')  # comma-separated row names, for tests
STD = "depends on axioms: [propext, Classical.choice, Quot.sound]"
TIMEOUT = int(os.environ.get('UV_TIMEOUT', '10800'))

def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def record(st, rec):
    with open(st, 'a') as f:
        f.write(json.dumps(rec) + '\n'); f.flush(); os.fsync(f.fileno())
def done_set(st):
    ok = {}
    if os.path.exists(st):
        for line in open(st):
            try: r = json.loads(line)
            except ValueError: continue
            if r.get('stage') == 'build': ok[r['row']] = r if r.get('ok') else None
    return {k: v['module_sha'] for k, v in ok.items() if v}

def build(mod, name):
    """Build a copy of the module with `#print axioms charts0` appended; returns (ok, secs, peak_kB, note)."""
    tmp = os.path.join(DEST, name + 'Ax.lean')
    src = open(mod).read()
    src = src.replace('namespace %s.%s\n' % (NS, name), 'namespace %s.%sAx\n' % (NS, name))
    src = src.replace('end %s.%s\n' % (NS, name), 'end %s.%sAx\n' % (NS, name))
    src += '\n#print axioms %s.%sAx.charts0\n' % (NS, name)
    open(tmp, 'w').write(src)
    t0 = time.time(); peak = 0
    p = subprocess.Popen(['lake', 'env', 'lean', tmp], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = b''
    import threading
    def rd():
        nonlocal out
        out = p.stdout.read()
    th = threading.Thread(target=rd); th.start()
    while p.poll() is None:
        try:
            for pid in [p.pid] + [int(x) for x in subprocess.run(['pgrep', '-P', str(p.pid)], capture_output=True, text=True).stdout.split()]:
                for line in open('/proc/%d/status' % pid):
                    if line.startswith('VmRSS'): peak = max(peak, int(line.split()[1]))
        except (OSError, ValueError): pass
        if time.time() - t0 > TIMEOUT: p.kill(); break
        time.sleep(5)
    th.join(); os.remove(tmp)
    txt = out.decode(errors='replace')
    errs = sum(1 for l in txt.splitlines() if 'error' in l)
    ok = (p.returncode == 0 and errs == 0 and STD in txt and 'sorryAx' not in txt)
    return ok, round(time.time() - t0), peak, ('rc=%s errors=%d std_axioms=%s' % (p.returncode, errs, STD in txt)), txt[-2000:]

def main():
    dep, runs = sys.argv[1], sys.argv[2]
    rest = [int(x) for x in sys.argv[3:]]
    files = list(zip(rest[::2], rest[1::2])) if rest else BOX
    W = os.path.join(runs, 'uv'); os.makedirs(os.path.join(W, 'rows'), exist_ok=True)
    os.makedirs(os.path.join(W, 'modules'), exist_ok=True)
    st = os.path.join(W, 'state.jsonl'); nok = nfail = 0
    for N, m in files:
        subprocess.run([sys.executable, '-I', os.path.join(HERE, 'export_ladder_rows.py'), dep, str(N), str(m),
                        os.path.join(W, 'rows')], check=True, stdout=subprocess.DEVNULL)
        dsha = sha('%s/certificates/ladders/N%d/m%d.json' % (dep, N, m))
        for pr in ('00', '01', '11'):
            name = 'N%dm%d_p%s' % (N, m, pr)
            if ONLY and name not in ONLY.split(','): continue
            js = os.path.join(W, 'rows', name + '.json'); mod = os.path.join(DEST, name + '.lean')
            g = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'uv_charts.py'), js, mod, '--ns', NS,
                                '--round', '64'] + OPTS.get(name, []), capture_output=True, text=True)
            gline = (g.stdout.strip().splitlines() or [''])[-1]
            if g.returncode != 0 or not gline.startswith('UV_OK'):
                record(st, dict(stage='gen', row=name, ok=False, out=g.stdout[-500:] + g.stderr[-500:]))
                nfail += 1; print('GEN_FAIL', name, flush=True); continue
            msha = sha(mod)
            if done_set(st).get(name) == msha:
                print('SKIP', name, '(built ok on module', msha[:12] + ')', flush=True); nok += 1; continue
            ok, secs, peak, note, tail = build(mod, name)
            record(st, dict(stage='build', row=name, ok=ok, secs=secs, peak_kB=peak, note=note,
                            json_sha=sha(js), module_sha=msha, deposit_sha=dsha, gen=gline,
                            tail=None if ok else tail))
            if ok: shutil.copy(mod, os.path.join(W, 'modules', name + '.lean')); nok += 1
            else: nfail += 1
            print(('OK' if ok else 'FAIL'), name, secs, 's', peak // 1024, 'MB', note, flush=True)
    print('UV_DRIVER_DONE ok=%d fail=%d' % (nok, nfail))

if __name__ == '__main__':
    main()
