#!/usr/bin/env python3
"""Restart-proof driver, split form: each pair row is cut into piece modules (uv_charts.py --split),
and each piece is one checkpoint of under an hour.

Usage (atlas-lean root, elan on PATH):
    python3 -I scripts/jaswal_ladder/uv/driver_uv_split.py DEP RUNS [N m ...]      default: the 8 box files
Per row: export the deposit's pair row, generate `<row>/Row.lean`, `<row>/P<i>.lean` (one strip, or up to 8
corner pieces each) and the assembly `<row>.lean`, then `lake build` the parts ONE AT A TIME in import order,
each with a cap of UV_PART_TIMEOUT s (default 3600). After each part builds, its build outputs
(.lake/build/{lib/lean,ir}/<path>.*) are copied to RUNS/uv/split/<row>/ and a record goes to RUNS/uv/state.jsonl
(append + fsync) with the part's source sha256. On a restart a part whose last record is ok on the same sha has its
outputs copied back first, so lake finds it up to date and the restart loses at most the part in flight.
Last, `#print axioms charts0` must show the standard axioms only. A part over the cap is recorded as failed and the
row is reported for the PC list. Prints UV_SPLIT_DONE ok=K fail=F pc=[...].
"""
import sys, os, json, hashlib, subprocess, time, shutil, glob, threading
ROOT = os.getcwd()
HERE = os.path.join(ROOT, 'scripts/jaswal_ladder/uv')
REL = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/UV'
DEST = os.path.join(ROOT, REL)
NS = 'D4Packing.CasePairs.Ladder.UV'
BOX = [(22, 6), (22, 7), (22, 8), (22, 9), (23, 5), (23, 6), (23, 7), (23, 8)]
OPTS = {'N22m8_p01': ['--scale', '100', '--fmax', '10'], 'N22m9_p00': ['--scale', '100', '--fmax', '10', '--split-strips', '3']}
ONLY = os.environ.get('UV_ONLY')
STD = "depends on axioms: [propext, Classical.choice, Quot.sound]"
TIMEOUT = int(os.environ.get('UV_PART_TIMEOUT', '3600'))
BUILD = os.path.join(ROOT, '.lake/build')

def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def record(st, rec):
    with open(st, 'a') as f:
        f.write(json.dumps(rec) + '\n'); f.flush(); os.fsync(f.fileno())
def ok_parts(st):
    d = {}
    if os.path.exists(st):
        for line in open(st):
            try: r = json.loads(line)
            except ValueError: continue
            if r.get('stage') in ('part', 'axioms'): d[(r['stage'], r['mod'])] = r['src_sha'] if r.get('ok') else None
    return d
def outputs(mod):
    p = mod.replace('.', '/')
    return [f for sub in ('lib/lean', 'ir') for f in glob.glob(os.path.join(BUILD, sub, p + '.*'))]

def run(cmd, cap):
    """Run cmd; returns (rc or None on timeout, secs, peak_kB of the process tree, output)."""
    t0 = time.time(); peak = 0
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    buf = []
    th = threading.Thread(target=lambda: buf.append(p.stdout.read())); th.start()
    killed = False
    while p.poll() is None:
        try:
            tree = subprocess.run(['pgrep', '-g', str(p.pid)], capture_output=True, text=True).stdout.split()
            rss = 0
            for pid in tree:
                for line in open('/proc/%s/status' % pid):
                    if line.startswith('VmRSS'): rss += int(line.split()[1])
            peak = max(peak, rss)
        except (OSError, ValueError): pass
        if time.time() - t0 > cap:
            os.killpg(p.pid, 9); killed = True; break
        time.sleep(5)
    p.wait(); th.join()
    return (None if killed else p.returncode), round(time.time() - t0), peak, (buf[0] if buf else b'').decode(errors='replace')

def main():
    dep, runs = sys.argv[1], sys.argv[2]
    rest = [int(x) for x in sys.argv[3:]]
    files = list(zip(rest[::2], rest[1::2])) if rest else BOX
    W = os.path.join(runs, 'uv'); os.makedirs(os.path.join(W, 'rows'), exist_ok=True)
    st = os.path.join(W, 'state.jsonl'); nok = nfail = 0; pc = []
    for N, m in files:
        subprocess.run([sys.executable, '-I', os.path.join(HERE, 'export_ladder_rows.py'), dep, str(N), str(m),
                        os.path.join(W, 'rows')], check=True, stdout=subprocess.DEVNULL)
        dsha = sha('%s/certificates/ladders/N%d/m%d.json' % (dep, N, m))
        for pr in ('00', '01', '11'):
            name = 'N%dm%d_p%s' % (N, m, pr)
            if ONLY and name not in ONLY.split(','): continue
            js = os.path.join(W, 'rows', name + '.json'); top = os.path.join(DEST, name + '.lean')
            g = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'uv_charts.py'), js, top, '--ns', NS,
                                '--round', '64', '--split'] + OPTS.get(name, []), capture_output=True, text=True)
            lines = g.stdout.strip().splitlines()
            spl = [l for l in lines if l.startswith('UV_SPLIT ')]
            if g.returncode != 0 or not any(l.startswith('UV_OK') for l in lines) or not spl:
                record(st, dict(stage='gen', row=name, ok=False, out=g.stdout[-500:] + g.stderr[-500:]))
                nfail += 1; print('GEN_FAIL', name, flush=True); continue
            parts = spl[0].split('parts=')[1].split(',')
            order = parts                          # emit_split's order: Row, P0..Pn, then the assembly
            topq = '%s.%s' % (REL.replace('/', '.'), name)
            assert order[0].endswith('.Row') and order[-1] == topq, order
            tag = lambda q: 'TOP' if q == topq else q.split('.')[-1]
            save = os.path.join(W, 'split', name); os.makedirs(save, exist_ok=True)
            row_ok = True; total = 0
            for q in order:
                src = os.path.join(ROOT, q.replace('.', '/') + '.lean'); ssha = sha(src)
                if ok_parts(st).get(('part', q)) == ssha:
                    sd = os.path.join(save, tag(q))
                    for sub in ('lib/lean', 'ir'):
                        for f in glob.glob(os.path.join(sd, sub.replace('/', '_'), '*')):
                            dst = os.path.join(BUILD, sub, os.path.dirname(q.replace('.', '/')), os.path.basename(f))
                            if not os.path.exists(dst):
                                os.makedirs(os.path.dirname(dst), exist_ok=True); shutil.copy2(f, dst)
                    print('SKIP', q, flush=True); continue
                rc, secs, peak, out = run(['lake', 'build', q], TIMEOUT); total += secs
                errs = [l for l in out.splitlines() if 'error' in l]
                ok = (rc == 0 and not errs)
                record(st, dict(stage='part', row=name, mod=q, ok=ok, secs=secs, peak_kB=peak, rc=rc,
                                src_sha=ssha, json_sha=sha(js), deposit_sha=dsha, tail=None if ok else out[-1500:]))
                print(('PART_OK' if ok else 'PART_FAIL'), q, secs, 's', peak // 1024, 'MB',
                      'TIMEOUT' if rc is None else 'rc=%s' % rc, flush=True)
                if not ok:
                    row_ok = False
                    if rc is None: pc.append(name)
                    break
                sd = os.path.join(save, tag(q))
                if os.path.isdir(sd): shutil.rmtree(sd)
                for sub in ('lib/lean', 'ir'):
                    os.makedirs(os.path.join(sd, sub.replace('/', '_')), exist_ok=True)
                for f in outputs(q):
                    sub = 'lib_lean' if '/lib/lean/' in f else 'ir'
                    shutil.copy2(f, os.path.join(sd, sub, os.path.basename(f)))
                shutil.copy2(src, os.path.join(sd, os.path.basename(src)))
            if not row_ok:
                nfail += 1; continue
            ax = os.path.join(W, 'ax_%s.lean' % name)
            open(ax, 'w').write('import %s\n#print axioms %s.%s.charts0\n' % (topq, NS, name))
            rc, secs, peak, out = run(['lake', 'env', 'lean', ax], 1800)
            ok = rc == 0 and STD in out and 'sorryAx' not in out and 'error' not in out
            record(st, dict(stage='axioms', row=name, mod=topq, ok=ok, src_sha=sha(top), out=out[-500:]))
            print(('OK' if ok else 'AX_FAIL'), name, 'parts=%d' % len(order), 'build_secs=%d' % total, flush=True)
            nok += ok; nfail += (not ok)
    print('UV_SPLIT_DONE ok=%d fail=%d pc=%s' % (nok, nfail, pc), flush=True)

if __name__ == '__main__':
    main()
