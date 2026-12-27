#!/usr/bin/env python3
"""rebuild_cut.py F [T...] : rebuild the finished cut cells of ladder file F (e.g. F22_3) on the assembly branch and save the build outputs.

Needs: ATLAS = a checkout of atlas-lean, branch claude/project-thread-rzygeo at or after 2ee50e2fc (mathlib cache fetched);
       SAVE  = a checkout of jaswal-sp4-data on YOUR OWN branch; lake on PATH.
Options (environment): EXTRA (folders with more <F>_<T>.tar, comma-separated), LANES (3), CAPGB (18.5), ONLY (comma-separated cell ids), SAVEGB (0.4: raw size that triggers a save).
Sources: cut-cells/<F>_<T>.tar in the project folder and <F>_<T>.donelist (cell, branch, commit). Every module is checked
against the sha256 in its .done record and for forbidden words. A cell is one `lake build`, single-threaded.
Saves: SAVE/oleans-assembly/<F>/<F>_<T>_<time>.tgz plus <F>.index (one line per archive: time, name, n, "cells", size, sha256) and
<F>.saved (cell ids). Each save is pushed and the remote head compared. A failed save stops the run (exit 4). Restart = same command."""
import sys, os, re, io, json, tarfile, hashlib, subprocess, threading, time
A, S = os.environ['ATLAS'].rstrip('/') + '/', os.environ['SAVE'].rstrip('/') + '/'
LANES, CAP = int(os.environ.get('LANES', 3)), float(os.environ.get('CAPGB', 18.5))
SAVEGB = float(os.environ.get('SAVEGB', 0.4))
CC = os.environ.get('CUTCELLS', '/mnt/project-files/board-1215-sidework/BB7-T2c/cut-cells/')
F = sys.argv[1]
TS = sys.argv[2:] or ['111', '011', '001', '000']
P = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/Cut/%s/' % F
LIB, IR = '.lake/build/lib/lean/' + P, '.lake/build/ir/' + P
O = 'oleans-assembly/%s/' % F
BAD = re.compile(rb'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b')
say = lambda *a: print(time.strftime('%T'), *a, flush=True)
git = lambda *a: subprocess.run(['git', '-C', S, *a], capture_output=True, text=True, check=True).stdout.strip()


def gh(path, ref):
    return subprocess.run(['gh', 'api', '-H', 'Accept: application/vnd.github.raw',
        'repos/chironthecentaur/jaswal-sp4-data/contents/%s?ref=%s' % (path, ref)], capture_output=True, check=True).stdout


def table(T):
    s = open(A + P + 'C%s.lean' % T).read()
    return {'T%s_%s_c%s' % (T, a, b) for a, b in re.findall(r'\bc?_?([0hm]{3}_j[0-9n]+)_(\d+)\b', s)}


def unpack(c, rec, blob):
    """check and write one cell; returns (cell, GB to reserve)"""
    d = json.loads(rec); assert d['cid'] == c
    x = tarfile.open(fileobj=io.BytesIO(blob))
    got = {os.path.basename(m.name): x.extractfile(m).read() for m in x if m.isfile()}
    k = 'K' + c[1:]
    assert set(got) == set(d['sha']) and all(n == k + '.lean' or n.startswith(k + '_') for n in got), c
    for n, s in got.items():
        assert hashlib.sha256(s).hexdigest() == d['sha'][n] and not BAD.search(s), (c, n)
        if not (os.path.exists(A + P + n) and open(A + P + n, 'rb').read() == s):
            open(A + P + n, 'wb').write(s)
    pk = [int(m.group(1)) for l in d['build'] for m in [re.search(r'peak=(\d+)MB', l)] if m]
    return c, min(max(max(pk) / 1024 - 1.6, 2.5), 7.5)


def sources():
    out, miss = [], []
    for T in TS:
        want = table(T); only = os.environ.get('ONLY')
        if only: want &= set(only.split(','))
        b = CC + '%s_%s' % (F, T); dl, tar = {}, {}
        if os.path.exists(b + '.donelist'):
            dl = {l.split()[0]: l.split()[2] for l in open(b + '.donelist') if len(l.split()) > 2}
        if os.path.exists(b + '.tar'):
            t = tarfile.open(fileobj=io.BytesIO(open(b + '.tar', 'rb').read()))
            tar = {os.path.basename(m.name): t.extractfile(m).read() for m in t if m.isfile()}
        for x in filter(None, os.environ.get('EXTRA', '').split(',')):   # more folders with <F>_<T>.tar
            if os.path.exists('%s/%s_%s.tar' % (x, F, T)):
                t = tarfile.open('%s/%s_%s.tar' % (x, F, T))
                for m in t:
                    if m.isfile(): tar.setdefault(os.path.basename(m.name), t.extractfile(m).read())
        for c in sorted(want):
            if c in dl:
                q = 'cut-cells/%s_%s/%s' % (F, T, c); out.append(unpack(c, gh(q + '.done', dl[c]), gh(q + '.tgz', dl[c])))
            elif c + '.done' in tar:
                out.append(unpack(c, tar[c + '.done'], tar[c + '.tgz']))
            else:
                miss.append(c)
    say('%d cells unpacked, %d not found:' % (len(out), len(miss)), *miss)
    return out


built = lambda c: os.path.exists(A + LIB + 'K' + c[1:] + '.olean')
lock, running, todo, fresh, stop = threading.Lock(), {}, [], [], []


def lane():
    while not stop:
        with lock:
            if not todo: return
            c, g, n = todo[0]
            av = int(re.search(r'MemAvailable:\s+(\d+)', open('/proc/meminfo').read()).group(1)) / 2**20
            ok = not running or (sum(running.values()) + g <= CAP and av >= g + 3)
            if ok: todo.pop(0); running[c] = g
        if not ok: time.sleep(3); continue
        t0 = time.time(); L = '/tmp/rebuild_%s_%s.log' % (F, c)
        rc = subprocess.run(['lake', 'build', (P + 'K' + c[1:]).replace('/', '.')], cwd=A, stdout=open(L, 'w'), stderr=subprocess.STDOUT,
                            env=dict(os.environ, LEAN_NUM_THREADS='1')).returncode
        with lock:
            running.pop(c); say(c, 'rc', rc, '%d s' % (time.time() - t0), 'left', len(todo))
            if rc == 0: fresh.append(c)
            elif n < 3: todo.append((c, 7.5, n + 1))   # usually killed for memory: again later, with more room
            else: say('FAILED', c, open(L).read()[-300:])


def outputs(c):
    k = 'K' + c[1:]
    return [d + n for d in (LIB, IR) for n in sorted(os.listdir(A + d)) if re.match(re.escape(k) + r'[._]', n)]


def save(cells):
    os.makedirs(S + O, exist_ok=True); names = []
    for T in TS:
        batch, z = [], 0
        def flush():
            if not batch: return
            time.sleep(1.1); n = '%s_%s_%s.tgz' % (F, T, time.strftime('%m%dT%H%M%S'))
            with tarfile.open(S + O + n, 'w:gz') as t:
                for c in batch:
                    for f in outputs(c):
                        if not f.endswith('.setup.json'): t.add(A + f, f)
            b = open(S + O + n, 'rb').read(); assert len(b) < 95e6, 'archive too big for GitHub: ' + n
            open(S + O + F + '.index', 'a').write('%s %s %d cells %d %s\n' % (time.strftime('%T'), n, len(batch), len(b), hashlib.sha256(b).hexdigest())); names.append(n)
        for c in [c for c in cells if c.startswith('T%s_' % T)]:
            w = sum(os.path.getsize(A + f) for f in outputs(c) if not f.endswith('.setup.json'))
            if batch and z + w > 150e6: flush(); batch, z = [], 0
            batch.append(c); z += w
        flush()
    open(S + O + F + '.saved', 'a').write(''.join(c + '\n' for c in cells))
    git('add', O); git('commit', '-qm', '%s cut cells: build outputs of %d cells (assembly branch)' % (F, len(cells)))
    push()
    for c in cells:   # Lake reads the recorded hashes, so these are no longer needed here
        for f in outputs(c):
            if f.endswith('.setup.json'): os.remove(A + f)
            elif f.endswith('.c'): open(A + f, 'w').close()
    say('saved %d cells in %d archives' % (len(cells), len(names)))


def push():
    br = git('rev-parse', '--abbrev-ref', 'HEAD'); assert br.startswith('claude/'), br
    for i in (2, 4, 8, 16, 0):
        if subprocess.run(['git', '-C', S, 'push', '-q', 'origin', 'HEAD:' + br]).returncode == 0: break
        time.sleep(i)
    assert git('ls-remote', 'origin', 'refs/heads/' + br).split()[0] == git('rev-parse', 'HEAD'), 'remote differs'


def main():
    say('atlas', subprocess.run(['git', '-C', A, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip())
    push()   # an earlier save that never reached the remote goes first
    cells = sources(); sv = S + O + F + '.saved'; done = set(open(sv).read().split()) if os.path.exists(sv) else set()
    cells = [(c, g) for c, g in cells if c not in done]
    fresh.extend(c for c, _ in cells if built(c)); todo.extend((c, g, 1) for c, g in cells if not built(c))
    say(len(done), 'saved before,', len(fresh), 'built but not saved,', len(todo), 'to build')
    ths = [threading.Thread(target=lane) for _ in range(LANES)]; [t.start() for t in ths]
    while True:
        alive = any(t.is_alive() for t in ths)
        with lock: b = list(fresh)
        z = sum(os.path.getsize(A + f) for c in b for f in outputs(c) if not f.endswith('.setup.json')) / 1e9
        if b and (z > SAVEGB or not alive):
            try: save(b)
            except Exception as e: stop.append(1); say('SAVE FAILED', e); [t.join() for t in ths]; sys.exit(4)
            with lock: del fresh[:len(b)]
        if not alive and not fresh: break
        time.sleep(10)
    bad = [c for c, _ in cells if not built(c)]; say('ALL DONE' if not bad else 'NOT BUILT: %s' % bad); sys.exit(bool(bad))


main()
