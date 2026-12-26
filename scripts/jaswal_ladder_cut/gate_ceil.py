#!/usr/bin/env python3
"""Gate of the cosine-ceiling cut cells (T2a/CeilCut.lean, CeilTab.lean of F23_3 / F23_4, gen_fexcut.py --ceil).

usage: gate_ceil.py NAME CID DUMP.tsv.gz DEPOSIT_DIR [--jobs 2]     (from the atlas-lean root; DEPOSIT_DIR has m3.json, m4.json)
The cell must already be built by cell_driver.py. Prints one line per check and GATE PASS / GATE FAIL last.

  A  hashes of every file under test, and the commit
  B  `#print axioms` of the theorems and of the cell: exactly the three standard ones (control: a planted sorry is seen)
  C  the cell's statement, restated here by hand with the ceilings `Tab.kapQ` of its three sides
  D  CeilTab.lean = what gen_ceiltab.py writes from the deposit file (control: an altered deposit file is refused)
  E  without --ceil the search fails on this cell; with it, it closes and gives the built modules, byte for byte
  F  planted errors in the cell: Lean must refuse the named theorem of the planted module, AND prove that the same
     check evaluates to `false` (a "failed to reduce" alone would not show that the check saw the error)
"""
import sys, os, re, subprocess, hashlib, json, glob, tempfile, shutil, argparse
from concurrent.futures import ThreadPoolExecutor
ap = argparse.ArgumentParser(); ap.add_argument('file'); ap.add_argument('cid'); ap.add_argument('dump'); ap.add_argument('dep')
ap.add_argument('--jobs', type=int, default=2)
a = ap.parse_args()
F, C, T = a.file, a.cid, a.cid[1:4]
ROOT = os.getcwd(); KIT = 'scripts/jaswal_ladder_cut'
PD = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs'
PM = PD.replace('/', '.'); NS = 'D4Packing.CasePairs'
CD = '%s/Ladder/Cut/%s' % (PD, F); CM = CD.replace('/', '.')
CT = CD + '/CeilTab.lean'
BASE = 'K' + C[1:]
TMP = tempfile.mkdtemp(prefix='gate_ceil_')
STD = {'propext', 'Classical.choice', 'Quot.sound'}
bad = []


def say(ok, name, info=''):
    print('%-4s %s %s' % ('PASS' if ok else 'FAIL', name, info), flush=True)
    if not ok:
        bad.append(name)


def run(cmd, **k):
    return subprocess.run(cmd, capture_output=True, text=True, **k)


def lean(src, tag):
    p = '%s/%s.lean' % (TMP, tag)
    open(p, 'w').write(src)
    r = run(['lake', 'env', 'lean', p])
    return r.returncode, r.stdout + r.stderr


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


# A
print('commit', run(['git', 'rev-parse', 'HEAD']).stdout.strip(), 'cell', F, C)
CELLF = sorted(glob.glob('%s/%s.lean' % (CD, BASE)) + glob.glob('%s/%s_[DPTQ]*.lean' % (CD, BASE)))
CELLF = [p for p in CELLF if re.fullmatch(re.escape(BASE) + r'(_D|_P\d+|_T\d*|_Q)?\.lean', os.path.basename(p))]
SRC = [PD + '/T2a/CeilChart.lean', PD + '/T2a/CeilCut.lean'] + ['%s/Ladder/Cut/%s/CeilTab.lean' % (PD, f) for f in ('F23_3', 'F23_4')] + \
      ['%s/%s' % (KIT, f) for f in ('gen_ceiltab.py', 'gen_fexcut.py', 'treesearch.c', 'split_cell.py', 'cell_driver.py', 'gate_ceil.py')]
for p in SRC + CELLF:
    print('sha256', sha(p), p)
dirty = run(['git', 'status', '--porcelain', '--'] + SRC).stdout.strip()
say(not dirty, 'A committed', dirty.replace('\n', '; '))
r = run(['lake', 'build', '--no-build', CM + '.' + BASE, PM + '.Ladder.Cut.F23_3.CeilTab', PM + '.Ladder.Cut.F23_4.CeilTab'])
say(r.returncode == 0, 'A oleans up to date with these sources', '' if r.returncode == 0 else (r.stdout + r.stderr)[-300:])

# B
names = [NS + '.T2a.CeilCut.' + n for n in ('tripleBoundK_rowT_cut', 'TripleBoundK.of_tripleBound', 'cellOKK_of_cutPieces',
                                            'cellOKK_of_cutPieces_groups')] + ['%s.Ladder.Cut.%s.%s.cell' % (NS, F, BASE), 'planted']
rc, out = lean('import %s.%s\ntheorem planted : (2 : Nat) = 3 := sorry\n' % (CM, BASE) + ''.join('#print axioms %s\n' % n for n in names), 'ax')
ax = {m.group(1): set(m.group(2).replace('\n', ' ').replace(' ', '').split(','))
      for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)}
say(set(ax) == set(names), 'B every theorem reported', str(sorted(set(names) - set(ax))))
for n in names[:-1]:
    say(ax.get(n) == STD, 'B axioms ' + n, ','.join(sorted(ax.get(n, []))))
say(ax.get('planted') == {'sorryAx'}, 'B control: a planted sorry is seen')

# C
Fs, Js, k = re.match(r'T\d{3}_([0hm]{3})_j(n|\d+)_c(\d+)$', C).groups()
J = '∅' if Js == 'n' else '{%s}' % ', '.join(Js)
t = '(%s, %s, %s)' % tuple(T)
STMT = '''import %s.%s
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx D4Packing.MarkedBridge
open %s.Ladder.%s %s.Ladder.%s.Tab
example (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (hg : 0 ≤ Charts.gram fun e => (chartXC (CutTab.bq %s) (CutTab.wq %s) %s
      %s.Ladder.Cut.%s.C%s.c%s_j%s_%s e).ev z)
    (h01 : (chartXC (CutTab.bq %s) (CutTab.wq %s) %s %s.Ladder.Cut.%s.C%s.c%s_j%s_%s 0).ev z ≤ (kapQ %s %s : ℝ))
    (h02 : (chartXC (CutTab.bq %s) (CutTab.wq %s) %s %s.Ladder.Cut.%s.C%s.c%s_j%s_%s 1).ev z ≤ (kapQ %s %s : ℝ))
    (h12 : (chartXC (CutTab.bq %s) (CutTab.wq %s) %s %s.Ladder.Cut.%s.C%s.c%s_j%s_%s 2).ev z ≤ (kapQ %s %s : ℝ)) :
    0 ≤ ((rowPiecesC tab ubar %s (CutTab.L %s) (CutTab.bq %s) (CutTab.wq %s) %s
      %s.Ladder.Cut.%s.C%s.c%s_j%s_%s).map (QE.ev z)).sum :=
  %s.Ladder.Cut.%s.%s.cell z hz hg (by intro e; fin_cases e; exacts [h01, h02, h12])
'''


def stmt(ks):
    cn = (NS, F, T, Fs, Js, k)
    args = [CM, BASE, NS, F, NS, F, t, t, J, *cn]
    for i, j in ks:
        args += [t, t, J, *cn, i, j]
    return STMT % tuple(args + [t, t, t, t, J, *cn, NS, F, BASE])


sides = [(T[0], T[1]), (T[0], T[2]), (T[1], T[2])]
wrong = [('1', '1') if s == ('0', '0') else ('0', '0') for s in sides]
rc, out = lean(stmt(sides), 'stmt')
say(rc == 0 and 'error' not in out and 'sorry' not in out, 'C statement restated by hand', out[:300].replace('\n', ' '))
rc, out = lean(stmt(wrong), 'stmtw')
say(rc != 0 and 'mismatch' in out, 'C control: other sides\' ceilings are refused')

# D
for m in (3, 4):
    f = 'F23_%d' % m
    o = '%s/%s.lean' % (TMP, f)
    r = run([sys.executable, '-I', KIT + '/gen_ceiltab.py', '%s/m%d.json' % (a.dep, m), '23', str(m), o])
    p = '%s/Ladder/Cut/%s/CeilTab.lean' % (PD, f)
    say(r.returncode == 0 and open(o).read() == open(p).read(), 'D %s CeilTab is the deposit\'s upper_cos' % f)
    d = json.load(open('%s/m%d.json' % (a.dep, m))); d['upper_cos'][0][1] += 1; d['upper_cos'][1][0] += 1
    alt = '%s/alt%d.json' % (TMP, m); json.dump(d, open(alt, 'w'))
    r = run([sys.executable, '-I', KIT + '/gen_ceiltab.py', alt, '23', str(m), o + 'x'])
    say(r.returncode != 0 and 'deposit file is not the one' in r.stderr and not os.path.exists(o + 'x'), 'D control: altered %s refused' % f)

# E
FM = {'0': 'some false', 'h': 'some true', 'm': 'none'}
D = '%s.Ladder.%s' % (NS, F)


def gen(tag, *extra):
    b = BASE + tag
    r = run([sys.executable, '-I', KIT + '/gen_fexcut.py', a.dump, C, '%s/%s.lean' % (TMP, b), '--mod', CM + '.' + b, '--data', F,
             '--cells', '%s.C%s' % (CM, T), '--cellns', '%s.Ladder.Cut.%s.C%s' % (NS, F, T), '--cellname', 'c%s_j%s_%s' % (Fs, Js, k),
             '--chartJ', J, '--chartF', '![%s]' % ', '.join(FM[c] for c in Fs), '--sys', D + '.Tab.sysC',
             '--tidx', str(['000', '001', '011', '111'].index(T)), '--tabns', D, '--opens', D + '.Tab'] + list(extra))
    m = re.search(r'"stats": (\{.*\})\}', r.stdout)
    return r.returncode, json.loads(m.group(1)) if m else {}, r.stderr


def split(b, d):
    os.makedirs(d, exist_ok=True)
    env = dict(os.environ, LCUT_QGROUP='1', LCUT_PBUDGET='24000000')
    subprocess.run([sys.executable, '-I', KIT + '/split_cell.py', '%s/%s.lean' % (TMP, b), d, CM + '.' + b], check=True,
                   capture_output=True, env=env)


for prec in ([], ['--Bp', '96', '--Br', '64']):
    rc, st, _ = gen('_old', '--stopfails', '0', '--treeonly', *prec)
    say(rc == 2 and st['fail'] > 0, 'E without the ceilings the cell fails %s' % ' '.join(prec), json.dumps(st))
rc, st, _ = gen('', '--ceil', CT)
say(rc == 0 and st['fail'] == 0 and len(st.get('nets', [])) > 1, 'E with the ceilings it closes', json.dumps(st))
split(BASE, TMP + '/real')
g = {os.path.basename(p): sha(p) for p in glob.glob(TMP + '/real/*.lean')}
say(g == {os.path.basename(p): sha(p) for p in CELLF}, 'E regenerated modules = built modules', '%d files' % len(g))

# F: plant -> (module suffix, theorem that must be refused)
PLANTS = {'field': ('P', r'hp_0'), 'leaf': ('T', r'hchk_\w+'), 'ceil': ('Q', r'hcon_[1-3]'), 'con': ('T', r'hchk_\w+'),
          'cleaf': ('T', r'hchk_\w+')}


def plant(p):
    b = BASE + '_' + p
    rc, st, err = gen('_' + p, '--ceil', CT, '--plant', p)
    if rc:
        return [(False, 'F %s generated' % p, err[-300:])]
    d = TMP + '/' + p; split(b, d)
    suf, thm = PLANTS[p]
    res = []
    dmod = '%s/%s_D.lean' % (CD, b)
    shutil.copy(d + '/%s_D.lean' % b, dmod)
    try:
        r = run(['lake', 'build', '%s.%s_D' % (CM, b)])
        if r.returncode:
            return [(False, 'F %s data module builds' % p, (r.stdout + r.stderr)[-300:])]
        for f in sorted(glob.glob('%s/%s_%s*.lean' % (d, b, suf))):
            src = open(f).read()
            decls = [(src[:m.start()].count('\n') + 2, m.group(1)) for m in re.finditer(r'\ntheorem (\w+)', src)]
            if not any(re.fullmatch(thm, n) for _, n in decls):
                continue
            rc, out = lean(src, 'pl_%s' % p)
            red = set()
            for m in re.finditer(r':(\d+):\d+: error', out):
                red.add([n for l, n in decls if l <= int(m.group(1))][-1])
            res.append((rc != 0 and bool(red) and all(re.fullmatch(thm, n) for n in red), 'F %s refused at' % p, ' '.join(sorted(red))))
            # twin: exactly the refused theorems, with `= false`
            i0 = src.index('\ntheorem '); i1 = re.search(r'\nend \S+\s*$', src).start()
            parts = [q for q in re.split(r'\n(?=theorem )', src[i0 + 1:i1]) if re.match(r'theorem (\w+)', q).group(1) in red]
            tw = [re.sub(r'= true := by', '= false := by', q) for q in parts]
            okt = bool(tw) and all(x != y for x, y in zip(tw, parts))
            rc, out = lean(src[:i0 + 1] + '\n\n'.join(tw) + src[i1:], 'tw_%s' % p)
            res.append((okt and rc == 0 and 'error' not in out and 'sorry' not in out, 'F %s: the same check is proved false' % p, out[:200] if rc else ''))
        if not res:
            res = [(False, 'F %s theorem found' % p, '')]
        return res
    finally:
        os.remove(dmod)


with ThreadPoolExecutor(a.jobs) as ex:
    for rs in ex.map(plant, PLANTS):
        for x in rs:
            say(*x)
shutil.rmtree(TMP)
print('GATE', 'FAIL ' + '; '.join(bad) if bad else 'PASS')
sys.exit(1 if bad else 0)
