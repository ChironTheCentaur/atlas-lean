#!/usr/bin/env python3
"""Gate for the generated assembly files of the bent slices (run after every module is built with lake).

  gate_assembly.py GEN_PIECE.py CELLTAB.lean [--slices S2310,..]   (a trial on some slices can't pass)   GEN_PIECE / CELLTAB: the cell sweep's generator and one cell table

Checks: git head and committed files; generator reproduces the files byte for byte; lake accepts every module as built
from the files on disk; no sorry/admit; standard axioms of `cert`; statement of `cert` is the type of Cert2624F2.rN cut
from Pair2624Explicit.lean; `Open` has exactly the fields t000, t001, t011; `Open` follows from the sweep's `dep`
statements (check_dep.py). Every check is shown to fail on a planted defect. Prints GATE PASS or GATE FAIL."""
import sys, os, re, subprocess, hashlib, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_assembly as A
gp, ct = map(os.path.abspath, sys.argv[1:3]); HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(A.ROOT); os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH']
T = tempfile.mkdtemp(); fail = []; D = os.path.relpath(A.PAIRS, A.ROOT) + '/T2f'
SL = [x for x in A.SLICES if '--slices' not in sys.argv or x in sys.argv[sys.argv.index('--slices') + 1].split(',')]; STD = '[propext, Classical.choice, Quot.sound]'
def run(*c): p = subprocess.run(c, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); return p.returncode, p.stdout
def say(ok, m):
    print('OK  ' if ok else 'FAIL', m, flush=True)
    if not ok: fail.append(m)
def lean(txt, nm):
    f = os.path.join(T, nm + '.lean'); open(f, 'w').write(txt); return run('lake', 'env', 'lean', f)
def red(rc, out):   # refused by the kernel or elaborator, not for a missing build file
    return rc != 0 and re.search(r'\berror', out) is not None and 'object file' not in out and 'nknown' not in out
sha = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()
print('head', run('git', 'rev-parse', 'HEAD')[1].strip())
FILES = [D + '/SweepPieces.lean', D + '/Slices/S2250/UVBound.lean', D + '/Slices/S2275/UV2Tie.lean', D + '/Slices/S2300/Sweep.lean'] + \
        [D + '/Slices/S2275/UV2/' + f for f in sorted(os.listdir(D + '/Slices/S2275/UV2'))] + [D + '/Slices/%s/Assembly.lean' % s for s in SL]
before = {f: sha(f) for f in FILES}
for f in FILES: print(before[f], f)
say(run('git', 'status', '--porcelain')[1].strip() == '', 'A  tree clean, everything committed')
# B generator
g = os.path.join(T, 'gen'); rc, o = run(sys.executable, '-I', HERE + '/gen_assembly.py', '--out', g)
gen = {os.path.join(r, f)[len(g) + 1:]: sha(os.path.join(r, f)) for r, _, fs in os.walk(g) for f in fs}
want = {f[len(D + '/Slices/'):]: before[f] for f in FILES if f.endswith(('/Assembly.lean', '/UVBound.lean', '/Sweep.lean'))}
say(rc == 0 and gen == want and len(want) == 13, 'B  generator reproduces %d files byte for byte' % len(want))
# C build state: lake has nothing left to build and reports no error for these modules
mods = [f[:-5].replace('/', '.') for f in FILES]
rc, o = run('lake', 'build', '--no-build', *mods)
say(rc == 0, 'C  lake: all %d modules are built from the files on disk' % len(mods))
bad = [f for f in FILES if re.search(r'\b(sorry|admit|native_decide|axiom)\b', open(f).read())]
say(not bad, 'C2 no sorry, admit, native_decide or axiom in the files %s' % bad)
B = A.BASE + '.Slices.'; N = 'D4Packing.CasePairs.T2f.'
# D axioms
decl = [N + s + '.Assembly.cert' for s in SL] + [N + 'S2300.Assembly.open_of_sweep', N + 'S2300.Assembly.cert', N + 'tripleBound_of_sweep', N + 'sweep_of_box']
def axioms(imports, ds, extra=''):
    rc, o = lean('\n'.join('import ' + m for m in imports) + '\n' + extra + '\n'.join('#print axioms ' + d for d in ds), 'ax')
    return rc, set(re.findall(r"'([^']+)' depends on axioms: \[propext,\s*Classical.choice,\s*Quot.sound\]", o)), o
rc, ok, o = axioms([B + s + '.Assembly' for s in SL] + [B + 'S2300.Sweep'], decl)
say(rc == 0 and ok == set(decl), 'D  standard axioms %s on %d/%d declarations' % (STD, len(ok & set(decl)), len(decl)))
rc, ok, o = axioms([B + 'S2250.Assembly'], ['bad'], 'theorem bad : (1 : Nat) = 2 := sorry\n')
say('bad' not in ok and 'sorryAx' in o, 'D- plant: a sorry is seen by the axiom check')
# E statements, F fields
OP = 'open D4Packing.CasePairsData D4Packing.CasePairs D4Packing.PackingBounds\n'
def pin(s, r): return lean('import %s%s.Assembly\n%sexample (O : %s%s.Assembly.Open) : %s :=\n  %s%s.Assembly.cert O\n' % (B, s, OP, N, s, A.row_type(r)['ty'], N, s), 'pin')
for i, s in enumerate(SL):
    rc, o = pin(s, A.SLICES[s]); say(rc == 0 and 'error' not in o, 'E  %s: cert is Cert2624F2.%s = %s' % (s, A.SLICES[s], A.row_type(A.SLICES[s])['ty']))
    r2 = A.SLICES[SL[(i + 1) % len(SL)]]; rc, o = pin(s, r2); say(red(rc, o), 'E- plant: %s against row %s is refused' % (s, r2))
    fl = re.findall(r'^  (\w+) :', re.search(r'structure Open : Prop where\n(.*?)\n\n', open(D + '/Slices/%s/Assembly.lean' % s).read(), re.S).group(1), re.M)
    say(fl == ['t000', 't001', 't011'], 'F  %s: Open = %s' % (s, fl))
# G the sweep's dep statements give Open
for s in SL:
    f = os.path.join(T, 'dep.lean')
    def dep(*x): rc, o = run(sys.executable, '-I', HERE + '/check_dep.py', s, gp, ct, f, *x); assert rc == 0, o; return (o.strip(),) + run('lake', 'env', 'lean', f)
    n, rc, o = dep(); say(rc == 0 and re.search(r"open_of_dep' depends on axioms: \[propext,\s*Classical.choice,\s*Quot.sound\]", o), 'G  Open from the sweep\'s dep statements, %s' % n)
    for p in ('drop-piece', 'wrong-branch'):
        _, rc, o = dep('--plant', p); say(red(rc, o), 'G- plant %s: %s refused' % (p, s))
# H planted errors in the files themselves
def plant(nm, s, old, new):
    t = open(D + '/Slices/%s/Assembly.lean' % s).read(); assert old in t, (nm, 'pattern')
    rc, o = lean(t.replace(old, new, 1), 'plant'); say(red(rc, o), 'H- plant %s in %s refused: %s' % (nm, s, (re.findall(r'error[^\n]*', o) or ['?'])[0][:110]))
t = open(D + '/Slices/S2310/Assembly.lean').read(); rc, o = lean(t, 'plain'); say(rc == 0 and 'error' not in o, 'H  control: the unplanted copy of S2310 compiles the same way')
for s in SL:
    plant('hmin_tight', s, '≤ H r := by', '≤ H r / 2 := by')
    plant('hsum', s, '1 ≤ 24 * H 0', '10 ≤ 24 * H 0')
    plant('psd_dropped', s, 'hpos Psd.psdQ Psd.psdF', 'hpos Psd.psdF Psd.psdF')
    plant('hTB_unused', s, '(hTB O) hN', '(fun _ _ _ _ => le_refl _) hN')
for s in ('S2250', 'S2310', 'S2430'): plant('swap_bounds', s, 'theorem Lp00 : Lp (0, 0)', 'theorem Lp00 : Lp (0, 1)')
for s in ('S2430', 'S2440'):
    plant('count_seven', s, 'exact termB_bent hj', 'exact termC_bent hj')
    plant('counts_dropped', s, '(Scalars.cC : ℝ) UV2TieCounts.lat hpos', '(Scalars.cC : ℝ) [] hpos')
after = {f: sha(f) for f in FILES}
say(after == before and run('git', 'status', '--porcelain')[1].strip() == '', 'Z  files unchanged by the gate')
print('GATE FAIL (%d)' % len(fail) if fail else 'GATE PASS'); sys.exit(bool(fail))
