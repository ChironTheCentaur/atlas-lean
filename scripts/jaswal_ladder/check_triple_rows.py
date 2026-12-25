"""For each N22/N23 box ladder file: the triple rows of the base checker (marked.py) on the file with its
extra fields removed equal the triple rows of the deposit's own checker for that kind (two_class/products.py
build_rows for N22, fixed_steps/lower23.py prepare for N23). Pairs are reported, not required equal."""
import sys, json, hashlib
DEP = sys.argv[1]; CK = DEP + '/checker/marked'
sys.path[:0] = [CK, CK + '/two_class', CK + '/fixed_steps']
import marked as M
import products, lower23, ladders
ok = True
for N, m in [(21, 8), (22, 6), (22, 7), (22, 8), (22, 9), (23, 5), (23, 6), (23, 7), (23, 8)]:
    p = '%s/certificates/ladders/N%d/m%d.json' % (DEP, N, m)
    raw = json.load(open(p)); md5 = hashlib.md5(open(p, 'rb').read()).hexdigest()
    base = {k: v for k, v in raw.items() if k in M.FIELDS}
    cb = M.Certificate(base); _, rb = M.step_c_rows(cb)
    if N in (21, 22):
        cd = products.Certificate(raw, n=None); ladders.step_a(cd); ladders.step_b(cd); _, rd = products.build_rows(cd)
        tri = [t for t in rb if len(t) == 3]
        # products rows are R - L; marked rows are R (upper separate): compare R - L
        same = all(rb[t] == rd[t] for t in tri)   # same convention (R - L), calibrated: N21 m8 (base form) is the control
        samep = all(rb[t] == rd[t] for t in rb if len(t) == 2)
    else:
        _, st, cd, C, rd = lower23.prepare(raw, md5)
        tri = [t for t in rb if len(t) == 3]
        same = all(rb[t] == rd[t] for t in tri)
        samep = all(rb[t] == rd[t] for t in rb if len(t) == 2)
    print('N%d m%d triples %d equal=%s pairs equal=%s' % (N, m, len(tri), same, samep), flush=True)
    ok &= same
print('TRIPLE_ROWS_MATCH' if ok else 'TRIPLE_ROWS_DIFFER'); sys.exit(0 if ok else 1)
