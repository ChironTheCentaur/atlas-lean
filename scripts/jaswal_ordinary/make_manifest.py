"""canonical_charts.tsv in gen_dispatch.py's numbering: one row per canonical chart of each triple type of
each file: file t F J grid boxes cid. Canonical = first chart of its vertex-swap orbit in the enumeration of
the proof (gen_dispatch.plan); t111 gets the S3 swaps like t000."""
import sys, glob, ast, os
sys.argv_saved = sys.argv; sys.argv = ['x', 'none']
GEN = '/mnt/project-files/board-1215-sidework/JASWAL-FINISH/generators'
src = open(os.path.join(GEN, 'gen_dispatch.py')).read().split("\nif sys.argv[1] == 'list':")[0]
ns = {}; exec(src, ns)
ns['SWAPS']['t111'] = ['01', '12']
census_dir, out = sys.argv_saved[1], sys.argv_saved[2]
rows = []
for f in sorted(glob.glob(os.path.join(census_dir, '*.tsv'))):
    info = {}
    for l in open(f):
        if l.startswith('#') or not l.strip(): continue
        p = l.rstrip('\n').split('\t'); t = 't' + ''.join(map(str, ast.literal_eval(p[0][5:])))
        F = tuple({'0': '0', 'h': '1', '-': 'n'}[ch] for ch in p[1]); J = tuple(ast.literal_eval(p[2]))
        info[(t, F, J)] = (p[3], p[5])
    types = sorted({k[0] for k in info})
    for t in types:
        C, res = ns['plan'](t)
        for i, (F, J) in enumerate(C):
            if res[i][0] != i: continue
            g, b = info[(t, F, J)]
            rows.append([os.path.basename(f)[:-4], t, ','.join(F), ','.join(map(str, J)), g, b, 'c%02d' % i])
open(out, 'w').write(''.join('\t'.join(r) + '\n' for r in rows))
print(len(rows), 'canonical charts')
