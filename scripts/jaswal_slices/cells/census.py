"""Census of the floored/bent triple pieces of the c2624 slices (T2f G4b): for every slice, triple
type, floor branch and cap-part combination, run gen_cells.py (JSON only) and record its entries,
empty entries and cells. Output: one JSON line per piece in OUT (resumable: done pieces skipped).
usage: census.py DEPOSIT OUT.jsonl [-j 4]"""
import sys, os, json, subprocess, argparse, itertools
from concurrent.futures import ThreadPoolExecutor
ap = argparse.ArgumentParser(); ap.add_argument('dep'); ap.add_argument('out'); ap.add_argument('-j', type=int, default=4)
a = ap.parse_args()
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(a.dep, 'checker', 'marked', 'two_class'))
sys.path.insert(0, os.path.join(a.dep, 'checker', 'marked'))
cwd = os.getcwd(); os.chdir(a.dep)
import products as Pm, products_signs as PS  # noqa: E402
os.chdir(cwd)
SL = ['2.275-2.30', '2.30-2.31', '2.31-2.318', '2.318-2.33', '2.33-2.355', '2.355-2.385', '2.385-2.400',
      '2.400-2.420', '2.420-2.430', '2.430-2.440', '2.440-2.445']
done = set()
if os.path.exists(a.out):
    for l in open(a.out):
        d = json.loads(l); done.add((d['slice'], d['type'], d['branch'], d['combo']))
jobs = []
for s in SL:
    rel = 'pairs/26-24/slice_%s.json' % s
    cert = Pm.Certificate(json.load(open(os.path.join(a.dep, 'certificates', rel))))
    for t in [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)]:
        try:
            nb = len(PS.mark_domains(cert, t))
            nc = [len(PS.cap_parts(cert, t[i], t[j], i, j, 3)) for i, j in PS.SIDES]
        except Exception as e:
            print('skip', s, t, e); continue
        for b in range(nb):
            for co in itertools.product(*[range(k) for k in nc]):
                key = (rel, 't%d%d%d' % t, b, ''.join(map(str, co)))
                if key not in done:
                    jobs.append(key)
print(len(jobs), 'pieces to run', flush=True)
def run(k):
    rel, typ, b, co = k
    tmp = '/home/user/work/census/%s_%s_%d_%s.json' % (rel.split('_')[-1][:-5], typ, b, co)
    p = subprocess.run([sys.executable, '-I', os.path.join(here, 'gen_cells.py'), a.dep, rel, typ, str(b), co, tmp],
                       capture_output=True, text=True, timeout=3600)
    st = None
    for l in p.stdout.splitlines():
        if l.startswith('{'):
            st = json.loads(l)
    return dict(slice=rel, type=typ, branch=b, combo=co, rc=p.returncode, stats=st, err=p.stderr[-300:] if p.returncode else '')
with ThreadPoolExecutor(a.j) as ex, open(a.out, 'a') as fh:
    for r in ex.map(run, jobs):
        fh.write(json.dumps(r) + '\n'); fh.flush()
