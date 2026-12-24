# variant: shifted boxes only (lower floors kept as box faces, no sum cut, no oblique region rows),
# each affine cap part over the whole shifted box.
import sys, os, json, time
DEP=os.environ['JASWAL_DEP']  # unpacked jaswal-sp4-data deposit
sys.path.insert(0, DEP+'/checker/marked/two_class'); sys.path.insert(0, DEP+'/checker/marked')
os.chdir(DEP)
import products as P, products_signs as PS
from fractions import Fraction as Fr
f = sys.argv[1]
data = json.load(open(f)); cert = P.Certificate(data)
P.step_a(cert, 'x'); E, rows = P.build_rows(cert)
orig_md, orig_cp = PS.mark_domains, PS.cap_parts
def md(cert, classes):
    out = []
    for br in orig_md(cert, classes):
        keep = [(co, k) for co, k in br if sum(1 for z in co if z != 0) == 1]   # box faces and floors only
        if keep not in out: out.append(keep)
    return out
def cp(cert, r, s, i, j, m):
    return [([], cap) for reg, cap in orig_cp(cert, r, s, i, j, m)]
PS.mark_domains, PS.cap_parts = md, cp
print('slice', f.split('/')[-1], 'h', [float(z) for z in cert.h], 'l', float(cert.l), 'l0', float(cert.l0))
t0=time.time()
for p in ['00','01','11']:
    try:
        done = PS.step_d(cert, rows, None, 60, 10**6, only=p)
        print('PASS shifted', p, len(done), 'pieces', sum(d[2] for d in done),'boxes', round(time.time()-t0,1), flush=True)
    except Exception as ex:
        print('FAIL shifted', p, str(ex)[:300], round(time.time()-t0,1), flush=True)
