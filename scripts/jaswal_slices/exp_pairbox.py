import sys, os, json, time
DEP=os.environ['JASWAL_DEP']  # unpacked jaswal-sp4-data deposit
sys.path.insert(0, DEP+'/checker/marked/two_class'); sys.path.insert(0, DEP+'/checker/marked')
os.chdir(DEP)
import products as P, products_signs as PS
from fractions import Fraction as Fr
f = sys.argv[1]; mode = sys.argv[2]   # mode: box (no sum, no floors) | boxsum (no floors)
data = json.load(open(f)); cert = P.Certificate(data)
P.step_a(cert, 'x'); E, rows = P.build_rows(cert)
def dom(cert, classes):
    m=len(classes); h=cert.h
    def e(a,s=1): return tuple(Fr(s) if b==a else Fr(0) for b in range(m))
    box=[]
    for a in range(m):
        box.append((e(a,-1),Fr(0))); box.append((e(a),h[classes[a]]))
    if mode == 'boxsum': box.append((tuple(Fr(1) for _ in range(m)),Fr(1)))
    return [box]
if mode != 'orig': PS.mark_domains = dom
print('h', cert.h, 'l', cert.l, 'l0', cert.l0, 'gamma', cert.gamma, 'b', cert.b, 'w', cert.w)
t0=time.time()
for p in ['00','01','11']:
    try:
        done = PS.step_d(cert, rows, None, 60, 10**6, only=p)
        print('PASS', mode, p, sum(d[1] for d in done), 'charts', sum(d[2] for d in done),'boxes', round(time.time()-t0,1), flush=True)
    except Exception as ex:
        print('FAIL', mode, p, str(ex)[:200], round(time.time()-t0,1), flush=True)
