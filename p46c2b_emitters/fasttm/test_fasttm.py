"""Self-test for fasttm: (1) run SECONDS of a real solve_mixed_rect with FASTTM_CHECK=1 (every compiled call is
compared bit-for-bit with the pure-Python one); (2) planted control: perturb the Python reference by one unit in
the last place and confirm the check raises.
usage: python3 -I test_fasttm.py <emitters_dir> <cert.json> <eq.pkl> s0 s1 e0 e1 [SECONDS]"""
import os, sys, json, pickle, signal
from fractions import Fraction as Fr
os.environ["FASTTM_CHECK"] = "1"
tools = os.path.abspath(sys.argv[1]); sys.path.insert(0, tools); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fastpatch as fp  # noqa: E402
import emit_bi_q2_lean as E  # noqa: E402
rec = json.load(open(sys.argv[2])); eq = pickle.load(open(sys.argv[3], "rb"))
s0, s1, e0, e1 = (Fr(x) for x in sys.argv[4:8]); secs = int(sys.argv[8]) if len(sys.argv) > 8 else 120
n = {"h": 0, "e": 0, "d": 0, "c": 0, "q": 0}
for key, mod, name in (("e", fp.c3, "even_head_scalar_go"), ("d", fp.ec, "diag_ode_even_tm2"),
                       ("c", fp.c3, "collapse_with_cpows"), ("q", fp.vbq, "tm2_quad_mul")):
    f = getattr(mod, name)
    def w(*a, _f=f, _k=key):
        n[_k] += 1; return _f(*a)
    setattr(mod, name, w)
class Stop(Exception): pass
def alarm(*a): raise Stop()
signal.signal(signal.SIGALRM, alarm); signal.alarm(secs)
try:
    E.solve_mixed_rect(rec, eq, s0, s1, e0, e1, poleSig=True, p0_override=int(rec.get("cone_p0", 48)),
                       iso_candidates=[(1, 1), (1, 2), (2, 2), (1, 4), (2, 4)])
except Stop:
    pass
except RuntimeError as ex:   # a failing tile is fine: the check ran on every call made before it
    print("solve ended:", str(ex)[:120])
signal.alarm(0)
print("checked calls (all bit-identical):", n)
assert n["e"] > 0 and n["d"] > 0 and n["c"] > 0, "check covered nothing"
# planted control: reference off by one ulp in c0.hi -> the check must fail
orig = fp._oe
def bad(*a):
    r = orig(*a); r.c0.hi += 1; return r
fp._oe = bad
S = eq["S"]; T, SI = fp.TM2, fp.SI
h = SI(S // 1000, S // 1000); one = T.of_int(S, 1)
try:
    fp.even_head_scalar_go(S, h, one, [one, one], [SI(S, S)], [one], 1)
    raise SystemExit("PLANT NOT CAUGHT: check is blind")
except AssertionError as ex:
    print("planted control caught:", ex)
print("PASS")
