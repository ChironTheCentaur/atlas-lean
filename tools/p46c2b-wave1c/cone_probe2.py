# Probe: does the t07 cone failure depend on alpha rounding (D_exp), p0 or Dw? Cone stage fails within seconds;
# a variant that runs past 90 s without a cone error has passed the cone (it is then in the iso/odd stages).
import sys, json, pickle, multiprocessing as mp, time
from fractions import Fraction as Fr
T = "/home/user/emitters/p46c2b_emitters"; sys.path.insert(0, T)
cert, rect, variants = sys.argv[1], [Fr(x) for x in sys.argv[2:6]], json.loads(sys.argv[6])
def run(v, q):
    import emit_bi_q2_lean as E
    if v.get("skipcone"): E.vbq.check_cone_slice_q2 = lambda *a, **k: True
    eq = pickle.load(open(f"{T}/plans/eq11_s35.pkl", "rb")); rec = json.load(open(cert))
    try:
        E.solve_mixed_rect(rec, eq, *rect, poleSig=True, p0_override=v.get("p0", 48), D_exp=v.get("D_exp", 25), Dw=v.get("Dw", 3200))
        q.put("FULL PASS")
    except Exception as e: q.put(f"{type(e).__name__}: {str(e)[:120]}")
for v in variants:
    q = mp.Queue(); p = mp.Process(target=run, args=(v, q)); p.start(); p.join(int(__import__("os").environ.get("TMO","90")))
    if p.is_alive(): p.terminate(); r = "no cone error in 90 s (cone PASSED)"
    else: r = q.get()
    print(v, "->", r, flush=True)
