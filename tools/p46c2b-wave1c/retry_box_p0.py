"""Retry one tile of a run_boxes.py entry at a deeper bisect depth.
args: tools_dir phase_b_dir out_dir boxes_json tile_idx max_depth"""
import sys, json, os
from pathlib import Path
from fractions import Fraction as Fr
tools, pb, out, bj, idx, md = sys.argv[1:7]
sys.path.insert(0, tools)
import gcp_parallel_bundle as G
mp, npfx, jn, a, b, c, d, ns, ne = json.load(open(bj))[0]
rec = json.load(open(Path(pb) / jn))
assert rec["verdict"] == "EXCLUDED" and int(rec["lambda"]) == 11
box = [Fr(rec[k]) for k in ("s_lo", "s_hi", "e_lo", "e_hi")]
r = [Fr(x) for x in (a, b, c, d)]
assert box[0] <= r[0] < r[1] <= box[1] and box[2] <= r[2] < r[3] <= box[3], "rect not inside cert box"
spec = G.BoxSpec(group="wave1c", mod_prefix=mp, name_prefix=npfx, json_name=jn, s_lo=r[0], s_hi=r[1],
    e_lo=r[2], e_hi=r[3], n_s=ns, n_e=ne, eq_pkl="eq11_s35.pkl", scale_prefix="s35", tbl_prefix="e11s35",
    eq_mod="Bootstrap3DEqTableL11S35", p0=int(os.environ.get("P0_OVERRIDE", rec.get("cone_p0", 48))), pole_sig=True)
jobs = {j[1]: j for j in G.build_tile_jobs([spec])}
_, i, s0, s1, e0, e1 = jobs[int(idx)]
print("tile", i, G._rect_desc(s0, s1, e0, e1), flush=True)
res = G._worker_task((spec, i, s0, s1, e0, e1, int(md), out, str(Path(tools) / "plans"), pb))
print({k: v for k, v in res.items() if k != "mods"}, "nmods", len(res.get("mods", [])), flush=True)
if res["ok"]:
    errs = G.audit_modules(Path(out), res["mods"])
    print("audit errors:", len(errs), errs[:10], flush=True)
