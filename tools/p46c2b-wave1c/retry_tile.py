"""Retry one Wave 1C left_m7_b_b_lo tile at a deeper bisect depth.
args: tools_dir phase_b_dir out_dir tile_idx max_depth"""
import sys
from pathlib import Path
from fractions import Fraction as Fr
tools, pb, out, idx, md = sys.argv[1:6]
sys.path.insert(0, tools)
import gcp_parallel_bundle as G
spec = G.BoxSpec(group="wave1c", mod_prefix="Bootstrap3DLeftM7BbLo", name_prefix="m7bblo",
    json_name="left_m7_b_b_lo_L11.json", s_lo=Fr(5120, 10000), s_hi=Fr(5150, 10000),
    e_lo=Fr(13350, 10000), e_hi=Fr(13575, 10000), n_s=2, n_e=6, eq_pkl="eq11_s35.pkl",
    scale_prefix="s35", tbl_prefix="e11s35", eq_mod="Bootstrap3DEqTableL11S35", p0=48, pole_sig=True)
jobs = {j[1]: j for j in G.build_tile_jobs([spec])}
_, i, s0, s1, e0, e1 = jobs[int(idx)]
print("tile", i, G._rect_desc(s0, s1, e0, e1), flush=True)
res = G._worker_task((spec, i, s0, s1, e0, e1, int(md), out, str(Path(tools) / "plans"), pb))
print({k: v for k, v in res.items() if k != "mods"}, "nmods", len(res.get("mods", [])), flush=True)
if res["ok"]:
    errs = G.audit_modules(Path(out), res["mods"])
    print("audit errors:", len(errs), errs[:10], flush=True)
