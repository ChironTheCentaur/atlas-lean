"""Re-emit one MANIFEST tile (or one of its bisection sub-leaves) at a deeper bisect depth.
args: tools_dir phase_b_dir out_dir module_name max_depth [suffix]
module_name = <mod_prefix><idx:02d>, e.g. Bootstrap3DLeftM7A17; suffix = bisect letters of a sub-leaf (probe)."""
import sys, json, time, hashlib
from pathlib import Path
tools, pb, out, modname, md = sys.argv[1:6]
suffix = sys.argv[6] if len(sys.argv) > 6 else ""
sys.path.insert(0, tools)
import gcp_parallel_bundle as G
cands = [s for s in G.MANIFEST if modname.startswith(s.mod_prefix) and modname[len(s.mod_prefix):].isdigit()]
assert len(cands) == 1, (modname, [c.mod_prefix for c in cands])
spec = cands[0]; idx = int(modname[len(spec.mod_prefix):])
jobs = {j[1]: j for j in G.build_tile_jobs([spec])}
_, i, s0, s1, e0, e1 = jobs[idx]
jp = Path(pb) / spec.json_name
print("tile", modname, spec.json_name, "sha256", hashlib.sha256(jp.read_bytes()).hexdigest()[:16],
      "eq", spec.eq_pkl, "p0", spec.p0, G._rect_desc(s0, s1, e0, e1), flush=True)
depth = 0
for ch in suffix:   # replay the bundle's bisection rule to reach the sub-leaf
    ds, de = s1 - s0, e1 - e0
    if de >= 2 * ds:
        m = (e0 + e1) / 2; e0, e1 = (e0, m) if ch == "a" else (m, e1)
    else:
        m = (s0 + s1) / 2; s0, s1 = (s0, m) if ch == "a" else (m, s1)
    depth += 1
print("leaf", modname + suffix, G._rect_desc(s0, s1, e0, e1), "start depth", depth, "max", md, flush=True)
t = time.time()
Path(out).mkdir(parents=True, exist_ok=True)
try:
    mods, leaves = G._solve_and_emit_recursive(spec, modname + suffix, f"{spec.name_prefix}_{idx:02d}{suffix}",
        s0, s1, e0, e1, depth, int(md), Path(out), Path(tools) / "plans", Path(pb))
    errs = G.audit_modules(Path(out), mods)
    print(json.dumps({"ok": True, "mod": modname + suffix, "nmods": len(mods), "leaves": leaves,
                      "audit_errors": len(errs), "elapsed": round(time.time() - t, 1)}), flush=True)
except Exception as exc:
    print(json.dumps({"ok": False, "mod": modname + suffix, "error": str(exc).splitlines()[0],
                      "elapsed": round(time.time() - t, 1)}), flush=True)
