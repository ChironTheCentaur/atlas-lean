"""Re-emit failed MANIFEST modules at a deeper bisect depth; write gcp_manifest_refail_<batch>.json in the
bundle's own manifest format. args: tools_dir phase_b_dir out_dir manifest_path max_depth workers MOD [MOD...]
Each module goes into its own subdir out_dir/<MOD>/ (bundle reuses existing sub-leaves there, so reruns resume)."""
import sys, json, time, hashlib
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor, as_completed
import os, dataclasses
from fractions import Fraction as Fr
tools, pb, out, mpath, md, nw, *mods = sys.argv[1:]
sys.path.insert(0, tools)
import gcp_parallel_bundle as G
# Optional seam fallback: SEAMS=<json file> {"<module>": "<seam cert json in phase_b dir>"}. A leaf of that module that
# fails at max depth is re-solved from the seam cert (same leaf name, up to 2 more bisect levels), only if the leaf
# rect lies inside the seam cert's certified box and the seam cert's verdict is EXCLUDED. Provenance -> manifest.
SEAMS = json.load(open(os.environ["SEAMS"])) if os.environ.get("SEAMS") else {}
_orig = G._solve_and_emit_recursive


def _seam_wrap(spec, mod_base, name, s0, s1, e0, e1, depth, max_depth, out_dir, plans_dir, phase_b_dir):
    try:
        return _orig(spec, mod_base, name, s0, s1, e0, e1, depth, max_depth, out_dir, plans_dir, phase_b_dir)
    except RuntimeError as exc:
        owner = [m for m in SEAMS if mod_base.startswith(m)]
        if depth < max_depth or not owner or spec.json_name == SEAMS[owner[0]]:
            raise
        jn = SEAMS[owner[0]]
        rec = json.load(open(Path(phase_b_dir) / jn, encoding="utf-8"))
        box = [Fr(rec[k]) for k in ("s_lo", "s_hi", "e_lo", "e_hi")]
        EQ = {11: ("eq11_s35.pkl", "s35", "e11s35", "Bootstrap3DEqTableL11S35")}
        if not (rec.get("verdict") == "EXCLUDED" and int(rec["lambda"]) in EQ
                and box[0] <= s0 < s1 <= box[1] and box[2] <= e0 < e1 <= box[3]):
            raise RuntimeError(f"{exc} [seam {jn} does not contain {G._rect_desc(s0, s1, e0, e1)}]")
        pk, sc, tb, em = EQ[int(rec["lambda"])]   # seam cert's own L and cone_p0 (an L=9 module can take an L=11 seam)
        sspec = dataclasses.replace(spec, json_name=jn, eq_pkl=pk, scale_prefix=sc, tbl_prefix=tb, eq_mod=em,
                                    p0=int(rec.get("cone_p0", 48)))
        mods, leaves = _orig(sspec, mod_base, name, s0, s1, e0, e1, depth, max_depth + 2, out_dir, plans_dir, phase_b_dir)
        (Path(out_dir) / f"{mod_base}.SEAM").write_text(f"{jn} {G._rect_desc(s0, s1, e0, e1)} {len(mods)} mods\n")
        print(f"SEAM {mod_base} {G._rect_desc(s0, s1, e0, e1)} from {jn}: {len(mods)} mods", flush=True)
        return mods, leaves


G._solve_and_emit_recursive = _seam_wrap
SHARED = ("Bootstrap3DEqTableL11S35", "Bootstrap3DEqTableL9S25", "Bootstrap3DHalfPoleSchurCert")
EQ_MODS_EXTRA = {"Bootstrap3DEqTableL11S35"} if os.environ.get("SEAMS") else set()
items, specs = [], []
for modname in mods:
    c = [s for s in G.MANIFEST if modname.startswith(s.mod_prefix) and modname[len(s.mod_prefix):].isdigit()]
    assert len(c) == 1, modname
    spec = c[0]; idx = int(modname[len(spec.mod_prefix):])
    _, i, s0, s1, e0, e1 = {j[1]: j for j in G.build_tile_jobs([spec])}[idx]
    d = Path(out) / modname; d.mkdir(parents=True, exist_ok=True)
    print("job", modname, spec.json_name, G._rect_desc(s0, s1, e0, e1), flush=True)
    items.append((spec, i, s0, s1, e0, e1, int(md), str(d), str(Path(tools) / "plans"), pb)); specs.append(spec)
prov = {}
t = time.time(); ok_mods, leaves, fails, audit = [], 0, [], []
with ProcessPoolExecutor(max_workers=int(nw)) as pool:
    futs = {pool.submit(G._worker_task, it): it for it in items}
    for f in as_completed(futs):
        r = f.result(); it = futs[f]
        if r["ok"]:
            errs = [e for e in G.audit_modules(Path(it[7]), r["mods"])
                    if not any(e.endswith(f"-> {x}.lean") for x in SHARED)]  # shared base modules live on the build tree
            audit += errs; ok_mods += r["mods"]; leaves += r["leaves"]
            (Path(it[7]) / "SHA256SUMS").write_text("".join(
                f"{hashlib.sha256((Path(it[7]) / (m + '.lean')).read_bytes()).hexdigest()}  {m}.lean\n"
                for m in sorted(set(r["mods"]))))
            seam = sorted(p.read_text().strip() for p in Path(it[7]).glob("*.SEAM"))
            prov[r["mod_base"]] = {"cert": it[0].json_name, "seam_leaves": seam}
            print(f"OK {r['mod_base']} {r['rect']} -> {len(r['mods'])} mods ({r['leaves']} leaf) "
                  f"audit_errs={len(errs)} in {r['elapsed']:.0f}s", flush=True)
        else:
            fails.append(r); print(f"FAIL {r['mod_base']} {r['rect']}: {r['error'].splitlines()[0]}", flush=True)
summary = {"group": Path(mpath).stem.replace("gcp_manifest_", ""), "elapsed_seconds": round(time.time() - t, 2),
           "initial_tiles": len(items), "leaf_tiles": leaves, "modules_count": len(set(ok_mods)),
           "eq_tables_required": sorted({s.eq_mod for s in specs} | EQ_MODS_EXTRA), "modules": sorted(set(ok_mods)),
           "failures": fails, "audit_errors": audit, "shared_imports_not_checked_here": list(SHARED), "max_bisect_depth": int(md), "provenance": prov,
           "phase_b_sha256": {jn: hashlib.sha256((Path(pb) / jn).read_bytes()).hexdigest()
                              for jn in sorted({s.json_name for s in specs} | set(SEAMS.values()))}}
Path(mpath).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
print("DONE", mpath, len(set(ok_mods)), "mods", len(fails), "failures", len(audit), "audit errs", flush=True)
