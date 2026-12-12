# Keep the passed leaves of a failed tile: audit them and record hashes. args: tile_dir mod_base leaf_suffixes...
import sys, re, hashlib
sys.path.insert(0, "/home/user/emitters/p46c2b_emitters")
from pathlib import Path
import gcp_parallel_bundle as G
o, base, leaves = Path(sys.argv[1]), sys.argv[2], sys.argv[3:]
OK = {"Bootstrap3DEqTableL11S35.lean", "Bootstrap3DHalfPoleSchurCert.lean"}
mods = []
for l in leaves:
    m = G._collect_existing_mods(o, base + l, 0); assert m, l; mods += m
errs = G.audit_modules(o, mods)
bad = [e for e in errs if not (e.startswith("MISSING_IMPORT:") and e.split("-> ")[-1] in OK)]
assert not bad, bad[:5]
for m in mods: assert not re.search(rb"\b(sorry|admit)\b", (o / f"{m}.lean").read_bytes()), m
Path(f"partial_{base}.sha256").write_text("".join(f"{hashlib.sha256((o/f'{m}.lean').read_bytes()).hexdigest()}  {m}.lean\n" for m in mods))
print(len(mods), "mods ok; audit errs (expected only):", len(errs))
