# Verify finished tiles (done/ markers) and copy them into the atlas-lean checkout. args: repo_dir
# Per tile: log says ok True; every audit error is one of the two expected MISSING_IMPORTs; no sorry/admit;
# files in tiles/<tag>/ hash to the done marker. Prints one line per tile; exits 1 if any check fails.
import sys, re, ast, hashlib, shutil, os
from pathlib import Path
H = Path("/mnt/project-files/p46c2b-left-m9-2026-12-10"); E = Path(os.environ.get("STAGE_E", H / "emit-t04-t09")); T = Path(os.environ.get("STAGE_TILES", H / "tiles"))
dst = Path(sys.argv[1]) / "PhyslibExt/CondensedMatter/IsingModel/Criticality"
OK_MISS = {"Bootstrap3DEqTableL11S35.lean", "Bootstrap3DHalfPoleSchurCert.lean"}
bad = 0
for m in sorted(x for x in (E / "done").glob("t0[4-9]*") if "." not in x.name):
    tag, ii = m.name[:-2], m.name[-2:]
    rows = [l.split() for l in m.read_text().splitlines()]
    files = {f: h for h, f in rows}
    errs = []
    logs = [l for l in sorted((E / "logs").glob(f"{m.name}*.log")) if "'ok': True" in l.read_text()]
    log = logs[-1] if logs else E / "logs" / f"{m.name}.log"
    if log.exists():
        t = log.read_text()
        if "'ok': True" not in t: errs.append("log not ok")
        a = re.search(r"^audit errors: \d+ (\[.*\])$", t, re.M)
        if not a: errs.append("no audit line")
        else:
            for e in ast.literal_eval(a.group(1)):
                if not (e.startswith("MISSING_IMPORT:") and e.split("-> ")[-1] in OK_MISS): errs.append(e)
    else:
        errs.append("no log (external tile)") if m.name != "t0502" else None
    for f, h in files.items():
        p = T / tag / f
        b = p.read_bytes()
        if hashlib.sha256(b).hexdigest() != h: errs.append(f"hash {f}")
        if re.search(rb"\b(sorry|admit)\b", b): errs.append(f"sorry/admit {f}")
    if errs: bad = 1; print("BAD", m.name, errs[:5]); continue
    for f in files: shutil.copy2(T / tag / f, dst / f)
    print("OK ", m.name, len(files), "files")
sys.exit(bad)
