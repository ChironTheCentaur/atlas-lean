"""Emit Wave 1C tiles for an explicit box list (JSON file), through gcp_parallel_bundle.py.
Each entry: [mod_prefix, name_prefix, json_name, s_lo, s_hi, e_lo, e_hi, n_s, n_e] (bounds as
decimal strings). L is read from the JSON. Refuses any rect not inside its JSON's certified box."""
import sys, json
from fractions import Fraction as Fr
from pathlib import Path

TOOLS = Path(sys.argv.pop(1)); BOXES = Path(sys.argv.pop(1))
sys.path.insert(0, str(TOOLS))
import gcp_parallel_bundle as G  # noqa: E402

EQ = {11: ("eq11_s35.pkl", "Bootstrap3DEqTableL11S35"), 15: ("eq15_s35.pkl", "Bootstrap3DEqTableL15")}


def specs_for(phase_b_dir):
    out = []
    for mp, npfx, jn, a, b, c, d, ns, ne in json.load(open(BOXES)):
        rec = json.load(open(Path(phase_b_dir) / jn, encoding="utf-8"))
        L = int(rec["lambda"])
        box = [Fr(rec[k]) for k in ("s_lo", "s_hi", "e_lo", "e_hi")]
        r = [Fr(x) for x in (a, b, c, d)]
        ok = (box[0] <= r[0] < r[1] <= box[1] and box[2] <= r[2] < r[3] <= box[3]
              and rec.get("verdict") == "EXCLUDED")
        print(f"  [CONTAIN {'OK' if ok else 'FAIL'}] {jn} L={L}: rect {[str(x) for x in r]} in "
              f"{[str(x) for x in box]} verdict={rec.get('verdict')}", flush=True)
        if not ok:
            raise SystemExit(f"ERROR: rect not inside certified box: {jn}")
        pkl, mod = EQ[L]
        out.append(G.BoxSpec(group="wave1c", mod_prefix=mp, name_prefix=npfx, json_name=jn,
                             s_lo=r[0], s_hi=r[1], e_lo=r[2], e_hi=r[3], n_s=ns, n_e=ne,
                             eq_pkl=pkl, scale_prefix="s35", tbl_prefix=f"e{L}s35", eq_mod=mod,
                             p0=int(rec.get("cone_p0", 48)), pole_sig=True))
    return out


G.resolve_wave1c_specs = specs_for
raise SystemExit(G.main())
