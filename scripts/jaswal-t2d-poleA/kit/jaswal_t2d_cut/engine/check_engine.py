#!/usr/bin/env python3
"""check_engine.py TREE  -> prints ENGINE_B_OK <combined> (exit 0) or ENGINE_MISMATCH file... (exit 1).
   check_engine.py --record RECORD.json -> checks a saved cell/chart record's "engine" field equals ENGINE_B.combined.
Files in REF["extra"] (repo-relative) must match when present.
Records without an "engine" field count as NOT B (exit 1).  Run with python3 -I."""
import hashlib, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
REF = json.load(open(os.path.join(HERE, "ENGINE_B.json")))
P = "MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/"
def tree_digest(tree):
    d = {}
    for rel in REF["files"]:
        p = os.path.join(tree, P + rel)
        d[rel] = hashlib.sha256(open(p, "rb").read()).hexdigest() if os.path.exists(p) else "MISSING"
    comb = hashlib.sha256("".join(d[k] for k in sorted(d)).encode()).hexdigest()
    return d, comb
if __name__ == "__main__":
    if sys.argv[1] == "--record":
        r = json.loads(open(sys.argv[2]).read().splitlines()[0])
        e = r.get("engine")
        if e == REF["combined"]: print("ENGINE_B_OK", e); sys.exit(0)
        print("ENGINE_NOT_B", e); sys.exit(1)
    d, comb = tree_digest(sys.argv[1])
    bad = [k for k in sorted(d) if d[k] != REF["files"][k]]
    for rel, h in REF.get("extra", {}).items():
        p = os.path.join(sys.argv[1], rel)
        if os.path.exists(p) and hashlib.sha256(open(p, "rb").read()).hexdigest() != h: bad.append("EXTRA:" + rel)
    if not bad and comb == REF["combined"]: print("ENGINE_B_OK", comb); sys.exit(0)
    print("ENGINE_MISMATCH", " ".join(bad)); sys.exit(1)
