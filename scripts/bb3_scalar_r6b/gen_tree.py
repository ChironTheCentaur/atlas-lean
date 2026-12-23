"""BB3-R6b: generate the restart-proof pieces of the Jaswal scalar test (the 214 leaves of tree0 other than
the R5c leaf).

usage: python3 -I gen_tree.py <R5 data dir> <atlas-lean root> <out manifest.json> [--only PIECE ...]

Pieces (each one or two Lean modules under WeightedFlags/ScalarTree/, generated deterministically from the
sha256-pinned R5 root lanes):
  node  N_<path>  : the packed tensor at an internal node of depth 4, 8 or 12 (a checkpoint shared by every leaf
                    below it), with the kernel check `walkP k seg parent = cp`, at most 4 halvings.
  leaf  L<idx>    : two modules. L<idx>P: the leaf literal (40 blocks) and `leafP path p = lit`, from its deepest
                    checkpoint (at most 4 halvings + the r cut). L<idx>: 40 `leafPass` block checks and
                    `leafSound_<idx> : LeafSound path p θ` via `leafSound_of_blocks`.
  final ScalarTreeAll : `vPos_scalar : VPos` from `vPos_of_tree0` and the 214 leaf theorems.
No module stores more than one tensor literal plus its check, and no kernel check runs more than 4 halvings.
"""
import hashlib, json, os, pickle, sys
import numpy as np
from fractions import Fraction
from pathlib import Path

D, ROOT, MAN = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
ONLY = set(sys.argv[sys.argv.index("--only") + 1:]) if "--only" in sys.argv else None
STEP = 4
W, NL, COLS, PER = 66, 168345, 3915, 100
BB = W * 43 * PER
NB = (COLS + PER - 1) // PER
CB = 65536
LEAF0 = "RRRRRRLRRRLRLRLL"            # proved in R5c (RootLeaf0), skipped here
PKG = "MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags"
ODIR = ROOT / "MathlibExt/Geometry/SpherePackingDimensionFour/WeightedFlags/ScalarTree"
MOD = PKG + ".ScalarTree"

LEAVES_SHA = "1b82fa9b1597f813"
raw_leaves = (D / "leaves.json").read_bytes()
assert hashlib.sha256(raw_leaves).hexdigest().startswith(LEAVES_SHA), "leaves.json is not the R5 tree"
leaves = json.loads(raw_leaves)
assert len(leaves) == 215
meta = json.loads((D / "root_meta.json").read_text())
N, NX, NBB, BETA = meta["N"], meta["NX"], meta["NB"], meta["BETA"]
U0 = np.array(pickle.load(open(D / "root_lanes.pkl", "rb")), dtype=np.int64).reshape(N + 1, NX + 1, NBB + 1)
ROOTSHA = "967b77fa807e0d709e1932449b9542619a0a43ae6e56c1d23cb31e37c0d52690"
rraw = (D / "root_P.hex").read_bytes()
assert hashlib.sha256(rraw).hexdigest() == ROOTSHA

def halves(U, axis):
    n = U.shape[axis] - 1; U = np.moveaxis(U, axis, 0); L = [U[0]]; R = [U[n]]; cur = U
    for k in range(1, n + 1):
        cur = (cur[:-1] + cur[1:]) >> 1; L.append(cur[0]); R.append(cur[-1])
    return np.moveaxis(np.stack(L), 0, axis), np.moveaxis(np.stack(R[::-1]), 0, axis)
def left_at(C, p):
    n = C.shape[0] - 1; Ls = [C[0]]; cur = C
    for k in range(1, n + 1):
        cur = ((2 ** 12 - p) * cur[:-1] + p * cur[1:]) >> 12; Ls.append(cur[0])
    return np.stack(Ls)
def pack_slow(C):
    lanes = C.reshape(N + 1, -1).T.reshape(-1).astype(object) + BETA
    x = 0
    for l in reversed(list(lanes)): x = (x << W) | int(l)
    return x
def pack(C):
    """lane l (66 bits, lowest first) = C in layout i + 43 b + 3741 x, plus BETA; same value as pack_slow."""
    lanes = C.reshape(N + 1, -1).T.reshape(-1) + BETA
    assert (lanes >= 0).all() and (lanes < 2 ** 63).all()
    lo = lanes.astype("<u8")                            # bits 0..63; bits 64,65 are 0 since lane < 2^63
    bits = np.unpackbits(lo.view(np.uint8).reshape(-1, 8), axis=1, bitorder="little")
    bits = np.concatenate([bits, np.zeros((bits.shape[0], W - 64), np.uint8)], axis=1).reshape(-1)
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")
assert pack(U0) == int(rraw.decode().strip(), 16), "root lanes do not match root_P.hex"
_t = halves(U0, 2)[1][:, :3, :5]
assert pack_slow(np.broadcast_to(_t, _t.shape)) == pack(_t), "fast pack differs"

cache = {"": U0}
def tensor(path):
    if path not in cache:
        par = tensor(path[:-1]); k = len(path) - 1
        L_, R_ = halves(par, 2 if k % 2 == 0 else 1)
        cache[path] = R_ if path[-1] == "R" else L_
    return cache[path]

def cp_of(depth_path):
    """deepest checkpoint strictly above a node at this path ('' = root)."""
    d = len(depth_path)
    c = STEP * ((d - 1) // STEP)
    return depth_path[:c]

LF = json.loads((D / "leaf_path.json").read_text())
assert LF["path"] == LEAF0
_P0 = pack(left_at(tensor(LEAF0), LF["p"]))
assert hashlib.sha256((D / "leaf_P.hex").read_bytes()).hexdigest() == LF["sha256_leaf_hex"]
assert _P0 == int((D / "leaf_P.hex").read_text().strip(), 16), "pipeline does not reproduce the R5c leaf"
nodes = sorted({l["path"][:c] for l in leaves for c in range(STEP, len(l["path"]), STEP)}, key=lambda s: (len(s), s))
LIC = open(ROOT / "MathlibExt/Geometry/SpherePackingDimensionFour/WeightedFlags/RootLeaf0Lit.lean").read().split("module")[0] + "module\n\n"
LL = "\n-- generated data file: long numerals and generated statements\nset_option linter.style.longLine false\n\n"
NS = "namespace D4Packing.Scalar.Dep.Root.T0\n\nopen D4Packing.Scalar.Dep.Root\n\n"
END = "end D4Packing.Scalar.Dep.Root.T0\n"
HDR = "@[expose] public section\n\nset_option autoImplicit false\n\n-- data file: one 65536-bit numeral per line\nset_option linter.style.longLine false\n\n"

def chunks(x, nbits):
    """the 65536-bit chunks of x (lowest first), n of them; slicing bytes, since % 2^CB on a 11-Mbit int is slow."""
    n = (nbits + CB - 1) // CB
    assert x < 2 ** (CB * n)
    by = x.to_bytes(CB // 8 * n, "little")
    return [int.from_bytes(by[CB // 8 * k: CB // 8 * (k + 1)], "little") for k in range(n)]
def litdef(name, x, nbits, doc):
    body = ",\n  ".join("0x" + format(c, "x") for c in chunks(x, nbits))
    return f"/-- {doc} -/\nnoncomputable def {name} : ℕ := ofChunks {CB} [\n  {body}]\n\n"
def bl(sx): return "[" + ", ".join("true" if c == "R" else "false" for c in sx) + "]"
def cpname(path): return "rootN" if path == "" else f"cp_{path}"
def cpmod(path): return f"{PKG}.RootPath" if path == "" else f"{MOD}.N_{path}"

def write(name, text):
    f = ODIR / f"{name}.lean"
    old = f.read_text() if f.exists() else None
    if old != text: f.write_text(text)          # unchanged bytes keep lake's trace, so a rerun skips it
    return hashlib.sha256(text.encode()).hexdigest()

ODIR.mkdir(parents=True, exist_ok=True)
man = {"step": STEP, "root_sha256": ROOTSHA, "pieces": []}

for path in nodes:
    nm = f"N_{path}"
    par = cp_of(path); seg = path[len(par):]
    piece = {"id": nm, "kind": "node", "modules": [f"{MOD}.{nm}"], "deps": [] if par == "" else [f"N_{par}"],
             "halvings": len(seg)}
    if ONLY is None or nm in ONLY:
        x = pack(tensor(path))
        if os.environ.get("R6B_PLANT") == nm:          # planted control: +2^52 on lane 0 of this checkpoint
            x += 1 << 52
        txt = [LIC, f"public import {cpmod(par)}\n", f"public import {PKG}.RootLiteral\n", LL,
               f"/-!\n# Scalar tree checkpoint at `{path}`\n\nThe packed tensor at the node `{path}` of the R5 tree (66-bit lanes, layout of the root),\n"
               f"and the kernel check that {len(seg)} halvings from `{cpname(par)}` compute it. Generated by `gen_tree.py`.\n-/\n\n",
               HDR, NS, litdef(cpname(path), x, W * NL, f"The packed tensor at node `{path}`."),
               "set_option Elab.async false\n\n",
               f"/-- Halvings {len(par)+1} to {len(path)} of the path, from `{cpname(par)}`. -/\n"
               f"theorem {cpname(path)}_eq : walkP {len(par)} {bl(seg)} {cpname(par)} = {cpname(path)} := by\n  decide +kernel\n\n", END]
        piece["sha256"] = [write(nm, "".join(txt))]
    man["pieces"].append(piece)

leafmods = []
for idx, lf in enumerate(leaves):
    path, p, th = lf["path"], lf["p"], Fraction(lf["theta"])
    if path == LEAF0: continue
    nm = f"L{idx:03d}"
    leafmods.append((idx, lf))
    par = cp_of(path); seg = path[len(par):]
    piece = {"id": nm, "kind": "leaf", "modules": [f"{MOD}.{nm}P", f"{MOD}.{nm}"],
             "deps": [] if par == "" else [f"N_{par}"], "halvings": len(seg), "path": path, "p": p, "theta": lf["theta"]}
    if ONLY is None or nm in ONLY:
        P = pack(left_at(tensor(path), p))
        blocks = [(P >> (BB * j)) & ((1 << BB) - 1) for j in range(NB)]
        assert sum(b << (BB * j) for j, b in enumerate(blocks)) == P
        # the path from the root as checkpoint segments
        cps = [path[:c] for c in range(STEP, len(path), STEP)]
        segs, prev = [], ""
        for c in cps + [path]:
            segs.append(path[len(prev):len(c)]); prev = c
        pdef = f"tpath{idx}"
        segdefs = "".join(f"def {pdef}_{i} : List Bool := {bl(s)}\n\n" for i, s in enumerate(segs))
        joined = " ++ (".join(f"{pdef}_{i}" for i in range(len(segs))) + ")" * (len(segs) - 1)
        imports = [f"public import {PKG}.RootPath\n", f"public import {PKG}.RootLiteral\n"] + \
                  [f"public import {cpmod(c)}\n" for c in cps]
        txtP = [LIC] + imports + [LL,
                f"/-!\n# Scalar tree leaf {idx}: literal and path\n\nLeaf `{path}` of the R5 tree, cut at `{p} / 2¹²`: its packed tensor as {NB} blocks of {PER} columns\n"
                f"and `leaf{idx}_path : leafP {pdef} {p} = leafLit{idx}`, through the checkpoints {', '.join('`'+c+'`' for c in cps) or '(none)'}.\nGenerated by `gen_tree.py`.\n-/\n\n",
                HDR, NS]
        for j in range(NB):
            txtP.append(litdef(f"leaf{idx}C{j}", blocks[j], BB, f"Block {j}: columns `{PER*j}` to `{min(COLS, PER*(j+1))-1}`."))
        names = [f"leaf{idx}C{j}" for j in range(NB)]
        txtP.append(f"/-- The blocks, lowest first. -/\nnoncomputable def leaf{idx}Cs : List ℕ :=\n  [" +
                    ",\n   ".join(", ".join(names[i:i + 8]) for i in range(0, NB, 8)) + "]\n\n")
        txtP.append(f"/-- The leaf tensor. -/\nnoncomputable def leafLit{idx} : ℕ := ofChunks ({W} * 4300) leaf{idx}Cs\n\n")
        txtP.append(segdefs)
        txtP.append(f"/-- The path of leaf {idx}: `{path}`. -/\ndef {pdef} : List Bool := {joined}\n\n")
        txtP.append("set_option Elab.async false\n\n")
        last = cps[-1] if cps else ""
        txtP.append(f"/-- The last {len(segs[-1])} halvings and the cut. -/\n"
                    f"theorem leaf{idx}_last : cutP {p} (walkP {len(last)} {bl(segs[-1])} {cpname(last)}) = leafLit{idx} := by\n  decide +kernel\n\n")
        # proof of the path through the checkpoints
        rw_app = ", ".join(["walkP_append"] * (len(segs) - 1))
        steps = ", ".join([f"{cpname(c)}_eq" for c in cps] + [f"leaf{idx}_last"])
        txtP.append(f"/-- **The packed path from the root computes the leaf literal.** -/\n"
                    f"theorem leaf{idx}_path : leafP {pdef} {p} = leafLit{idx} := by\n")
        if len(segs) > 1:
            nest = "rootN"
            for i in range(len(segs)):
                st = len(path[:sum(len(s) for s in segs[:i])])
                nest = f"walkP {st} {bl(segs[i])} ({nest})"
            txtP.append(f"  have e : walkP 0 {pdef} rootN = {nest} := by\n    rw [{pdef}, {rw_app}]\n    rfl\n")
            txtP.append(f"  rw [leafP, e, {steps}]\n\n")
        else:
            txtP.append(f"  exact leaf{idx}_last\n\n")
        txtP.append(END)
        sP = write(nm + "P", "".join(txtP))
        thl = f"({th.numerator} / {th.denominator} : ℚ)"
        txt = [LIC, f"public import {MOD}.{nm}P\npublic import {PKG}.RootTree\n", LL,
               f"/-!\n# Scalar tree leaf {idx}: the leaf test\n\n`leafPass` at `θ = {th}` on each of the {NB} blocks of leaf `{path}` (one kernel check each), and\n"
               f"`leafSound{idx} : LeafSound tpath{idx} {p} ttheta{idx}` via `leafSound_of_blocks`. Generated by `gen_tree.py`.\n-/\n\n",
               "@[expose] public section\n\nset_option autoImplicit false\n\n", NS,
               f"/-- The `θ` of the leaf. -/\ndef ttheta{idx} : ℚ := {lf['theta'] if '/' in lf['theta'] else lf['theta'] + ' / 1'}\n\n",
               f"theorem leaf{idx}Cs_lt : (List.range {NB}).all\n    (fun j => decide (leaf{idx}Cs.getD j 0 < 2 ^ ({W} * ((42 + 1) * kBlk j)))) = true := by\n  decide +kernel\n\n",
               f"theorem leaf{idx}_block {{j : ℕ}} (hj : j < {NB}) :\n    (leafP {pdef} {p} >>> ({W} * ((42 + 1) * ({PER} * j)))) % 2 ^ ({W} * ((42 + 1) * kBlk j)) =\n      leaf{idx}Cs.getD j 0 := by\n"
               f"  have hb : ∀ i < {NB}, leaf{idx}Cs.getD i 0 < 2 ^ ({W} * ((42 + 1) * kBlk i)) := fun i hi => by\n"
               f"    have := List.all_eq_true.mp leaf{idx}Cs_lt i (List.mem_range.mpr hi)\n    simpa only [decide_eq_true_eq] using this\n"
               f"  have hk : ∀ i, {W} * ((42 + 1) * kBlk i) ≤ {W} * 4300 := fun i => by unfold kBlk; omega\n"
               f"  rw [leaf{idx}_path, show {W} * ((42 + 1) * ({PER} * j)) = {W} * 4300 * j by ring, leafLit{idx}]\n"
               f"  generalize {W} * 4300 = W at hk ⊢\n"
               f"  exact block_of_ofChunks (fun i hi => lt_of_lt_of_le (hb i (by rw [show leaf{idx}Cs.length = {NB} from rfl] at hi; exact hi))\n"
               f"    (Nat.pow_le_pow_right Nat.two_pos (hk i))) (by rw [show leaf{idx}Cs.length = {NB} from rfl]; exact hj) (hk j) (hb j hj)\n\n",
               "set_option Elab.async false\n\n"]
        for j in range(NB):
            k = min(PER, COLS - PER * j)
            txt.append(f"theorem leaf{idx}_block_{j} : leafPass {W} {k} 42 (2 ^ 50) ttheta{idx} leaf{idx}C{j} = true := by\n  decide +kernel\n")
        txt.append(f"\n/-- **`LeafSound` at leaf {idx}** (`{path}`, cut `{p}`, `θ = {th}`). -/\n"
                   f"theorem leafSound{idx} : LeafSound {pdef} {p} ttheta{idx} := by\n"
                   f"  refine leafSound_of_blocks (by norm_num) (by norm_num [ttheta{idx}]) (by norm_num [ttheta{idx}]) fun j hj => ?_\n"
                   f"  rw [leaf{idx}_block hj]\n  match j, hj with\n")
        for j in range(NB):
            txt.append(f"  | {j}, _ => exact leaf{idx}_block_{j}\n")
        txt.append(f"  | _ + {NB}, h => exact absurd h (by omega)\n\n")
        txt.append(END)
        s = write(nm, "".join(txt))
        piece["sha256"] = [sP, s]
    man["pieces"].append(piece)

# the final piece: VPos from vPos_of_tree0 and the 214 leaves
STUB = "--final-stub" in sys.argv                     # shape test only: sorry in place of the leaf theorems
ents, terms = [], []
for idx, lf in enumerate(leaves):
    if lf["path"] == LEAF0:
        ents.append("(Root.path0, 3129, Root.theta0)"); terms.append("fun h => absurd rfl h")
    else:
        ents.append(f"(tpath{idx}, {lf['p']}, ttheta{idx})"); terms.append("fun _ => sorry" if STUB else f"fun _ => leafSound{idx}")
imps = "".join(f"public import {MOD}.L{i:03d}\n" for i, lf in enumerate(leaves) if lf["path"] != LEAF0 and not STUB)
stubdefs = ""
if STUB:
    for idx, lf in enumerate(leaves):
        if lf["path"] == LEAF0: continue
        th = lf["theta"] if "/" in lf["theta"] else lf["theta"] + " / 1"
        stubdefs += f"def tpath{idx} : List Bool := {bl(lf['path'])}\ndef ttheta{idx} : ℚ := {th}\n"
fin = [LIC, f"public import {PKG}.RootTree0\n", imps, LL,
       "/-!\n# The scalar test: all leaves\n\n`vPos_scalar : VPos` from `vPos_of_tree0` (R6a) and the 214 leaf theorems `leafSoundK` of the\n"
       "`ScalarTree.L*` modules. Generated by `gen_tree.py`.\n-/\n\n@[expose] public section\n\nset_option autoImplicit false\n\n", NS, stubdefs,
       "/-- The leaves of `tree0`, in order. -/\ntheorem tree0_leaves_eq : tree0.leaves = [\n    " + ",\n    ".join(ents) + "] := by\n  decide +kernel\n\n",
       "/-- **`VPos`**: the scalar test of the Jaswal package holds. -/\ntheorem vPos_scalar : VPos := by\n"
       "  refine vPos_of_tree0 ?_\n  rw [tree0_leaves_eq]\n  refine List.forall_iff_forall_mem.1 ?_\n"
       "  exact ⟨" + ",\n    ".join(terms) + "⟩\n\n",
       "/-- info: 'D4Packing.Scalar.Dep.Root.T0.vPos_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
       "#guard_msgs in\n#print axioms vPos_scalar\n\n", END]
fname = "ScalarTreeAllStub" if STUB else "ScalarTreeAll"
man["pieces"].append({"id": "ALL", "kind": "final", "modules": [f"{MOD}.{fname}"],
                      "deps": [p_["id"] for p_ in man["pieces"]], "sha256": [write(fname, "".join(fin))] if (ONLY is None or "ALL" in ONLY) else None})
MAN.write_text(json.dumps(man, indent=1))
print("nodes", len(nodes), "leaves", len(leafmods), "pieces", len(man["pieces"]))
