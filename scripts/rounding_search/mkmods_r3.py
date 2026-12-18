#!/usr/bin/env python3
"""BB5c R3b: the Lean modules of a whole cover check (c18 or c26) from gen_r3.py outputs.

Usage: python3 -I mkmods_r3.py GENDIR TAG E0NUM E0DEN CERTDIR ROOTDIR MODPREFIX
  GENDIR/TAG_L{kk}_{U,par,lag}.txt, _meta.json for kk = 2..12 (gen_r3.py), CERTDIR/final.npz and
  CERTDIR/TAG_classes.bin; ROOTDIR/MODPREFIX/ receives the modules, e.g.
  ROOTDIR = repo, MODPREFIX = MathlibExtTest/Geometry/SpherePackingDimensionFour/RoundingSearch/C18.
Environment: R3_MAXBITS (candidate bits per slice theorem, default 800), R3_MODBITS (candidate
bits per parent module, default 40000), R3_LAGB (blocks per Lagrangian module, default 2),
R3_LAGPIECE (certificate bits per Lagrangian piece theorem, default 6000). A parent that gen_r3.py
split ('S' line: head and pieces) is a slice of its own, with one theorem per piece.

Modules (namespace NS = module path with dots):
  Lev{kk}      the level blocks U{kk}_b{i} and UB{kk} (kk = 1 is the matrix [2])
  Step{k1}_{j} parent word lists, slice certificates PC{k1}_s{s} and slice theorems
  Step{k1}     the balanced tree of slices and parK{k1} : ∀ P ∈ aliveB UB{k}, ParentGood …
  Lag{k1}_{j}  Lagrangian chunks lagK{k1}_c{j} : LagGood E0 k1 UB{k1}_c{j}
  Lag{k1}      lagK{k1} : LagGood E0 k1 UB{k1}
  Cover        the final certificates and the cover theorem
"""
import sys, os, json
import numpy as np

MAXBITS = int(os.environ.get('R3_MAXBITS', '800'))
MODBITS = int(os.environ.get('R3_MODBITS', '40000'))
LAGB = int(os.environ.get('R3_LAGB', '2'))
LAGPIECE = int(os.environ.get('R3_LAGPIECE', '6000'))

HDR = """/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

"""


def lst(name, typ, items, ind="  "):
    if not items:
        return ["def %s : %s := []" % (name, typ)]
    out = ["def %s : %s := [" % (name, typ)]
    for i, it in enumerate(items):
        out.append(ind + it + ("," if i + 1 < len(items) else "]"))
    return out


def nest(f, hs):
    t = hs[0]
    for h in hs[1:]:
        t = "(%s %s %s)" % (f, t, h)
    return t


def split_par(k1, p, line, stmt, par_of):
    """The theorems of a parent split by gen_r3.py into a head and pieces."""
    k = k1 - 1
    parts = line.split(" ; ")
    h = parts[0].split()
    assert h[0] == "S" and h[2] == "H"
    m0 = int(h[1])
    body = lst("H%02d_%d" % (k1, p), "List ℕ", ["0x" + x for x in h[3:]])
    head = "(headRows %d (decodeParent %d H%02d_%d))" % (m0, k1, k1, p)
    Pt = "((%s.drop %d).headD (decodeM 1 2))" % (par_of, p)
    rs, names, o = [], [], 0
    for i, part in enumerate(parts[1:]):
        w = part.split()
        c = int(w[0])
        body += lst("Q%02d_%d_%d" % (k1, p, i), "List ℕ", ["0x" + x for x in w[1:]])
        R = "((%s.drop %d).take %d)" % (head, o, c)
        name = "parK%02d_p%d_q%d" % (k1, p, i)
        body.append("theorem %s :" % name)
        body.append("    PieceGood %s %d (by norm_num) UB%02d" % (E0G[0], k, k1))
        body.append("      %s %d" % (Pt, m0))
        body.append("      %s :=" % R)
        body.append("  pieceGood_of_pieceFast (pc := decodeParent %d Q%02d_%d_%d) (by decide +kernel)"
                    % (k1, k1, p, i))
        body.append("")
        rs.append(R)
        names.append(name)
        o += c
    body.append("theorem parK%02d_s%d :" % (k1, p))
    body.append("    " + stmt(p, 1) + " :=")
    body.append("  forall_take_one _ %d (decodeM 1 2) <| parentGood_of_split (m0 := %d)" % (p, m0))
    body.append("    (pc := decodeParent %d H%02d_%d)" % (k1, k1, p))
    body.append("    (Rs := [")
    for i, R in enumerate(rs):
        body.append("      %s%s" % (R, "," if i + 1 < len(rs) else "])"))
    body.append("    (by decide +kernel)")
    term = "fun _ h => nomatch h"
    for n in reversed(names):
        term = "List.forall_mem_cons.mpr ⟨%s,\n      %s⟩" % (n, term)
    body.append("    (" + term + ")")
    body.append("")
    return body


E0G = [None]


def main():
    gd, tag, en, ed, cdir, root, mp = sys.argv[1:8]
    E0 = "(%s / %s : ℚ)" % (en, ed)
    E0G[0] = E0
    ns = mp.replace("/", ".")
    os.makedirs(os.path.join(root, mp), exist_ok=True)
    mods = []

    def write(name, imports, body, doc):
        txt = HDR + "".join("public import %s\n" % i for i in imports) + "\n" + \
            "/-! %s -/\n\n@[expose] public section\n\nnamespace %s\n\n" % (doc, ns) + \
            "open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch\n\n" + \
            "\n".join(body) + "\nend %s\n" % ns
        for i, l in enumerate(txt.split("\n")):
            assert len(l) <= 100, (name, i, len(l))
        open(os.path.join(root, mp, name + ".lean"), "w").write(txt)
        mods.append(name)

    FD = "MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastData"
    meta = {kk: json.load(open(os.path.join(gd, "%s_L%02d_meta.json" % (tag, kk))))
            for kk in range(2, 13)}
    # levels
    nblocks = {1: 1}
    write("Lev01", [FD], ["/-- The matrix `[2]` of level `1`, as one alive block. -/",
                          "def UB01 : List (List (M12 × Bool)) := [[(decodeM 1 2, true)]]", ""],
          "Level 1 of the search: the matrix `[2]`.")
    for kk in range(2, 13):
        blocks = [l for l in open(os.path.join(gd, "%s_L%02d_U.txt" % (tag, kk))).read()
                  .split("\n") if l]
        nblocks[kk] = len(blocks)
        body = []
        for b, line in enumerate(blocks):
            body += lst("U%02d_b%d" % (kk, b), "List ℕ", ["0x" + x for x in line.split()])
        chunks = [list(range(s, min(s + LAGB, len(blocks)))) for s in range(0, len(blocks), LAGB)]
        for i, ch in enumerate(chunks):
            body += lst("UB%02d_c%d" % (kk, i), "List (List (M12 × Bool))",
                        ["decodeBlock %d U%02d_b%d" % (kk, kk, b) for b in ch])
        body += lst("UBC%02d" % kk, "List (List (List (M12 × Bool)))",
                    ["UB%02d_c%d" % (kk, i) for i in range(len(chunks))])
        body.append("def UB%02d : List (List (M12 × Bool)) := UBC%02d.flatten" % (kk, kk))
        body.append("")
        write("Lev%02d" % kk, [FD], body,
              "Level %d of the search (generated from `level_%02d.npz` by BB5c R3 `gen_r3.py`)."
              % (kk, kk))
        meta[kk]['lagchunks'] = chunks
    # steps
    for k1 in range(2, 13):
        k = k1 - 1
        pars = [l for l in open(os.path.join(gd, "%s_L%02d_par.txt" % (tag, k1))).read()
                .split("\n") if l]
        pbits = meta[k1]['pbits']
        assert len(pbits) == len(pars)
        sl = []
        s0, acc = 0, 0
        for p, nbp in enumerate(pbits):
            if p > s0 and (acc + nbp > MAXBITS or pars[p].startswith("S")
                           or pars[p - 1].startswith("S")):
                sl.append((s0, p - s0, acc))
                s0, acc = p, 0
            acc += nbp
        sl.append((s0, len(pars) - s0, acc))
        groups = []
        cur, acc = [], 0
        for x in sl:
            if cur and acc + x[2] > MODBITS:
                groups.append(cur)
                cur, acc = [], 0
            cur.append(x)
            acc += x[2]
        groups.append(cur)
        par_of = "(aliveB UB%02d)" % k
        stmt = lambda s_, n_: ("∀ P ∈ (%s.drop %d).take %d,\n      ParentGood %s %d (by norm_num) UB%02d P"
                               % (par_of, s_, n_, E0, k, k1))
        imps = ["%s.Lev%02d" % (ns, k), "%s.Lev%02d" % (ns, k1)]
        for j, g in enumerate(groups):
            body = []
            for (s_, n_, _) in g:
                if pars[s_].startswith("S"):
                    assert n_ == 1
                    body += split_par(k1, s_, pars[s_], stmt, par_of)
                    continue
                for p in range(s_, s_ + n_):
                    body += lst("P%02d_%d" % (k1, p), "List ℕ", ["0x" + x for x in pars[p].split()])
                body += lst("PC%02d_s%d" % (k1, s_), "List ParentFast",
                            ["decodeParent %d P%02d_%d" % (k1, k1, p) for p in range(s_, s_ + n_)])
                body.append("theorem parK%02d_s%d :" % (k1, s_))
                body.append("    " + stmt(s_, n_) + " :=")
                body.append("  parentGood_of_allPairs (pcs := PC%02d_s%d) (by decide +kernel)"
                            % (k1, s_))
                body.append("")
            write("Step%02d_%d" % (k1, j), imps, body,
                  "Parents %d to %d of the step to level %d (generated by BB5c R3)."
                  % (g[0][0], g[-1][0] + g[-1][1] - 1, k1))
        body = []
        cnt = [0]

        def tree(lo, hi):
            if hi - lo == 1:
                return "parK%02d_s%d" % (k1, sl[lo][0])
            mid = (lo + hi) // 2
            s_, n_ = sl[lo][0], sl[hi - 1][0] + sl[hi - 1][1] - sl[lo][0]
            m_ = sl[mid][0] - s_
            left, right = tree(lo, mid), tree(mid, hi)
            cnt[0] += 1
            name = "parK%02d_t%d" % (k1, cnt[0])
            body.append("theorem %s :" % name)
            body.append("    " + stmt(s_, n_) + " :=")
            body.append("  forall_slice_split _ %d %d %d (by norm_num)" % (s_, n_, m_))
            body.append("    %s %s" % (left, right))
            body.append("")
            return name

        top = tree(0, len(sl))
        body.append("theorem parK%02d :" % k1)
        body.append("    ∀ P ∈ aliveB UB%02d, ParentGood %s %d (by norm_num) UB%02d P :=" % (k, E0, k, k1))
        body.append("  forall_of_slice _ %d (by decide +kernel) %s" % (len(pars), top))
        body.append("")
        write("Step%02d" % k1, ["%s.Step%02d_%d" % (ns, k1, j) for j in range(len(groups))], body,
              "The step to level %d: every parent of level %d is good." % (k1, k))
    # Lagrangian chunks
    for k1 in range(2, 13):
        lags = [l for l in open(os.path.join(gd, "%s_L%02d_lag.txt" % (tag, k1))).read()
                .split("\n") if l]
        q = meta[k1]['q']
        chunks = meta[k1]['lagchunks']
        for i, ch in enumerate(chunks):
            body = []
            for b in ch:
                body += lst("G%02d_b%d" % (k1, b), "List ℕ", ["0x" + x for x in lags[b].split()])
                cost = meta[k1]['lagcost'][b]
                rng, s0, acc = [], 0, 0
                for j, c in enumerate(cost):
                    if j > s0 and acc + c > LAGPIECE:
                        rng.append((s0, j - s0))
                        s0, acc = j, 0
                    acc += c
                rng.append((s0, len(cost) - s0))
                Bt = "decodeBlock %d U%02d_b%d" % (k1, k1, b)
                for (o, c) in rng:
                    body.append("theorem lagK%02d_b%d_%d :" % (k1, b, o))
                    body.append("    LagGood %s %d [((%s).drop %d).take %d] :=" % (E0, k1, Bt, o, c))
                    body.append("  lagGood_of_matFast (m := %d) (q := %d) (B := ((%s).drop %d).take %d)"
                                % (k1 - 1, q, Bt, o, c))
                    body.append("    (cs := ((decodeLags %d G%02d_b%d).drop %d).take %d) (by norm_num)"
                                % (k1, k1, b, o, c))
                    body.append("    (by decide +kernel)")
                    body.append("")
                term = "(lagGood_drop_length %d (by decide +kernel))" % len(cost)
                for (o, c) in reversed(rng):
                    term = "(lagGood_piece %d %d lagK%02d_b%d_%d\n    %s)" % (o, c, k1, b, o, term)
                body.append("theorem lagK%02d_b%d : LagGood %s %d [%s] :=" % (k1, b, E0, k1, Bt))
                body.append("  lagGood_of_drop_zero " + term)
                body.append("")
            term = "lagGood_nil _ _"
            for b in reversed(ch):
                term = "lagGood_cons lagK%02d_b%d\n    (%s)" % (k1, b, term)
            body.append("theorem lagK%02d_c%d : LagGood %s %d UB%02d_c%d :=" % (k1, i, E0, k1, k1, i))
            body.append("  " + term)
            body.append("")
            write("Lag%02d_%d" % (k1, i), ["%s.Lev%02d" % (ns, k1)], body,
                  "Matrices of level %d, blocks %s: valid, Lagrangian discards (generated by BB5c R3)."
                  % (k1, ch))
        body = ["theorem lagK%02d : LagGood %s %d UB%02d := by" % (k1, E0, k1, k1)]
        names = ["lagK%02d_c%d" % (k1, i) for i in range(len(chunks))]
        body.append("  refine lagGood_flatten fun C hC => ?_")
        body.append("  simp only [UBC%02d, List.mem_cons, List.not_mem_nil, or_false] at hC" % k1)
        pat = ["rfl"] * len(names)
        line = "  rcases hC with " + pat[0]
        for x in pat[1:]:
            if len(line) > 90:
                body.append(line)
                line = "   "
            line += " | " + x
        body.append(line)
        line = "  exacts ["
        for i, nm in enumerate(names):
            piece = nm + (", " if i + 1 < len(names) else "]")
            if len(line) + len(piece) > 98:
                body.append(line.rstrip())
                line = "    "
            line += piece
        body.append(line)
        body.append("")
        write("Lag%02d" % k1, ["%s.Lag%02d_%d" % (ns, k1, i) for i in range(len(chunks))], body,
              "Every matrix of level %d is valid, with a Lagrangian discard if discarded." % k1)
    # final certificates
    z = np.load(os.path.join(cdir, "final.npz"))
    fidx, fperm, fsign = z['fidx'], z['fperm'], z['fsign']
    raw = open(os.path.join(cdir, "%s_classes.bin" % tag), 'rb').read()
    K = len(raw) // 66
    pats = []
    for t in range(K):
        F = [[2 if i == j else 0 for j in range(12)] for i in range(12)]
        ix = 0
        for i in range(12):
            for j in range(i + 1, 12):
                v = {1: -1, 2: 0, 3: 1}[raw[66 * t + ix]]
                F[i][j] = F[j][i] = v
                ix += 1
        pats.append(F)
    z12 = np.load(os.path.join(gd and cdir, "level_12.npz"))
    alive12 = [z12['U'][i] for i in range(len(z12['U'])) if z12['alive'][i]]
    assert sorted(int(x) for x in fidx) == list(range(K)) == list(range(len(alive12)))
    inv = {int(fidx[t]): t for t in range(K)}
    finals = []
    for i, M in enumerate(alive12):
        t = inv[i]
        pi = [int(x) for x in fperm[t]]
        d = [int(x) for x in fsign[t]]
        assert sorted(pi) == list(range(12)) and all(x in (1, -1) for x in d)
        assert all(int(M[pi[a]][pi[b]]) == d[a] * d[b] * pats[t][a][b]
                   for a in range(12) for b in range(12)), ("final", i)
        finals.append("(%d, [%s], [%s])" % (t, ", ".join(map(str, pi)), ", ".join(map(str, d))))
    cls = "class18" if tag == "c18" else "class2"
    goal = "C18CoverCheck" if tag == "c18" else "C26CoverCheck"
    body = lst("finals", "List FinalCert", finals)
    body.append("")
    body.append("/-- The levels of the search as blocks. -/")
    body.append("def UBof : ℕ → List (List (M12 × Bool))")
    for kk in range(1, 13):
        body.append("  | %d => UB%02d" % (kk, kk))
    body.append("  | _ => []")
    body.append("")
    body.append("theorem finals_ok : allPairs (finalOK %s) (aliveB UB12) finals = true := by" % cls)
    body.append("  decide +kernel")
    body.append("")
    body.append("/-- **The cover check of the search at `E0 = %s/%s`**, from the checked levels. -/"
                % (en, ed))
    body.append("theorem cover : %s := by" % goal)
    body.append("  refine coverCheck_of_good %s %s (fun k => aliveB (UBof k)) UBof" % (cls, E0))
    body.append("    ⟨decodeM 1 2, by decide +kernel, valid_of_validB (by decide +kernel)⟩")
    body.append("    (fun k _ _ => rfl) ?_ ?_ ?_")
    body.append("  · intro k hk1 hk")
    body.append("    interval_cases k")
    for k1 in range(2, 13):
        body.append("    · exact parK%02d" % k1)
    body.append("  · intro k hk1 hk")
    body.append("    interval_cases k")
    for k1 in range(2, 13):
        body.append("    · exact lagK%02d" % k1)
    body.append("  · intro P hP")
    body.append("    obtain ⟨c, hc⟩ := allPairs_sound _ _ _ finals_ok P hP")
    body.append("    exact finalOK_sound hc")
    body.append("")
    imps = ["%s.Step%02d" % (ns, k1) for k1 in range(2, 13)] + \
           ["%s.Lag%02d" % (ns, k1) for k1 in range(2, 13)] + ["%s.Lev01" % ns,
                                                               "Mathlib.Tactic.IntervalCases"]
    write("Cover", imps, body, "The cover check of the search, assembled (generated by BB5c R3).")
    json.dump(dict(mods=mods), open(os.path.join(root, mp, "MODULES.json"), "w"), indent=0)
    print(len(mods), "modules")


if __name__ == "__main__":
    main()
