/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastTab

/-!
# The fast class A engine, column tiles and the dominance data on a stored matrix

For one class A row (integer encoding `PZ`, `SC`, `RowEnc`, see `ClassAEnc`, `ClassAZ`) the engine
computes the packed rows of `M = K·RM` with an accumulator tree: pure `ℕ`/`List` recursion,
`bif`/`Nat.beq`, and the literal tables of `ClassAFastTab`. The `Z̃` terms dominate the cost, and
one declaration evaluating the whole row does not fit in the kernel's memory. So the row is split:

* a stored literal matrix `Ml` (row `i` = the packed row `i` of `M` plus the offset `offs S 367`);
* **column tiles** `tileOK S lo hi`: the engine with the `Z̃` terms restricted to the target rows
  `lo ≤ p < hi` (`rowsOfH`) computes, for every row, the columns those terms can reach (the
  diagonal `67 + p` and the segment `[rowBase lo, rowBase hi)`, plus `[0, 67)` in the first tile),
  and those columns must equal the digits of `Ml`;
* the **dominance data** `ddOf`: a `KPack.DDData` whose rows are the rows of `Ml + Mlᵀ`, repacked
  at the dominance digit width `s` (`symRow`), and whose columns are a stored integer factor.

This file holds only the computable definitions and the block lemmas that turn per-block Boolean
checks into statements over all `367` indices. The equalities linking the engine to `K·RM`, the
tiles to the full engine, and `symRow` to `symM` are separate (open) steps.
-/

@[expose] public section

namespace SpherePackingDimensionFour.Capture

namespace FastEng

open FastTab

/-- A sparse integer vector: `(key, coefficient)`. Keys `< 367` are coordinates (`ixToNat`), key
`367 + 3j + a` is the row `(j, a)` of `2·Bst`. -/
abbrev SV := List (ℕ × ℤ)

/-- `fu4 j a k`, from the literal table. -/
def fu4N (j a k : ℕ) : ℤ := zzI (((fuT.getD j []).getD a []).getD k 0)

/-- `ff4 i a j b`, from the literal table. -/
def ff4N (i a j b : ℕ) : ℤ := zzI ((((ffT.getD i []).getD a []).getD j []).getD b 0)

/-- `uu4 i j`, from the literal table. -/
def uu4N (i j : ℕ) : ℤ := zzI ((uuT.getD i []).getD j 0)

/-- The partner of `i`. -/
def ptn (i : ℕ) : ℕ := ptT.getD i 0

/-- The coordinate of `X_{ij}` (`i ≠ j`) or `α_i` (`i = j`). -/
def xPosN (i j : ℕ) : ℕ :=
  if i = j then 67 + i else if i < j then 91 + pairIdx i j else 91 + pairIdx j i

/-- `c · utau8 k j` as a sparse vector. -/
def utauSV (c : ℤ) (k j : ℕ) : SV :=
  [(367 + 3 * j, c * fu4N j 0 k), (367 + 3 * j + 1, c * fu4N j 1 k),
    (367 + 3 * j + 2, c * fu4N j 2 k)]

/-- `c · ∑ᵣ α_r`. -/
def tgSV (c : ℤ) : SV := (List.range 24).map fun r => (67 + r, c)

/-- `c · ∑ (α_i + α_{π i} + 2 X_{i π i})` over the pairs `i < π i`. -/
def pair2SV (c : ℤ) : SV := (List.range 24).flatMap fun i =>
  if i < ptn i then [(67 + i, c), (67 + ptn i, c), (xPosN i (ptn i), 2 * c)] else []

/-- `k_F F_n`, sparse (`n` is the numeric form code of `ClassAEnc`). -/
def fsp (Z : PZ) (n : ℕ) : SV :=
  let k : ℤ := Z.k8
  let i := n / 24 % 24
  let j := n % 24
  match n / 576 with
  | 0 => (0, Z.capc) :: utauSV (-k) i j ++ utauSV (-k) j i ++
      [(67 + i, 2 * k), (67 + j, 2 * k), (xPosN i j, -8 * k)]
  | 1 => [(67 + i, 8 * k), (67 + j, 8 * k), (xPosN i j, 16 * k)]
  | 2 => [(67 + i, 8 * k), (67 + j, 8 * k), (xPosN i j, -16 * k)]
  | 3 => [(0, Z.dmax), (67 + j, -4 * k), (67 + ptn j, -4 * k), (xPosN j (ptn j), -8 * k)]
  | 4 => [(67, 8 * k), (67 + j, -8 * k)]
  | 5 => [(0, 8 * k)]
  | 6 => [(0, Z.ahi), (67, -8 * k)]
  | 7 => [(67, 8 * k), (0, -Z.alo)]
  | 8 => (0, -Z.tlo) :: tgSV (8 * k)
  | 9 => (0, Z.rho2) :: tgSV (-8 * k)
  | 10 => (67, 192 * k) :: tgSV (-8 * k)
  | _ => (0, Z.smax) :: pair2SV (-4 * k)

/-- `c · X` for a pair `X = (positive, negative)`. -/
def smulZ (c : ℤ) (X : NP) : NP := match c with
  | .ofNat a => (a * X.1, a * X.2)
  | .negSucc a => ((a + 1) * X.2, (a + 1) * X.1)

/-- Sum of pairs. -/
def addN (x y : NP) : NP := (x.1 + y.1, x.2 + y.2)

/-- The pack of the row `k` of `2·Bst`. -/
def cvPk (S k : ℕ) : NP :=
  b2S.foldl (fun acc x => if x.1 = k then
    (if x.2.2 % 2 = 0 then (acc.1 + (x.2.2 / 2) <<< (S * (1 + x.2.1)), acc.2)
      else (acc.1, acc.2 + (x.2.2 / 2) <<< (S * (1 + x.2.1)))) else acc) (0, 0)

/-- The packs of the `72` rows of `2·Bst` (stored per row as a literal `cv`). -/
def cvTab (S : ℕ) : List NP := (List.range 72).map (cvPk S)

/-- `c · pk(key k)`. -/
def keyPk (S : ℕ) (cv : List NP) (k : ℕ) (c : ℤ) : NP :=
  bif Nat.blt k 367 then
    match c with
    | .ofNat a => (a <<< (S * k), 0)
    | .negSucc a => (0, (a + 1) <<< (S * k))
  else smulZ c (cv.getD (k - 367) (0, 0))

/-- The pack of a sparse vector. -/
def svPk (S : ℕ) (cv : List NP) : SV → NP
  | [] => (0, 0)
  | x :: xs => addN (keyPk S cv x.1 x.2) (svPk S cv xs)

/-! ### Accumulator tree -/

/-- Add `x` to the leaf `k` (depth `d`, bits from the top). -/
def ins (x : NP) : ℕ → ℕ → Acc → Acc
  | _, _, .leaf y => .leaf (addN y x)
  | 0, _, t => t
  | d + 1, k, .node l r =>
    bif ((k >>> d) % 2).beq 0 then .node (ins x d k l) r else .node l (ins x d k r)

/-- Route `u ⊗ W`: add `c · W` to the leaf of each key `(k, c)` of `u`. -/
def route (W : NP) : SV → Acc → Acc
  | [], t => t
  | (k, c) :: us, t => route W us (ins (smulZ c W) 9 k t)

/-! ### Groups -/

/-- `∑ −q·zzI(m)·pk(fsp B)` over the products of a group. -/
def prodW (S : ℕ) (cv : List NP) (Z : PZ) (q : ℕ) : List (ℕ × ℕ) → NP → NP
  | [], acc => acc
  | (b, m) :: xs, acc =>
    let F := svPk S cv (fsp Z b)
    let c := m / 2 * q
    prodW S cv Z q xs (bif (m % 2).beq 0 then (acc.1 + c * F.2, acc.2 + c * F.1)
      else (acc.1 + c * F.1, acc.2 + c * F.2))

/-- One target row of a `Z̃` term: the off-diagonal segment and the diagonal code. -/
def segRow (S : ℕ) : List ℕ → List ℕ → NP → ℕ → NP × ℕ
  | z :: zs, s :: ss, acc, d =>
    bif s.beq 0 then segRow S zs ss acc d
    else bif s.beq 1 then segRow S zs ss acc z
    else
      let v := (z >>> 1) <<< (S * (s - 2) + 1)
      segRow S zs ss (bif (z % 2).beq 0 then (acc.1 + v, acc.2) else (acc.1, acc.2 + v)) d
  | _, _, acc, d => (acc, d)

/-- The first column of the segment of target row `a`: the coordinate of `X_{a,a+1}`. -/
def rowBase (a : ℕ) : ℕ := 91 + pairIdx a (a + 1)

/-- The `Z̃` term rows, restricted to target rows `lo ≤ p < hi`. -/
def zRowsH (S lo hi : ℕ) : List (List ℕ) → List (List ℕ) → List ℕ → NP → NP → NP × NP
  | r :: rs, s :: ss, pi :: ps, acc, dg =>
    bif Nat.blt pi lo || !Nat.blt pi hi then zRowsH S lo hi rs ss ps acc dg else
    let x := segRow S r s (0, 0) 0
    let acc' := (acc.1 + x.1.1 <<< (S * rowBase pi), acc.2 + x.1.2 <<< (S * rowBase pi))
    let d := x.2
    let dv := (d / 2) <<< (S * pi)
    let dg' := bif (d % 2).beq 0 then (dg.1 + dv, dg.2) else (dg.1, dg.2 + dv)
    zRowsH S lo hi rs ss ps acc' dg'
  | _, _, _, acc, dg => (acc, dg)

/-- The weight of one `Z̃` term, restricted to target rows `lo ≤ p < hi`. -/
def zWH (S q lo hi : ℕ) (E : RowEnc) (z : ℕ × ℕ × ℕ) : NP :=
  let r := zRowsH S lo hi (E.zt.getD z.2.2 []) (slotL.getD z.2.1 []) (g0Tab.getD z.2.1 [])
    (0, 0) (0, 0)
  (q * (r.1.2 + r.2.2 <<< (S * 67)), q * (r.1.1 + r.2.1 <<< (S * 67)))

/-- The other groups `(u, v)`: `u ⊗ v`. -/
def otherGrps (C : SC) (E : RowEnc) : List (SV × SV) :=
  ([(0, 1)], [(0, C.zG + C.zS)]) :: (tgSV 1, [(0, -(C.K : ℤ))]) ::
  ((List.range 72).map fun k => ([(367 + k, 1)], [(367 + k, C.zS4)])) ++
  ((List.range 24).map fun r => ([(67 + r, 1)], [(67 + r, C.zS)])) ++
  ((List.range 276).map fun p => ([(91 + p, 1)], [(91 + p, C.zS)])) ++
  (E.cs.flatMap fun w => let i := w.1 % 24; let j := w.2.1 % 24; let c := zzI w.2.2 * C.qC
      [([(67 + i, 1)], [(67 + j, -c)]), ([(xPosN i j, 1)], [(xPosN i j, c)])]) ++
  E.lk.flatMap fun l => let i := l.1 % 24; let j := l.2.1 % 24; let z := zzI l.2.2 * C.qL
    if i = j then
      ([(67 + i, 1)], [(0, -(16 * z)), (67 + i, 4 * z)]) ::
        (List.range 3).map fun a => ([(367 + 3 * i + a, 1)], [(367 + 3 * i + a, 4 * z)])
    else
      [([(xPosN i j, 1)], [(0, -(16 * z))]), ([(67 + j, 1)], utauSV (-z) j i),
        ([(67 + i, 1)], utauSV (-z) i j ++ [(67 + j, z * uu4N i j)])] ++
      (List.range 3).map fun a => ([(367 + 3 * i + a, 1)],
        (List.range 3).map fun b => (367 + 3 * j + b, z * ff4N i a j b))

/-- All groups routed, with the `Z̃` terms restricted to target rows `lo ≤ p < hi`. -/
def accAllH (S lo hi : ℕ) (cv : List NP) (Z : PZ) (C : SC) (E : RowEnc) : Acc :=
  let t0 := (otherGrps C E).foldl (fun t g => route (svPk S cv g.2) g.1 t) (Acc.zero 9)
  let t1 := E.pg.foldl (fun t g => route (prodW S cv Z C.qP g.2 (0, 0)) (fsp Z g.1) t) t0
  E.zs.foldl (fun t z => route (zWH S C.qZ lo hi E z) (fsp Z z.1) t) t1

/-- The packed rows (`367`), the rows of `2·Bst` expanded. -/
def rowsOfH (S lo hi : ℕ) (cv : List NP) (Z : PZ) (C : SC) (E : RowEnc) : List NP :=
  let L := (accAllH S lo hi cv Z C E).toList
  let cvl := (L.drop 367).take 72
  b2S.foldl (fun rs x => rs.modify (1 + x.2.1) fun r =>
    addN r (smulZ (zzI x.2.2) (cvl.getD x.1 (0, 0)))) (L.take 367)

/-! ### Column tiles -/

/-- The digits `[c₀, c₁)` (base `2^S`) of `a` and `b` agree. -/
def segEq (S : ℕ) (a b : ℕ) (c : ℕ × ℕ) : Bool :=
  let w := 2 ^ (S * (c.2 - c.1))
  Nat.beq ((a >>> (S * c.1)) % w) ((b >>> (S * c.1)) % w)

/-- The column ranges reached by the `Z̃` terms of target rows `lo ≤ p < hi` (and `[0, 67)`, which
no `Z̃` term reaches, in the tile `lo = 0`). -/
def tileCols (lo hi : ℕ) : List (ℕ × ℕ) :=
  (bif Nat.beq lo 0 then [(0, 67)] else []) ++ [(67 + lo, 67 + hi), (rowBase lo, rowBase hi)]

/-- Every computed row agrees with the stored row on the given columns. -/
def rowsAgree (S off : ℕ) (cs : List (ℕ × ℕ)) : List NP → List ℕ → Bool
  | [], [] => true
  | x :: xs, m :: ms => cs.all (segEq S (x.1 + off - x.2) m) && rowsAgree S off cs xs ms
  | _, _ => false

/-- **Column tile** `[lo, hi)`: the restricted engine agrees with the stored matrix `Ml` on the
columns of the tile, in every row. -/
def tileOK (S off lo hi : ℕ) (cv : List NP) (Z : PZ) (C : SC) (E : RowEnc) (Ml : List ℕ) :
    Bool :=
  rowsAgree S off (tileCols lo hi) (rowsOfH S lo hi cv Z C E) Ml

/-! ### Dominance data on the stored matrix -/

/-- Row `i` of `Ml + Mlᵀ` (digits of width `S`, offset `2^(S-1)`), repacked at width `s` with
offset `2^(s-1)` (needs `S < s`). -/
def symAux (S s i Yi : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | Yj :: ys, j, acc =>
    symAux S s i Yi ys (j + 1)
      (acc + ((Yi >>> (S * j)) % 2 ^ S + (Yj >>> (S * i)) % 2 ^ S + 2 ^ (s - 1) - 2 ^ S) <<<
        (s * j))

/-- The packed row `i` of `Ml + Mlᵀ` at width `s`. -/
def symRow (S s : ℕ) (Ml : List ℕ) (i : ℕ) : ℕ := symAux S s i (Ml.getD i 0) Ml 0 0

/-- The dominance data of a row: matrix `(Ml + Mlᵀ) / den`, stored factor columns `V`. -/
def ddOf (S s P den bL off : ℕ) (Ml V : List ℕ) : KPack.DDData where
  s := s
  n := 367
  P := P
  den := den
  bL := bL
  off := off
  R := (List.range 367).map (symRow S s Ml)
  V := V

/-! ### Blocks -/

/-- `f` holds on `[a, a + b)` below `n`. -/
def blockOK (f : ℕ → Bool) (n a b : ℕ) : Bool :=
  (List.range' a b).all fun i => !decide (i < n) || f i

lemma upto_succ {f : ℕ → Bool} {n b m : ℕ} (h : ∀ i < b * m, i < n → f i = true)
    (hb : blockOK f n (b * m) b = true) : ∀ i < b * (m + 1), i < n → f i = true := by
  intro i hi hn
  by_cases him : i < b * m
  · exact h i him hn
  · simp only [blockOK, List.all_eq_true, List.mem_range'_1] at hb
    have := hb i ⟨by omega, by rw [Nat.mul_succ] at hi; omega⟩
    simpa [hn] using this

lemma upto_zero (f : ℕ → Bool) (n b : ℕ) : ∀ i < b * 0, i < n → f i = true := by
  intro i hi; simp at hi

lemma all_of_upto {f : ℕ → Bool} {n b m : ℕ} (hm : n ≤ b * m)
    (h : ∀ i < b * m, i < n → f i = true) : ∀ i < n, f i = true :=
  fun i hi => h i (by omega) hi

end FastEng

end SpherePackingDimensionFour.Capture
