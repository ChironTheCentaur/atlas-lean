/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.QPoly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RadialInt
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Bounds
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.PairCharts

/-!
# The pair rows of a certificate as rational coefficient lists

For form data `fd`, the pair part `G2 r s x a b` of `Υ` is `A₂(x) + a B_a(x) + b B_b(x)` with
explicit rational coefficient lists (`G2_eq`): `Z_k` from `Reduction.Ulist`, the weight `1 − a/ū_r`
through `hinv = 1/ū_r`, and the blocks of `F_{α,r,k}` with `(1 − x²)ᵏ`. Then the pair row
`rowP = mainP + movP` of `MarkedBridge.Bounds` is `A(y) + B₁(y) a + B₂(y) b` with lists `rowA`,
`rowB1`, `rowB2` (`rowP_eq`), given the row's count factor, its shares, and its edge and flows as
coefficient lists. Everything here is computable, so the kernel can evaluate the lists of a
deposit file.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ordinary

open Finset PackedBernstein D4Packing.MarkedBridge D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- `Z_k = U_k/(k + 1)` as a rational coefficient list. -/
def zq (k : ℕ) : List ℚ := QPoly.smul (1 / ((k : ℚ) + 1)) (QPoly.ofZ (D4Packing.Reduction.Ulist k))

theorem ev_zq (k : ℕ) (x : ℝ) : QPoly.ev (zq k) x = D4Packing.Engine.Zk k x := by
  rw [zq, QPoly.ev_smul, QPoly.ev_ofZ, RadInt.ev_Ulist, D4Packing.Engine.Zk]
  push_cast
  ring

/-- The part of `F_{α,r,k}` on a pair `(r, s)`: twice the anchor row (for `k = 0`) plus the block
`Σ_{t,t'} F[(s,t),(s,t')] xᵗ⁺ᵗ'` times `(1 − x²)ᵏ`. -/
def fpart (fd : FormData C) (α : Fin 2) (r s : C) (k : ℕ) : List ℚ :=
  QPoly.add
    (if k = 0 then QPoly.smul 2 (QPoly.sumR (fun t => QPoly.mono (fd.F α r 0 none (some (s, t))) t)
      (D4Packing.Engine.blen (fd.deg α r s) 0)) else [])
    (QPoly.mul (QPoly.sumR (fun t => QPoly.sumR (fun t' =>
        QPoly.mono (fd.F α r k (some (s, t)) (some (s, t'))) (t + t'))
        (D4Packing.Engine.blen (fd.deg α r s) k)) (D4Packing.Engine.blen (fd.deg α r s) k))
      (QPoly.pow [1, 0, -1] k))

omit [Fintype C] in
theorem ev_fpart (fd : FormData C) (α : Fin 2) (r s : C) (k : ℕ) (x : ℝ) :
    QPoly.ev (fpart fd α r s k) x =
      2 * (if k = 0 then ∑ t : Fin (D4Packing.Engine.blen (fd.deg α r s) 0),
          (fd.F α r 0 none (some (s, t)) : ℝ) * x ^ (t : ℕ) else 0)
        + (∑ t : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
            ∑ t' : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
              x ^ (t : ℕ) * (x ^ (t' : ℕ) * fd.F α r k (some (s, t)) (some (s, t'))))
          * (1 - x ^ 2) ^ k := by
  rw [fpart, QPoly.ev_add, QPoly.ev_mul, QPoly.ev_pow]
  congr 1
  · split_ifs
    · rw [QPoly.ev_smul, QPoly.ev_sumR, Fin.sum_univ_eq_sum_range
        (fun t => (fd.F α r 0 none (some (s, t)) : ℝ) * x ^ t)]
      simp only [QPoly.ev_mono, Rat.cast_intCast]
      push_cast
      ring
    · simp
  · congr 1
    · rw [QPoly.ev_sumR, Fin.sum_univ_eq_sum_range (fun t => ∑ t' : Fin _,
        x ^ t * (x ^ (t' : ℕ) * (fd.F α r k (some (s, t)) (some (s, t')) : ℝ)))]
      refine sum_congr rfl fun t _ => ?_
      rw [QPoly.ev_sumR, Fin.sum_univ_eq_sum_range (fun t' =>
        x ^ t * (x ^ t' * (fd.F α r k (some (s, t)) (some (s, t')) : ℝ)))]
      refine sum_congr rfl fun t' _ => ?_
      rw [QPoly.ev_mono, Rat.cast_intCast, pow_add]
      ring
    · simp only [QPoly.ev_cons, QPoly.ev_nil]
      push_cast
      ring

/-- `Σ_{k < K} c_k Z_{k+1}` for the coefficients `c_k` of the random forms. -/
def zsum (K : ℕ) (c : ℕ → ℤ) : List ℚ := QPoly.sumR (fun k => QPoly.smul (c k) (zq (k + 1))) K

theorem ev_zsum (K : ℕ) (c : ℕ → ℤ) (x : ℝ) :
    QPoly.ev (zsum K c) x = ∑ k ∈ range K, D4Packing.Engine.Zk (k + 1) x * c k := by
  rw [zsum, QPoly.ev_sumR]
  refine sum_congr rfl fun k _ => ?_
  rw [QPoly.ev_smul, ev_zq, Rat.cast_intCast, mul_comm]

/-- `Σ_{k < nr α r} fpart α r s k`. -/
def fsum (fd : FormData C) (α : Fin 2) (r s : C) : List ℚ :=
  QPoly.sumR (fpart fd α r s) (fd.nr α r)

/-- The constant part `A₂` of `G2 r s`. -/
def g2A (fd : FormData C) (r s : C) : List ℚ :=
  QPoly.add (zsum fd.K fun k => fd.Q (k + 1) (r, false) (s, false)) (fsum fd 0 r s)

/-- The coefficient `B_a` of the mark of `r` in `G2 r s`, with `hinv = 1/ū_r`. -/
def g2Ba (fd : FormData C) (hinv : ℚ) (r s : C) : List ℚ :=
  QPoly.add
    (zsum fd.K fun k => fd.Q (k + 1) (r, true) (s, false) - fd.Q (k + 1) (r, false) (s, false))
    (QPoly.add (QPoly.smul (-hinv) (fsum fd 0 r s)) (fsum fd 1 r s))

/-- The coefficient `B_b` of the mark of `s` in `G2 r s`. -/
def g2Bb (fd : FormData C) (r s : C) : List ℚ :=
  zsum fd.K fun k => fd.Q (k + 1) (r, false) (s, true) - fd.Q (k + 1) (r, false) (s, false)

omit [Fintype C] [Fintype ι] in
theorem G2_eq (fd : FormData C) (S : System C ι) {hinv : ℚ} {r : C}
    (hh : (hinv : ℝ) = 1 / S.h r) (s : C) (x a b : ℝ) :
    fd.G2 S r s x a b = QPoly.ev (g2A fd r s) x + a * QPoly.ev (g2Ba fd hinv r s) x
      + b * QPoly.ev (g2Bb fd r s) x := by
  have hz : ∑ k ∈ range fd.K, D4Packing.Engine.Zk (k + 1) x *
      (a * fd.Q (k + 1) (r, true) (s, false) + b * fd.Q (k + 1) (r, false) (s, true)
        + (1 - a - b) * fd.Q (k + 1) (r, false) (s, false)) =
      QPoly.ev (zsum fd.K fun k => fd.Q (k + 1) (r, false) (s, false)) x
        + a * QPoly.ev (zsum fd.K fun k =>
          fd.Q (k + 1) (r, true) (s, false) - fd.Q (k + 1) (r, false) (s, false)) x
        + b * QPoly.ev (zsum fd.K fun k =>
          fd.Q (k + 1) (r, false) (s, true) - fd.Q (k + 1) (r, false) (s, false)) x := by
    simp only [ev_zsum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hf : ∀ α : Fin 2, ∑ k ∈ range (fd.nr α r), om S α r a *
      (2 * (if k = 0 then ∑ t : Fin (D4Packing.Engine.blen (fd.deg α r s) 0),
          (fd.F α r 0 none (some (s, t)) : ℝ) * x ^ (t : ℕ) else 0)
        + (∑ t : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
            ∑ t' : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
              x ^ (t : ℕ) * (x ^ (t' : ℕ) * fd.F α r k (some (s, t)) (some (s, t'))))
          * (1 - x ^ 2) ^ k) = om S α r a * QPoly.ev (fsum fd α r s) x := fun α => by
    rw [fsum, QPoly.ev_sumR, mul_sum]
    simp only [ev_fpart]
  rw [FormData.G2, hz, Fin.sum_univ_two, hf 0, hf 1]
  simp only [g2A, g2Ba, g2Bb, QPoly.ev_add, QPoly.ev_smul, om]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Rat.cast_neg, hh]
  ring

/-- The data of one pair row beyond the forms: `1/ū` of its two classes, its count factor
`N/m`, the shares `σ₁ a + σ₂ b` of the marks, the edge `E_p` and the flows `Φ₀ + Φ₁ a + Φ₂ b`
summed over the triple types. -/
structure PairRowData where
  /-- `1/ū_r`. -/
  h1 : ℚ
  /-- `1/ū_s`. -/
  h2 : ℚ
  /-- `N/m`. -/
  c : ℚ
  /-- The share on the first mark. -/
  σ1 : ℚ
  /-- The share on the second mark. -/
  σ2 : ℚ
  /-- The edge. -/
  E : List ℚ
  /-- The flows, constant part. -/
  Φ0 : List ℚ
  /-- The flows, coefficient of the first mark. -/
  Φ1 : List ℚ
  /-- The flows, coefficient of the second mark. -/
  Φ2 : List ℚ

/-- The constant part `A` of the pair row `(r, s)`. -/
def rowA (fd : FormData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (QPoly.smul D.c (QPoly.add (g2A fd r s) (g2A fd s r))) (QPoly.add D.E D.Φ0)

/-- The coefficient `B₁` of the first mark in the pair row `(r, s)`. -/
def rowB1 (fd : FormData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (QPoly.smul D.c (QPoly.add (g2Ba fd D.h1 r s) (g2Bb fd s r)))
    (QPoly.add [D.σ1] (QPoly.add (QPoly.smul (-1) D.E) D.Φ1))

/-- The coefficient `B₂` of the second mark in the pair row `(r, s)`. -/
def rowB2 (fd : FormData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (QPoly.smul D.c (QPoly.add (g2Bb fd r s) (g2Ba fd D.h2 s r)))
    (QPoly.add [D.σ2] (QPoly.add (QPoly.smul (-1) D.E) D.Φ2))

/-- `D` describes the pair row `p` of `S`, `M`. -/
structure PairRowData.Spec (S : System C ι) (M : MoveData C) (p : C × C) (D : PairRowData) :
    Prop where
  hh1 : (D.h1 : ℝ) = 1 / S.h p.1
  hh2 : (D.h2 : ℝ) = 1 / S.h p.2
  hc : ((S.pairTuples p.1 p.2).card : ℝ) / mP p.1 p.2 = D.c
  hsh : ∀ a b, (if p.1 = p.2 then M.share p.1 p / 2 * (a + b)
    else M.share p.1 p * a + M.share p.2 p * b) = D.σ1 * a + D.σ2 * b
  hE : ∀ y, M.edge p y = QPoly.ev D.E y
  hF : ∀ y a b, (M.ts.map fun t => ind (cntS t p ≠ 0) * M.flow t p y a b).sum =
    QPoly.ev D.Φ0 y + a * QPoly.ev D.Φ1 y + b * QPoly.ev D.Φ2 y

omit [Fintype C] in
/-- **The pair row as coefficient lists.** -/
theorem rowP_eq (fd : FormData C) (S : System C ι) (M : MoveData C) (p : C × C)
    {D : PairRowData} (hD : D.Spec S M p) (y a b : ℝ) :
    rowP S fd M p y a b = QPoly.ev (rowA fd D p.1 p.2) y + a * QPoly.ev (rowB1 fd D p.1 p.2) y
      + b * QPoly.ev (rowB2 fd D p.1 p.2) y := by
  rw [rowP, mainP, MoveData.movP, hD.hc, hD.hsh, hD.hE, hD.hF, G2_eq fd S hD.hh1,
    G2_eq fd S hD.hh2]
  simp only [rowA, rowB1, rowB2, QPoly.ev_add, QPoly.ev_smul, QPoly.ev_cons, QPoly.ev_nil]
  push_cast
  ring

/-- The pair row `(r, s)` in integers, scaled by `q`, with the bound `L_z / q`. -/
def rowZ (fd : FormData C) (D : PairRowData) (r s : C) (q : ℕ) (Lz : ℤ) : PairRowZ :=
  ⟨QPoly.toZ (rowA fd D r s) q, QPoly.toZ (rowB1 fd D r s) q, QPoly.toZ (rowB2 fd D r s) q, q, Lz⟩

/-- The integrality and length checks of `rowZ`, decidable. -/
def rowZOK (fd : FormData C) (D : PairRowData) (r s : C) (q N : ℕ) : Prop :=
  0 < q ∧ QPoly.IsZ q (rowA fd D r s) ∧ QPoly.IsZ q (rowB1 fd D r s) ∧
    QPoly.IsZ q (rowB2 fd D r s) ∧ (rowA fd D r s).length ≤ N + 1 ∧
    (rowB1 fd D r s).length ≤ N + 1 ∧ (rowB2 fd D r s).length ≤ N + 1

instance (fd : FormData C) (D : PairRowData) (r s : C) (q N : ℕ) :
    Decidable (rowZOK fd D r s q N) := by unfold rowZOK; infer_instance

omit [Fintype C] in
theorem rowEnc_of (fd : FormData C) (D : PairRowData) (r s : C) {q N : ℕ} (Lz : ℤ)
    (h : rowZOK fd D r s q N) :
    RowEnc (rowZ fd D r s q Lz) N (fun y => QPoly.ev (rowA fd D r s) y)
      (fun y => QPoly.ev (rowB1 fd D r s) y) (fun y => QPoly.ev (rowB2 fd D r s) y)
      ((Lz : ℝ) / q) := by
  obtain ⟨hq, hA, hB1, hB2, lA, lB1, lB2⟩ := h
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨by simpa [rowZ] using hq, fun y => ?_, fun y => ?_, fun y => ?_, by simp [rowZ], ?_, ?_,
    ?_⟩
  · simp only [rowZ, QPoly.ev_toZ hA, Int.cast_natCast]; field_simp
  · simp only [rowZ, QPoly.ev_toZ hB1, Int.cast_natCast]; field_simp
  · simp only [rowZ, QPoly.ev_toZ hB2, Int.cast_natCast]; field_simp
  · simpa [rowZ, QPoly.length_toZ] using lA
  · simpa [rowZ, QPoly.length_toZ] using lB1
  · simpa [rowZ, QPoly.length_toZ] using lB2

/-! ### The eight charts of a pair row with the file's integer caps -/

/-- A cover: its total `D`, its degree `M` and its pieces `ws`. -/
abbrev CoverData := ℤ × ℕ × List ℤ

/-- The covers of the eight charts: vertices `(a, b) ∈ {0, h₁} × {0, h₂}`, edges with `b` fixed
(`a0`, `a1`) and edges with `a` fixed (`b0`, `b1`). -/
structure ChartCovers where
  /-- Vertex covers, indexed `(i, j)`. -/
  v : Bool → Bool → CoverData
  /-- Edge covers with the second mark at `vtxZ H₂ j`. -/
  ea : Bool → CoverData
  /-- Edge covers with the first mark at `vtxZ H₁ i`. -/
  eb : Bool → CoverData

/-- One cover check. -/
def coverChk (Q : List ℤ) (c : CoverData) : Bool :=
  decide (0 < c.1) && decide (c.2.2.sum = c.1) && coverOK Q c.1 c.2.1 0 c.2.2

theorem coverChk_spec {Q : List ℤ} {c : CoverData} (h : coverChk Q c = true) :
    0 < c.1 ∧ c.2.2.sum = c.1 ∧ coverOK Q c.1 c.2.1 0 c.2.2 = true := by
  simpa [coverChk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- The cosine end of the vertex chart `(i, j)` in units of `E⁻²`:
`B E + W₁ vtx₁ + W₂ vtx₂`, the cap `b + w₁ a + w₂ b'` at the vertex exactly. -/
def capV (Bb W1 W2 H1 H2 E : ℤ) (i j : Bool) : ℤ := Bb * E + W1 * vtxZ H1 i + W2 * vtxZ H2 j

/-- All eight chart checks of the pair row `P` with caps `B/E + (W₁/E) a + (W₂/E) b`, marks in
`[0, H₁/E] × [0, H₂/E]` and cosine charts over `d = E²`. -/
def chartsOK (P : PairRowZ) (N : ℕ) (Bb W1 W2 H1 H2 E : ℤ) (cv : ChartCovers) : Bool :=
  decide (0 < E) && decide (0 < H1) && decide (0 < H2) &&
    [false, true].all (fun i => [false, true].all fun j =>
      decide (0 < capV Bb W1 W2 H1 H2 E i j + E ^ 2) &&
      coverChk (chartQ P [-(E ^ 2), capV Bb W1 W2 H1 H2 E i j + E ^ 2] (E ^ 2) N E [vtxZ H1 i]
        [vtxZ H2 j]) (cv.v i j)) &&
    [false, true].all (fun j => coverChk (chartQ P [Bb * E + W2 * vtxZ H2 j, W1 * H1] (E ^ 2) N E
      [0, H1] [vtxZ H2 j]) (cv.ea j)) &&
    [false, true].all (fun i => coverChk (chartQ P [Bb * E + W1 * vtxZ H1 i, W2 * H2] (E ^ 2) N E
      [vtxZ H1 i] [0, H2]) (cv.eb i))

theorem all_bool {f : Bool → Bool} (h : [false, true].all f = true) (i : Bool) : f i = true := by
  cases i <;> simp_all

/-- **The chart conditions of a pair row from its kernel checks.** -/
theorem pairCharts_of {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {Bb W1 W2 H1 H2 E : ℤ} {cv : ChartCovers} (hok : chartsOK P N Bb W1 W2 H1 H2 E cv = true) :
    Charts.PairCharts ((H1 : ℝ) / E) ((H2 : ℝ) / E) ((Bb : ℝ) / E) ((W1 : ℝ) / E) ((W2 : ℝ) / E)
      L R := by
  simp only [chartsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hE, hH1⟩, hH2⟩, hV⟩, hA⟩, hB⟩ := hok
  have hER : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hd : 0 < E ^ 2 := pow_pos hE 2
  refine ⟨?_, ?_, ?_⟩
  · have hVv : ∀ i j, 0 < capV Bb W1 W2 H1 H2 E i j + E ^ 2 ∧
        coverChk (chartQ P [-(E ^ 2), capV Bb W1 W2 H1 H2 E i j + E ^ 2] (E ^ 2) N E
          [vtxZ H1 i] [vtxZ H2 j]) (cv.v i j) = true := fun i j => by
      have := all_bool (all_bool hV i) j
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
    refine pair_hV h R hR hE hd _ _ _ (capV Bb W1 W2 H1 H2 E) (fun i j => (hVv i j).1)
      (fun i j => ?_) (fun i j => (cv.v i j).1) (fun i j => (coverChk_spec (hVv i j).2).1)
      (fun i j => (cv.v i j).2.1) (fun i j => (cv.v i j).2.2)
      (fun i j => (coverChk_spec (hVv i j).2).2.1) (fun i j => (coverChk_spec (hVv i j).2).2.2)
    apply le_of_eq
    simp only [capV]
    push_cast
    field_simp
  · refine pair_hA h R hR hE hH1 hd _ _ _ (fun j => Bb * E + W2 * vtxZ H2 j) (fun _ => W1 * H1)
      (fun j a => ?_) (fun j => (cv.ea j).1) (fun j => (coverChk_spec (all_bool hA j)).1)
      (fun j => (cv.ea j).2.1) (fun j => (cv.ea j).2.2)
      (fun j => (coverChk_spec (all_bool hA j)).2.1)
      (fun j => (coverChk_spec (all_bool hA j)).2.2)
    have hH : (H1 : ℝ) ≠ 0 := by exact_mod_cast hH1.ne'
    push_cast
    field_simp
    ring
  · refine pair_hB h R hR hE hH2 hd _ _ _ (fun i => Bb * E + W1 * vtxZ H1 i) (fun _ => W2 * H2)
      (fun i b => ?_) (fun i => (cv.eb i).1) (fun i => (coverChk_spec (all_bool hB i)).1)
      (fun i => (cv.eb i).2.1) (fun i => (cv.eb i).2.2)
      (fun i => (coverChk_spec (all_bool hB i)).2.1)
      (fun i => (coverChk_spec (all_bool hB i)).2.2)
    have hH : (H2 : ℝ) ≠ 0 := by exact_mod_cast hH2.ne'
    push_cast
    field_simp

omit [Fintype C] in
/-- **A pair row of a certificate satisfies its chart conditions** when its integer encoding
passes `rowZOK` and its eight charts pass `chartsOK`. -/
theorem pairCharts_row (fd : FormData C) (S : System C ι) (M : MoveData C) (p : C × C)
    {D : PairRowData} (hD : D.Spec S M p) {q N : ℕ} {Lz : ℤ} (hz : rowZOK fd D p.1 p.2 q N)
    {Bb W1 W2 H1 H2 E : ℤ} {cv : ChartCovers}
    (hok : chartsOK (rowZ fd D p.1 p.2 q Lz) N Bb W1 W2 H1 H2 E cv = true)
    (hh1 : S.h p.1 = (H1 : ℝ) / E) (hh2 : S.h p.2 = (H2 : ℝ) / E) :
    Charts.PairCharts (S.h p.1) (S.h p.2) ((Bb : ℝ) / E) ((W1 : ℝ) / E) ((W2 : ℝ) / E)
      ((Lz : ℝ) / q) (rowP S fd M p) := by
  rw [hh1, hh2]
  exact pairCharts_of (rowEnc_of fd D p.1 p.2 Lz hz) _
    (fun y a b => by rw [rowP_eq fd S M p hD]; ring) hok

/-- **Smaller mark boxes.** The chart conditions on `[0, h₁'] × [0, h₂']` give those on any
`[0, h₁] × [0, h₂]` inside it (the statement's `ū ≤` the file's rounded-up `h'`). -/
theorem pairCharts_mono {h1 h2 h1' h2' c0 w1 w2 L : ℝ} {R : ℝ → ℝ → ℝ → ℝ} (A B1 B2 : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    (H : Charts.PairCharts h1' h2' c0 w1 w2 L R) (h10 : 0 ≤ h1) (h20 : 0 ≤ h2) (hle1 : h1 ≤ h1')
    (hle2 : h2 ≤ h2') : Charts.PairCharts h1 h2 c0 w1 w2 L R := by
  have full : ∀ y a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
      R y a b ≤ L := fun y a b ha0 ha1 hb0 hb1 hy0 hy1 =>
    Charts.pair_le h1' h2' c0 w1 w2 L R A B1 B2 hR H.1 H.2.1 H.2.2 y a b ha0 (ha1.trans hle1) hb0
      (hb1.trans hle2) hy0 hy1
  refine ⟨fun a b ha hb y hy0 hy1 => ?_, fun a b ha0 ha1 hb h => ?_, fun a b ha hb0 hb1 h => ?_⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      exact full _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) hy0 hy1
  · rcases hb with rfl | rfl <;>
      exact full _ _ _ ha0 ha1 (by linarith) (by linarith) h le_rfl
  · rcases ha with rfl | rfl <;>
      exact full _ _ _ (by linarith) (by linarith) hb0 hb1 h le_rfl

end D4Packing.CasePairs.Ordinary
