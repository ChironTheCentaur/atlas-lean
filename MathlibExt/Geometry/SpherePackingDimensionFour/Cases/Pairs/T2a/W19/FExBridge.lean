/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FastFEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FastFExPieces
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.TripleSym

/-!
# Soundness bridge from `FastFEx` to `TripleSym.ChartOK`

Connects the structured fast Kronecker evaluator `D4Packing.CasePairs.T2a.W19.FastFEx.FEx` directly
to the bridge's triple row `rowT S T.fd T.md t` on any box chart `(F, J)`:
- `ev_legListEx`: closed-form Legendre representation matches `D4Packing.Engine.Hk` for `k ≤ 18`.
- `ev_g3Ex`: matches the bilinear block sum of `FormData.G3`.
- `ev_chartFEx`: `chartFEx P FT t L F J` evaluates to `L - rowT S T.fd T.md t` on the chart,
  incorporating exact `om₀`/`om₁` mark-bound cancellation and `(i1 ↔ i2)` symmetry merging.
- `gram_nonneg_of_OK`: decidable 3-variable polynomial equality proving
  `0 ≤ Charts.gram (chartX ... z) → 0 ≤ Terms.ev G z`.
- `chartOK_of_FEx`: single-step closure of `ChartOK` from `bindFEx`, `okBFast`, `bindUpFast`,
  `check`, `chartFExOK`, and `gramTermsOK`.
- `chartOK_of_FEx_pieces`: piece-split native-degree closure via `sound_FEx_elev_pieces`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2a.W19.FExBridge

open Finset PackedBernstein PackedBernstein.Hom
open D4Packing.Marked D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastHom D4Packing.CasePairs.T2a.W19.FastFEx
open D4Packing.CasePairs.T2a.W19.FastFExPieces
open scoped Classical

/-! ## Rational constants with trimmed exponent lists -/

/-- Drop trailing zeros from an exponent list. -/
def trimZeros : List ℕ → List ℕ
  | [] => []
  | a :: l =>
    match trimZeros l with
    | [] => if a = 0 then [] else [a]
    | t => a :: t

private theorem trimZeros_getD : ∀ (l : List ℕ) (j : ℕ), (trimZeros l).getD j 0 = l.getD j 0
  | [], _ => rfl
  | a :: l, j => by
    have ih := trimZeros_getD l
    unfold trimZeros
    cases ht : trimZeros l with
    | nil =>
      have hl0 : ∀ k, l.getD k 0 = 0 := fun k => by rw [← ih k, ht]; rfl
      split_ifs with ha
      · cases j with
        | zero => simp [ha]
        | succ k => simpa using (hl0 k).symm
      · cases j with
        | zero => rfl
        | succ k => simpa using (hl0 k).symm
    | cons b t =>
      cases j with
      | zero => rfl
      | succ k =>
        have := ih k
        rw [ht] at this
        simpa using this

theorem kf_trimZeros (P ks : List ℕ) : kf P (trimZeros ks) = kf P ks := by
  simp only [kf_eq, trimZeros_getD]

/-- Trimmed exponents of `d` along `P`, matching `QE.vals` modulo trailing zeros. -/
def valsTrim (P : List ℕ) (d : ℕ) : List ℕ := trimZeros (QE.vals P d)

/-- Exact `FEx` constant for `r : ℚ`. -/
def qFEx (P : List ℕ) (r : ℚ) : FEx := .c r.num (valsTrim P r.den)

/-- Check that `∏ P_j ^ ks_j = r.den`. -/
def qokF (P : List ℕ) (r : ℚ) : Bool := kf P (valsTrim P r.den) == (r.den : ℤ)

theorem ev_qFEx (P : List ℕ) (z : Fin 3 → ℝ) (r : ℚ) (h : qokF P r = true) :
    ((qFEx P r).toEx P 0).ev P z = (r : ℝ) := by
  simp only [qokF, valsTrim, kf_trimZeros, beq_iff_eq] at h
  simp only [qFEx, FEx.toEx, valsTrim, Ex.ev, kf_trimZeros, h]
  push_cast
  exact (Rat.cast_def r).symm

theorem ev_qFEx_i2 (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (r : ℚ) (h : qokF P r = true) :
    ((qFEx P r).toEx P i2).ev P z = (r : ℝ) := by
  simpa [qFEx, FEx.toEx] using ev_qFEx P z r h

theorem kf_nil (P : List ℕ) : kf P [] = 1 := by simp [kf_eq]

theorem ev_c_nil (P : List ℕ) (z : Fin 3 → ℝ) (n : ℤ) : (Ex.c n []).ev P z = (n : ℝ) := by
  simp [Ex.ev, kf_nil]

private theorem ev_FEx_smul (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (k : ℤ) (e : FEx) :
    ((FEx.smul k e).toEx P i2).ev P z = (k : ℝ) * (e.toEx P i2).ev P z := by
  simp [FEx.toEx, Ex.ev, kf_nil]

private theorem ev_FEx_mul (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (a b : FEx) :
    ((FEx.mul a b).toEx P i2).ev P z = (a.toEx P i2).ev P z * (b.toEx P i2).ev P z := rfl

private theorem ev_FEx_add (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (a b : FEx) :
    ((FEx.add a b).toEx P i2).ev P z = (a.toEx P i2).ev P z + (b.toEx P i2).ev P z := rfl

private theorem ev_FEx_c_nil (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (k : ℤ) :
    ((FEx.c k []).toEx P i2).ev P z = (k : ℝ) := by
  simp [FEx.toEx, Ex.ev, kf_nil]

private theorem ev_FEx_v (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (i : ℕ) :
    ((FEx.v i).toEx P i2).ev P z = TripleEx.QE.zv z i := by
  simp [FEx.toEx, TripleEx.QE.ev_v]

theorem ev_exZero (P : List ℕ) (z : Fin 3 → ℝ) : exZero.ev P z = 0 := by
  simpa [exZero] using ev_c_nil P z 0

theorem ev_padEx (P : List ℕ) (z : Fin 3 → ℝ) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    (padEx ks d0 d1 d2).ev P z = 0 := by
  simp [padEx, Ex.ev]

/-! ## Sums, univariate polynomials, and `QPoly` matching -/

/-- Right-associated sum of `FEx` nodes (zero if empty, bare node if singleton). -/
def sumFEx : List FEx → FEx
  | [] => .c 0 []
  | [a] => a
  | a :: b :: l => .add a (sumFEx (b :: l))

theorem ev_sumFEx (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) : ∀ l : List FEx,
    ((sumFEx l).toEx P i2).ev P z = (l.map fun e => (e.toEx P i2).ev P z).sum
  | [] => by simp [sumFEx, FEx.toEx, ev_c_nil]
  | [a] => by simp [sumFEx]
  | a :: b :: l => by
    simp only [sumFEx, FEx.toEx, Ex.ev, ev_sumFEx P i2 z (b :: l), List.map_cons, List.sum_cons]

theorem powsEx_length (x : Ex) (n : ℕ) : (powsEx x n).length = n + 1 := by
  have hgo : ∀ (cur : Ex) (k : ℕ), (powsEx.go x cur k).length = k := fun cur k => by
    induction k generalizing cur with
    | zero => rfl
    | succ k ih => simp [powsEx.go, ih]
  cases n with
  | zero => rfl
  | succ n => simp [powsEx, hgo]

theorem ev_powsEx_getD (P : List ℕ) (z : Fin 3 → ℝ) (x : Ex) (n i : ℕ) (hi : i ≤ n) :
    ((powsEx x n).getD i exZero).ev P z = (x.ev P z) ^ i := by
  have hgo : ∀ (cur : Ex) (k j : ℕ), j < k →
      ((powsEx.go x cur k).getD j exZero).ev P z = cur.ev P z * (x.ev P z) ^ (j + 1) := by
    intro cur k
    induction k generalizing cur with
    | zero => intro _ hj; omega
    | succ k ih =>
      intro j hj
      cases j with
      | zero => simp [powsEx.go, Ex.ev]
      | succ j =>
        have h := ih (.mul cur x) j (by omega)
        simp only [powsEx.go, List.getD_cons_succ, h, Ex.ev]
        ring
  cases n with
  | zero =>
    have : i = 0 := by omega
    subst this
    simpa [powsEx] using ev_c_nil P z 1
  | succ n =>
    cases i with
    | zero => simpa [powsEx] using ev_c_nil P z 1
    | succ j =>
      have h := hgo (.c 1 []) (n + 1) j (by omega)
      simp only [powsEx, List.getD_cons_succ, h, ev_c_nil, Int.cast_one, one_mul]

theorem ev_dotExAux (P : List ℕ) (z : Fin 3 → ℝ) (pad : Ex) (hpad : pad.ev P z = 0) :
    ∀ (cs : List ℤ) (es : List Ex),
      (dotExAux cs es pad).ev P z =
        ((List.range (min cs.length es.length)).map fun j =>
          (cs.getD j 0 : ℝ) * ((es.getD j exZero).ev P z)).sum
  | [], _ => by simp [dotExAux, hpad]
  | _ :: _, [] => by simp [dotExAux, hpad]
  | c :: cs, e :: es => by
    have hk1 : kf P [] = 1 := by simp [kf_eq]
    simp only [dotExAux, Ex.ev, hk1, Int.cast_one, div_one, ev_dotExAux P z pad hpad cs es,
      List.length_cons, Nat.succ_min_succ, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.getD_cons_zero, List.map_map, Function.comp_def, List.getD_cons_succ]

/-- Clean `List.range` sum helper matching `Finset.sum (range n)`. -/
private theorem list_map_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem ev_FEx_poly (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (x : FEx) (cs : List ℤ) :
    ((FEx.poly x cs).toEx P i2).ev P z =
      ∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) * ((x.toEx P i2).ev P z) ^ j := by
  simp only [FEx.toEx]
  rw [ev_dotExAux P z _ (ev_padEx P z _ _ _ _)]
  have hlen : (powsEx (x.toEx P i2) (cs.length - 1)).length = cs.length - 1 + 1 :=
    powsEx_length _ _
  have hmin : min cs.length (powsEx (x.toEx P i2) (cs.length - 1)).length = cs.length := by
    rw [hlen]; omega
  rw [hmin, list_map_range_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [ev_powsEx_getD P z _ (cs.length - 1) j (by omega)]

/-- Integer-scaled rational polynomial as `FEx`: `(1 / den) * poly x cs`. -/
def qpolyFEx (P : List ℕ) (x : FEx) (p : ℕ × List ℤ) : FEx :=
  match p.2 with
  | [] => .c 0 []
  | cs =>
    if p.1 = 1 then .poly x cs
    else .mul (qFEx P ((1 : ℚ) / (p.1 : ℚ))) (.poly x cs)

/-- Check that `(den, cs)` represents the rational list `qs` exactly and `1 / den` encodes in `P`.
-/
def qpolyOK (P : List ℕ) (p : ℕ × List ℤ) (qs : List ℚ) : Bool :=
  decide (0 < p.1) &&
    (p.2.isEmpty || p.1 == 1 || qokF P ((1 : ℚ) / (p.1 : ℚ))) &&
    (p.2.map fun (c : ℤ) => (c : ℚ) / (p.1 : ℚ)) == qs

private theorem qpoly_ev_eq (y : ℝ) : ∀ qs : List ℚ,
    QPoly.ev qs y = ∑ j ∈ range qs.length, (qs.getD j 0 : ℝ) * y ^ j
  | [] => by simp [QPoly.ev]
  | q :: qs => by
    simp only [QPoly.ev, List.length_cons, sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, qpoly_ev_eq y qs, mul_sum, List.getD_cons_succ]
    ring_nf

theorem ev_qpolyFEx (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (x : FEx)
    (p : ℕ × List ℤ) (qs : List ℚ) (h : qpolyOK P p qs = true) :
    ((qpolyFEx P x p).toEx P i2).ev P z = QPoly.ev qs ((x.toEx P i2).ev P z) := by
  simp only [qpolyOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hpos, hden⟩, hqs⟩ := h
  subst hqs
  unfold qpolyFEx
  cases hcs : p.2 with
  | nil => simp [FEx.toEx, ev_c_nil]
  | cons c cs =>
    simp only [hcs, List.isEmpty_cons] at hden ⊢
    rw [qpoly_ev_eq]
    have hdenR : (p.1 : ℝ) ≠ 0 := by positivity
    split_ifs with h1
    · rw [ev_FEx_poly, List.length_map]
      refine sum_congr rfl fun j _ => ?_
      rw [h1]
      have hg : ((c :: cs).map fun (a : ℤ) => (a : ℚ) / ((1 : ℕ) : ℚ)).getD j 0 =
          ((c :: cs).getD j 0 : ℚ) := by
        have hm := List.getD_map (f := fun (a : ℤ) => (a : ℚ) / ((1 : ℕ) : ℚ))
          (l := c :: cs) (n := j) (d := 0)
        simpa using hm
      rw [hg]; push_cast; ring
    · have hqok : qokF P ((1 : ℚ) / (p.1 : ℚ)) = true :=
        hden.resolve_left (by simpa using h1)
      have hmul : ((FEx.mul (qFEx P ((1 : ℚ) / (p.1 : ℚ))) (FEx.poly x (c :: cs))).toEx P i2).ev
            P z =
          (1 / (p.1 : ℝ)) *
            ∑ j ∈ range (c :: cs).length,
              ((c :: cs).getD j 0 : ℝ) * ((x.toEx P i2).ev P z) ^ j := by
        rw [show ((FEx.mul _ _).toEx P i2).ev P z =
              ((qFEx P ((1 : ℚ) / (p.1 : ℚ))).toEx P i2).ev P z *
                ((FEx.poly x (c :: cs)).toEx P i2).ev P z from rfl,
          ev_qFEx_i2 P i2 z _ hqok, ev_FEx_poly]
        push_cast; rfl
      rw [hmul, List.length_map, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hg : ((c :: cs).map fun a : ℤ => (a : ℚ) / (p.1 : ℚ)).getD j 0 =
          ((c :: cs).getD j 0 : ℚ) / (p.1 : ℚ) := by
        have hm := List.getD_map (f := fun a : ℤ => (a : ℚ) / (p.1 : ℚ))
          (l := c :: cs) (n := j) (d := 0)
        simpa using hm
      rw [hg]
      push_cast
      field_simp

/-! ## Closed-form Legendre `H_k` (`k ≤ 18`) and `g3` evaluation -/

theorem kf_pow2Ks (P : List ℕ) (i2 d : ℕ) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length) :
    kf P (pow2Ks i2 d) = (2 : ℤ) ^ d := by
  rw [kf_eq]
  unfold pow2Ks
  split_ifs with hd
  · subst hd; simp
  · rw [prod_eq_single i2]
    · have hg : (List.replicate i2 0 ++ [d]).getD i2 0 = d := by
        simp [List.getD_eq_getElem?_getD]
      rw [hi2, hg]; norm_num
    · intro j _ hne
      have hg : (List.replicate i2 0 ++ [d]).getD j 0 = 0 := by
        by_cases hlt : j < i2
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlt]
        · have hgt : i2 < j := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, show i2 ≤ j by omega]
          have : j - i2 ≠ 0 := by omega
          simp [this]
      rw [hg, pow_zero]
    · intro hnot; exact absurd (mem_range.mpr hilen) hnot

private theorem Hk_step (k : ℕ) (x y z : ℝ) :
    D4Packing.Engine.Hk (k + 2) x y z =
      ((2 * (k : ℝ) + 3) * (z - x * y) * D4Packing.Engine.Hk (k + 1) x y z -
        ((k : ℝ) + 1) * ((1 - x ^ 2) * (1 - y ^ 2)) * D4Packing.Engine.Hk k x y z) /
      ((k : ℝ) + 2) := by
  have hr := D4Packing.Engine.Hk_rec (k + 1) x y z
  simp only [Nat.add_sub_cancel] at hr
  have hk : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [eq_div_iff (by positivity : (k : ℝ) + 2 ≠ 0)]
  rw [hcast, hcast1] at hr
  linarith

set_option maxHeartbeats 800000 in
private theorem Hk_closed (k : ℕ) (hk : k ≤ 18) (x y z : ℝ) :
    let a := z - x * y
    let b := (1 - x ^ 2) * (1 - y ^ 2)
    let p := legData k
    D4Packing.Engine.Hk k x y z =
      ((1 : ℝ) / (2 : ℝ) ^ p.1) *
        ((if k % 2 = 1 then a else 1) *
          ∑ j ∈ range (k / 2 + 1),
            (p.2.getD j 0 : ℝ) * (a * a) ^ (k / 2 - j) * b ^ j) := by
  have h0 : D4Packing.Engine.Hk 0 x y z = 1 := D4Packing.Engine.Hk_zero x y z
  have h1 : D4Packing.Engine.Hk 1 x y z = z - x * y := D4Packing.Engine.Hk_one x y z
  have h2 : D4Packing.Engine.Hk 2 x y z =
      (3 * (z - x * y) ^ 2 - (1 - x ^ 2) * (1 - y ^ 2)) / 2 := by
    rw [Hk_step 0, h1, h0]; norm_num; ring
  have h3 : D4Packing.Engine.Hk 3 x y z =
      (z - x * y) * (5 * (z - x * y) ^ 2 - 3 * ((1 - x ^ 2) * (1 - y ^ 2))) / 2 := by
    rw [Hk_step 1, h2, h1]; norm_num; ring
  have h4 : D4Packing.Engine.Hk 4 x y z =
      (35 * (z - x * y) ^ 4 - 30 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        3 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2) / 8 := by
    rw [Hk_step 2, h3, h2]; norm_num; ring
  have h5 : D4Packing.Engine.Hk 5 x y z =
      (z - x * y) * (63 * (z - x * y) ^ 4 -
        70 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        15 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2) / 8 := by
    rw [Hk_step 3, h4, h3]; norm_num; ring
  have h6 : D4Packing.Engine.Hk 6 x y z =
      (231 * (z - x * y) ^ 6 - 315 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        105 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        5 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3) / 16 := by
    rw [Hk_step 4, h5, h4]; norm_num; ring
  have h7 : D4Packing.Engine.Hk 7 x y z =
      (z - x * y) * (429 * (z - x * y) ^ 6 -
        693 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        315 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        35 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3) / 16 := by
    rw [Hk_step 5, h6, h5]; norm_num; ring
  have h8 : D4Packing.Engine.Hk 8 x y z =
      (6435 * (z - x * y) ^ 8 - 12012 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        6930 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        1260 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        35 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4) / 128 := by
    rw [Hk_step 6, h7, h6]; norm_num; ring
  have h9 : D4Packing.Engine.Hk 9 x y z =
      (z - x * y) * (12155 * (z - x * y) ^ 8 -
        25740 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        18018 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        4620 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        315 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4) / 128 := by
    rw [Hk_step 7, h8, h7]; norm_num; ring
  have h10 : D4Packing.Engine.Hk 10 x y z =
      (46189 * (z - x * y) ^ 10 - 109395 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        90090 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        30030 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        3465 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        63 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5) / 256 := by
    rw [Hk_step 8, h9, h8]; norm_num; ring
  have h11 : D4Packing.Engine.Hk 11 x y z =
      (z - x * y) * (88179 * (z - x * y) ^ 10 -
        230945 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        218790 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        90090 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        15015 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        693 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5) / 256 := by
    rw [Hk_step 9, h10, h9]; norm_num; ring
  have h12 : D4Packing.Engine.Hk 12 x y z =
      (676039 * (z - x * y) ^ 12 - 1939938 * (z - x * y) ^ 10 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        2078505 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        1021020 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        225225 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        18018 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5 +
        231 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 6) / 1024 := by
    rw [Hk_step 10, h11, h10]; norm_num; ring
  have h13 : D4Packing.Engine.Hk 13 x y z =
      (z - x * y) * (1300075 * (z - x * y) ^ 12 -
        4056234 * (z - x * y) ^ 10 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        4849845 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        2771340 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        765765 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        90090 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5 +
        3003 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 6) / 1024 := by
    rw [Hk_step 11, h12, h11]; norm_num; ring
  have h14 : D4Packing.Engine.Hk 14 x y z =
      (5014575 * (z - x * y) ^ 14 - 16900975 * (z - x * y) ^ 12 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        22309287 * (z - x * y) ^ 10 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        14549535 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        4849845 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        765765 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5 +
        45045 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 6 -
        429 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 7) / 2048 := by
    rw [Hk_step 12, h13, h12]; norm_num; ring
  have h15 : D4Packing.Engine.Hk 15 x y z =
      (z - x * y) * (9694845 * (z - x * y) ^ 14 -
        35102025 * (z - x * y) ^ 12 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        50702925 * (z - x * y) ^ 10 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        37182145 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        14549535 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        2909907 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5 +
        255255 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 6 -
        6435 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 7) / 2048 := by
    rw [Hk_step 13, h14, h13]; norm_num; ring
  have h16 : D4Packing.Engine.Hk 16 x y z =
      (300540195 * (z - x * y) ^ 16 -
        1163381400 * (z - x * y) ^ 14 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        1825305300 * (z - x * y) ^ 12 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        1487285800 * (z - x * y) ^ 10 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        669278610 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        162954792 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5 +
        19399380 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 6 -
        875160 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 7 +
        6435 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 8) / 32768 := by
    rw [Hk_step 14, h15, h14]; norm_num; ring
  have h17 : D4Packing.Engine.Hk 17 x y z =
      (z - x * y) * (583401555 * (z - x * y) ^ 16 -
        2404321560 * (z - x * y) ^ 14 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        4071834900 * (z - x * y) ^ 12 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        3650610600 * (z - x * y) ^ 10 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        1859107250 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        535422888 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5 +
        81477396 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 6 -
        5542680 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 7 +
        109395 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 8) / 32768 := by
    rw [Hk_step 15, h16, h15]; norm_num; ring
  have h18 : D4Packing.Engine.Hk 18 x y z =
      (2268783825 * (z - x * y) ^ 18 -
        9917826435 * (z - x * y) ^ 16 * ((1 - x ^ 2) * (1 - y ^ 2)) +
        18032411700 * (z - x * y) ^ 14 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 2 -
        17644617900 * (z - x * y) ^ 12 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 3 +
        10039179150 * (z - x * y) ^ 10 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 4 -
        3346393050 * (z - x * y) ^ 8 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 5 +
        624660036 * (z - x * y) ^ 6 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 6 -
        58198140 * (z - x * y) ^ 4 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 7 +
        2078505 * (z - x * y) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 8 -
        12155 * ((1 - x ^ 2) * (1 - y ^ 2)) ^ 9) / 65536 := by
    rw [Hk_step 16, h17, h16]; norm_num; ring
  interval_cases k
  · simp [h0, legData]
  · simp [h1, legData]
  · rw [h2]; simp [legData, sum_range_succ]; ring
  · rw [h3]; simp [legData, sum_range_succ]; ring
  · rw [h4]; simp [legData, sum_range_succ]; ring
  · rw [h5]; simp [legData, sum_range_succ]; ring
  · rw [h6]; simp [legData, sum_range_succ]; ring
  · rw [h7]; simp [legData, sum_range_succ]; ring
  · rw [h8]; simp [legData, sum_range_succ]; ring
  · rw [h9]; simp [legData, sum_range_succ]; ring
  · rw [h10]; simp [legData, sum_range_succ]; ring
  · rw [h11]; simp [legData, sum_range_succ]; ring
  · rw [h12]; simp [legData, sum_range_succ]; ring
  · rw [h13]; simp [legData, sum_range_succ]; ring
  · rw [h14]; simp [legData, sum_range_succ]; ring
  · rw [h15]; simp [legData, sum_range_succ]; ring
  · rw [h16]; simp [legData, sum_range_succ]; ring
  · rw [h17]; simp [legData, sum_range_succ]; ring
  · rw [h18]; simp [legData, sum_range_succ]; ring

private theorem legData_len (k : ℕ) (hk : k ≤ 18) : (legData k).2.length = k / 2 + 1 := by
  interval_cases k <;> decide

theorem ev_legListEx (P : List ℕ) (i2 : ℕ) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (z' : Fin 3 → ℝ) (x y z : Ex) (nr k : ℕ) (hnr : nr ≤ 19) (hk : k < nr) :
    ((legListEx P i2 x y z nr).getD k exZero).ev P z' =
      D4Packing.Engine.Hk k (x.ev P z') (y.ev P z') (z.ev P z') := by
  unfold legListEx
  split_ifs with h1 h2
  · omega
  · have : k = 0 := by omega
    subst this; simp [D4Packing.Engine.Hk_zero, ev_c_nil]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    by_cases hk0 : k = 0
    · subst hk0; simp [D4Packing.Engine.Hk_zero, ev_c_nil]
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [hk0, ↓reduceIte, Ex.ev, kf_nil, Int.cast_neg, Int.cast_one,
          D4Packing.Engine.Hk_one, div_one]
        ring
      · simp only [hk0, hk1, ↓reduceIte]
        have hk14 : k ≤ 18 := by omega
        set aEx : Ex := .add z (.mul (.c (-1) []) (.mul x y))
        set a2Ex : Ex := .mul aEx aEx
        set bEx : Ex := .mul (.add (.c 1 []) (.mul (.c (-1) []) (.mul x x)))
          (.add (.c 1 []) (.mul (.c (-1) []) (.mul y y)))
        have ha : aEx.ev P z' = z.ev P z' - x.ev P z' * y.ev P z' := by
          simp [aEx, Ex.ev, kf_nil]; ring
        have ha2 : a2Ex.ev P z' = (z.ev P z' - x.ev P z' * y.ev P z') *
            (z.ev P z' - x.ev P z' * y.ev P z') := by
          simp [a2Ex, Ex.ev, ha]
        have hb : bEx.ev P z' = (1 - x.ev P z' ^ 2) * (1 - y.ev P z' ^ 2) := by
          simp [bEx, Ex.ev, kf_nil]; ring
        have hdot : ∀ (sh : List ℕ × ℕ × ℕ × ℕ), (dotExAux (legData k).2
            (homMonsEx (powsEx a2Ex ((nr - 1) / 2)) (powsEx bEx ((nr - 1) / 2)) (k / 2))
            (padEx sh.1 sh.2.1 sh.2.2.1 sh.2.2.2)).ev P z' =
            ∑ j ∈ range (k / 2 + 1),
              ((legData k).2.getD j 0 : ℝ) *
                ((z.ev P z' - x.ev P z' * y.ev P z') *
                  (z.ev P z' - x.ev P z' * y.ev P z')) ^ (k / 2 - j) *
                ((1 - x.ev P z' ^ 2) * (1 - y.ev P z' ^ 2)) ^ j := fun sh => by
          rw [ev_dotExAux P z' _ (ev_padEx P z' _ _ _ _)]
          have hmlen : (homMonsEx (powsEx a2Ex ((nr - 1) / 2)) (powsEx bEx ((nr - 1) / 2))
              (k / 2)).length = k / 2 + 1 := by simp [homMonsEx]
          have hclen := legData_len k hk14
          rw [hclen, hmlen, min_self, list_map_range_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          have hmg : (homMonsEx (powsEx a2Ex ((nr - 1) / 2)) (powsEx bEx ((nr - 1) / 2))
              (k / 2)).getD j exZero =
              .mul ((powsEx a2Ex ((nr - 1) / 2)).getD (k / 2 - j) exZero)
                   ((powsEx bEx ((nr - 1) / 2)).getD j exZero) := by
            simp [homMonsEx, List.getD_eq_getElem?_getD, hj]
          rw [hmg, Ex.ev, ev_powsEx_getD P z' a2Ex _ _ (by omega),
            ev_powsEx_getD P z' bEx _ _ (by omega), ha2, hb]
          ring
        have hclose := Hk_closed k hk14 (x.ev P z') (y.ev P z') (z.ev P z')
        rw [hclose]
        have hpre : ∀ (e : Ex),
            (if (legData k).1 = 0 then e
             else .mul (.c 1 (pow2Ks i2 (legData k).1)) e).ev P z' =
            ((1 : ℝ) / (2 : ℝ) ^ (legData k).1) * e.ev P z' := fun e => by
          split_ifs with hd
          · simp [hd]
          · simp only [Ex.ev, kf_pow2Ks P i2 (legData k).1 hi2 hilen]
            push_cast; ring
        rw [hpre]
        congr 1
        split_ifs with hodd
        · simp [Ex.ev, ha, hdot _]
        · simp [hdot _]

theorem ev_dotExBil (P : List ℕ) (z : Fin 3 → ℝ) (padX padY : Ex)
    (hpx : padX.ev P z = 0) (hpy : padY.ev P z = 0) (ys : List Ex) :
    ∀ (M : List (List ℤ)) (xs : List Ex),
      (dotExBil M xs ys padX padY).ev P z =
        ∑ t1 ∈ range (min M.length xs.length),
          ∑ t2 ∈ range (min (M.getD t1 []).length ys.length),
            ((xs.getD t1 exZero).ev P z) *
              (((ys.getD t2 exZero).ev P z) * (((M.getD t1 []).getD t2 0 : ℤ) : ℝ))
  | [], _ => by simp [dotExBil, Ex.ev, hpx, hpy]
  | _ :: _, [] => by simp [dotExBil, Ex.ev, hpx, hpy]
  | row :: rows, x :: xs' => by
    simp only [dotExBil, Ex.ev, ev_dotExAux P z padY hpy row ys,
      ev_dotExBil P z padX padY hpx hpy ys rows xs', List.length_cons, Nat.succ_min_succ,
      sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, list_map_range_sum, sum_mul]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun t2 _ => by ring

private theorem maxRowLen_ge (M : List (List ℤ)) : ∀ r ∈ M, r.length ≤ maxRowLen M := by
  unfold maxRowLen
  have hgo : ∀ (acc : ℕ) (l : List (List ℤ)),
      acc ≤ l.foldl (fun a r => max a r.length) acc ∧
      ∀ r ∈ l, r.length ≤ l.foldl (fun a r => max a r.length) acc := fun acc l => by
    induction l generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons r l ih =>
      obtain ⟨h1, h2⟩ := ih (max acc r.length)
      refine ⟨(le_max_left _ _).trans h1, fun r' hr' => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr''
      · exact (le_max_right _ _).trans h1
      · exact h2 r' hr''
  exact (hgo 0 M).2

private theorem maxMatRow_ge (Ms : List (List (List ℤ))) :
    ∀ M ∈ Ms, M.length ≤ maxMatRow Ms := by
  unfold maxMatRow
  have hgo : ∀ (acc : ℕ) (l : List (List (List ℤ))),
      acc ≤ l.foldl (fun a M => max a M.length) acc ∧
      ∀ M ∈ l, M.length ≤ l.foldl (fun a M => max a M.length) acc := fun acc l => by
    induction l generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons M l ih =>
      obtain ⟨h1, h2⟩ := ih (max acc M.length)
      refine ⟨(le_max_left _ _).trans h1, fun M' hM' => ?_⟩
      rcases List.mem_cons.mp hM' with rfl | hM''
      · exact (le_max_right _ _).trans h1
      · exact h2 M' hM''
  exact (hgo 0 Ms).2

private theorem maxMatCol_ge (Ms : List (List (List ℤ))) :
    ∀ M ∈ Ms, maxRowLen M ≤ maxMatCol Ms := by
  unfold maxMatCol
  have hgo : ∀ (acc : ℕ) (l : List (List (List ℤ))),
      acc ≤ l.foldl (fun a M => max a (maxRowLen M)) acc ∧
      ∀ M ∈ l, maxRowLen M ≤ l.foldl (fun a M => max a (maxRowLen M)) acc := fun acc l => by
    induction l generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons M l ih =>
      obtain ⟨h1, h2⟩ := ih (max acc (maxRowLen M))
      refine ⟨(le_max_left _ _).trans h1, fun M' hM' => ?_⟩
      rcases List.mem_cons.mp hM' with rfl | hM''
      · exact (le_max_right _ _).trans h1
      · exact h2 M' hM''
  exact (hgo 0 Ms).2

private theorem ev_g3_mat (P : List ℕ) (z : Fin 3 → ℝ) (x y : Ex) (mx my : ℕ)
    (M : List (List ℤ)) (hrow : M.length ≤ mx + 1) (hcol : maxRowLen M ≤ my + 1) :
    let l1 := M.length
    let l2 := maxRowLen M
    let xs := (powsEx x mx).take l1
    let ys := (powsEx y my).take l2
    let shX := maxShape (xs.map (hv P 1 1 1))
    let shY := maxShape (ys.map (hv P 1 1 1))
    (if l1 = 0 ∨ l2 = 0 then exZero
     else dotExBil M xs ys
       (padEx shX.1 shX.2.1 shX.2.2.1 shX.2.2.2)
       (padEx shY.1 shY.2.1 shY.2.2.1 shY.2.2.2)).ev P z =
      ∑ t1 ∈ range M.length, ∑ t2 ∈ range (M.getD t1 []).length,
        (x.ev P z) ^ t1 * ((y.ev P z) ^ t2 * (((M.getD t1 []).getD t2 0 : ℤ) : ℝ)) := by
  dsimp only
  split_ifs with hl
  · rw [ev_exZero]
    rcases hl with h1 | h2
    · simp [h1]
    · symm
      refine sum_eq_zero fun t1 ht1 => ?_
      have ht1' : t1 < M.length := mem_range.mp ht1
      have hm : M.getD t1 [] ∈ M := by
        simp [List.getD_eq_getElem?_getD, ht1']
      have hlen : (M.getD t1 []).length = 0 := Nat.le_zero.mp ((maxRowLen_ge M _ hm).trans h2.le)
      simp [List.getD_eq_getElem?_getD, ht1'] at hlen ⊢
      simp [hlen]
  · push Not at hl
    rw [ev_dotExBil P z _ _ (ev_padEx P z _ _ _ _) (ev_padEx P z _ _ _ _)]
    have hxsl : ((powsEx x mx).take M.length).length = M.length := by
      simp [powsEx_length]; omega
    have hysl : ((powsEx y my).take (maxRowLen M)).length = maxRowLen M := by
      simp [powsEx_length]; omega
    rw [hxsl, min_self]
    refine sum_congr rfl fun t1 ht1 => ?_
    rw [mem_range] at ht1
    have hm : M.getD t1 [] ∈ M := by
      simp [List.getD_eq_getElem?_getD, ht1]
    have hrl : (M.getD t1 []).length ≤ maxRowLen M := maxRowLen_ge M _ hm
    rw [hysl, min_eq_left hrl]
    refine sum_congr rfl fun t2 ht2 => ?_
    rw [mem_range] at ht2
    have hgx : ((powsEx x mx).take M.length).getD t1 exZero = (powsEx x mx).getD t1 exZero := by
      simp [List.getD_eq_getElem?_getD, ht1]
    have hgy : ((powsEx y my).take (maxRowLen M)).getD t2 exZero =
        (powsEx y my).getD t2 exZero := by
      have : t2 < maxRowLen M := lt_of_lt_of_le ht2 hrl
      simp [List.getD_eq_getElem?_getD, this]
    rw [hgx, hgy, ev_powsEx_getD P z x mx t1 (by omega), ev_powsEx_getD P z y my t2 (by omega)]

theorem ev_g3Ex (P : List ℕ) (i2 : ℕ) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (z' : Fin 3 → ℝ) (x y z : Ex) (Ms : List (List (List ℤ))) (hnr : Ms.length ≤ 19) :
    (g3Ex P i2 x y z Ms).ev P z' =
      ∑ k ∈ range Ms.length,
        (∑ t1 ∈ range (Ms.getD k []).length,
          ∑ t2 ∈ range ((Ms.getD k []).getD t1 []).length,
            (x.ev P z') ^ t1 *
              ((y.ev P z') ^ t2 * ((((Ms.getD k []).getD t1 []).getD t2 0 : ℤ) : ℝ))) *
          D4Packing.Engine.Hk k (x.ev P z') (y.ev P z') (z.ev P z') := by
  unfold g3Ex
  set mx := maxMatRow Ms - 1
  set my := maxMatCol Ms - 1
  set hs := legListEx P i2 x y z Ms.length
  have hloop : ∀ (off : ℕ) (ms : List (List (List ℤ))),
      (∀ M ∈ ms, M.length ≤ mx + 1 ∧ maxRowLen M ≤ my + 1) →
      off + ms.length = Ms.length →
      (g3Ex.loop P (powsEx x mx) (powsEx y my) ms (hs.drop off)).ev P z' =
        ∑ j ∈ range ms.length,
          (∑ t1 ∈ range (ms.getD j []).length,
            ∑ t2 ∈ range ((ms.getD j []).getD t1 []).length,
              (x.ev P z') ^ t1 *
                ((y.ev P z') ^ t2 * ((((ms.getD j []).getD t1 []).getD t2 0 : ℤ) : ℝ))) *
            D4Packing.Engine.Hk (off + j) (x.ev P z') (y.ev P z') (z.ev P z') := by
    intro off ms
    induction ms generalizing off with
    | nil => intros; simp [g3Ex.loop, ev_exZero]
    | cons M rest ih =>
      intro hbnd hoff
      have hlen_hs : hs.length = Ms.length := by
        unfold hs legListEx; split_ifs <;> simp <;> omega
      have hdrop : hs.drop off = hs.getD off exZero :: hs.drop (off + 1) := by
        have hlt : off < hs.length := by simp at hoff; omega
        rw [List.drop_eq_getElem_cons hlt]
        simp [List.getD_eq_getElem?_getD, hlt]
      have hhk : (hs.getD off exZero).ev P z' =
          D4Packing.Engine.Hk off (x.ev P z') (y.ev P z') (z.ev P z') :=
        ev_legListEx P i2 hi2 hilen z' x y z Ms.length off hnr (by simp at hoff; omega)
      obtain ⟨hMr, hMc⟩ := hbnd M (by simp)
      have hmat := ev_g3_mat P z' x y mx my M hMr hMc
      rw [hdrop]
      cases rest with
      | nil =>
        simp only [g3Ex.loop, List.length_singleton, range_one, sum_singleton, add_zero,
          List.getD_cons_zero]
        dsimp only at hmat ⊢
        split_ifs with hl
        · simp only [hl, ↓reduceIte] at hmat
          rw [ev_exZero] at hmat ⊢
          rw [← hmat, zero_mul]
        · simp only [hl, ↓reduceIte] at hmat
          rw [Ex.ev, hmat, hhk]
      | cons M' rest' =>
        have hih := ih (off + 1) (fun A hA => hbnd A (by simp [hA])) (by simp at hoff ⊢; omega)
        simp only [g3Ex.loop] at hih ⊢
        rw [List.length_cons, sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        have hshift : ∑ k ∈ range (M' :: rest').length,
            (∑ t1 ∈ range ((M' :: rest').getD k []).length,
              ∑ t2 ∈ range (((M' :: rest').getD k []).getD t1 []).length,
                (x.ev P z') ^ t1 *
                  ((y.ev P z') ^ t2 *
                    (((((M' :: rest').getD k []).getD t1 []).getD t2 0 : ℤ) : ℝ))) *
              D4Packing.Engine.Hk (off + (k + 1)) (x.ev P z') (y.ev P z') (z.ev P z') =
            ∑ k ∈ range (M' :: rest').length,
              (∑ t1 ∈ range ((M' :: rest').getD k []).length,
                ∑ t2 ∈ range (((M' :: rest').getD k []).getD t1 []).length,
                  (x.ev P z') ^ t1 *
                    ((y.ev P z') ^ t2 *
                      (((((M' :: rest').getD k []).getD t1 []).getD t2 0 : ℤ) : ℝ))) *
                D4Packing.Engine.Hk (off + 1 + k) (x.ev P z') (y.ev P z') (z.ev P z') :=
          sum_congr rfl fun k _ => by congr 1; congr 1; omega
        rw [hshift, ← hih]
        dsimp only at hmat ⊢
        split_ifs with hl
        · simp only [hl, ↓reduceIte] at hmat
          rw [Ex.ev, ev_exZero]
          rw [ev_exZero] at hmat
          rw [← hmat, zero_mul, add_zero, zero_add]
        · simp only [hl, ↓reduceIte] at hmat
          rw [Ex.ev, Ex.ev, hmat, hhk, add_comm]
  have h0 := hloop 0 Ms (fun M hM =>
    ⟨by have := maxMatRow_ge Ms M hM; omega, by have := maxMatCol_ge Ms M hM; omega⟩) (by omega)
  simpa [hs] using h0

/-! ## Symmetry of `H_k` and `G3` -/

theorem Hk_swap_xy (k : ℕ) (x y z : ℝ) :
    D4Packing.Engine.Hk k y x z = D4Packing.Engine.Hk k x y z := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [D4Packing.Engine.Hk_zero]
    | 1 => simp [D4Packing.Engine.Hk_one]; ring
    | n + 2 =>
      rw [Hk_step n y x z, Hk_step n x y z, ih (n + 1) (by omega), ih n (by omega)]
      ring

/-- Every matrix `T.mat α r k` is square and symmetric. -/
def matSymOK (M : List (List ℤ)) : Bool :=
  (List.range M.length).all fun i =>
    (M.getD i []).length == M.length &&
      (List.range M.length).all fun j =>
        (M.getD i []).getD j 0 == (M.getD j []).getD i 0

private theorem matSym_get (M : List (List ℤ)) (h : matSymOK M = true) (i j : ℕ) :
    (M.getD i []).getD j 0 = (M.getD j []).getD i 0 := by
  simp only [matSymOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  by_cases hi : i < M.length
  · by_cases hj : j < M.length
    · exact (h i hi).2 j hj
    · have hj' : M.length ≤ j := Nat.le_of_not_lt hj
      have hjg : M.getD j [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj']
      have hlen : (M.getD i []).length = M.length := (h i hi).1
      have hig : (M.getD i []).getD j 0 = 0 := by
        have : (M.getD i []).length ≤ j := hlen ▸ hj'
        rw [List.getD_eq_getElem?_getD (l := M.getD i []), List.getElem?_eq_none this]; rfl
      rw [hig, hjg]; simp
  · have hi' : M.length ≤ i := Nat.le_of_not_lt hi
    have hig : M.getD i [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi']
    by_cases hj : j < M.length
    · have hlen : (M.getD j []).length = M.length := (h j hj).1
      have hjg : (M.getD j []).getD i 0 = 0 := by
        have : (M.getD j []).length ≤ i := hlen ▸ hi'
        rw [List.getD_eq_getElem?_getD (l := M.getD j []), List.getElem?_eq_none this]; rfl
      rw [hig, hjg]; simp
    · have hj' : M.length ≤ j := Nat.le_of_not_lt hj
      have hjg : M.getD j [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj']
      rw [hig, hjg]; rfl

theorem G3_swap_st {c : ℕ} {ι : Type} (T : FileTab c) (S : System (Fin c) ι)
    (hsym : ∀ (α : Fin 2) (r : Fin c) (k : ℕ), matSymOK (T.mat α r k) = true)
    (r s t : Fin c) (X Y Z a b d : ℝ) :
    T.fd.G3 S r t s Y X Z a b d = T.fd.G3 S r s t X Y Z a d b := by
  unfold FormData.G3
  refine sum_congr rfl fun α _ => sum_congr rfl fun k _ => ?_
  rw [Hk_swap_xy]
  congr 1; congr 1
  rw [sum_comm]
  refine sum_congr rfl fun t1 _ => sum_congr rfl fun t2 _ => ?_
  have hF : T.fd.F α r k (some (t, t2)) (some (s, t1)) =
      T.fd.F α r k (some (s, t1)) (some (t, t2)) :=
    matSym_get (T.mat α r k) (hsym α r k) _ _
  rw [hF]; ring

/-! ## Pre-extracted literal table `FastTab` and chart `FEx` builder -/

/-- Exact integer-scaled rational polynomial check against a `List ℚ`. -/
def qpolyEq (p : ℕ × List ℤ) (qs : List ℚ) : Bool :=
  decide (0 < p.1) && (p.2.map fun (c : ℤ) => (c : ℚ) / (p.1 : ℚ)) == qs

/-- Pre-extracted block matrices of `T` for `(α, r, s, t)`. -/
def blockMats {c : ℕ} (T : FileTab c) (α : Fin 2) (r s t : Fin c) : List (List (List ℤ)) :=
  (List.range (T.fd.nr α r)).map fun k =>
    (List.range (D4Packing.Engine.blen (T.fd.deg α r s) k)).map fun t1 =>
      (List.range (D4Packing.Engine.blen (T.fd.deg α r t) k)).map fun t2 =>
        T.fd.F α r k (some (s, t1)) (some (t, t2))

/-- Pre-extracted literal tables matching a `FileTab c` so `chartFEx` reduces quickly. -/
structure FastTab (c : ℕ) where
  n : List ℕ
  ubar : Fin c → ℚ
  bQ : Fin c → Fin c → ℚ
  wQ : Fin c → Fin c → ℚ
  blocks : Fin 2 → Fin c → Fin c → Fin c → List (List (List ℤ))
  edgeInt : Fin c × Fin c → ℕ × List ℤ
  flowInt : (Fin c × Fin c × Fin c) → (Fin c × Fin c) →
    (ℕ × List ℤ) × (ℕ × List ℤ) × (ℕ × List ℤ)
  margQ : (Fin c × Fin c × Fin c) → Fin c → ℚ

/-- Exact decidable agreement of `FT` with `T`, `ubar`, `bQ`, `wQ`, plus symmetry and `nr ≤ 19`. -/
def FastTab.matches {c : ℕ} (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ)
    (bQ wQ : Fin c → Fin c → ℚ) : Bool :=
  (FT.n == T.n) &&
    ((List.finRange c).all fun r => FT.ubar r == ubar r && decide (0 < FT.ubar r)) &&
    ((List.finRange c).all fun i => (List.finRange c).all fun j =>
      FT.bQ i j == bQ i j && FT.wQ i j == wQ i j) &&
    ((List.finRange 2).all fun α => (List.finRange c).all fun r =>
      Nat.ble (T.fd.nr α r) 19 &&
        ((List.range (T.fd.nr α r)).all fun k => matSymOK (T.mat α r k)) &&
        ((List.finRange c).all fun s => (List.finRange c).all fun t =>
          FT.blocks α r s t == blockMats T α r s t)) &&
    ((List.finRange c).all fun i => (List.finRange c).all fun j =>
      qpolyEq (FT.edgeInt (i, j)) ((T.edge.lookup (i, j)).getD [])) &&
    (T.ts.all fun t =>
      ((FileTab.sidesL t).all fun p =>
        let fl := FT.flowInt t p
        let tr := T.flowOf t p
        qpolyEq fl.1 tr.1 && qpolyEq fl.2.1 tr.2.1 && qpolyEq fl.2.2 tr.2.2) &&
      ((List.finRange c).all fun r =>
        FT.margQ t r == (T.marg.lookup (t, r)).getD 0))

/-- Extract the side index (`0`, `1`, `2`) between distinct triple vertices `i, j`. -/
def sdIdx (i j : Fin 3) : Fin 3 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
  else 2

/-- Mark `u_a` as `FEx` on chart `(F, J)`. -/
def chartUFEx {c : ℕ} (P : List ℕ) (FT : FastTab c) (t : Fin c × Fin c × Fin c)
    (F : Fin 3 → Option Bool) (a : Fin 3) : FEx :=
  let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  match F a with
  | some false => .c 0 []
  | some true => qFEx P (FT.ubar (vt a))
  | none => .mul (qFEx P (FT.ubar (vt a))) (.v (fidx F a))

/-- Cosine `x_e` as `FEx` on chart `(F, J)`. -/
def chartXFEx {c : ℕ} (P : List ℕ) (FT : FastTab c) (t : Fin c × Fin c × Fin c)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (e : Fin 3) : FEx :=
  let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  let i := (ends e).1
  let j := (ends e).2
  let h_i := FT.ubar (vt i)
  let h_j := FT.ubar (vt j)
  let w_ij := FT.wQ (vt i) (vt j)
  let w_ji := FT.wQ (vt j) (vt i)
  let c0 := FT.bQ (vt i) (vt j) +
    (if F i == some true then w_ij * h_i else 0) +
    (if F j == some true then w_ji * h_j else 0)
  let vp :=
    (if F i == none then [.mul (qFEx P (w_ij * h_i)) (.v (fidx F i))] else []) ++
    (if F j == none then [.mul (qFEx P (w_ji * h_j)) (.v (fidx F j))] else [])
  if e ∈ J then sumFEx (qFEx P c0 :: vp)
  else .add (.c (-1) []) (.mul (.v (sidx F J e)) (sumFEx (qFEx P (c0 + 1) :: vp)))

/-- Side term `sideQ` as `FEx` with zero-mark pruning. -/
def sideFEx {c : ℕ} (P : List ℕ) (FT : FastTab c) (t : Fin c × Fin c × Fin c)
    (F : Fin 3 → Option Bool) (U X : Fin 3 → FEx) (e : Fin 3) (ia ib ic : Fin 3) : FEx :=
  let p := sideT t e
  let th := thirdT t e
  let fl := FT.flowInt t p
  let sp0 := [qpolyFEx P (X e) fl.1]
  let sp1 := if F ia != some false then [.mul (U ia) (qpolyFEx P (X e) fl.2.1)] else []
  let sp2 := if F ib != some false then [.mul (U ib) (qpolyFEx P (X e) fl.2.2)] else []
  let c3 : ℤ := (FT.n.getD th 0 : ℤ) - (if p.1 = th then 1 else 0) - (if p.2 = th then 1 else 0)
  let sp3 := if F ic != some false && c3 != 0 then
    [.mul (.smul c3 (qpolyFEx P (X e) (FT.edgeInt p))) (U ic)] else []
  let ss := sumFEx (sp0 ++ sp1 ++ sp2 ++ sp3)
  let cs := cntSQ t p
  if cs == 1 then ss else .mul (qFEx P (1 / cs)) ss

/-- Number of ordered triples from `n : List ℕ`. -/
def cardQN {c : ℕ} (n : List ℕ) (t : Fin c × Fin c × Fin c) : ℚ :=
  (n.getD t.1 0 : ℚ) * ((n.getD t.2.1 0 : ℚ) - indQ (t.1 = t.2.1)) *
    ((n.getD t.2.2 0 : ℚ) - indQ (t.1 = t.2.2) - indQ (t.2.1 = t.2.2))

/-- Exact piece list `movedAst :: rparts` for `L - rowT` on chart `(F, J)` with `om₀`/`om₁`
cancellation and `(i1 ↔ i2)` symmetry merging. -/
def chartFExPieces {c : ℕ} (P : List ℕ) (FT : FastTab c) (t : Fin c × Fin c × Fin c) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) : List FEx :=
  let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  let U := fun a => chartUFEx P FT t F a
  let X := fun e => chartXFEx P FT t F J e
  let margPart := [0, 1, 2].flatMap fun a : Fin 3 =>
    if F a != some false then
      let mc := FT.margQ t (vt a) / cntCQ t (vt a)
      if mc != 0 then [.mul (qFEx P mc) (U a)] else []
    else []
  let movedAst := sumFEx (qFEx P L :: margPart ++
    [sideFEx P FT t F U X 0 0 1 2,
     sideFEx P FT t F U X 1 0 2 1,
     sideFEx P FT t F U X 2 1 2 0])
  let cm2 : ℤ := (-(2 * cardQN FT.n t / mTQ t)).num
  let rparts := [(0, 1, 2), (1, 0, 2), (2, 0, 1)].flatMap fun (i0, i1, i2) =>
    let r0 := vt i0
    let s0 := vt i1
    let t0 := vt i2
    let eX := sdIdx i0 i1
    let eY := sdIdx i0 i2
    let eZ := sdIdx i1 i2
    ([0, 1] : List (Fin 2)).flatMap fun α =>
      if (α == 0 && F i0 == some true) || (α == 1 && F i0 == some false) then []
      else
        let g3e := FEx.g3 (X eX) (X eY) (X eZ) (FT.blocks α r0 s0 t0)
        if α == 0 && F i0 == some false then [.smul cm2 g3e]
        else if α == 0 then
          [.smul cm2 (.mul (.add (.c 1 []) (.smul (-1) (.v (fidx F i0)))) g3e)]
        else [.smul cm2 (.mul (U i0) g3e)]
  movedAst :: rparts

/-- Exact `FEx` for `L - rowT` on chart `(F, J)` with `om₀`/`om₁` cancellation and `(i1 ↔ i2)`
symmetry merging. -/
def chartFEx {c : ℕ} (P : List ℕ) (FT : FastTab c) (t : Fin c × Fin c × Fin c) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) : FEx :=
  sumFEx (chartFExPieces P FT t L F J)

/-- Check that every rational constant appearing in `chartFEx` encodes exactly along `P`,
and that `cm2` is an exact integer. -/
def chartFExOK {c : ℕ} (P : List ℕ) (FT : FastTab c) (t : Fin c × Fin c × Fin c) (L : ℚ)
    (F : Fin 3 → Option Bool) (_J : Finset (Fin 3)) : Bool :=
  let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  let hOK := (List.finRange 3).all fun a => qokF P (FT.ubar (vt a))
  let xOK := (List.finRange 3).all fun e =>
    let i := (ends e).1
    let j := (ends e).2
    let h_i := FT.ubar (vt i)
    let h_j := FT.ubar (vt j)
    let w_ij := FT.wQ (vt i) (vt j)
    let w_ji := FT.wQ (vt j) (vt i)
    let c0 := FT.bQ (vt i) (vt j) +
      (if F i == some true then w_ij * h_i else 0) +
      (if F j == some true then w_ji * h_j else 0)
    qokF P c0 && qokF P (c0 + 1) && qokF P (w_ij * h_i) && qokF P (w_ji * h_j)
  let mOK := (List.finRange 3).all fun a =>
    qokF P (FT.margQ t (vt a) / cntCQ t (vt a))
  let sOK := (List.finRange 3).all fun e =>
    let p := sideT t e
    let fl := FT.flowInt t p
    let ep := FT.edgeInt p
    let qd := fun q : ℕ × List ℤ => q.2.isEmpty || q.1 == 1 || qokF P ((1 : ℚ) / (q.1 : ℚ))
    qd fl.1 && qd fl.2.1 && qd fl.2.2 && qd ep && qokF P (1 / cntSQ t p)
  let cm2Q := -(2 * cardQN FT.n t / mTQ t)
  qokF P L && hOK && xOK && mOK && sOK && (cm2Q.den == 1)

private theorem ev_chartUFEx {c : ℕ} (P : List ℕ) (i2 : ℕ) (FT : FastTab c)
    (t : Fin c × Fin c × Fin c) (F : Fin 3 → Option Bool) (z : Fin 3 → ℝ) (a : Fin 3)
    (hOK : qokF P (FT.ubar (![t.1, t.2.1, t.2.2] a)) = true) :
    ((chartUFEx P FT t F a).toEx P i2).ev P z =
      (chartU (fun k => FT.ubar (![t.1, t.2.1, t.2.2] k)) F a).ev z := by
  unfold chartUFEx
  rw [ev_chartU]
  cases hFa : F a with
  | none =>
    simp only [FEx.toEx, Ex.ev, ev_qFEx_i2 P i2 z _ hOK, TripleEx.QE.ev_v]
  | some b =>
    cases b
    · simp only [FEx.toEx, ev_c_nil, Int.cast_zero]
    · simp only [ev_qFEx_i2 P i2 z _ hOK]

private theorem ev_chartXFEx {c : ℕ} (P : List ℕ) (i2 : ℕ) (FT : FastTab c)
    (t : Fin c × Fin c × Fin c) (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (z : Fin 3 → ℝ)
    (e : Fin 3)
    (hc0 : let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
           let i := (ends e).1; let j := (ends e).2
           let c0 := FT.bQ (vt i) (vt j) +
             (if F i == some true then FT.wQ (vt i) (vt j) * FT.ubar (vt i) else 0) +
             (if F j == some true then FT.wQ (vt j) (vt i) * FT.ubar (vt j) else 0)
           qokF P c0 = true ∧ qokF P (c0 + 1) = true ∧
           qokF P (FT.wQ (vt i) (vt j) * FT.ubar (vt i)) = true ∧
           qokF P (FT.wQ (vt j) (vt i) * FT.ubar (vt j)) = true) :
    let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
    let hA : Fin 3 → ℚ := fun k => FT.ubar (vt k)
    let b : Fin 3 → ℚ := fun k => FT.bQ (vt (ends k).1) (vt (ends k).2)
    let w : Fin 3 → Fin 3 → ℚ :=
      wrow (FT.wQ t.1 t.2.1) (FT.wQ t.2.1 t.1) (FT.wQ t.1 t.2.2) (FT.wQ t.2.2 t.1)
        (FT.wQ t.2.1 t.2.2) (FT.wQ t.2.2 t.2.1)
    ((chartXFEx P FT t F J e).toEx P i2).ev P z = (chartX hA b w F J e).ev z := by
  dsimp only
  obtain ⟨h0, h1, hwi, hwj⟩ := hc0
  set vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  set i := (ends e).1
  set j := (ends e).2
  have hw1 : wrow (FT.wQ t.1 t.2.1) (FT.wQ t.2.1 t.1) (FT.wQ t.1 t.2.2) (FT.wQ t.2.2 t.1)
      (FT.wQ t.2.1 t.2.2) (FT.wQ t.2.2 t.2.1) e i = FT.wQ (vt i) (vt j) := by
    fin_cases e <;> rfl
  have hw2 : wrow (FT.wQ t.1 t.2.1) (FT.wQ t.2.1 t.1) (FT.wQ t.1 t.2.2) (FT.wQ t.2.2 t.1)
      (FT.wQ t.2.1 t.2.2) (FT.wQ t.2.2 t.2.1) e j = FT.wQ (vt j) (vt i) := by
    fin_cases e <;> rfl
  have hvp : ∀ (c : ℚ), qokF P c = true →
      ((sumFEx (qFEx P c ::
        ((if F i == none then [.mul (qFEx P (FT.wQ (vt i) (vt j) * FT.ubar (vt i)))
            (.v (fidx F i))] else []) ++
         (if F j == none then [.mul (qFEx P (FT.wQ (vt j) (vt i) * FT.ubar (vt j)))
            (.v (fidx F j))] else [])))).toEx P i2).ev P z =
      (c : ℝ) +
        (if F i = none then
          (FT.wQ (vt i) (vt j) : ℝ) * (FT.ubar (vt i) : ℝ) * TripleEx.QE.zv z (fidx F i)
         else 0) +
        (if F j = none then
          (FT.wQ (vt j) (vt i) : ℝ) * (FT.ubar (vt j) : ℝ) * TripleEx.QE.zv z (fidx F j)
         else 0) := fun c hc => by
    rw [ev_sumFEx, List.map_cons, List.sum_cons, ev_qFEx_i2 P i2 z c hc, List.map_append,
      List.sum_append]
    have hpi : ((if F i == none then [FEx.mul (qFEx P (FT.wQ (vt i) (vt j) * FT.ubar (vt i)))
          (.v (fidx F i))] else []).map fun e => (e.toEx P i2).ev P z).sum =
        if F i = none then
          (FT.wQ (vt i) (vt j) : ℝ) * (FT.ubar (vt i) : ℝ) * TripleEx.QE.zv z (fidx F i)
        else 0 := by
      cases F i <;> simp [FEx.toEx, Ex.ev, ev_qFEx_i2 P i2 z _ hwi, TripleEx.QE.ev_v]
    have hpj : ((if F j == none then [FEx.mul (qFEx P (FT.wQ (vt j) (vt i) * FT.ubar (vt j)))
          (.v (fidx F j))] else []).map fun e => (e.toEx P i2).ev P z).sum =
        if F j = none then
          (FT.wQ (vt j) (vt i) : ℝ) * (FT.ubar (vt j) : ℝ) * TripleEx.QE.zv z (fidx F j)
        else 0 := by
      cases F j <;> simp [FEx.toEx, Ex.ev, ev_qFEx_i2 P i2 z _ hwj, TripleEx.QE.ev_v]
    rw [hpi, hpj]; ring
  have hcap_eq : (capQ (fun k => FT.ubar (vt k)) (fun k => FT.bQ (vt (ends k).1) (vt (ends k).2))
      (wrow (FT.wQ t.1 t.2.1) (FT.wQ t.2.1 t.1) (FT.wQ t.1 t.2.2) (FT.wQ t.2.2 t.1)
        (FT.wQ t.2.1 t.2.2) (FT.wQ t.2.2 t.2.1)) F e).ev z =
      ((FT.bQ (vt i) (vt j) +
          (if F i == some true then FT.wQ (vt i) (vt j) * FT.ubar (vt i) else 0) +
          (if F j == some true then FT.wQ (vt j) (vt i) * FT.ubar (vt j) else 0) : ℚ) : ℝ) +
        (if F i = none then
          (FT.wQ (vt i) (vt j) : ℝ) * (FT.ubar (vt i) : ℝ) * TripleEx.QE.zv z (fidx F i)
         else 0) +
        (if F j = none then
          (FT.wQ (vt j) (vt i) : ℝ) * (FT.ubar (vt j) : ℝ) * TripleEx.QE.zv z (fidx F j)
         else 0) := by
    rw [ev_capQ, hw1, hw2, ev_chartU, ev_chartU]
    cases F i with
    | none =>
      cases F j with
      | none => simp; ring
      | some b => cases b <;> simp <;> ring
    | some b =>
      cases b
      · cases F j with
        | none => simp; ring
        | some b' => cases b' <;> simp <;> ring
      · cases F j with
        | none => simp; ring
        | some b' => cases b' <;> simp <;> ring
  unfold chartXFEx
  rw [ev_chartX]
  split_ifs with he
  · rw [hvp _ h0, hcap_eq]
  · dsimp only
    rw [ev_FEx_add, ev_FEx_c_nil, ev_FEx_mul, ev_FEx_v, hvp _ h1, hcap_eq]
    push_cast; ring

private theorem ev_qpoly_from_eq (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (x : FEx)
    (p : ℕ × List ℤ) (qs : List ℚ) (heq : qpolyEq p qs = true)
    (hd : (p.2.isEmpty || p.1 == 1 || qokF P ((1 : ℚ) / (p.1 : ℚ))) = true) :
    ((qpolyFEx P x p).toEx P i2).ev P z = QPoly.ev qs ((x.toEx P i2).ev P z) := by
  refine ev_qpolyFEx P i2 z x p qs ?_
  simp only [qpolyEq, Bool.and_eq_true] at heq
  simp only [qpolyOK, Bool.and_eq_true]
  exact ⟨⟨heq.1, hd⟩, heq.2⟩

/-- **Master evaluation theorem:** `chartFEx P FT t L F J` evaluates on any chart `(F, J)` to
`L - rowT S T.fd T.md t` at the chart point. -/
theorem ev_chartFEx {c : ℕ} {ι : Type} [Fintype ι] (P : List ℕ) (i2 : ℕ)
    (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3))
    (hOK : chartFExOK P FT t L F J = true) (z : Fin 3 → ℝ) :
    let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
    let hA : Fin 3 → ℚ := fun k => ubar (vt k)
    let b : Fin 3 → ℚ := fun k => bQ (vt (ends k).1) (vt (ends k).2)
    let w : Fin 3 → Fin 3 → ℚ :=
      wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
        (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)
    ((chartFEx P FT t L F J).toEx P i2).ev P z =
      (L : ℝ) - rowT S T.fd T.md t
        ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z) ((chartX hA b w F J 2).ev z)
        ((chartU hA F 0).ev z) ((chartU hA F 1).ev z) ((chartU hA F 2).ev z) := by
  dsimp only
  simp only [FastTab.matches, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    List.mem_range, Nat.ble_eq, beq_iff_eq, decide_eq_true_eq, true_implies] at hmatch
  obtain ⟨⟨⟨⟨⟨hnEq, hubarEq⟩, hbwEq⟩, hblkEq⟩, hedgeEq⟩, htsEq⟩ := hmatch
  have hU_eq : ∀ r : Fin c, FT.ubar r = ubar r := fun r => (hubarEq r).1
  have hU_pos : ∀ r : Fin c, 0 < FT.ubar r := fun r => (hubarEq r).2
  have hb_eq : ∀ i j : Fin c, FT.bQ i j = bQ i j := fun i j => (hbwEq i j).1
  have hw_eq : ∀ i j : Fin c, FT.wQ i j = wQ i j := fun i j => (hbwEq i j).2
  have hnr : ∀ α r, T.fd.nr α r ≤ 19 := fun α r => (hblkEq α r).1.1
  have hsym : ∀ (α : Fin 2) (r : Fin c) (k : ℕ), matSymOK (T.mat α r k) = true := by
    intro α r k
    by_cases hk : k < T.fd.nr α r
    · exact (hblkEq α r).1.2 k hk
    · have : T.mat α r k = [] := by
        have hk' : ((T.root.getD α []).getD r []).length ≤ k := Nat.le_of_not_lt hk
        rw [FileTab.mat, List.getD_eq_getElem?_getD (l := (T.root.getD α []).getD r []),
          List.getElem?_eq_none hk']
        rfl
      simp [this, matSymOK]
  have hblks : ∀ α r s t', FT.blocks α r s t' = blockMats T α r s t' :=
    fun α r s t' => (hblkEq α r).2 s t'
  have hflEq : ∀ p ∈ FileTab.sidesL t,
      qpolyEq (FT.flowInt t p).1 (T.flowOf t p).1 = true ∧
      qpolyEq (FT.flowInt t p).2.1 (T.flowOf t p).2.1 = true ∧
      qpolyEq (FT.flowInt t p).2.2 (T.flowOf t p).2.2 = true := by
    intro p hp
    have := (htsEq t ht).1 p hp
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hmargEq : ∀ r : Fin c, FT.margQ t r = (T.marg.lookup (t, r)).getD 0 :=
    (htsEq t ht).2
  simp only [chartFExOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, true_implies] at hOK
  obtain ⟨⟨⟨⟨⟨hLOK, hAOK⟩, hXOK⟩, hMOK⟩, hSOK⟩, hcm2Den⟩ := hOK
  set vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  set hA : Fin 3 → ℚ := fun k => ubar (vt k)
  set b : Fin 3 → ℚ := fun k => bQ (vt (ends k).1) (vt (ends k).2)
  set w : Fin 3 → Fin 3 → ℚ :=
    wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
      (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)
  have hevU : ∀ a : Fin 3, ((chartUFEx P FT t F a).toEx P i2).ev P z = (chartU hA F a).ev z :=
    fun a => by
      have := ev_chartUFEx P i2 FT t F z a (hAOK a)
      simpa only [hA, hU_eq] using this
  have hevX : ∀ e : Fin 3,
      ((chartXFEx P FT t F J e).toEx P i2).ev P z = (chartX hA b w F J e).ev z :=
    fun e => by
      have hxe := hXOK e
      have := ev_chartXFEx P i2 FT t F J z e
        ⟨by simpa only [beq_iff_eq] using hxe.1.1.1,
         by simpa only [beq_iff_eq] using hxe.1.1.2, hxe.1.2, hxe.2⟩
      simpa only [hA, b, w, hU_eq, hb_eq, hw_eq] using this
  -- Rewrite RHS via sum_pieces
  rw [← sum_pieces T ubar S z hh hn t L]
  rw [pieces, List.map_cons, List.sum_cons, ev_moved T S z hn]
  unfold chartFEx chartFExPieces
  rw [ev_sumFEx, List.map_cons, List.sum_cons]
  -- Helper: moved part matches
  set UF : Fin 3 → FEx := fun a => chartUFEx P FT t F a
  set XF : Fin 3 → FEx := fun e => chartXFEx P FT t F J e
  have hmoved : ((sumFEx (qFEx P L :: ([0, 1, 2].flatMap fun a : Fin 3 =>
      if F a != some false then
        let mc := FT.margQ t (vt a) / cntCQ t (vt a)
        if mc != 0 then [FEx.mul (qFEx P mc) (UF a)] else []
      else []) ++
      [sideFEx P FT t F UF XF 0 0 1 2,
       sideFEx P FT t F UF XF 1 0 2 1,
       sideFEx P FT t F UF XF 2 1 2 0])).toEx P i2).ev P z =
      (L : ℝ) - T.md.movT S t ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
        ((chartX hA b w F J 2).ev z) ((chartU hA F 0).ev z) ((chartU hA F 1).ev z)
        ((chartU hA F 2).ev z) := by
    rw [ev_sumFEx, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ev_qFEx_i2 P i2 z L hLOK]
    have hmp : ∀ a : Fin 3,
        (((if F a != some false then
            let mc := FT.margQ t (vt a) / cntCQ t (vt a)
            if mc != 0 then [FEx.mul (qFEx P mc) (UF a)] else []
          else []).map fun e => (e.toEx P i2).ev P z).sum) =
        (((FT.margQ t (vt a) / cntCQ t (vt a) : ℚ) : ℝ)) * (chartU hA F a).ev z := fun a => by
      by_cases hFa : F a = some false
      · simp [hFa, ev_chartU]
      · simp only [bne_iff_ne, hFa, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hmc : FT.margQ t (vt a) / cntCQ t (vt a) = 0
        · simp [hmc]
        · simp [hmc, UF, ev_FEx_mul, ev_qFEx_i2 P i2 z _ (hMOK a), hevU a]
    have hside : ∀ (e ia ib ic : Fin 3) (hpos : sideT t e ∈ FileTab.sidesL t),
        ((sideFEx P FT t F UF XF e ia ib ic).toEx P i2).ev P z =
          T.md.sideTerm S t e ((chartX hA b w F J e).ev z)
            ((chartU hA F ia).ev z) ((chartU hA F ib).ev z) ((chartU hA F ic).ev z) :=
        fun e ia ib ic hpos => by
      unfold sideFEx MoveData.sideTerm FileTab.md
      have hse := hSOK e
      obtain ⟨⟨⟨⟨hf0d, hf1d⟩, hf2d⟩, hed⟩, hcsOK⟩ := hse
      obtain ⟨hf0e, hf1e, hf2e⟩ := hflEq (sideT t e) hpos
      have hee := hedgeEq (sideT t e).1 (sideT t e).2
      have hsp0 : ((qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).1).toEx P i2).ev P z =
          QPoly.ev (T.flowOf t (sideT t e)).1 ((chartX hA b w F J e).ev z) := by
        rw [ev_qpoly_from_eq P i2 z _ _ _ hf0e hf0d, hevX e]
      have hsp1 : (((if F ia != some false then
            [FEx.mul (UF ia) (qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).2.1)] else []).map
            fun x => (x.toEx P i2).ev P z).sum) =
          (chartU hA F ia).ev z *
            QPoly.ev (T.flowOf t (sideT t e)).2.1 ((chartX hA b w F J e).ev z) := by
        by_cases hF : F ia = some false
        · simp [hF, ev_chartU]
        · simp [hF, UF, XF, ev_FEx_mul, hevU ia,
            ev_qpoly_from_eq P i2 z _ _ _ hf1e hf1d, hevX e]
      have hsp2 : (((if F ib != some false then
            [FEx.mul (UF ib) (qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).2.2)] else []).map
            fun x => (x.toEx P i2).ev P z).sum) =
          (chartU hA F ib).ev z *
            QPoly.ev (T.flowOf t (sideT t e)).2.2 ((chartX hA b w F J e).ev z) := by
        by_cases hF : F ib = some false
        · simp [hF, ev_chartU]
        · simp [hF, UF, XF, ev_FEx_mul, hevU ib,
            ev_qpoly_from_eq P i2 z _ _ _ hf2e hf2d, hevX e]
      set c3 : ℤ := (FT.n.getD (thirdT t e).val 0 : ℤ) -
        (if (sideT t e).1 = thirdT t e then 1 else 0) -
        (if (sideT t e).2 = thirdT t e then 1 else 0)
      have hc3_eq : (c3 : ℝ) = ncl S.cls (thirdT t e) -
          ind ((sideT t e).1 = thirdT t e) - ind ((sideT t e).2 = thirdT t e) := by
        simp only [c3, hnEq, hn, ind_eq, indQ]; split_ifs <;> simp
      have hsp3 : (((if F ic != some false && c3 != 0 then
            [FEx.mul (FEx.smul c3 (qpolyFEx P (XF e) (FT.edgeInt (sideT t e))))
              (UF ic)] else []).map fun x => (x.toEx P i2).ev P z).sum) =
          (ncl S.cls (thirdT t e) - ind ((sideT t e).1 = thirdT t e) -
            ind ((sideT t e).2 = thirdT t e)) *
            QPoly.ev ((T.edge.lookup (sideT t e)).getD []) ((chartX hA b w F J e).ev z) *
            (chartU hA F ic).ev z := by
        by_cases hF : F ic = some false
        · simp [hF, ev_chartU]
        · by_cases hc0 : c3 = 0
          · rw [← hc3_eq, hc0]; simp
          · have hcond : (F ic != some false && c3 != 0) = true := by simp [hF, hc0]
            simp only [hcond, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, UF, XF, ev_FEx_mul, ev_FEx_smul, hevU ic,
              ev_qpoly_from_eq P i2 z _ _ _ hee hed, hevX e, hc3_eq]
      have hsum_in : ((sumFEx ([qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).1] ++
          (if F ia != some false then
            [FEx.mul (UF ia) (qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).2.1)] else []) ++
          (if F ib != some false then
            [FEx.mul (UF ib) (qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).2.2)] else []) ++
          (if F ic != some false && c3 != 0 then
            [FEx.mul (FEx.smul c3 (qpolyFEx P (XF e) (FT.edgeInt (sideT t e)))) (UF ic)]
           else []))).toEx P i2).ev P z =
          QPoly.ev (T.flowOf t (sideT t e)).1 ((chartX hA b w F J e).ev z) +
          (chartU hA F ia).ev z *
            QPoly.ev (T.flowOf t (sideT t e)).2.1 ((chartX hA b w F J e).ev z) +
          (chartU hA F ib).ev z *
            QPoly.ev (T.flowOf t (sideT t e)).2.2 ((chartX hA b w F J e).ev z) +
          (ncl S.cls (thirdT t e) - ind ((sideT t e).1 = thirdT t e) -
            ind ((sideT t e).2 = thirdT t e)) *
            QPoly.ev ((T.edge.lookup (sideT t e)).getD []) ((chartX hA b w F J e).ev z) *
            (chartU hA F ic).ev z := by
        rw [ev_sumFEx, List.map_append, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, hsp0, hsp1, hsp2, hsp3]
      have hcnt : cntS t (sideT t e) = (cntSQ t (sideT t e) : ℝ) := cntS_eq t (sideT t e)
      dsimp only
      by_cases h1 : cntSQ t (sideT t e) = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        rw [hsum_in, hcnt, h1]; push_cast; ring
      · simp only [beq_iff_eq, h1, ↓reduceIte, ev_FEx_mul, ev_qFEx_i2 P i2 z _ hcsOK]
        rw [hsum_in, hcnt]; push_cast; ring
    have hs0 : sideT t 0 ∈ FileTab.sidesL t := by simp [sideT, FileTab.sidesL]
    have hs1 : sideT t 1 ∈ FileTab.sidesL t := by simp [sideT, FileTab.sidesL]
    have hs2 : sideT t 2 ∈ FileTab.sidesL t := by simp [sideT, FileTab.sidesL]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hmp 0, hmp 1, hmp 2, hside 0 0 1 2 hs0, hside 1 0 2 1 hs1, hside 2 1 2 0 hs2]
    simp only [MoveData.movT, FileTab.md, vt, hmargEq, cntC_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  -- Helper: root part matches
  have hcm2 : ((-(2 * cardQN FT.n t / mTQ t)).num : ℝ) =
      -2 * ((cardQ T t / mTQ t : ℚ) : ℝ) := by
    have hq : -(2 * cardQN FT.n t / mTQ t) = -2 * (cardQ T t / mTQ t) := by
      simp [cardQN, cardQ, nQ, hnEq]; ring
    have hd : (-(2 * cardQN FT.n t / mTQ t) : ℚ) = ((-(2 * cardQN FT.n t / mTQ t)).num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (-(2 * cardQN FT.n t / mTQ t))]
      rw [hcm2Den]; simp
    have hR : ((-(2 * cardQN FT.n t / mTQ t)).num : ℝ) =
        ((-(2 * cardQN FT.n t / mTQ t) : ℚ) : ℝ) := by exact_mod_cast hd.symm
    rw [hR, hq]; push_cast; ring
  have hpair : ∀ (j0 j1 j2 : Fin 3), j0 ≠ j1 → j0 ≠ j2 → j1 ≠ j2 →
      (((([0, 1] : List (Fin 2)).flatMap fun α =>
        if (α == 0 && F j0 == some true) || (α == 1 && F j0 == some false) then []
        else
          let g3e := FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
            (FT.blocks α (vt j0) (vt j1) (vt j2))
          if α == 0 && F j0 == some false then
            [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num g3e]
          else if α == 0 then
            [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
              (FEx.mul (FEx.add (FEx.c 1 []) (FEx.smul (-1) (FEx.v (fidx F j0)))) g3e)]
          else [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num (FEx.mul (UF j0) g3e)]).map
        fun (e : FEx) => (e.toEx P i2).ev P z).sum) =
      -((cardQ T t / mTQ t : ℚ) : ℝ) *
        (termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
          ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z) ((chartX hA b w F J 2).ev z)
          ((chartU hA F 0).ev z) ((chartU hA F 1).ev z) ((chartU hA F 2).ev z) (j0, j1, j2) +
         termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
          ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z) ((chartX hA b w F J 2).ev z)
          ((chartU hA F 0).ev z) ((chartU hA F 1).ev z) ((chartU hA F 2).ev z) (j0, j2, j1)) := by
    intro j0 j1 j2 h01 h02 h12
    have hg3 : ∀ α : Fin 2,
        ((FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
            (FT.blocks α (vt j0) (vt j1) (vt j2))).toEx P i2).ev P z =
        ∑ k ∈ range (T.fd.nr α (vt j0)),
          (∑ t1 : Fin (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j1)) k),
            ∑ t2 : Fin (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k),
              ((chartX hA b w F J (sdIdx j0 j1)).ev z) ^ (t1 : ℕ) *
                (((chartX hA b w F J (sdIdx j0 j2)).ev z) ^ (t2 : ℕ) *
                  (T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) : ℝ))) *
            D4Packing.Engine.Hk k ((chartX hA b w F J (sdIdx j0 j1)).ev z)
              ((chartX hA b w F J (sdIdx j0 j2)).ev z)
              ((chartX hA b w F J (sdIdx j1 j2)).ev z) := fun α => by
      simp only [XF, FEx.toEx, hblks]
      have hblen : (blockMats T α (vt j0) (vt j1) (vt j2)).length = T.fd.nr α (vt j0) := by
        simp [blockMats]
      rw [ev_g3Ex P i2 hi2 hilen z _ _ _ _ (by rw [hblen]; exact hnr α (vt j0)), hblen]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [hevX, hevX, hevX]
      congr 1
      have hMk : (blockMats T α (vt j0) (vt j1) (vt j2)).getD k [] =
          (List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j1)) k)).map fun t1 =>
            (List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k)).map fun t2 =>
              T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) := by
        simp [blockMats, List.getD_eq_getElem?_getD, hk]
      rw [hMk, List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun t1 _ => ?_
      have hR1 : ((List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j1)) k)).map fun a =>
            (List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k)).map fun b =>
              T.fd.F α (vt j0) k (some (vt j1, a)) (some (vt j2, b))).getD t1 [] =
          (List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k)).map fun b =>
            T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, b)) := by
        simp [List.getD_eq_getElem?_getD, t1.isLt]
      rw [hR1, List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun t2 _ => ?_
      have hR2 : ((List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k)).map fun b =>
            T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, b))).getD t2 0 =
          T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) := by
        simp [List.getD_eq_getElem?_getD, t2.isLt]
      rw [hR2]
    have hterm_eq : termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
        ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z) ((chartX hA b w F J 2).ev z)
        ((chartU hA F 0).ev z) ((chartU hA F 1).ev z) ((chartU hA F 2).ev z) (j0, j2, j1) =
        termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
        ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z) ((chartX hA b w F J 2).ev z)
        ((chartU hA F 0).ev z) ((chartU hA F 1).ev z) ((chartU hA F 2).ev z) (j0, j1, j2) := by
      simp only [termσ]
      rw [show sd3 ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
            ((chartX hA b w F J 2).ev z) j2 j1 =
          sd3 ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
            ((chartX hA b w F J 2).ev z) j1 j2 by fin_cases j1 <;> fin_cases j2 <;> rfl]
      have hUat : ∀ j : Fin 3,
          ![(chartU hA F 0).ev z, (chartU hA F 1).ev z, (chartU hA F 2).ev z] j =
            (chartU hA F j).ev z := fun j => by fin_cases j <;> rfl
      rw [hUat j0, hUat j1, hUat j2]
      exact G3_swap_st T S hsym (vt j0) (vt j1) (vt j2)
        (sd3 ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
          ((chartX hA b w F J 2).ev z) j0 j1)
        (sd3 ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
          ((chartX hA b w F J 2).ev z) j0 j2)
        (sd3 ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
          ((chartX hA b w F J 2).ev z) j1 j2)
        ((chartU hA F j0).ev z) ((chartU hA F j1).ev z) ((chartU hA F j2).ev z)
    rw [hterm_eq]
    have hG3_0 : om S 0 (vt j0) ((chartU hA F j0).ev z) *
        ∑ k ∈ range (T.fd.nr 0 (vt j0)),
          (∑ t1 : Fin (D4Packing.Engine.blen (T.fd.deg 0 (vt j0) (vt j1)) k),
            ∑ t2 : Fin (D4Packing.Engine.blen (T.fd.deg 0 (vt j0) (vt j2)) k),
              ((chartX hA b w F J (sdIdx j0 j1)).ev z) ^ (t1 : ℕ) *
                (((chartX hA b w F J (sdIdx j0 j2)).ev z) ^ (t2 : ℕ) *
                  (T.fd.F 0 (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) : ℝ))) *
            D4Packing.Engine.Hk k ((chartX hA b w F J (sdIdx j0 j1)).ev z)
              ((chartX hA b w F J (sdIdx j0 j2)).ev z)
              ((chartX hA b w F J (sdIdx j1 j2)).ev z) +
        om S 1 (vt j0) ((chartU hA F j0).ev z) *
        ∑ k ∈ range (T.fd.nr 1 (vt j0)),
          (∑ t1 : Fin (D4Packing.Engine.blen (T.fd.deg 1 (vt j0) (vt j1)) k),
            ∑ t2 : Fin (D4Packing.Engine.blen (T.fd.deg 1 (vt j0) (vt j2)) k),
              ((chartX hA b w F J (sdIdx j0 j1)).ev z) ^ (t1 : ℕ) *
                (((chartX hA b w F J (sdIdx j0 j2)).ev z) ^ (t2 : ℕ) *
                  (T.fd.F 1 (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) : ℝ))) *
            D4Packing.Engine.Hk k ((chartX hA b w F J (sdIdx j0 j1)).ev z)
              ((chartX hA b w F J (sdIdx j0 j2)).ev z)
              ((chartX hA b w F J (sdIdx j1 j2)).ev z) =
        termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
          ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z) ((chartX hA b w F J 2).ev z)
          ((chartU hA F 0).ev z) ((chartU hA F 1).ev z) ((chartU hA F 2).ev z) (j0, j1, j2) := by
      simp only [termσ, FormData.G3, Fin.sum_univ_two, mul_sum]
      have hsdX : (chartX hA b w F J (sdIdx j0 j1)).ev z =
          sd3 ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
            ((chartX hA b w F J 2).ev z) j0 j1 := by
        fin_cases j0 <;> fin_cases j1 <;> first | exact absurd rfl h01 | rfl
      have hsdY : (chartX hA b w F J (sdIdx j0 j2)).ev z =
          sd3 ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
            ((chartX hA b w F J 2).ev z) j0 j2 := by
        fin_cases j0 <;> fin_cases j2 <;> first | exact absurd rfl h02 | rfl
      have hsdZ : (chartX hA b w F J (sdIdx j1 j2)).ev z =
          sd3 ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z)
            ((chartX hA b w F J 2).ev z) j1 j2 := by
        fin_cases j1 <;> fin_cases j2 <;> first | exact absurd rfl h12 | rfl
      rw [hsdX, hsdY, hsdZ]
      have hvt : ![t.1, t.2.1, t.2.2] = vt := rfl
      have hU0 : ![((chartU hA F 0).ev z), ((chartU hA F 1).ev z), ((chartU hA F 2).ev z)] j0 =
          (chartU hA F j0).ev z := by fin_cases j0 <;> rfl
      rw [hvt, hU0]
    have hSpos : (S.h (vt j0)) ≠ 0 := by
      rw [hh, ← hU_eq]; exact_mod_cast (hU_pos (vt j0)).ne'
    cases hFi : F j0 with
    | none =>
      have hom0 : om S 0 (vt j0) ((chartU hA F j0).ev z) =
          1 - TripleEx.QE.zv z (fidx F j0) := by
        rw [ev_chartU, hFi, om]; simp only [↓reduceIte, hA, ← hh]; field_simp
      have hom1 : om S 1 (vt j0) ((chartU hA F j0).ev z) = (chartU hA F j0).ev z := by
        simp [om]
      have hfl : (([0, 1] : List (Fin 2)).flatMap fun α =>
          if (α == 0 && (none : Option Bool) == some true) ||
             (α == 1 && (none : Option Bool) == some false) then []
          else
            let g3e := FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
              (FT.blocks α (vt j0) (vt j1) (vt j2))
            if α == 0 && (none : Option Bool) == some false then
              [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num g3e]
            else if α == 0 then
              [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
                (FEx.mul (FEx.add (FEx.c 1 []) (FEx.smul (-1) (FEx.v (fidx F j0)))) g3e)]
            else [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num (FEx.mul (UF j0) g3e)]) =
          [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
            (FEx.mul (FEx.add (FEx.c 1 []) (FEx.smul (-1) (FEx.v (fidx F j0))))
              (FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks 0 (vt j0) (vt j1) (vt j2)))),
           FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
            (FEx.mul (UF j0)
              (FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks 1 (vt j0) (vt j1) (vt j2))))] := rfl
      rw [hfl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ev_FEx_smul, ev_FEx_mul, ev_FEx_add, ev_FEx_c_nil, ev_FEx_v, Int.cast_one, Int.cast_neg,
        UF, hevU j0, hg3 0, hg3 1, hcm2, ← hG3_0, hom0, hom1]
      ring
    | some b =>
      cases b
      · have hom0 : om S 0 (vt j0) ((chartU hA F j0).ev z) = 1 := by
          rw [ev_chartU, hFi]; simp [om]
        have hom1 : om S 1 (vt j0) ((chartU hA F j0).ev z) = 0 := by
          rw [ev_chartU, hFi]; simp [om]
        have hfl : (([0, 1] : List (Fin 2)).flatMap fun α =>
            if (α == 0 && some false == some true) ||
               (α == 1 && some false == some false) then []
            else
              let g3e := FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks α (vt j0) (vt j1) (vt j2))
              if α == 0 && some false == some false then
                [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num g3e]
              else if α == 0 then
                [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
                  (FEx.mul (FEx.add (FEx.c 1 []) (FEx.smul (-1) (FEx.v (fidx F j0)))) g3e)]
              else [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num (FEx.mul (UF j0) g3e)]) =
            [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
              (FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks 0 (vt j0) (vt j1) (vt j2)))] := rfl
        rw [hfl]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ev_FEx_smul, hg3 0, hcm2, ← hG3_0, hom0, hom1]
        ring
      · have hom0 : om S 0 (vt j0) ((chartU hA F j0).ev z) = 0 := by
          rw [ev_chartU, hFi, om]; simp only [↓reduceIte, hA, ← hh]; field_simp; ring
        have hom1 : om S 1 (vt j0) ((chartU hA F j0).ev z) = (chartU hA F j0).ev z := by
          simp [om]
        have hfl : (([0, 1] : List (Fin 2)).flatMap fun α =>
            if (α == 0 && some true == some true) ||
               (α == 1 && some true == some false) then []
            else
              let g3e := FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks α (vt j0) (vt j1) (vt j2))
              if α == 0 && some true == some false then
                [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num g3e]
              else if α == 0 then
                [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
                  (FEx.mul (FEx.add (FEx.c 1 []) (FEx.smul (-1) (FEx.v (fidx F j0)))) g3e)]
              else [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num (FEx.mul (UF j0) g3e)]) =
            [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
              (FEx.mul (UF j0)
                (FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                  (FT.blocks 1 (vt j0) (vt j1) (vt j2))))] := rfl
        rw [hfl]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ev_FEx_smul, ev_FEx_mul, UF, hevU j0, hg3 1, hcm2, ← hG3_0, hom0, hom1]
        ring
  have houter3 : ∀ (f : Fin 3 × Fin 3 × Fin 3 → List FEx),
      ([(0, 1, 2), (1, 0, 2), (2, 0, 1)] : List (Fin 3 × Fin 3 × Fin 3)).flatMap f =
        f (0, 1, 2) ++ f (1, 0, 2) ++ f (2, 0, 1) := fun f => by
    simp [List.append_assoc]
  rw [hmoved, houter3, List.map_append, List.map_append, List.sum_append, List.sum_append,
    hpair 0 1 2 (by decide) (by decide) (by decide),
    hpair 1 0 2 (by decide) (by decide) (by decide),
    hpair 2 0 1 (by decide) (by decide) (by decide)]
  simp only [perms3, List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ev_root_pair T ubar S z hh]
  ring

/-! ## The pieces on arbitrary mark and cosine expressions (cut-domain cells)

`piecesUX` is `chartFExPieces` with the marks `U`, the cosines `X` and the weights `1 - U/ū` (`OM`)
given as arguments instead of the box chart's, so that a cell of a cut chart (whose marks and
cosines are other affine/quadratic expressions) reuses the fast `g3`/`qpoly` pieces.
`ev_piecesUX`: their sum is `L - rowT` at the values of `U`, `X`, given the zero/top pruning of
`F` holds for `U`. -/

/-- `chartFExPieces` with marks `U`, cosines `X`, weights `OM` as arguments. -/
def piecesUX {c : ℕ} (P : List ℕ) (FT : FastTab c) (t : Fin c × Fin c × Fin c) (L : ℚ)
    (F : Fin 3 → Option Bool) (U X OM : Fin 3 → FEx) : List FEx :=
  let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  let margPart := [0, 1, 2].flatMap fun a : Fin 3 =>
    if F a != some false then
      let mc := FT.margQ t (vt a) / cntCQ t (vt a)
      if mc != 0 then [.mul (qFEx P mc) (U a)] else []
    else []
  let movedAst := sumFEx (qFEx P L :: margPart ++
    [sideFEx P FT t F U X 0 0 1 2,
     sideFEx P FT t F U X 1 0 2 1,
     sideFEx P FT t F U X 2 1 2 0])
  let cm2 : ℤ := (-(2 * cardQN FT.n t / mTQ t)).num
  let rparts := [(0, 1, 2), (1, 0, 2), (2, 0, 1)].flatMap fun (i0, i1, i2) =>
    let r0 := vt i0
    let s0 := vt i1
    let t0 := vt i2
    let eX := sdIdx i0 i1
    let eY := sdIdx i0 i2
    let eZ := sdIdx i1 i2
    ([0, 1] : List (Fin 2)).flatMap fun α =>
      if (α == 0 && F i0 == some true) || (α == 1 && F i0 == some false) then []
      else
        let g3e := FEx.g3 (X eX) (X eY) (X eZ) (FT.blocks α r0 s0 t0)
        if α == 0 && F i0 == some false then [.smul cm2 g3e]
        else if α == 0 then
          [.smul cm2 (.mul (OM i0) g3e)]
        else [.smul cm2 (.mul (U i0) g3e)]
  movedAst :: rparts

/-- **Evaluation of `piecesUX`** (the proof of `ev_chartFEx`, on arbitrary `U`, `X`, `OM`). -/
theorem ev_piecesUX {c : ℕ} {ι : Type} [Fintype ι] (P : List ℕ) (i2 : ℕ)
    (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3))
    (hOK : chartFExOK P FT t L F J = true) (z : Fin 3 → ℝ)
    (UF XF OM : Fin 3 → FEx) (UQ XQ : Fin 3 → QE)
    (hevU : ∀ a, ((UF a).toEx P i2).ev P z = (UQ a).ev z)
    (hevX : ∀ e, ((XF e).toEx P i2).ev P z = (XQ e).ev z)
    (hZ : ∀ a, F a = some false → (UQ a).ev z = 0)
    (hT : ∀ a, F a = some true → (UQ a).ev z = (ubar (![t.1, t.2.1, t.2.2] a) : ℝ))
    (hOM : ∀ a, F a = none →
      ((OM a).toEx P i2).ev P z = 1 - (UQ a).ev z / (ubar (![t.1, t.2.1, t.2.2] a) : ℝ)) :
    ((sumFEx (piecesUX P FT t L F UF XF OM)).toEx P i2).ev P z =
      (L : ℝ) - rowT S T.fd T.md t
        ((XQ 0).ev z) ((XQ 1).ev z) ((XQ 2).ev z)
        ((UQ 0).ev z) ((UQ 1).ev z) ((UQ 2).ev z) := by
  simp only [FastTab.matches, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    List.mem_range, Nat.ble_eq, beq_iff_eq, decide_eq_true_eq, true_implies] at hmatch
  obtain ⟨⟨⟨⟨⟨hnEq, hubarEq⟩, hbwEq⟩, hblkEq⟩, hedgeEq⟩, htsEq⟩ := hmatch
  have hU_eq : ∀ r : Fin c, FT.ubar r = ubar r := fun r => (hubarEq r).1
  have hU_pos : ∀ r : Fin c, 0 < FT.ubar r := fun r => (hubarEq r).2
  have hb_eq : ∀ i j : Fin c, FT.bQ i j = bQ i j := fun i j => (hbwEq i j).1
  have hw_eq : ∀ i j : Fin c, FT.wQ i j = wQ i j := fun i j => (hbwEq i j).2
  have hnr : ∀ α r, T.fd.nr α r ≤ 19 := fun α r => (hblkEq α r).1.1
  have hsym : ∀ (α : Fin 2) (r : Fin c) (k : ℕ), matSymOK (T.mat α r k) = true := by
    intro α r k
    by_cases hk : k < T.fd.nr α r
    · exact (hblkEq α r).1.2 k hk
    · have : T.mat α r k = [] := by
        have hk' : ((T.root.getD α []).getD r []).length ≤ k := Nat.le_of_not_lt hk
        rw [FileTab.mat, List.getD_eq_getElem?_getD (l := (T.root.getD α []).getD r []),
          List.getElem?_eq_none hk']
        rfl
      simp [this, matSymOK]
  have hblks : ∀ α r s t', FT.blocks α r s t' = blockMats T α r s t' :=
    fun α r s t' => (hblkEq α r).2 s t'
  have hflEq : ∀ p ∈ FileTab.sidesL t,
      qpolyEq (FT.flowInt t p).1 (T.flowOf t p).1 = true ∧
      qpolyEq (FT.flowInt t p).2.1 (T.flowOf t p).2.1 = true ∧
      qpolyEq (FT.flowInt t p).2.2 (T.flowOf t p).2.2 = true := by
    intro p hp
    have := (htsEq t ht).1 p hp
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hmargEq : ∀ r : Fin c, FT.margQ t r = (T.marg.lookup (t, r)).getD 0 :=
    (htsEq t ht).2
  simp only [chartFExOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, true_implies] at hOK
  obtain ⟨⟨⟨⟨⟨hLOK, hAOK⟩, hXOK⟩, hMOK⟩, hSOK⟩, hcm2Den⟩ := hOK
  set vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  -- Rewrite RHS via sum_pieces
  rw [← sum_pieces T ubar S z hh hn t L]
  rw [pieces, List.map_cons, List.sum_cons, ev_moved T S z hn]
  unfold piecesUX
  rw [ev_sumFEx, List.map_cons, List.sum_cons]
  -- Helper: moved part matches
  have hmoved : ((sumFEx (qFEx P L :: ([0, 1, 2].flatMap fun a : Fin 3 =>
      if F a != some false then
        let mc := FT.margQ t (vt a) / cntCQ t (vt a)
        if mc != 0 then [FEx.mul (qFEx P mc) (UF a)] else []
      else []) ++
      [sideFEx P FT t F UF XF 0 0 1 2,
       sideFEx P FT t F UF XF 1 0 2 1,
       sideFEx P FT t F UF XF 2 1 2 0])).toEx P i2).ev P z =
      (L : ℝ) - T.md.movT S t ((XQ 0).ev z) ((XQ 1).ev z)
        ((XQ 2).ev z) ((UQ 0).ev z) ((UQ 1).ev z)
        ((UQ 2).ev z) := by
    rw [ev_sumFEx, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ev_qFEx_i2 P i2 z L hLOK]
    have hmp : ∀ a : Fin 3,
        (((if F a != some false then
            let mc := FT.margQ t (vt a) / cntCQ t (vt a)
            if mc != 0 then [FEx.mul (qFEx P mc) (UF a)] else []
          else []).map fun e => (e.toEx P i2).ev P z).sum) =
        (((FT.margQ t (vt a) / cntCQ t (vt a) : ℚ) : ℝ)) * (UQ a).ev z := fun a => by
      by_cases hFa : F a = some false
      · simp [hFa, hZ a hFa]
      · simp only [bne_iff_ne, hFa, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hmc : FT.margQ t (vt a) / cntCQ t (vt a) = 0
        · simp [hmc]
        · simp [hmc, ev_FEx_mul, ev_qFEx_i2 P i2 z _ (hMOK a), hevU a]
    have hside : ∀ (e ia ib ic : Fin 3) (hpos : sideT t e ∈ FileTab.sidesL t),
        ((sideFEx P FT t F UF XF e ia ib ic).toEx P i2).ev P z =
          T.md.sideTerm S t e ((XQ e).ev z)
            ((UQ ia).ev z) ((UQ ib).ev z) ((UQ ic).ev z) :=
        fun e ia ib ic hpos => by
      unfold sideFEx MoveData.sideTerm FileTab.md
      have hse := hSOK e
      obtain ⟨⟨⟨⟨hf0d, hf1d⟩, hf2d⟩, hed⟩, hcsOK⟩ := hse
      obtain ⟨hf0e, hf1e, hf2e⟩ := hflEq (sideT t e) hpos
      have hee := hedgeEq (sideT t e).1 (sideT t e).2
      have hsp0 : ((qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).1).toEx P i2).ev P z =
          QPoly.ev (T.flowOf t (sideT t e)).1 ((XQ e).ev z) := by
        rw [ev_qpoly_from_eq P i2 z _ _ _ hf0e hf0d, hevX e]
      have hsp1 : (((if F ia != some false then
            [FEx.mul (UF ia) (qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).2.1)] else []).map
            fun x => (x.toEx P i2).ev P z).sum) =
          (UQ ia).ev z *
            QPoly.ev (T.flowOf t (sideT t e)).2.1 ((XQ e).ev z) := by
        by_cases hF : F ia = some false
        · simp [hF, hZ ia hF]
        · simp [hF, ev_FEx_mul, hevU ia,
            ev_qpoly_from_eq P i2 z _ _ _ hf1e hf1d, hevX e]
      have hsp2 : (((if F ib != some false then
            [FEx.mul (UF ib) (qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).2.2)] else []).map
            fun x => (x.toEx P i2).ev P z).sum) =
          (UQ ib).ev z *
            QPoly.ev (T.flowOf t (sideT t e)).2.2 ((XQ e).ev z) := by
        by_cases hF : F ib = some false
        · simp [hF, hZ ib hF]
        · simp [hF, ev_FEx_mul, hevU ib,
            ev_qpoly_from_eq P i2 z _ _ _ hf2e hf2d, hevX e]
      set c3 : ℤ := (FT.n.getD (thirdT t e).val 0 : ℤ) -
        (if (sideT t e).1 = thirdT t e then 1 else 0) -
        (if (sideT t e).2 = thirdT t e then 1 else 0)
      have hc3_eq : (c3 : ℝ) = ncl S.cls (thirdT t e) -
          ind ((sideT t e).1 = thirdT t e) - ind ((sideT t e).2 = thirdT t e) := by
        simp only [c3, hnEq, hn, ind_eq, indQ]; split_ifs <;> simp
      have hsp3 : (((if F ic != some false && c3 != 0 then
            [FEx.mul (FEx.smul c3 (qpolyFEx P (XF e) (FT.edgeInt (sideT t e))))
              (UF ic)] else []).map fun x => (x.toEx P i2).ev P z).sum) =
          (ncl S.cls (thirdT t e) - ind ((sideT t e).1 = thirdT t e) -
            ind ((sideT t e).2 = thirdT t e)) *
            QPoly.ev ((T.edge.lookup (sideT t e)).getD []) ((XQ e).ev z) *
            (UQ ic).ev z := by
        by_cases hF : F ic = some false
        · simp [hF, hZ ic hF]
        · by_cases hc0 : c3 = 0
          · rw [← hc3_eq, hc0]; simp
          · have hcond : (F ic != some false && c3 != 0) = true := by simp [hF, hc0]
            simp only [hcond, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, ev_FEx_mul, ev_FEx_smul, hevU ic,
              ev_qpoly_from_eq P i2 z _ _ _ hee hed, hevX e, hc3_eq]
      have hsum_in : ((sumFEx ([qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).1] ++
          (if F ia != some false then
            [FEx.mul (UF ia) (qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).2.1)] else []) ++
          (if F ib != some false then
            [FEx.mul (UF ib) (qpolyFEx P (XF e) (FT.flowInt t (sideT t e)).2.2)] else []) ++
          (if F ic != some false && c3 != 0 then
            [FEx.mul (FEx.smul c3 (qpolyFEx P (XF e) (FT.edgeInt (sideT t e)))) (UF ic)]
           else []))).toEx P i2).ev P z =
          QPoly.ev (T.flowOf t (sideT t e)).1 ((XQ e).ev z) +
          (UQ ia).ev z *
            QPoly.ev (T.flowOf t (sideT t e)).2.1 ((XQ e).ev z) +
          (UQ ib).ev z *
            QPoly.ev (T.flowOf t (sideT t e)).2.2 ((XQ e).ev z) +
          (ncl S.cls (thirdT t e) - ind ((sideT t e).1 = thirdT t e) -
            ind ((sideT t e).2 = thirdT t e)) *
            QPoly.ev ((T.edge.lookup (sideT t e)).getD []) ((XQ e).ev z) *
            (UQ ic).ev z := by
        rw [ev_sumFEx, List.map_append, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, hsp0, hsp1, hsp2, hsp3]
      have hcnt : cntS t (sideT t e) = (cntSQ t (sideT t e) : ℝ) := cntS_eq t (sideT t e)
      dsimp only
      by_cases h1 : cntSQ t (sideT t e) = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        rw [hsum_in, hcnt, h1]; push_cast; ring
      · simp only [beq_iff_eq, h1, ↓reduceIte, ev_FEx_mul, ev_qFEx_i2 P i2 z _ hcsOK]
        rw [hsum_in, hcnt]; push_cast; ring
    have hs0 : sideT t 0 ∈ FileTab.sidesL t := by simp [sideT, FileTab.sidesL]
    have hs1 : sideT t 1 ∈ FileTab.sidesL t := by simp [sideT, FileTab.sidesL]
    have hs2 : sideT t 2 ∈ FileTab.sidesL t := by simp [sideT, FileTab.sidesL]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hmp 0, hmp 1, hmp 2, hside 0 0 1 2 hs0, hside 1 0 2 1 hs1, hside 2 1 2 0 hs2]
    simp only [MoveData.movT, FileTab.md, vt, hmargEq, cntC_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  -- Helper: root part matches
  have hcm2 : ((-(2 * cardQN FT.n t / mTQ t)).num : ℝ) =
      -2 * ((cardQ T t / mTQ t : ℚ) : ℝ) := by
    have hq : -(2 * cardQN FT.n t / mTQ t) = -2 * (cardQ T t / mTQ t) := by
      simp [cardQN, cardQ, nQ, hnEq]; ring
    have hd : (-(2 * cardQN FT.n t / mTQ t) : ℚ) = ((-(2 * cardQN FT.n t / mTQ t)).num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (-(2 * cardQN FT.n t / mTQ t))]
      rw [hcm2Den]; simp
    have hR : ((-(2 * cardQN FT.n t / mTQ t)).num : ℝ) =
        ((-(2 * cardQN FT.n t / mTQ t) : ℚ) : ℝ) := by exact_mod_cast hd.symm
    rw [hR, hq]; push_cast; ring
  have hpair : ∀ (j0 j1 j2 : Fin 3), j0 ≠ j1 → j0 ≠ j2 → j1 ≠ j2 →
      (((([0, 1] : List (Fin 2)).flatMap fun α =>
        if (α == 0 && F j0 == some true) || (α == 1 && F j0 == some false) then []
        else
          let g3e := FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
            (FT.blocks α (vt j0) (vt j1) (vt j2))
          if α == 0 && F j0 == some false then
            [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num g3e]
          else if α == 0 then
            [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
              (FEx.mul (OM j0) g3e)]
          else [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num (FEx.mul (UF j0) g3e)]).map
        fun (e : FEx) => (e.toEx P i2).ev P z).sum) =
      -((cardQ T t / mTQ t : ℚ) : ℝ) *
        (termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
          ((XQ 0).ev z) ((XQ 1).ev z) ((XQ 2).ev z)
          ((UQ 0).ev z) ((UQ 1).ev z) ((UQ 2).ev z) (j0, j1, j2) +
         termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
          ((XQ 0).ev z) ((XQ 1).ev z) ((XQ 2).ev z)
          ((UQ 0).ev z) ((UQ 1).ev z) ((UQ 2).ev z) (j0, j2, j1)) := by
    intro j0 j1 j2 h01 h02 h12
    have hg3 : ∀ α : Fin 2,
        ((FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
            (FT.blocks α (vt j0) (vt j1) (vt j2))).toEx P i2).ev P z =
        ∑ k ∈ range (T.fd.nr α (vt j0)),
          (∑ t1 : Fin (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j1)) k),
            ∑ t2 : Fin (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k),
              ((XQ (sdIdx j0 j1)).ev z) ^ (t1 : ℕ) *
                (((XQ (sdIdx j0 j2)).ev z) ^ (t2 : ℕ) *
                  (T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) : ℝ))) *
            D4Packing.Engine.Hk k ((XQ (sdIdx j0 j1)).ev z)
              ((XQ (sdIdx j0 j2)).ev z)
              ((XQ (sdIdx j1 j2)).ev z) := fun α => by
      simp only [FEx.toEx, hblks]
      have hblen : (blockMats T α (vt j0) (vt j1) (vt j2)).length = T.fd.nr α (vt j0) := by
        simp [blockMats]
      rw [ev_g3Ex P i2 hi2 hilen z _ _ _ _ (by rw [hblen]; exact hnr α (vt j0)), hblen]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [hevX, hevX, hevX]
      congr 1
      have hMk : (blockMats T α (vt j0) (vt j1) (vt j2)).getD k [] =
          (List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j1)) k)).map fun t1 =>
            (List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k)).map fun t2 =>
              T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) := by
        simp [blockMats, List.getD_eq_getElem?_getD, hk]
      rw [hMk, List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun t1 _ => ?_
      have hR1 : ((List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j1)) k)).map fun a =>
            (List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k)).map fun b =>
              T.fd.F α (vt j0) k (some (vt j1, a)) (some (vt j2, b))).getD t1 [] =
          (List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k)).map fun b =>
            T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, b)) := by
        simp [List.getD_eq_getElem?_getD, t1.isLt]
      rw [hR1, List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun t2 _ => ?_
      have hR2 : ((List.range (D4Packing.Engine.blen (T.fd.deg α (vt j0) (vt j2)) k)).map fun b =>
            T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, b))).getD t2 0 =
          T.fd.F α (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) := by
        simp [List.getD_eq_getElem?_getD, t2.isLt]
      rw [hR2]
    have hterm_eq : termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
        ((XQ 0).ev z) ((XQ 1).ev z) ((XQ 2).ev z)
        ((UQ 0).ev z) ((UQ 1).ev z) ((UQ 2).ev z) (j0, j2, j1) =
        termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
        ((XQ 0).ev z) ((XQ 1).ev z) ((XQ 2).ev z)
        ((UQ 0).ev z) ((UQ 1).ev z) ((UQ 2).ev z) (j0, j1, j2) := by
      simp only [termσ]
      rw [show sd3 ((XQ 0).ev z) ((XQ 1).ev z)
            ((XQ 2).ev z) j2 j1 =
          sd3 ((XQ 0).ev z) ((XQ 1).ev z)
            ((XQ 2).ev z) j1 j2 by fin_cases j1 <;> fin_cases j2 <;> rfl]
      have hUat : ∀ j : Fin 3,
          ![(UQ 0).ev z, (UQ 1).ev z, (UQ 2).ev z] j =
            (UQ j).ev z := fun j => by fin_cases j <;> rfl
      rw [hUat j0, hUat j1, hUat j2]
      exact G3_swap_st T S hsym (vt j0) (vt j1) (vt j2)
        (sd3 ((XQ 0).ev z) ((XQ 1).ev z)
          ((XQ 2).ev z) j0 j1)
        (sd3 ((XQ 0).ev z) ((XQ 1).ev z)
          ((XQ 2).ev z) j0 j2)
        (sd3 ((XQ 0).ev z) ((XQ 1).ev z)
          ((XQ 2).ev z) j1 j2)
        ((UQ j0).ev z) ((UQ j1).ev z) ((UQ j2).ev z)
    rw [hterm_eq]
    have hG3_0 : om S 0 (vt j0) ((UQ j0).ev z) *
        ∑ k ∈ range (T.fd.nr 0 (vt j0)),
          (∑ t1 : Fin (D4Packing.Engine.blen (T.fd.deg 0 (vt j0) (vt j1)) k),
            ∑ t2 : Fin (D4Packing.Engine.blen (T.fd.deg 0 (vt j0) (vt j2)) k),
              ((XQ (sdIdx j0 j1)).ev z) ^ (t1 : ℕ) *
                (((XQ (sdIdx j0 j2)).ev z) ^ (t2 : ℕ) *
                  (T.fd.F 0 (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) : ℝ))) *
            D4Packing.Engine.Hk k ((XQ (sdIdx j0 j1)).ev z)
              ((XQ (sdIdx j0 j2)).ev z)
              ((XQ (sdIdx j1 j2)).ev z) +
        om S 1 (vt j0) ((UQ j0).ev z) *
        ∑ k ∈ range (T.fd.nr 1 (vt j0)),
          (∑ t1 : Fin (D4Packing.Engine.blen (T.fd.deg 1 (vt j0) (vt j1)) k),
            ∑ t2 : Fin (D4Packing.Engine.blen (T.fd.deg 1 (vt j0) (vt j2)) k),
              ((XQ (sdIdx j0 j1)).ev z) ^ (t1 : ℕ) *
                (((XQ (sdIdx j0 j2)).ev z) ^ (t2 : ℕ) *
                  (T.fd.F 1 (vt j0) k (some (vt j1, t1)) (some (vt j2, t2)) : ℝ))) *
            D4Packing.Engine.Hk k ((XQ (sdIdx j0 j1)).ev z)
              ((XQ (sdIdx j0 j2)).ev z)
              ((XQ (sdIdx j1 j2)).ev z) =
        termσ (T.fd.G3 S) t.1 t.2.1 t.2.2
          ((XQ 0).ev z) ((XQ 1).ev z) ((XQ 2).ev z)
          ((UQ 0).ev z) ((UQ 1).ev z) ((UQ 2).ev z) (j0, j1, j2) := by
      simp only [termσ, FormData.G3, Fin.sum_univ_two, mul_sum]
      have hsdX : (XQ (sdIdx j0 j1)).ev z =
          sd3 ((XQ 0).ev z) ((XQ 1).ev z)
            ((XQ 2).ev z) j0 j1 := by
        fin_cases j0 <;> fin_cases j1 <;> first | exact absurd rfl h01 | rfl
      have hsdY : (XQ (sdIdx j0 j2)).ev z =
          sd3 ((XQ 0).ev z) ((XQ 1).ev z)
            ((XQ 2).ev z) j0 j2 := by
        fin_cases j0 <;> fin_cases j2 <;> first | exact absurd rfl h02 | rfl
      have hsdZ : (XQ (sdIdx j1 j2)).ev z =
          sd3 ((XQ 0).ev z) ((XQ 1).ev z)
            ((XQ 2).ev z) j1 j2 := by
        fin_cases j1 <;> fin_cases j2 <;> first | exact absurd rfl h12 | rfl
      rw [hsdX, hsdY, hsdZ]
      have hvt : ![t.1, t.2.1, t.2.2] = vt := rfl
      have hU0 : ![((UQ 0).ev z), ((UQ 1).ev z), ((UQ 2).ev z)] j0 =
          (UQ j0).ev z := by fin_cases j0 <;> rfl
      rw [hvt, hU0]
    have hSpos : (S.h (vt j0)) ≠ 0 := by
      rw [hh, ← hU_eq]; exact_mod_cast (hU_pos (vt j0)).ne'
    cases hFi : F j0 with
    | none =>
      have hom0 : om S 0 (vt j0) ((UQ j0).ev z) = ((OM j0).toEx P i2).ev P z := by
        rw [hOM j0 hFi, om]; simp only [↓reduceIte, ← hh]
      have hom1 : om S 1 (vt j0) ((UQ j0).ev z) = (UQ j0).ev z := by
        simp [om]
      have hfl : (([0, 1] : List (Fin 2)).flatMap fun α =>
          if (α == 0 && (none : Option Bool) == some true) ||
             (α == 1 && (none : Option Bool) == some false) then []
          else
            let g3e := FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
              (FT.blocks α (vt j0) (vt j1) (vt j2))
            if α == 0 && (none : Option Bool) == some false then
              [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num g3e]
            else if α == 0 then
              [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
                (FEx.mul (OM j0) g3e)]
            else [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num (FEx.mul (UF j0) g3e)]) =
          [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
            (FEx.mul (OM j0)
              (FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks 0 (vt j0) (vt j1) (vt j2)))),
           FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
            (FEx.mul (UF j0)
              (FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks 1 (vt j0) (vt j1) (vt j2))))] := rfl
      rw [hfl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ev_FEx_smul, ev_FEx_mul,
        hevU j0, hg3 0, hg3 1, hcm2, ← hG3_0, hom0, hom1]
      ring
    | some b =>
      cases b
      · have hom0 : om S 0 (vt j0) ((UQ j0).ev z) = 1 := by
          rw [hZ j0 hFi]; simp [om]
        have hom1 : om S 1 (vt j0) ((UQ j0).ev z) = 0 := by
          rw [hZ j0 hFi]; simp [om]
        have hfl : (([0, 1] : List (Fin 2)).flatMap fun α =>
            if (α == 0 && some false == some true) ||
               (α == 1 && some false == some false) then []
            else
              let g3e := FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks α (vt j0) (vt j1) (vt j2))
              if α == 0 && some false == some false then
                [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num g3e]
              else if α == 0 then
                [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
                  (FEx.mul (OM j0) g3e)]
              else [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num (FEx.mul (UF j0) g3e)]) =
            [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
              (FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks 0 (vt j0) (vt j1) (vt j2)))] := rfl
        rw [hfl]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ev_FEx_smul, hg3 0, hcm2, ← hG3_0, hom0, hom1]
        ring
      · have hom0 : om S 0 (vt j0) ((UQ j0).ev z) = 0 := by
          rw [hT j0 hFi, om]; simp only [↓reduceIte, ← hh]
          field_simp; ring
        have hom1 : om S 1 (vt j0) ((UQ j0).ev z) = (UQ j0).ev z := by
          simp [om]
        have hfl : (([0, 1] : List (Fin 2)).flatMap fun α =>
            if (α == 0 && some true == some true) ||
               (α == 1 && some true == some false) then []
            else
              let g3e := FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                (FT.blocks α (vt j0) (vt j1) (vt j2))
              if α == 0 && some true == some false then
                [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num g3e]
              else if α == 0 then
                [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
                  (FEx.mul (OM j0) g3e)]
              else [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num (FEx.mul (UF j0) g3e)]) =
            [FEx.smul (-(2 * cardQN FT.n t / mTQ t)).num
              (FEx.mul (UF j0)
                (FEx.g3 (XF (sdIdx j0 j1)) (XF (sdIdx j0 j2)) (XF (sdIdx j1 j2))
                  (FT.blocks 1 (vt j0) (vt j1) (vt j2))))] := rfl
        rw [hfl]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ev_FEx_smul, ev_FEx_mul, hevU j0, hg3 1, hcm2, ← hG3_0, hom0, hom1]
        ring
  have houter3 : ∀ (f : Fin 3 × Fin 3 × Fin 3 → List FEx),
      ([(0, 1, 2), (1, 0, 2), (2, 0, 1)] : List (Fin 3 × Fin 3 × Fin 3)).flatMap f =
        f (0, 1, 2) ++ f (1, 0, 2) ++ f (2, 0, 1) := fun f => by
    simp [List.append_assoc]
  rw [hmoved, houter3, List.map_append, List.map_append, List.sum_append, List.sum_append,
    hpair 0 1 2 (by decide) (by decide) (by decide),
    hpair 1 0 2 (by decide) (by decide) (by decide),
    hpair 2 0 1 (by decide) (by decide) (by decide)]
  simp only [perms3, List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ev_root_pair T ubar S z hh]
  ring


/-! ## Decidable 3-variable polynomial equality for `Charts.gram` -/

/-- Dense 3-variable polynomial over `ℚ`: `z0`-list of `z1`-lists of `z2`-lists. -/
abbrev Poly3 := List (List (List ℚ))

/-- Evaluate a `List ℚ` in Horner form at `s`. -/
def p1ev (s : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: p => (a : ℝ) + s * p1ev s p

/-- Evaluate a `List (List ℚ)` at `(s1, s2)`. -/
def p2ev (s1 s2 : ℝ) : List (List ℚ) → ℝ
  | [] => 0
  | p :: q => p1ev s2 p + s1 * p2ev s1 s2 q

/-- Evaluate a `Poly3` at `z`. -/
def p3ev (z : Fin 3 → ℝ) : Poly3 → ℝ
  | [] => 0
  | p :: q => p2ev (z 1) (z 2) p + z 0 * p3ev z q

def p1add : List ℚ → List ℚ → List ℚ
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: p1add p q

def p2add : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], q => q | p, [] => p | a :: p, b :: q => p1add a b :: p2add p q

def p3add : Poly3 → Poly3 → Poly3
  | [], q => q | p, [] => p | a :: p, b :: q => p2add a b :: p3add p q

def p1smul (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)
def p2smul (c : ℚ) (p : List (List ℚ)) : List (List ℚ) := p.map (p1smul c)
def p3smul (c : ℚ) (p : Poly3) : Poly3 := p.map (p2smul c)

def p1mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => p1add (p1smul a q) (0 :: p1mul p q)

def p2mul1 : List ℚ → List (List ℚ) → List (List ℚ)
  | _, [] => []
  | a, b :: q => p1mul a b :: p2mul1 a q

def p2mul : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | a :: p, q => p2add (p2mul1 a q) ([] :: p2mul p q)

def p3mul2 : List (List ℚ) → Poly3 → Poly3
  | _, [] => []
  | a, b :: q => p2mul a b :: p3mul2 a q

def p3mul : Poly3 → Poly3 → Poly3
  | [], _ => []
  | a :: p, q => p3add (p3mul2 a q) ([] :: p3mul p q)

def p1Zero (p : List ℚ) : Bool := p.all (· == 0)
def p2Zero (p : List (List ℚ)) : Bool := p.all p1Zero
def p3Zero (p : Poly3) : Bool := p.all p2Zero

private theorem p1ev_add (s : ℝ) : ∀ p q, p1ev s (p1add p q) = p1ev s p + p1ev s q
  | [], q => by simp [p1add, p1ev]
  | _ :: _, [] => by simp [p1add, p1ev]
  | a :: p, b :: q => by simp [p1add, p1ev, p1ev_add s p q]; ring

private theorem p2ev_add (s1 s2 : ℝ) : ∀ p q, p2ev s1 s2 (p2add p q) = p2ev s1 s2 p + p2ev s1 s2 q
  | [], q => by simp [p2add, p2ev]
  | _ :: _, [] => by simp [p2add, p2ev]
  | a :: p, b :: q => by simp [p2add, p2ev, p1ev_add, p2ev_add s1 s2 p q]; ring

theorem p3ev_add (z : Fin 3 → ℝ) : ∀ p q, p3ev z (p3add p q) = p3ev z p + p3ev z q
  | [], q => by simp [p3add, p3ev]
  | _ :: _, [] => by simp [p3add, p3ev]
  | a :: p, b :: q => by simp [p3add, p3ev, p2ev_add, p3ev_add z p q]; ring

private theorem p1ev_smul (s : ℝ) (c : ℚ) : ∀ p, p1ev s (p1smul c p) = (c : ℝ) * p1ev s p
  | [] => by simp [p1smul, p1ev]
  | a :: p => by
    simp only [p1smul, List.map_cons, p1ev, Rat.cast_mul]
    rw [show p.map (c * ·) = p1smul c p from rfl, p1ev_smul s c p]; ring

private theorem p2ev_smul (s1 s2 : ℝ) (c : ℚ) : ∀ p,
    p2ev s1 s2 (p2smul c p) = (c : ℝ) * p2ev s1 s2 p
  | [] => by simp [p2smul, p2ev]
  | a :: p => by
    simp only [p2smul, List.map_cons, p2ev, p1ev_smul]
    rw [show p.map (p1smul c) = p2smul c p from rfl, p2ev_smul s1 s2 c p]; ring

theorem p3ev_smul (z : Fin 3 → ℝ) (c : ℚ) : ∀ p, p3ev z (p3smul c p) = (c : ℝ) * p3ev z p
  | [] => by simp [p3smul, p3ev]
  | a :: p => by
    simp only [p3smul, List.map_cons, p3ev, p2ev_smul]
    rw [show p.map (p2smul c) = p3smul c p from rfl, p3ev_smul z c p]; ring

private theorem p1ev_mul (s : ℝ) : ∀ p q, p1ev s (p1mul p q) = p1ev s p * p1ev s q
  | [], _ => by simp [p1mul, p1ev]
  | a :: p, q => by simp [p1mul, p1ev, p1ev_add, p1ev_smul, p1ev_mul s p q]; ring

private theorem p2ev_mul1 (s1 s2 : ℝ) (a : List ℚ) : ∀ q,
    p2ev s1 s2 (p2mul1 a q) = p1ev s2 a * p2ev s1 s2 q
  | [] => by simp [p2mul1, p2ev]
  | b :: q => by simp [p2mul1, p2ev, p1ev_mul, p2ev_mul1 s1 s2 a q]; ring

private theorem p2ev_mul (s1 s2 : ℝ) : ∀ p q, p2ev s1 s2 (p2mul p q) = p2ev s1 s2 p * p2ev s1 s2 q
  | [], _ => by simp [p2mul, p2ev]
  | a :: p, q => by simp [p2mul, p2ev, p1ev, p2ev_add, p2ev_mul1, p2ev_mul s1 s2 p q]; ring

private theorem p3ev_mul2 (z : Fin 3 → ℝ) (a : List (List ℚ)) : ∀ q,
    p3ev z (p3mul2 a q) = p2ev (z 1) (z 2) a * p3ev z q
  | [] => by simp [p3mul2, p3ev]
  | b :: q => by simp [p3mul2, p3ev, p2ev_mul, p3ev_mul2 z a q]; ring

private theorem p3ev_mul (z : Fin 3 → ℝ) : ∀ p q, p3ev z (p3mul p q) = p3ev z p * p3ev z q
  | [], _ => by simp [p3mul, p3ev]
  | a :: p, q => by simp [p3mul, p3ev, p2ev, p3ev_add, p3ev_mul2, p3ev_mul z p q]; ring

private theorem p1ev_zero (s : ℝ) : ∀ p, p1Zero p = true → p1ev s p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [p1Zero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [p1ev, h.1, p1ev_zero s p h.2]

private theorem p2ev_zero (s1 s2 : ℝ) : ∀ p, p2Zero p = true → p2ev s1 s2 p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [p2Zero, List.all_cons, Bool.and_eq_true] at h
    simp [p2ev, p1ev_zero s2 a h.1, p2ev_zero s1 s2 p h.2]

theorem p3ev_zero (z : Fin 3 → ℝ) : ∀ p, p3Zero p = true → p3ev z p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [p3Zero, List.all_cons, Bool.and_eq_true] at h
    simp [p3ev, p2ev_zero (z 1) (z 2) a h.1, p3ev_zero z p h.2]

def p3OfQE : QE → Poly3
  | .q r => [[[r]]]
  | .v 0 => [[], [[1]]]
  | .v 1 => [[[], [1]]]
  | .v _ => [[[0, 1]]]
  | .add a b => p3add (p3OfQE a) (p3OfQE b)
  | .mul a b => p3mul (p3OfQE a) (p3OfQE b)

theorem p3ev_ofQE (z : Fin 3 → ℝ) : ∀ e : QE, p3ev z (p3OfQE e) = e.ev z
  | .q r => by simp [p3OfQE, p3ev, p2ev, p1ev, TripleEx.QE.ev]
  | .v 0 => by simp [p3OfQE, p3ev, p2ev, p1ev, TripleEx.QE.ev, TripleEx.QE.zv]
  | .v 1 => by simp [p3OfQE, p3ev, p2ev, p1ev, TripleEx.QE.ev, TripleEx.QE.zv]
  | .v (_ + 2) => by simp [p3OfQE, p3ev, p2ev, p1ev, TripleEx.QE.ev, TripleEx.QE.zv]
  | .add a b => by simp [p3OfQE, p3ev_add, p3ev_ofQE z a, p3ev_ofQE z b, TripleEx.QE.ev]
  | .mul a b => by simp [p3OfQE, p3ev_mul, p3ev_ofQE z a, p3ev_ofQE z b, TripleEx.QE.ev]

def p3OfIP0 (p : List ℤ) : Poly3 := p.map fun (c : ℤ) => [[(c : ℚ)]]
def p3OfIP1 (p : List ℤ) : Poly3 := [p.map fun (c : ℤ) => [(c : ℚ)]]
def p3OfIP2 (p : List ℤ) : Poly3 := [[p.map fun (c : ℤ) => (c : ℚ)]]

private theorem p3ev_IP0 (z : Fin 3 → ℝ) : ∀ p : List ℤ, p3ev z (p3OfIP0 p) = IPoly.ev p (z 0)
  | [] => rfl
  | a :: p => by
    have ih := p3ev_IP0 z p
    simp only [p3OfIP0, List.map_cons, p3ev, p2ev, p1ev, Rat.cast_intCast, mul_zero, add_zero,
      IPoly.ev] at ih ⊢
    rw [ih]

private theorem p3ev_IP1 (z : Fin 3 → ℝ) (p : List ℤ) : p3ev z (p3OfIP1 p) = IPoly.ev p (z 1) := by
  have h : ∀ q : List ℤ,
      p2ev (z 1) (z 2) (q.map fun (c : ℤ) => [(c : ℚ)]) = IPoly.ev q (z 1) := fun q => by
    induction q with
    | nil => rfl
    | cons a q ih =>
      simp only [List.map_cons, p2ev, p1ev, Rat.cast_intCast, mul_zero, add_zero, IPoly.ev]
      rw [ih]
  simp only [p3OfIP1, p3ev, h, mul_zero, add_zero]

private theorem p3ev_IP2 (z : Fin 3 → ℝ) (p : List ℤ) : p3ev z (p3OfIP2 p) = IPoly.ev p (z 2) := by
  have h : ∀ q : List ℤ, p1ev (z 2) (q.map fun (c : ℤ) => (c : ℚ)) = IPoly.ev q (z 2) := fun q => by
    induction q with
    | nil => rfl
    | cons a q ih =>
      simp only [List.map_cons, p1ev, Rat.cast_intCast, IPoly.ev]
      rw [ih]
  simp only [p3OfIP2, p3ev, p2ev, h, mul_zero, add_zero]

def p3OfTerms : List Term → Poly3
  | [] => []
  | t :: ts => p3add (p3smul (t.1 : ℚ) (p3mul (p3OfIP0 t.2.1) (p3mul (p3OfIP1 t.2.2.1)
      (p3OfIP2 t.2.2.2)))) (p3OfTerms ts)

theorem p3ev_ofTerms (z : Fin 3 → ℝ) : ∀ ts : List Term, p3ev z (p3OfTerms ts) = Terms.ev ts z
  | [] => by simp [p3OfTerms, p3ev, Terms.ev]
  | t :: ts => by
    simp only [p3OfTerms, p3ev_add, p3ev_smul, p3ev_mul, p3ev_IP0, p3ev_IP1, p3ev_IP2,
      p3ev_ofTerms z ts, Terms.ev, List.map_cons, List.sum_cons, Term.ev, Fin.prod_univ_three,
      Term.fac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    push_cast; ring

/-- The Gram determinant `1 + 2 x0 x1 x2 - x0^2 - x1^2 - x2^2` as a `QE`. -/
def gramQE (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (J : Finset (Fin 3)) : QE :=
  let x0 := chartX hA b w F J 0
  let x1 := chartX hA b w F J 1
  let x2 := chartX hA b w F J 2
  .add (.add (.q 1) (.mul (.q 2) (.mul x0 (.mul x1 x2))))
    (.mul (.q (-1)) (.add (.mul x0 x0) (.add (.mul x1 x1) (.mul x2 x2))))

/-- Decidable check that `Terms.ev G z = E_G * Charts.gram (chartX ... z)` with `0 < E_G`. -/
def gramTermsOK (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (J : Finset (Fin 3)) (E_G : ℕ) (G : List Term) : Bool :=
  decide (0 < E_G) &&
    p3Zero (p3add (p3OfTerms G) (p3smul (-(E_G : ℚ)) (p3OfQE (gramQE hA b w F J))))

theorem gram_nonneg_of_OK (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (F : Fin 3 → Option Bool)
    (J : Finset (Fin 3)) (E_G : ℕ) (G : List Term)
    (hOK : gramTermsOK hA b w F J E_G G = true) (z : Fin 3 → ℝ)
    (hg : 0 ≤ Charts.gram (fun e => (chartX hA b w F J e).ev z)) :
    0 ≤ Terms.ev G z := by
  simp only [gramTermsOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  have hz := p3ev_zero z _ hOK.2
  rw [p3ev_add, p3ev_ofTerms, p3ev_smul, p3ev_ofQE] at hz
  have hge : (gramQE hA b w F J).ev z = Charts.gram (fun e => (chartX hA b w F J e).ev z) := by
    simp [gramQE, Charts.gram, TripleEx.QE.ev]; ring
  rw [hge] at hz
  have hE : (0 : ℝ) < (E_G : ℝ) := by exact_mod_cast hOK.1
  have hmul : 0 ≤ (E_G : ℝ) * Charts.gram (fun e => (chartX hA b w F J e).ev z) :=
    mul_nonneg hE.le hg
  push_cast at hz
  linarith

/-! ## Single-step `ChartOK` closure theorem -/

/-- **Master chart-closure theorem:** closes `ChartOK` on a canonical chart `(F, J)` from
kernel-checked `FastFEx` certificate data and exact `ev_chartFEx` + `gramTermsOK` checks. -/
theorem chartOK_of_FEx {c : ℕ} {ι : Type} [Fintype ι]
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι) (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (hJ : J.card = Charts.nfree F)
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ} (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (hFExOK : chartFExOK P FT t L F J = true)
    {cfg : Cfg} (hc : cfg.Good) {ks : List ℕ} {Fb kp x y kg FG : ℕ}
    (hb : bindFEx cfg P i2 (chartFEx P FT t L F J) ks Fb kp x = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term}
    (hGOK : let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
            gramTermsOK (fun k => ubar (vt k)) (fun k => bQ (vt (ends k).1) (vt (ends k).2))
              (wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
                (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)) F J E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ChartOK ![(ubar t.1 : ℝ), (ubar t.2.1 : ℝ), (ubar t.2.2 : ℝ)]
      ![(bQ t.1 t.2.1 : ℝ), (bQ t.1 t.2.2 : ℝ), (bQ t.2.1 t.2.2 : ℝ)]
      (triW (wQ t.1 t.2.1 : ℝ) (wQ t.2.1 t.1 : ℝ) (wQ t.1 t.2.2 : ℝ) (wQ t.2.2 t.1 : ℝ)
        (wQ t.2.1 t.2.2 : ℝ) (wQ t.2.2 t.2.1 : ℝ))
      (L : ℝ) (rowT S T.fd T.md t) F J := by
  set vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  set hA : Fin 3 → ℚ := fun k => ubar (vt k)
  set b : Fin 3 → ℚ := fun k => bQ (vt (ends k).1) (vt (ends k).2)
  set w : Fin 3 → Fin 3 → ℚ :=
    wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
      (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)
  have key := chartOK_of_cube hA b w (L : ℝ) (rowT S T.fd T.md t) F J hJ fun z hz hg => by
    have hGz := gram_nonneg_of_OK hA b w F J E_G G hGOK z hg
    have hpos := sound_FEx hc hP hb hx hy hG hbG tr hchk z hz hGz
    rw [ev_chartFEx P i2 hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F J hFExOK z] at hpos
    linarith
  simpa only [hA, b, w, vt, ends, wrow, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using key

/-- Evaluation corollary for `chartFExPieces`. -/
theorem ev_chartFExPieces {c : ℕ} {ι : Type} [Fintype ι] (P : List ℕ) (i2 : ℕ)
    (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3))
    (hOK : chartFExOK P FT t L F J = true) (z : Fin 3 → ℝ) :
    let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
    let hA : Fin 3 → ℚ := fun k => ubar (vt k)
    let b : Fin 3 → ℚ := fun k => bQ (vt (ends k).1) (vt (ends k).2)
    let w : Fin 3 → Fin 3 → ℚ :=
      wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
        (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)
    ((chartFExPieces P FT t L F J).map fun e => (e.toEx P i2).ev P z).sum =
      (L : ℝ) - rowT S T.fd T.md t
        ((chartX hA b w F J 0).ev z) ((chartX hA b w F J 1).ev z) ((chartX hA b w F J 2).ev z)
        ((chartU hA F 0).ev z) ((chartU hA F 1).ev z) ((chartU hA F 2).ev z) := by
  dsimp only
  rw [← ev_sumFEx P i2 z (chartFExPieces P FT t L F J)]
  exact ev_chartFEx P i2 hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F J hOK z

/-- **Piece-split master chart-closure theorem:** closes `ChartOK` on a canonical chart `(F, J)`
by certifying each piece of `chartFExPieces` at its own native degree grid via
`sound_FEx_elev_pieces`. -/
theorem chartOK_of_FEx_pieces {c : ℕ} {ι : Type} [Fintype ι]
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι) (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (hJ : J.card = Charts.nfree F)
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ} (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (hFExOK : chartFExOK P FT t L F J = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = chartFExPieces P FT t L F J)
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (helev : elevSumOK cfg extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term}
    (hGOK : let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
            gramTermsOK (fun k => ubar (vt k)) (fun k => bQ (vt (ends k).1) (vt (ends k).2))
              (wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
                (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)) F J E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ChartOK ![(ubar t.1 : ℝ), (ubar t.2.1 : ℝ), (ubar t.2.2 : ℝ)]
      ![(bQ t.1 t.2.1 : ℝ), (bQ t.1 t.2.2 : ℝ), (bQ t.2.1 t.2.2 : ℝ)]
      (triW (wQ t.1 t.2.1 : ℝ) (wQ t.2.1 t.1 : ℝ) (wQ t.1 t.2.2 : ℝ) (wQ t.2.2 t.1 : ℝ)
        (wQ t.2.1 t.2.2 : ℝ) (wQ t.2.2 t.2.1 : ℝ))
      (L : ℝ) (rowT S T.fd T.md t) F J := by
  set vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  set hA : Fin 3 → ℚ := fun k => ubar (vt k)
  set b : Fin 3 → ℚ := fun k => bQ (vt (ends k).1) (vt (ends k).2)
  set w : Fin 3 → Fin 3 → ℚ :=
    wrow (wQ t.1 t.2.1) (wQ t.2.1 t.1) (wQ t.1 t.2.2) (wQ t.2.2 t.1)
      (wQ t.2.1 t.2.2) (wQ t.2.2 t.2.1)
  have key := chartOK_of_cube hA b w (L : ℝ) (rowT S T.fd T.md t) F J hJ fun z hz hg => by
    have hGz := gram_nonneg_of_OK hA b w F J E_G G hGOK z hg
    have hpos := sound_FEx_elev_pieces hc hP ps hp hqB helev hx hy hG hbG tr hchk z hz hGz
    have heq : (ps.map fun q => (q.1.toEx P i2).ev P z).sum =
        ((chartFExPieces P FT t L F J).map fun e => (e.toEx P i2).ev P z).sum := by
      rw [← hps, List.map_map]; rfl
    rw [heq,
      ev_chartFExPieces P i2 hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F J hFExOK z] at hpos
    linarith
  simpa only [hA, b, w, vt, ends, wrow, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using key

/-! ## Splitting the `g3` pieces by Legendre index

A `g3` piece sums over the Legendre index `k`; the matrices of `k` outside `[lo, hi)` can be
replaced by `[]` (no terms) and the two halves bound as separate pieces, each with fewer terms
and (for low `k`) a smaller degree grid. -/

/-- The block list with the matrices of index outside `[lo, hi)` emptied. -/
def g3Mask (lo hi : ℕ) (Ms : List (List (List ℤ))) : List (List (List ℤ)) :=
  (List.range Ms.length).map fun k => if lo ≤ k ∧ k < hi then Ms.getD k [] else []

theorem g3Mask_length (lo hi : ℕ) (Ms : List (List (List ℤ))) :
    (g3Mask lo hi Ms).length = Ms.length := by simp [g3Mask]

theorem g3Mask_getD (lo hi : ℕ) (Ms : List (List (List ℤ))) {k : ℕ} (hk : k < Ms.length) :
    (g3Mask lo hi Ms).getD k [] = if lo ≤ k ∧ k < hi then Ms.getD k [] else [] := by
  simp [g3Mask, List.getD_eq_getElem?_getD, hk]

theorem ev_g3Ex_split (P : List ℕ) (i2 : ℕ) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (z' : Fin 3 → ℝ) (x y z : Ex) (Ms : List (List (List ℤ))) (hnr : Ms.length ≤ 19) (m : ℕ) :
    (g3Ex P i2 x y z Ms).ev P z' =
      (g3Ex P i2 x y z (g3Mask 0 m Ms)).ev P z' + (g3Ex P i2 x y z (g3Mask m 1000 Ms)).ev P z' := by
  rw [ev_g3Ex P i2 hi2 hilen z' x y z Ms hnr,
    ev_g3Ex P i2 hi2 hilen z' x y z _ (by rw [g3Mask_length]; exact hnr),
    ev_g3Ex P i2 hi2 hilen z' x y z _ (by rw [g3Mask_length]; exact hnr),
    g3Mask_length, g3Mask_length, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [g3Mask_getD _ _ _ hk, g3Mask_getD _ _ _ hk]
  have h15 : k < 1000 := by omega
  by_cases hkm : k < m
  · simp [hkm, show ¬ m ≤ k by omega]
  · simp [hkm, show m ≤ k by omega, h15]

/-- Whether the `g3` of a piece of the form `c • (u * g3 …)` or `c • g3 …` has at most 19
blocks (the range of `ev_g3Ex`). -/
def g3ok : FEx → Bool
  | .smul _ (.mul _ (.g3 _ _ _ Ms)) => decide (Ms.length ≤ 19)
  | .smul _ (.g3 _ _ _ Ms) => decide (Ms.length ≤ 19)
  | _ => true

/-- Whether a split at `m` leaves both halves with a block. -/
def g3Both (m : ℕ) (Ms : List (List (List ℤ))) : Bool :=
  !((g3Mask 0 m Ms).all (·.isEmpty)) && !((g3Mask m 1000 Ms).all (·.isEmpty))

/-- Split a piece `c • (u * g3 …)` or `c • g3 …` at the Legendre index `m` (when both halves
keep a block). -/
def splitAt (m : ℕ) : FEx → List FEx
  | .smul c (.mul u (.g3 x y z Ms)) =>
    if g3Both m Ms then
      [.smul c (.mul u (.g3 x y z (g3Mask 0 m Ms))), .smul c (.mul u (.g3 x y z (g3Mask m 1000 Ms)))]
    else [.smul c (.mul u (.g3 x y z Ms))]
  | .smul c (.g3 x y z Ms) =>
    if g3Both m Ms then [.smul c (.g3 x y z (g3Mask 0 m Ms)), .smul c (.g3 x y z (g3Mask m 1000 Ms))]
    else [.smul c (.g3 x y z Ms)]
  | e => [e]

theorem ev_splitAt (P : List ℕ) (i2 : ℕ) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (z : Fin 3 → ℝ) (m : ℕ) (e : FEx) (h : g3ok e = true) :
    ((splitAt m e).map fun f => (f.toEx P i2).ev P z).sum = (e.toEx P i2).ev P z := by
  unfold splitAt
  split
  · rename_i c u x y z' Ms
    simp only [g3ok, decide_eq_true_eq] at h
    split_ifs
    pick_goal 2
    · simp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ev_FEx_smul,
      ev_FEx_mul]
    simp only [FEx.toEx]
    rw [ev_g3Ex_split P i2 hi2 hilen z _ _ _ Ms h m]
    ring
  · rename_i c x y z' Ms
    simp only [g3ok, decide_eq_true_eq] at h
    split_ifs
    pick_goal 2
    · simp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ev_FEx_smul]
    simp only [FEx.toEx]
    rw [ev_g3Ex_split P i2 hi2 hilen z _ _ _ Ms h m]
    ring
  · simp

theorem g3ok_splitAt (m : ℕ) (e : FEx) (h : g3ok e = true) : ∀ f ∈ splitAt m e, g3ok f = true := by
  intro f hf
  unfold splitAt at hf
  split at hf
  · simp only [g3ok, decide_eq_true_eq] at h
    split_ifs at hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [g3ok, g3Mask_length, h]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]; simp [g3ok, h]
  · simp only [g3ok, decide_eq_true_eq] at h
    split_ifs at hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [g3ok, g3Mask_length, h]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]; simp [g3ok, h]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rw [hf]; exact h

/-- Split every `g3` piece of the list at each index of `ms` in turn. -/
def splitAll (ms : List ℕ) (l : List FEx) : List FEx :=
  ms.foldl (fun l m => l.flatMap (splitAt m)) l

theorem ev_splitAll (P : List ℕ) (i2 : ℕ) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (z : Fin 3 → ℝ) : ∀ (ms : List ℕ) (l : List FEx), l.all g3ok = true →
    ((splitAll ms l).map fun f => (f.toEx P i2).ev P z).sum =
      (l.map fun f => (f.toEx P i2).ev P z).sum
  | [], l, _ => rfl
  | m :: ms, l, h => by
    rw [List.all_eq_true] at h
    have h1 : (l.flatMap (splitAt m)).all g3ok = true := by
      rw [List.all_eq_true]
      intro f hf
      obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
      exact g3ok_splitAt m e (h e he) f hfe
    have := ev_splitAll P i2 hi2 hilen z ms (l.flatMap (splitAt m)) h1
    simp only [splitAll, List.foldl_cons] at this ⊢
    rw [this, List.map_flatMap]
    clear this h1
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons]
      rw [ev_splitAt P i2 hi2 hilen z m e (h e (by simp)),
        ih (fun x hx => h x (by simp [hx]))]

end D4Packing.CasePairs.T2a.W19.FExBridge
