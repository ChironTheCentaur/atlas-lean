/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.KroneckerPack
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassACheck
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Field

/-!
# A kernel check of weak diagonal dominance of `A − 4^(-P) L Lᵗ`

`A = Â/Δ` with `Â` read from packed rows and `L` from packed columns (`KPack`). Row `i` of
`L Lᵗ` is read off the digits of `∑ₖ L_{ik} colₖ`, one big multiplication per column.
-/

@[expose] public section

open Finset

namespace SpherePackingDimensionFour.Capture.KPack

/-- `∑_{k<n} f k`, by recursion (for the kernel). -/
def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumTo f n + f n

lemma sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

/-- `∑ₖ L_{ik} (colₖ − offset)` over the packed columns `V`. -/
def xrow (s off i : ℕ) : List ℕ → ℤ
  | [] => 0
  | v :: vs => digZ s i v * ((v : ℤ) - off) + xrow s off i vs

lemma xrow_eq (s off i : ℕ) (V : List ℕ) :
    xrow s off i V =
      ∑ k ∈ range V.length, digZ s i (V.getD k 0) * ((V.getD k 0 : ℤ) - off) := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    rw [xrow, ih, List.length_cons, sum_range_succ']
    simp [add_comm]

/-- The data of a dominance check. -/
structure DDData where
  /-- Digit width. -/
  s : ℕ
  /-- Dimension. -/
  n : ℕ
  /-- `κ = 4^(-P)`. -/
  P : ℕ
  /-- Denominator of `A`. -/
  den : ℕ
  /-- Bound on the entries of `L`. -/
  bL : ℕ
  /-- The offset `offs s n`, stored (checked by `globOK`). -/
  off : ℕ
  /-- The rows of `Â = den · A`, packed. -/
  R : List ℕ
  /-- The columns of `L`, packed. -/
  V : List ℕ

variable (d : DDData)

/-- `Â_{ij}`. -/
def DDData.Az (i j : ℕ) : ℤ := digZ d.s j (d.R.getD i 0)

/-- `L_{jk}`. -/
def DDData.Lz (j k : ℕ) : ℤ := digZ d.s j (d.V.getD k 0)

/-- The entries `(L Lᵗ)_{ij}`, read off the digits of the packed row `∑ₖ L_{ik} colₖ`. -/
def DDData.bz (X : ℤ) (j : ℕ) : ℤ := digZ d.s j (X + d.off).toNat

/-- The dominance test of row `i`, given the packed row `X` of `L Lᵗ`. -/
def DDData.rowTest (i : ℕ) (X : ℤ) : Bool :=
  decide (sumTo (fun j => if j = i then 0 else
      |4 ^ d.P * d.Az i j - (d.den : ℤ) * d.bz X j|) d.n ≤
    4 ^ d.P * d.Az i i - (d.den : ℤ) * d.bz X i)

/-- The dominance check of row `i`. -/
def DDData.rowOK (i : ℕ) : Bool := d.rowTest i (xrow d.s d.off i d.V)

/-- The digits of every column are at most `bL` in absolute value, and the columns fit. -/
def DDData.colOK (k : ℕ) : Bool :=
  decide (d.V.getD k 0 < 2 ^ (d.s * d.n)) &&
    decide (sumTo (fun j => if |digZ d.s j (d.V.getD k 0)| ≤ d.bL then 0 else 1) d.n = 0)

/-- The global conditions. -/
def DDData.globOK : Bool :=
  decide (0 < d.s) && decide (d.V.length = d.n) && decide (0 < d.den) &&
    decide (d.n * d.bL ^ 2 < 2 ^ (d.s - 1)) && decide (d.off = offs d.s d.n)

lemma DDData.col_bound (k : ℕ) (hk : d.colOK k = true) (j : ℕ) (hj : j < d.n) :
    |d.Lz j k| ≤ d.bL := by
  simp only [DDData.colOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  have h := hk.2
  rw [sumTo_eq] at h
  have hnn : ∀ i ∈ range d.n, (0 : ℤ) ≤ if |digZ d.s i (d.V.getD k 0)| ≤ d.bL then 0 else 1 :=
    fun i _ => by split_ifs <;> norm_num
  have := (sum_eq_zero_iff_of_nonneg hnn).1 h j (mem_range.2 hj)
  unfold DDData.Lz
  split_ifs at this with hh
  · exact hh
  · exact absurd this one_ne_zero

lemma DDData.col_eq (k : ℕ) (hk : d.colOK k = true) :
    ((d.V.getD k 0 : ℕ) : ℤ) - offs d.s d.n = ∑ j ∈ range d.n, d.Lz j k * 2 ^ (d.s * j) := by
  simp only [DDData.colOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  rw [eq_sum_digN d.s d.n _ hk.1, offs_eq]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [DDData.Lz, digZ]
  ring

/-- **Soundness of the packed product.** -/
lemma DDData.bz_eq (hg : d.globOK = true) (hc : ∀ k < d.n, d.colOK k = true) (i : ℕ)
    (hi : i < d.n) (j : ℕ) (hj : j < d.n) :
    d.bz (xrow d.s d.off i d.V) j = ∑ k ∈ range d.n, d.Lz i k * d.Lz j k := by
  simp only [DDData.globOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hs, hlen⟩, hden⟩, hbnd⟩, hoff⟩ := hg
  set c : ℕ → ℤ := fun j => ∑ k ∈ range d.n, d.Lz i k * d.Lz j k with hcdef
  have hX : xrow d.s d.off i d.V = ∑ j ∈ range d.n, c j * 2 ^ (d.s * j) := by
    rw [xrow_eq, hlen]
    rw [hoff]
    have : ∀ k ∈ range d.n, digZ d.s i (d.V.getD k 0) * ((d.V.getD k 0 : ℤ) - offs d.s d.n) =
        ∑ j ∈ range d.n, d.Lz i k * d.Lz j k * 2 ^ (d.s * j) := fun k hk => by
      rw [d.col_eq k (hc k (mem_range.1 hk)), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [DDData.Lz]; ring
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hcdef, sum_mul]
  have hcb : ∀ j < d.n, -2 ^ (d.s - 1) ≤ c j ∧ c j < 2 ^ (d.s - 1) := by
    intro j hj
    have hb : |c j| ≤ d.n * d.bL ^ 2 := by
      calc |c j| ≤ ∑ k ∈ range d.n, |d.Lz i k * d.Lz j k| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range d.n, ((d.bL : ℤ) * d.bL) := by
          refine sum_le_sum fun k hk => ?_
          rw [abs_mul]
          exact mul_le_mul (d.col_bound k (hc k (mem_range.1 hk)) i hi)
            (d.col_bound k (hc k (mem_range.1 hk)) j hj) (abs_nonneg _) (by positivity)
        _ = d.n * d.bL ^ 2 := by simp [sq]
    have : ((d.n * d.bL ^ 2 : ℕ) : ℤ) < 2 ^ (d.s - 1) := by exact_mod_cast hbnd
    push_cast at this
    constructor <;> [linarith [neg_abs_le (c j)]; linarith [le_abs_self (c j)]]
  have hnn : 0 ≤ xrow d.s d.off i d.V + (d.off : ℤ) := by
    rw [hX, hoff, offs_eq]; push_cast; rw [← sum_add_distrib]
    refine sum_nonneg fun j hj => ?_
    have := (hcb j (mem_range.1 hj)).1
    have : (0 : ℤ) ≤ (c j + 2 ^ (d.s - 1)) * 2 ^ (d.s * j) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  unfold DDData.bz
  apply digZ_pack d.s d.n hs c hcb j hj
  rw [Int.toNat_of_nonneg hnn, hX, hoff]

/-- The matrix `A = Â/den` on `Fin n`. -/
def DDData.Am : Matrix (Fin d.n) (Fin d.n) ℚ := fun i j => (d.Az i j : ℚ) / d.den

/-- The matrix `L` on `Fin n`. -/
def DDData.Lm : Matrix (Fin d.n) (Fin d.n) ℤ := fun j k => d.Lz j k

lemma DDData.entry (hg : d.globOK = true) (hc : ∀ k < d.n, d.colOK k = true) (i j : Fin d.n) :
    (d.Am - (4 : ℚ) ^ (-(d.P : ℤ)) •
      (d.Lm.map (Int.cast : ℤ → ℚ) * (d.Lm.map (Int.cast : ℤ → ℚ)).transpose)) i j =
    ((4 ^ d.P * d.Az i j - (d.den : ℤ) * d.bz (xrow d.s d.off i d.V) j : ℤ) : ℚ) /
      ((d.den : ℚ) * 4 ^ d.P) := by
  have hden : (0 : ℚ) < d.den := by
    simp only [DDData.globOK, Bool.and_eq_true, decide_eq_true_eq] at hg; exact_mod_cast hg.1.1.2
  rw [d.bz_eq hg hc i i.2 j j.2]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, DDData.Am, DDData.Lm, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((d.Lz i k : ℤ) : ℚ) * (d.Lz j k : ℚ)) d.n]
  push_cast
  rw [zpow_neg, zpow_natCast]
  field_simp

/-- **Soundness of the dominance check.** -/
theorem DDData.dom (hg : d.globOK = true) (hc : ∀ k < d.n, d.colOK k = true)
    (hr : ∀ i < d.n, d.rowOK i = true) (i : Fin d.n) :
    offAbs (d.Am - (4 : ℚ) ^ (-(d.P : ℤ)) •
      (d.Lm.map (Int.cast : ℤ → ℚ) * (d.Lm.map (Int.cast : ℤ → ℚ)).transpose)) i ≤
    (d.Am - (4 : ℚ) ^ (-(d.P : ℤ)) •
      (d.Lm.map (Int.cast : ℤ → ℚ) * (d.Lm.map (Int.cast : ℤ → ℚ)).transpose)) i i := by
  have hden : (0 : ℚ) < (d.den : ℚ) * 4 ^ d.P := by
    simp only [DDData.globOK, Bool.and_eq_true, decide_eq_true_eq] at hg
    have : (0 : ℚ) < d.den := by exact_mod_cast hg.1.1.2
    positivity
  set e : ℕ → ℤ := fun j => 4 ^ d.P * d.Az i j - (d.den : ℤ) * d.bz (xrow d.s d.off i d.V) j
  have hrow := hr i i.2
  simp only [DDData.rowOK, DDData.rowTest, decide_eq_true_eq, sumTo_eq] at hrow
  unfold offAbs
  simp only [d.entry hg hc]
  have h1 : ∑ j : Fin d.n, (if j = i then (0 : ℚ) else
      |((e j : ℤ) : ℚ) / ((d.den : ℚ) * 4 ^ d.P)|) =
      (((∑ j ∈ range d.n, if j = (i : ℕ) then 0 else |e j| : ℤ)) : ℚ) /
        ((d.den : ℚ) * 4 ^ d.P) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j = (i : ℕ) then 0 else |e j|) d.n]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.val_inj]
    split_ifs
    · simp
    · rw [abs_div, abs_of_pos hden]
  rw [h1]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hrow) hden.le

end SpherePackingDimensionFour.Capture.KPack
