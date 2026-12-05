/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Kesten's theorem on intervals of bounded remainder

This file proves Kesten's length criterion for intervals of bounded remainder (the Erdős–Szüsz
conjecture, Kesten 1966) using Karl Petersen's (1973) Fourier-analytic / cohomological proof on
`AddCircle (1 : ℝ)`.

## Main result

* `kesten_bounded_remainder_interval_length`: if `α` is irrational, `0 ≤ u < v ≤ 1`, and the
  discrepancy `|#{1 ≤ m ≤ n : {α m} ∈ [u, v)} - n (v - u)|` is uniformly bounded in `n`, then
  `v - u = k * α + j` for some integers `k` and `j`.

## Proof outline (Petersen 1973)

1. Define the centered indicator `f := AddCircle.liftIco 1 0 (1_{[u, v)} - (v - u))` and its
   Birkhoff sums `S n t := ∑ m ∈ Icc 1 n, f (t + m α)` on `AddCircle (1 : ℝ)`.
2. The discrepancy bound gives `‖S n 0‖ ≤ C`, hence `‖S n (k α)‖ ≤ 2 C` for all `k, n : ℕ`.
   By right-density of `{k α}` (pigeonhole) and right-continuity of `[u, v)`, for each `t` and `n`
   there exists `k ≥ 1` with `S n t = S n (k α)` identically, so `‖S n t‖ ≤ 2 C` everywhere.
3. By Parseval on `S n` and averaging `‖z ^ n - 1‖ ^ 2 = 2 - 2 Re (z ^ n)` over `0 ≤ n < N`,
   the sequence `c r := fourierCoeff f r / (fourier r α - 1)` (`r ≠ 0`, `c 0 = 0`) lies in
   `ℓ²(ℤ, ℂ)`. Its inverse Fourier transform `g ∈ L²(AddCircle 1)` satisfies the coboundary
   equation `g (t + α) - g t = f t` almost everywhere.
4. Setting `h t := exp (2 π i Re (g t))` gives a unit-modulus `L²` function satisfying
   `h (t + α) = exp (-2 π i (v - u)) * h t` almost everywhere. Since `‖h‖₂ = 1 ≠ 0`, some Fourier
   coefficient `fourierCoeff h k` is nonzero, forcing `exp (2 π i k α) = exp (-2 π i (v - u))`
   and therefore `v - u = (-k) * α + j` for some `j : ℤ`.
-/

namespace MathlibExt.NumberTheory.KestenBoundedRemainder

open scoped Real
open MeasureTheory AddCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Step 1: Pigeonhole right-density of `{k * α}` for irrational `α` -/

private lemma fract_mul_ne_of_irrational {α : ℝ} (hα : Irrational α) {i j : ℕ} (hij : i ≠ j) :
    Int.fract ((i : ℝ) * α) ≠ Int.fract ((j : ℝ) * α) := by
  intro heq
  have hdiff : ((i : ℤ) - (j : ℤ) : ℝ) * α = ((⌊(i : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋ : ℤ) : ℝ) := by
    have hi := Int.fract_add_floor ((i : ℝ) * α)
    have hj := Int.fract_add_floor ((j : ℝ) * α)
    push_cast
    linarith
  have hne : ((i : ℤ) - (j : ℤ) : ℚ) ≠ 0 := by
    intro h0
    apply hij
    have : (i : ℤ) = (j : ℤ) := sub_eq_zero.mp (by exact_mod_cast h0)
    exact_mod_cast this
  apply hα
  refine ⟨((⌊(i : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋ : ℤ) : ℚ) / ((i : ℤ) - (j : ℤ) : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast]
  have hne' : ((i : ℤ) - (j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
  exact (div_eq_iff hne').mpr (by simpa [mul_comm] using hdiff.symm)

private lemma exists_fract_mul_mem_Ioo {α : ℝ} (hα : Irrational α)
    {x δ : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ Int.fract ((k : ℝ) * α) ∈ Set.Ioo x (x + δ) := by
  set ε : ℝ := min δ (1 - x)
  have hε : 0 < ε := lt_min hδ (sub_pos.mpr hx1)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    linarith
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinvN : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_real]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  let y : ℕ → ℝ := fun i => Int.fract ((i : ℝ) * α)
  let bucket : ℕ → ℕ := fun i => ⌊(N : ℝ) * y i⌋₊
  have hmaps : Set.MapsTo bucket ↑(Finset.range (N + 1)) ↑(Finset.range N) := by
    intro i _
    simp only [Finset.mem_coe, Finset.mem_range]
    rw [Nat.floor_lt (mul_nonneg hN_real.le (Int.fract_nonneg _))]
    have hy1 : y i < 1 := Int.fract_lt_one _
    nlinarith
  have hcard : (Finset.range N).card < (Finset.range (N + 1)).card := by simp
  obtain ⟨a, ha, b, hb, hab, hbucket⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hdist : |y a - y b| < 1 / (N : ℝ) := by
    have h1 : (bucket a : ℝ) ≤ (N : ℝ) * y a :=
      Nat.floor_le (mul_nonneg hN_real.le (Int.fract_nonneg _))
    have h2 : (N : ℝ) * y a < (bucket a : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (bucket b : ℝ) ≤ (N : ℝ) * y b :=
      Nat.floor_le (mul_nonneg hN_real.le (Int.fract_nonneg _))
    have h4 : (N : ℝ) * y b < (bucket b : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hbucket] at h1 h2
    rw [abs_lt]
    constructor
    · have : -(1 : ℝ) < (N : ℝ) * (y a - y b) := by linarith
      have hdiv := (div_lt_iff₀ hN_real).mpr (by linarith : -(1 : ℝ) < (y a - y b) * (N : ℝ))
      rw [neg_div] at hdiv
      exact hdiv
    · have : (N : ℝ) * (y a - y b) < 1 := by linarith
      exact (lt_div_iff₀ hN_real).mpr (by linarith)
  -- Order the pair as `i₁ < i₂` so `d := i₂ - i₁ > 0`.
  have hpair : ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ |y i₂ - y i₁| < ε := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a, b, hlt, ?_⟩
      rw [abs_sub_comm]
      exact lt_trans hdist hinvN
    · exact ⟨b, a, hgt, lt_trans hdist hinvN⟩
  obtain ⟨i₁, i₂, hi12, hdiff_lt⟩ := hpair
  set d : ℕ := i₂ - i₁
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hi12
  have hne : y i₁ ≠ y i₂ := fract_mul_ne_of_irrational hα (ne_of_lt hi12)
  have hd_cast : (d : ℝ) * α = (y i₂ - y i₁) + ((⌊(i₂ : ℝ) * α⌋ - ⌊(i₁ : ℝ) * α⌋ : ℤ) : ℝ) := by
    have h1 := Int.fract_add_floor ((i₁ : ℝ) * α)
    have h2 := Int.fract_add_floor ((i₂ : ℝ) * α)
    have hd_r : (d : ℝ) = (i₂ : ℝ) - (i₁ : ℝ) := Nat.cast_sub hi12.le
    rw [hd_r]
    push_cast
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Positive small step `s = y i₂ - y i₁ ∈ (0, ε)`
    set s : ℝ := y i₂ - y i₁
    have hs_pos : 0 < s := sub_pos.mpr hlt
    have hs_lt : s < ε := by
      have : |s| = s := abs_of_pos hs_pos
      linarith
    set m : ℕ := ⌊x / s⌋₊ + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hx_lt_ms : x < (m : ℝ) * s := by
      have hfl : x / s < (m : ℝ) := by
        simpa [m] using Nat.lt_floor_add_one (x / s)
      exact (div_lt_iff₀ hs_pos).mp hfl
    have hms_le : (m : ℝ) * s ≤ x + s := by
      have hfl : (⌊x / s⌋₊ : ℝ) ≤ x / s := Nat.floor_le (div_nonneg hx0 hs_pos.le)
      have hm_r : (m : ℝ) = (⌊x / s⌋₊ : ℝ) + 1 := by simp [m]
      rw [hm_r, add_mul, one_mul]
      have : (⌊x / s⌋₊ : ℝ) * s ≤ x := (le_div_iff₀ hs_pos).mp hfl
      linarith
    have hms_lt_one : (m : ℝ) * s < 1 := by
      have hε1 : ε ≤ 1 - x := min_le_right _ _
      linarith
    have hms_lt_xd : (m : ℝ) * s < x + δ := by
      have hεδ : ε ≤ δ := min_le_left _ _
      linarith
    refine ⟨m * d, Nat.mul_pos hm_pos hd_pos, ?_⟩
    have hfract : Int.fract (((m * d : ℕ) : ℝ) * α) = (m : ℝ) * s := by
      have hmul : (((m * d : ℕ) : ℝ) * α) =
          (m : ℝ) * s + ((m : ℤ) * (⌊(i₂ : ℝ) * α⌋ - ⌊(i₁ : ℝ) * α⌋) : ℤ) := by
        rw [Nat.cast_mul, mul_assoc, hd_cast]
        push_cast
        ring
      rw [hmul, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, hms_lt_one⟩]
    rw [hfract]
    exact ⟨hx_lt_ms, hms_lt_xd⟩
  · -- Negative small step `-s` with `s = y i₁ - y i₂ ∈ (0, ε)`
    set s : ℝ := y i₁ - y i₂
    have hs_pos : 0 < s := sub_pos.mpr hgt
    have hs_lt : s < ε := by
      have : |y i₂ - y i₁| = s := by
        rw [abs_sub_comm]
        exact abs_of_pos hs_pos
      linarith
    have hε1 : ε ≤ 1 - x := min_le_right _ _
    have hq_gt_one : 1 < (1 - x) / s := (one_lt_div hs_pos).mpr (lt_of_lt_of_le hs_lt hε1)
    set q : ℝ := (1 - x) / s
    have hceil_ge_two : 2 ≤ ⌈q⌉₊ := by
      by_contra hlt2
      have hle1 : ⌈q⌉₊ ≤ 1 := Nat.le_of_not_lt hlt2
      have : q ≤ (1 : ℝ) := le_trans (Nat.le_ceil q) (by exact_mod_cast hle1)
      linarith
    set m : ℕ := ⌈q⌉₊ - 1
    have hm_pos : 0 < m := by omega
    have hm_add_one : m + 1 = ⌈q⌉₊ := Nat.sub_add_cancel (by omega)
    have hm_lt_q : (m : ℝ) < q := by
      have h1 : m < ⌈q⌉₊ := by omega
      exact (Nat.lt_ceil).mp h1
    have hq_le_m1 : q ≤ (m : ℝ) + 1 := by
      have := Nat.le_ceil q
      rw [← hm_add_one] at this
      exact_mod_cast this
    have hms_lt : (m : ℝ) * s < 1 - x := (lt_div_iff₀ hs_pos).mp hm_lt_q
    have h1mx_le : 1 - x ≤ ((m : ℝ) + 1) * s := (div_le_iff₀ hs_pos).mp hq_le_m1
    have hval_gt_x : x < 1 - (m : ℝ) * s := by linarith
    have hval_lt_one : 1 - (m : ℝ) * s < 1 := by
      have : (0 : ℝ) < (m : ℝ) * s := mul_pos (Nat.cast_pos.mpr hm_pos) hs_pos
      linarith
    have hval_lt_xd : 1 - (m : ℝ) * s < x + δ := by
      have hεδ : ε ≤ δ := min_le_left _ _
      linarith
    refine ⟨m * d, Nat.mul_pos hm_pos hd_pos, ?_⟩
    have hfract : Int.fract (((m * d : ℕ) : ℝ) * α) = 1 - (m : ℝ) * s := by
      have hmul : (((m * d : ℕ) : ℝ) * α) =
          (1 - (m : ℝ) * s) + ((m : ℤ) * (⌊(i₂ : ℝ) * α⌋ - ⌊(i₁ : ℝ) * α⌋) - 1 : ℤ) := by
        rw [Nat.cast_mul, mul_assoc, hd_cast]
        have : y i₂ - y i₁ = -s := by simp [s]
        rw [this]
        push_cast
        ring
      rw [hmul, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, hval_lt_one⟩]
    rw [hfract]
    exact ⟨hval_gt_x, hval_lt_xd⟩

/-! ### Step 2: Centered indicator on `AddCircle 1` and uniform Birkhoff sum bound -/

private noncomputable def f0 (u v : ℝ) (x : ℝ) : ℂ :=
  (if x ∈ Set.Ico u v then (1 : ℂ) else 0) - ((v - u : ℝ) : ℂ)

private noncomputable def fCirc (u v : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIco 1 0 (f0 u v)

private noncomputable def birkhoffSum (α u v : ℝ) (n : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ m ∈ Finset.Icc 1 n, fCirc u v (t + (((m : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))

private lemma fCirc_coe_eq_f0_fract (u v x : ℝ) :
    fCirc u v (x : AddCircle (1 : ℝ)) = f0 u v (Int.fract x) := by
  have hmk : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq]
    refine ⟨-⌊x⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.fract, Int.cast_neg]
    ring
  rw [hmk, fCirc, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]

private lemma f0_measurable (u v : ℝ) : Measurable (f0 u v) :=
  (Measurable.ite measurableSet_Ico measurable_const measurable_const).sub measurable_const

private lemma fCirc_measurable (u v : ℝ) : Measurable (fCirc u v) := by
  have hcomp : fCirc u v = (f0 u v ∘ Subtype.val) ∘ (AddCircle.measurableEquivIco 1 0) := rfl
  rw [hcomp]
  exact ((f0_measurable u v).comp measurable_subtype_coe).comp
    (AddCircle.measurableEquivIco 1 0).measurable

private lemma norm_f0_le {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (x : ℝ) :
    ‖f0 u v x‖ ≤ 2 := by
  unfold f0
  have h1 : ‖(if x ∈ Set.Ico u v then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have h2 : ‖((v - u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr huv)]
    linarith
  calc
    ‖(if x ∈ Set.Ico u v then (1 : ℂ) else 0) - ((v - u : ℝ) : ℂ)‖
        ≤ ‖(if x ∈ Set.Ico u v then (1 : ℂ) else 0)‖ + ‖((v - u : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private lemma norm_fCirc_le {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (t : AddCircle (1 : ℝ)) : ‖fCirc u v t‖ ≤ 2 :=
  norm_f0_le hu huv hv _

private lemma fCirc_memLp {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    MemLp (fCirc u v) 2 haarAddCircle :=
  MemLp.of_bound (fCirc_measurable u v).aestronglyMeasurable 2
    (Filter.Eventually.of_forall (norm_fCirc_le hu huv hv))

private lemma birkhoffSum_zero_norm_le {α u v C : ℝ}
    (hC : ∀ n : ℕ,
      |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v}.ncard : ℝ) -
        n * (v - u)| ≤ C) (n : ℕ) :
    ‖birkhoffSum α u v n 0‖ ≤ C := by
  let S_fin : Finset ℕ := (Finset.Icc 1 n).filter (fun m => Int.fract (α * m) ∈ Set.Ico u v)
  have hset : {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v} = (S_fin : Set ℕ) := by
    ext m
    simp [S_fin, Finset.mem_Icc, and_assoc]
  have hncard :
      {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v}.ncard = S_fin.card := by
    rw [hset, Set.ncard_coe_finset]
  have hsum : birkhoffSum α u v n 0 = (((S_fin.card : ℝ) - (n : ℝ) * (v - u) : ℝ) : ℂ) := by
    unfold birkhoffSum
    simp only [zero_add, fCirc_coe_eq_f0_fract, f0, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    have hcard_sum :
        (∑ m ∈ Finset.Icc 1 n, if Int.fract ((m : ℝ) * α) ∈ Set.Ico u v then (1 : ℂ) else 0) =
          (S_fin.card : ℂ) := by
      simp_rw [mul_comm (_ : ℝ) α]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_sum]
    push_cast
    ring
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, ← hncard]
  exact hC n

private lemma birkhoffSum_mul_eq_sub (α u v : ℝ) (k n : ℕ) :
    birkhoffSum α u v n (((k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
      birkhoffSum α u v (k + n) 0 - birkhoffSum α u v k 0 := by
  unfold birkhoffSum
  have hshift :
      ∀ m : ℕ, (((k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) + (((m : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        ((((k + m : ℕ) : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
    intro m
    rw [← QuotientAddGroup.mk_add]
    congr 1
    push_cast
    ring
  simp_rw [hshift, zero_add]
  have hsplit : Finset.Icc 1 (k + n) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (k + n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (k + n)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_bij (fun m _ => k + m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m₁ _ m₂ _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨j - k, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro m _
    rfl

private lemma birkhoffSum_norm_le_two_mul {α u v C : ℝ} (hα : Irrational α)
    (hC : ∀ n : ℕ,
      |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v}.ncard : ℝ) -
        n * (v - u)| ≤ C) (n : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖birkhoffSum α u v n t‖ ≤ 2 * C := by
  set x : ℝ := (AddCircle.equivIco 1 0 t : ℝ)
  have hx_mem : x ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 t).property
  have hx0 : 0 ≤ x := hx_mem.1
  have hx1 : x < 1 := by simpa using hx_mem.2
  have htx : (x : AddCircle (1 : ℝ)) = t := AddCircle.coe_equivIco
  let tm : ℕ → ℝ := fun m => Int.fract (x + (m : ℝ) * α)
  let gap : ℕ → ℝ := fun m =>
    min (1 - tm m) (min (if tm m < u then u - tm m else 1) (if tm m < v then v - tm m else 1))
  have hgap_pos : ∀ m, 0 < gap m := by
    intro m
    dsimp [gap]
    refine lt_min (sub_pos.mpr (Int.fract_lt_one _)) (lt_min ?_ ?_)
    · split_ifs with h
      · exact sub_pos.mpr h
      · exact zero_lt_one
    · split_ifs with h
      · exact sub_pos.mpr h
      · exact zero_lt_one
  let gaps : Finset ℝ := insert (1 - x) ((Finset.Icc 1 n).image gap)
  have hgaps_ne : gaps.Nonempty := Finset.insert_nonempty _ _
  set δ : ℝ := gaps.min' hgaps_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact sub_pos.mpr hx1
    · rcases Finset.mem_image.mp hg' with ⟨m, _, rfl⟩
      exact hgap_pos m
  obtain ⟨k, _, hy_mem⟩ := exists_fract_mul_mem_Ioo hα hx0 hx1 hδ_pos
  set y : ℝ := Int.fract ((k : ℝ) * α)
  have hxy_pos : 0 < y - x := sub_pos.mpr hy_mem.1
  have hxy_lt_δ : y - x < δ := by linarith [hy_mem.2]
  have heq_sum : birkhoffSum α u v n t =
      birkhoffSum α u v n (((k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
    have hk_eq : (((k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq]
      refine ⟨-⌊(k : ℝ) * α⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one, y, Int.fract, Int.cast_neg]
      ring
    rw [← htx, hk_eq]
    unfold birkhoffSum
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
      fCirc_coe_eq_f0_fract, fCirc_coe_eq_f0_fract]
    have hδ_le_gap : δ ≤ gap m :=
      Finset.min'_le gaps (gap m) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap hm))
    have hxy_lt_gap : y - x < gap m := lt_of_lt_of_le hxy_lt_δ hδ_le_gap
    have hxy_lt_1 : y - x < 1 - tm m := lt_of_lt_of_le hxy_lt_gap (min_le_left _ _)
    have hfract_y : Int.fract (y + (m : ℝ) * α) = tm m + (y - x) := by
      have hdecomp : y + (m : ℝ) * α =
          (tm m + (y - x)) + (⌊x + (m : ℝ) * α⌋ : ℤ) := by
        have hfl := Int.fract_add_floor (x + (m : ℝ) * α)
        dsimp [tm]
        linarith
      rw [hdecomp, Int.fract_add_intCast, Int.fract_eq_self.mpr]
      exact ⟨by linarith [Int.fract_nonneg (x + (m : ℝ) * α)], by linarith⟩
    rw [hfract_y]
    have hiff : tm m + (y - x) ∈ Set.Ico u v ↔ tm m ∈ Set.Ico u v := by
      have hmin2 : y - x <
          min (if tm m < u then u - tm m else 1) (if tm m < v then v - tm m else 1) :=
        lt_of_lt_of_le hxy_lt_gap (min_le_right _ _)
      have hbu : y - x < if tm m < u then u - tm m else 1 :=
        lt_of_lt_of_le hmin2 (min_le_left _ _)
      have hbv : y - x < if tm m < v then v - tm m else 1 :=
        lt_of_lt_of_le hmin2 (min_le_right _ _)
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by linarith⟩
        by_contra hlt_u
        push Not at hlt_u
        simp only [hlt_u, ↓reduceIte] at hbu
        linarith
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, ?_⟩
        simp only [h2, ↓reduceIte] at hbv
        linarith
    simp only [f0, tm, hiff]
  rw [heq_sum, birkhoffSum_mul_eq_sub]
  calc
    ‖birkhoffSum α u v (k + n) 0 - birkhoffSum α u v k 0‖
        ≤ ‖birkhoffSum α u v (k + n) 0‖ + ‖birkhoffSum α u v k 0‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (birkhoffSum_zero_norm_le hC (k + n)) (birkhoffSum_zero_norm_le hC k)
    _ = 2 * C := by ring

/-! ### Step 3: Fourier analysis and L² coboundary solution -/

private lemma fourier_add_neg (r : ℤ) (t a : AddCircle (1 : ℝ)) :
    fourier (-r) (t + (-a)) = fourier r a * fourier (-r) t := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    induction a using QuotientAddGroup.induction_on with
    | H y =>
      rw [← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add,
        fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring

private lemma fourierCoeff_add_right (φ : AddCircle (1 : ℝ) → ℂ) (a : AddCircle (1 : ℝ))
    (r : ℤ) :
    fourierCoeff (fun t => φ (t + a)) r = fourier r a * fourierCoeff φ r := by
  unfold fourierCoeff
  rw [← integral_add_right_eq_self (μ := haarAddCircle)
    (fun t => fourier (-r) t • φ (t + a)) (-a)]
  simp only [smul_eq_mul, neg_add_cancel_right]
  simp_rw [fourier_add_neg, mul_assoc]
  rw [integral_const_mul]

private lemma fourier_ne_one_of_irrational {α : ℝ} (hα : Irrational α) {r : ℤ} (hr : r ≠ 0) :
    fourier r (α : AddCircle (1 : ℝ)) ≠ 1 := by
  intro h1
  rw [fourier_coe_apply, Complex.ofReal_one, div_one] at h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((r : ℂ) * (α : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * ((r : ℂ) * (α : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (α : ℂ) := by ring
      _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by ring
  have hcancel : (r : ℂ) * (α : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi hmul
  have hre : (r : ℝ) * α = (m : ℝ) := by
    have := congr_arg Complex.re hcancel
    simpa using this
  apply hα
  refine ⟨(m : ℚ) / (r : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  have hr' : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
  exact (div_eq_iff hr').mpr (by linarith)

private lemma norm_fourier_eq_one (r : ℤ) (a : AddCircle (1 : ℝ)) : ‖fourier r a‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma fourier_mul_nat (r : ℤ) (α : ℝ) (m : ℕ) :
    fourier r (((m : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
      (fourier r (α : AddCircle (1 : ℝ))) ^ m := by
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_one, div_one, div_one,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma fourierCoeff_fCirc_zero {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    fourierCoeff (fCirc u v) 0 = 0 := by
  rw [fCirc, fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, div_one, one_smul, zero_add]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∀ x : ℝ, f0 u v x =
      (Set.Ico u v).indicator (fun _ => (1 : ℂ)) x - ((v - u : ℝ) : ℂ) := by
    intro x
    simp [f0, Set.indicator_apply]
  simp_rw [hsub]
  have hint1 : IntegrableOn ((Set.Ico u v).indicator (fun _ => (1 : ℂ))) (Set.Ioc 0 1) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico
  have hint2 : IntegrableOn (fun _ : ℝ => ((v - u : ℝ) : ℂ)) (Set.Ioc 0 1) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  rw [integral_sub hint1 hint2, integral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico]
  simp only [setIntegral_const, Measure.real]
  have hIoc_vol : (volume (Set.Ioc (0 : ℝ) 1)).toReal = 1 := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have hinter_vol : (volume (Set.Ico u v ∩ Set.Ioc (0 : ℝ) 1)).toReal = v - u := by
    have hsub1 : Set.Ioo u v ⊆ Set.Ico u v ∩ Set.Ioc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨⟨hx.1.le, hx.2⟩, ⟨lt_of_le_of_lt hu hx.1, le_trans hx.2.le hv⟩⟩
    have hsub2 : Set.Ico u v ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc u v := by
      intro x hx
      exact ⟨hx.1.1, hx.1.2.le⟩
    have hle1 : ENNReal.ofReal (v - u) ≤ volume (Set.Ico u v ∩ Set.Ioc (0 : ℝ) 1) := by
      rw [← Real.volume_Ioo]
      exact measure_mono hsub1
    have hle2 : volume (Set.Ico u v ∩ Set.Ioc (0 : ℝ) 1) ≤ ENNReal.ofReal (v - u) := by
      rw [← Real.volume_Icc]
      exact measure_mono hsub2
    have heq : volume (Set.Ico u v ∩ Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (v - u) :=
      le_antisymm hle2 hle1
    rw [heq, ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le)]
  rw [hIoc_vol, hinter_vol]
  simp [Complex.real_smul]

private lemma fourierCoeff_birkhoffSum {α u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hα : Irrational α) (n : ℕ) {r : ℤ} (hr : r ≠ 0) :
    fourierCoeff (birkhoffSum α u v n) r =
      fourier r (α : AddCircle (1 : ℝ)) *
        (((fourier r (α : AddCircle (1 : ℝ))) ^ n - 1) /
          (fourier r (α : AddCircle (1 : ℝ)) - 1)) *
        fourierCoeff (fCirc u v) r := by
  have hint : ∀ m ∈ Finset.Icc 1 n,
      Integrable (fun t => fCirc u v (t + (((m : ℝ) * α : ℝ) : AddCircle (1 : ℝ))))
        haarAddCircle := by
    intro m _
    exact ((fCirc_memLp hu huv hv).comp_measurePreserving
      (measurePreserving_add_right haarAddCircle _)).integrable one_le_two
  have hfn : birkhoffSum α u v n =
      ∑ m ∈ Finset.Icc 1 n, fun t => fCirc u v (t + (((m : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) := by
    ext t
    simp [birkhoffSum]
  rw [hfn, fourierCoeff.sum _ _ hint, Finset.sum_apply]
  simp_rw [fourierCoeff_add_right, fourier_mul_nat, ← Finset.sum_mul]
  congr 1
  set z : ℂ := fourier r (α : AddCircle (1 : ℝ))
  have hz_ne : z ≠ 1 := fourier_ne_one_of_irrational hα hr
  have hreindex : ∑ m ∈ Finset.Icc 1 n, z ^ m = z * ∑ j ∈ Finset.range n, z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have h1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
  rw [hreindex, geom_sum_eq hz_ne]

private lemma norm_pow_sub_one_sq_sum_ge {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    2 * (N : ℝ) - 4 / ‖z - 1‖ ≤ ∑ n ∈ Finset.range N, ‖z ^ n - 1‖ ^ 2 := by
  have hterm : ∀ n : ℕ, ‖z ^ n - 1‖ ^ 2 = 2 - 2 * (z ^ n).re := by
    intro n
    have hzn : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hnsq : ‖z ^ n‖ ^ 2 = (z ^ n).re ^ 2 + (z ^ n).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hnsq2 : ‖z ^ n - 1‖ ^ 2 = ((z ^ n).re - 1) ^ 2 + (z ^ n).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      ring
    nlinarith
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hre_sum : ∑ n ∈ Finset.range N, (z ^ n).re = (∑ n ∈ Finset.range N, z ^ n).re := by
    rw [Complex.re_sum]
  rw [hre_sum]
  have hre_le : (∑ n ∈ Finset.range N, z ^ n).re ≤ 2 / ‖z - 1‖ := by
    calc
      (∑ n ∈ Finset.range N, z ^ n).re
          ≤ ‖∑ n ∈ Finset.range N, z ^ n‖ := Complex.re_le_norm _
      _ = ‖(z ^ N - 1) / (z - 1)‖ := by rw [geom_sum_eq hz1]
      _ = ‖z ^ N - 1‖ / ‖z - 1‖ := norm_div _ _
      _ ≤ 2 / ‖z - 1‖ := by
          gcongr
          calc
            ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  have h4 : 2 * (2 / ‖z - 1‖) = 4 / ‖z - 1‖ := by ring
  linarith

private lemma birkhoffSum_memLp {α u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (n : ℕ) :
    MemLp (birkhoffSum α u v n) 2 haarAddCircle := by
  have hfn : birkhoffSum α u v n =
      ∑ m ∈ Finset.Icc 1 n,
        fun t => fCirc u v (t + (((m : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) := by
    ext t
    simp [birkhoffSum]
  rw [hfn]
  induction Finset.Icc 1 n using Finset.induction_on with
  | empty =>
    simp
  | insert m s hm ih =>
    rw [Finset.sum_insert hm]
    exact ((fCirc_memLp hu huv hv).comp_measurePreserving
      (measurePreserving_add_right haarAddCircle _)).add ih

private lemma parseval_birkhoffSum_finset_le {α u v C : ℝ} (hα : Irrational α)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hC : ∀ n : ℕ,
      |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v}.ncard : ℝ) -
        n * (v - u)| ≤ C) (n : ℕ) (F : Finset ℤ) :
    ∑ r ∈ F, ‖fourierCoeff (birkhoffSum α u v n) r‖ ^ 2 ≤ (2 * C) ^ 2 := by
  have hmem := birkhoffSum_memLp (α := α) hu huv hv n
  set SnLp := hmem.toLp (birkhoffSum α u v n)
  have hhasSum := hasSum_sq_fourierCoeff SnLp
  have hfc : ∀ r : ℤ, fourierCoeff SnLp r = fourierCoeff (birkhoffSum α u v n) r := fun r =>
    congr_fun (fourierCoeff_congr_ae hmem.coeFn_toLp) r
  have hsum_le : ∑ r ∈ F, ‖fourierCoeff (birkhoffSum α u v n) r‖ ^ 2 ≤
      ∫ t : AddCircle (1 : ℝ), ‖SnLp t‖ ^ 2 ∂haarAddCircle := by
    simp_rw [← hfc]
    exact sum_le_hasSum F (fun r _ => sq_nonneg _) hhasSum
  have hint_eq : ∫ t : AddCircle (1 : ℝ), ‖SnLp t‖ ^ 2 ∂haarAddCircle =
      ∫ t : AddCircle (1 : ℝ), ‖birkhoffSum α u v n t‖ ^ 2 ∂haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with t ht
    rw [ht]
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hemp : {m : ℕ | 1 ≤ m ∧ m ≤ 0 ∧ Int.fract (α * m) ∈ Set.Ico u v} = ∅ := by
      ext m; simp; omega
    rw [hemp, Set.ncard_empty] at h0
    simpa using h0
  have hint_le : ∫ t : AddCircle (1 : ℝ), ‖birkhoffSum α u v n t‖ ^ 2 ∂haarAddCircle ≤
      (2 * C) ^ 2 := by
    calc
      ∫ t : AddCircle (1 : ℝ), ‖birkhoffSum α u v n t‖ ^ 2 ∂haarAddCircle
          ≤ ∫ _ : AddCircle (1 : ℝ), (2 * C) ^ 2 ∂haarAddCircle := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun t => ?_)
            have hbd := birkhoffSum_norm_le_two_mul hα hC n t
            nlinarith [norm_nonneg (birkhoffSum α u v n t)]
      _ = (2 * C) ^ 2 := by simp
  linarith

private lemma exists_coboundary_L2 {α u v C : ℝ} (hα : Irrational α)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hC : ∀ n : ℕ,
      |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v}.ncard : ℝ) -
        n * (v - u)| ≤ C) :
    ∃ g : Lp ℂ 2 (haarAddCircle : Measure (AddCircle (1 : ℝ))),
      (fun t => g (t + (α : AddCircle (1 : ℝ))) - g t) =ᵐ[haarAddCircle] fCirc u v := by
  let c : ℤ → ℂ := fun r =>
    if r = 0 then 0 else fourierCoeff (fCirc u v) r / (fourier r (α : AddCircle (1 : ℝ)) - 1)
  have hfin_bound : ∀ F : Finset ℤ, ∑ r ∈ F, ‖c r‖ ^ 2 ≤ 2 * C ^ 2 := by
    intro F
    set F' : Finset ℤ := F.erase 0
    have hsum_eq : ∑ r ∈ F, ‖c r‖ ^ 2 = ∑ r ∈ F', ‖c r‖ ^ 2 := by
      by_cases h0 : (0 : ℤ) ∈ F
      · rw [← Finset.add_sum_erase F _ h0]
        simp [c, F']
      · simp [F', Finset.erase_eq_of_notMem h0]
    rw [hsum_eq]
    set A : ℝ := ∑ r ∈ F', ‖c r‖ ^ 2
    set B : ℝ := 4 * ∑ r ∈ F', ‖c r‖ ^ 2 / ‖fourier r (α : AddCircle (1 : ℝ)) - 1‖
    have hN_ineq : ∀ N : ℕ, 2 * (N : ℝ) * A - B ≤ (N : ℝ) * (2 * C) ^ 2 := by
      intro N
      have h1 : 2 * (N : ℝ) * A - B ≤
          ∑ r ∈ F', ∑ n ∈ Finset.range N, ‖fourierCoeff (birkhoffSum α u v n) r‖ ^ 2 := by
        have hAB : 2 * (N : ℝ) * A - B =
            ∑ r ∈ F', (2 * (N : ℝ) - 4 / ‖fourier r (α : AddCircle (1 : ℝ)) - 1‖) * ‖c r‖ ^ 2 := by
          dsimp [A, B]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
        rw [hAB]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
        set z : ℂ := fourier r (α : AddCircle (1 : ℝ))
        have hz1 : z ≠ 1 := fourier_ne_one_of_irrational hα hr0
        have hzn : ‖z‖ = 1 := norm_fourier_eq_one r _
        have hcr : c r = fourierCoeff (fCirc u v) r / (z - 1) := by simp [c, hr0, z]
        have hterm : ∀ n : ℕ,
            ‖fourierCoeff (birkhoffSum α u v n) r‖ ^ 2 = ‖z ^ n - 1‖ ^ 2 * ‖c r‖ ^ 2 := by
          intro n
          rw [fourierCoeff_birkhoffSum hu huv hv hα n hr0, hcr]
          have hnorm :
              ‖z * ((z ^ n - 1) / (z - 1)) * fourierCoeff (fCirc u v) r‖ =
                ‖z ^ n - 1‖ * ‖fourierCoeff (fCirc u v) r / (z - 1)‖ := by
            rw [norm_mul, norm_mul, hzn, one_mul, norm_div, norm_div]
            ring
          rw [hnorm, mul_pow]
        simp_rw [hterm, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (norm_pow_sub_one_sq_sum_ge hzn hz1 N) (sq_nonneg _)
      have h2 : ∑ r ∈ F', ∑ n ∈ Finset.range N, ‖fourierCoeff (birkhoffSum α u v n) r‖ ^ 2 ≤
          (N : ℝ) * (2 * C) ^ 2 := by
        rw [Finset.sum_comm]
        calc
          ∑ n ∈ Finset.range N, ∑ r ∈ F', ‖fourierCoeff (birkhoffSum α u v n) r‖ ^ 2
              ≤ ∑ _ ∈ Finset.range N, (2 * C) ^ 2 :=
                Finset.sum_le_sum fun n _ => parseval_birkhoffSum_finset_le hα hu huv hv hC n F'
          _ = (N : ℝ) * (2 * C) ^ 2 := by simp
      exact le_trans h1 h2
    by_contra hgt
    push Not at hgt
    have hdiff_pos : 0 < 2 * A - (2 * C) ^ 2 := by nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt (B / (2 * A - (2 * C) ^ 2))
    have hBN : B < (N : ℝ) * (2 * A - (2 * C) ^ 2) := (div_lt_iff₀ hdiff_pos).mp hN
    have := hN_ineq N
    nlinarith
  have hsummable : Summable (fun r : ℤ => ‖c r‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin_bound
  have hc_mem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simpa using hsummable
  set g : Lp ℂ 2 (haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    fourierBasis.repr.symm ⟨c, hc_mem⟩
  have hg_fc : ∀ r : ℤ, fourierCoeff g r = c r := by
    intro r
    rw [← fourierBasis_repr]
    change (fourierBasis.repr (fourierBasis.repr.symm ⟨c, hc_mem⟩)) r = c r
    rw [LinearIsometryEquiv.apply_symm_apply]
  let gShift : AddCircle (1 : ℝ) → ℂ := fun t => g (t + (α : AddCircle (1 : ℝ)))
  have hgShift_memLp : MemLp gShift 2 haarAddCircle :=
    (Lp.memLp g).comp_measurePreserving (measurePreserving_add_right haarAddCircle _)
  have hf_memLp : MemLp (fCirc u v) 2 haarAddCircle := fCirc_memLp hu huv hv
  set lhsL2 : Lp ℂ 2 (haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    hgShift_memLp.toLp gShift - g
  set rhsL2 : Lp ℂ 2 (haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    hf_memLp.toLp (fCirc u v)
  have hlhs_ae : (lhsL2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] fun t => gShift t - g t := by
    filter_upwards [Lp.coeFn_sub (hgShift_memLp.toLp gShift) g, hgShift_memLp.coeFn_toLp] with
      t hsub hto
    simpa [lhsL2, Pi.sub_apply, hto] using hsub
  have hlhs_eq_rhs : lhsL2 = rhsL2 := by
    apply fourierBasis.repr.injective
    ext r
    rw [fourierBasis_repr, fourierBasis_repr]
    rw [congr_fun (fourierCoeff_congr_ae hlhs_ae) r,
      congr_fun (fourierCoeff_congr_ae hf_memLp.coeFn_toLp) r]
    have hsub_fc : fourierCoeff (fun t => gShift t - g t) r =
        fourierCoeff gShift r - fourierCoeff g r := by
      have h1 : (fun t => gShift t - g t) = gShift + (fun t => (-1 : ℂ) * g t) := by
        ext t; simp [sub_eq_add_neg]
      rw [h1, congr_fun (fourierCoeff.add (hgShift_memLp.integrable one_le_two)
        (((Lp.memLp g).integrable one_le_two).const_mul (-1 : ℂ))) r,
        Pi.add_apply, fourierCoeff.const_mul]
      ring
    rw [hsub_fc, fourierCoeff_add_right, hg_fc]
    by_cases hr0 : r = 0
    · subst hr0
      simp [c, fourierCoeff_fCirc_zero hu huv hv]
    · set z : ℂ := fourier r (α : AddCircle (1 : ℝ))
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fourier_ne_one_of_irrational hα hr0)
      have hcr : c r = fourierCoeff (fCirc u v) r / (z - 1) := by simp [c, hr0, z]
      rw [hcr]
      have hfact : z * (fourierCoeff (fCirc u v) r / (z - 1)) -
          fourierCoeff (fCirc u v) r / (z - 1) =
          (z - 1) * (fourierCoeff (fCirc u v) r / (z - 1)) := by ring
      rw [hfact, mul_div_cancel₀ _ hz1]
  refine ⟨g, ?_⟩
  filter_upwards [hlhs_ae, hf_memLp.coeFn_toLp] with t hl hr
  rw [← hl, hlhs_eq_rhs, hr]

/-! ### Step 4: Petersen's exponential eigenfunction argument and main theorem -/

/-- Kesten's theorem (1966) on intervals of bounded remainder (the Erdős–Szüsz conjecture):
if `α` is irrational, `0 ≤ u < v ≤ 1`, and the discrepancy
`|#{1 ≤ m ≤ n : {α m} ∈ [u, v)} - n (v - u)|` is uniformly bounded in `n`, then
`v - u = k * α + j` for some integers `k` and `j`. -/
public theorem kesten_bounded_remainder_interval_length
    {α u v : ℝ} (hα : Irrational α) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hC : ∃ C : ℝ, ∀ n : ℕ,
      |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v}.ncard : ℝ) -
        n * (v - u)| ≤ C) :
    ∃ k j : ℤ, v - u = k * α + j := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨g, hcob⟩ := exists_coboundary_L2 hα hu huv hv hC
  let h : AddCircle (1 : ℝ) → ℂ := fun t =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((g t).re : ℂ))
  have hh_norm : ∀ t, ‖h t‖ = 1 := by
    intro t
    dsimp [h]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((g t).re : ℂ) =
        ((2 * Real.pi * (g t).re : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hh_meas : AEStronglyMeasurable h haarAddCircle := by
    have hcont : Continuous (fun z : ℂ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z.re : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_re))
    exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)
  have hh_memLp : MemLp h 2 haarAddCircle :=
    MemLp.of_bound hh_meas 1 (Filter.Eventually.of_forall fun t => (hh_norm t).le)
  -- Eigenfunction identity: `h (t + α) = exp (-2 π i (v - u)) * h t` a.e.
  set lam : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((v - u : ℝ) : ℂ))
  have heigen : (fun t => h (t + (α : AddCircle (1 : ℝ)))) =ᵐ[haarAddCircle]
      fun t => lam * h t := by
    filter_upwards [hcob] with t ht
    have hre : (g (t + (α : AddCircle (1 : ℝ)))).re = (g t).re + (fCirc u v t).re := by
      have := congr_arg Complex.re ht
      simp only [Complex.sub_re] at this
      linarith
    have hf_exp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((fCirc u v t).re : ℂ)) = lam := by
      have hfre : (fCirc u v t).re =
          (if (AddCircle.equivIco 1 0 t : ℝ) ∈ Set.Ico u v then (1 : ℝ) else 0) - (v - u) := by
        simp only [fCirc, AddCircle.liftIco, Function.comp_apply, Set.domRestrict_apply, f0,
          Complex.sub_re, Complex.ofReal_re]
        split_ifs <;> simp
      rw [hfre]
      split_ifs
      · have hexp_split :
            2 * (Real.pi : ℂ) * Complex.I * (((1 : ℝ) - (v - u) : ℝ) : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I +
                (-2 * (Real.pi : ℂ) * Complex.I * ((v - u : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hexp_split, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      · dsimp [lam]
        congr 1
        push_cast; ring
    dsimp [h]
    rw [hre]
    have hsplit :
        2 * (Real.pi : ℂ) * Complex.I * (((g t).re + (fCirc u v t).re : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((fCirc u v t).re : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((g t).re : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, hf_exp]
  -- Some Fourier coefficient of `h` is nonzero because `‖h‖₂ = 1`.
  have hexists_k : ∃ k : ℤ, fourierCoeff h k ≠ 0 := by
    by_contra hall
    push Not at hall
    set hLp := hh_memLp.toLp h
    have htsum := tsum_sq_fourierCoeff hLp
    have hfc_zero : ∀ k : ℤ, fourierCoeff hLp k = 0 := fun k => by
      rw [congr_fun (fourierCoeff_congr_ae hh_memLp.coeFn_toLp) k, hall k]
    simp_rw [hfc_zero, norm_zero, zero_pow two_ne_zero, tsum_zero] at htsum
    have hint_one : ∫ t : AddCircle (1 : ℝ), ‖hLp t‖ ^ 2 ∂haarAddCircle = 1 := by
      have hae : (fun t => ‖hLp t‖ ^ 2) =ᵐ[haarAddCircle] fun _ => (1 : ℝ) := by
        filter_upwards [hh_memLp.coeFn_toLp] with t ht
        rw [ht, hh_norm t, one_pow]
      rw [integral_congr_ae hae]
      simp
    linarith
  obtain ⟨k, hk_ne⟩ := hexists_k
  have hmul_eq : fourier k (α : AddCircle (1 : ℝ)) * fourierCoeff h k = lam * fourierCoeff h k := by
    rw [← fourierCoeff_add_right, congr_fun (fourierCoeff_congr_ae heigen) k,
      fourierCoeff.const_mul]
  have heig_val : fourier k (α : AddCircle (1 : ℝ)) = lam := mul_right_cancel₀ hk_ne hmul_eq
  rw [fourier_coe_apply, Complex.ofReal_one, div_one] at heig_val
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp heig_val
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcancel : ((k : ℂ) * (α : ℂ)) = -((v - u : ℝ) : ℂ) + (j : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (α : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ) := by ring
      _ = -2 * (Real.pi : ℂ) * Complex.I * ((v - u : ℝ) : ℂ) +
            (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hj
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (-((v - u : ℝ) : ℂ) + (j : ℂ)) := by ring
  have hre := congr_arg Complex.re hcancel
  simp only [Complex.mul_re, Complex.intCast_re, Complex.ofReal_re, Complex.intCast_im,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.neg_re] at hre
  exact ⟨-k, j, by push_cast; linarith⟩

end MathlibExt.NumberTheory.KestenBoundedRemainder
