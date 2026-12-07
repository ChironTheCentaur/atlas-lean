/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The period-two (`α = 1 / 2`) almost Mathieu operator

At frequency `α = 1 / 2` the almost Mathieu potential is the alternating sequence
`V(n) = (-1) ^ n V₀` with `V₀ = 2 λ cos(2 π θ)`, so `H = B + S + V` is a period-two Jacobi
operator. Its square is `H² = B² + S² + (2 + V₀²)`, and its spectrum is the two-band set

`σ(H) = {E ∈ ℝ | |V₀| ≤ |E| ≤ √(4 + V₀²)}`.

## Main results

* `almostMathieuPotential_half` : `V(n) = (-1) ^ n V₀` at `α = 1 / 2`.
* `almostMathieuCLM_half_sq` : `H² = B² + S² + (2 + V₀²) • 1`.
* `not_mem_spectrum_almostMathieuCLM_half_of_abs_lt` : spectral gap `|E| < |V₀|`.
* `not_mem_spectrum_almostMathieuCLM_half_of_lt_sq` : outer resolvent set `4 + V₀² < E²`.
* `mem_spectrum_almostMathieuCLM_half_of_sq_eq` : every `E` with `E² = V₀² + 4 cos² φ` lies in the
  spectrum (via finite-window period-two Bloch quasimodes).
* `spectrum_almostMathieuCLM_half`, `mem_spectrum_almostMathieuCLM_half_iff` : the exact
  two-band spectrum.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open scoped _root_.lp ENNReal

section PeriodTwo

/-- At `α = 1 / 2` the almost Mathieu potential alternates: `V(n) = (-1) ^ n V₀`. -/
theorem almostMathieuPotential_half (coupling θ : ℝ) (n : ℤ) :
    almostMathieuPotential (1 / 2) coupling θ n =
      (-1 : ℝ) ^ n * (2 * coupling * Real.cos (2 * Real.pi * θ)) := by
  have harg : 2 * Real.pi * (θ + (n : ℝ) * (1 / 2)) = 2 * Real.pi * θ + (n : ℝ) * Real.pi := by
    ring
  rw [almostMathieuPotential, harg, Real.cos_add_int_mul_pi]
  ring

/-- Pointwise formula for the period-two almost Mathieu operator. -/
theorem almostMathieuCLM_half_apply (coupling θ : ℝ) (u : EllTwo) (n : ℤ) :
    almostMathieuCLM (1 / 2) coupling θ u n =
      u (n + 1) + u (n - 1) +
        (((-1 : ℝ) ^ n * (2 * coupling * Real.cos (2 * Real.pi * θ)) : ℝ) : ℂ) * u n := by
  rw [almostMathieuCLM_apply, ← almostMathieuPotential_half]
  rfl

/-- **Square of the period-two operator.** `H² = B² + S² + (2 + V₀²) • 1`. -/
theorem almostMathieuCLM_half_sq (coupling θ : ℝ) :
    (almostMathieuCLM (1 / 2) coupling θ) ^ 2 =
      bilateralBackwardCLM ^ 2 + bilateralShiftCLM ^ 2 +
        ((2 + (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 : ℝ) : ℂ) •
          (1 : EllTwo →L[ℂ] EllTwo) := by
  ext u n
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hn1 : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by
    rw [zpow_add_one₀ hne]; ring
  have hn2 : (-1 : ℝ) ^ (n - 1) = -(-1 : ℝ) ^ n := by
    rw [zpow_sub_one₀ hne, inv_neg, inv_one]; ring
  have hss : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_zpow]; norm_num
  simp only [pow_two, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, almostMathieuCLM_half_apply,
    bilateralBackwardCLM_apply, bilateralBackwardFun_apply, bilateralShiftCLM_apply,
    bilateralShiftFun_apply, hn1, hn2, add_sub_cancel_right, sub_add_cancel]
  generalize (-1 : ℝ) ^ n = s at hss ⊢
  generalize 2 * coupling * Real.cos (2 * Real.pi * θ) = V
  have hssC : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hss
  push_cast
  linear_combination ((V : ℂ) ^ 2 * u n) * hssC

/-- `‖B² + S²‖ ≤ 2` on `ℓ²(ℤ, ℂ)`. -/
theorem norm_bilateralBackward_sq_add_bilateralShift_sq_le :
    ‖(bilateralBackwardCLM ^ 2 + bilateralShiftCLM ^ 2 : EllTwo →L[ℂ] EllTwo)‖ ≤ 2 := by
  have hB : ‖(bilateralBackwardCLM ^ 2 : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 := by
    rw [pow_two]
    calc _ ≤ ‖(bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo)‖ *
          ‖(bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo)‖ := norm_mul_le _ _
      _ = 1 := by rw [norm_bilateralBackwardCLM, one_mul]
  have hS : ‖(bilateralShiftCLM ^ 2 : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 := by
    rw [pow_two]
    calc _ ≤ ‖(bilateralShiftCLM : EllTwo →L[ℂ] EllTwo)‖ *
          ‖(bilateralShiftCLM : EllTwo →L[ℂ] EllTwo)‖ := norm_mul_le _ _
      _ = 1 := by rw [norm_bilateralShiftCLM, one_mul]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add hB hS
    _ = 2 := by norm_num

/-- **Neumann series.** If `2 < |c|`, then `c • 1 + B² + S²` is invertible. -/
theorem isUnit_smul_one_add_bilateralBackward_sq_add_bilateralShift_sq {c : ℝ} (hc : 2 < |c|) :
    IsUnit ((c : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) + bilateralBackwardCLM ^ 2 +
      bilateralShiftCLM ^ 2) := by
  have hcpos : 0 < |c| := by linarith
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hcpos)
  have hnorm : ‖-((c : ℂ)⁻¹ • (bilateralBackwardCLM ^ 2 + bilateralShiftCLM ^ 2 :
      EllTwo →L[ℂ] EllTwo))‖ < 1 := by
    rw [norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc |c|⁻¹ * ‖(bilateralBackwardCLM ^ 2 + bilateralShiftCLM ^ 2 : EllTwo →L[ℂ] EllTwo)‖
        ≤ |c|⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left norm_bilateralBackward_sq_add_bilateralShift_sq_le
            (by positivity)
      _ = 2 / |c| := by ring
      _ < 1 := (div_lt_one hcpos).mpr hc
  have hX := isUnit_one_sub_of_norm_lt_one hnorm
  have heq : (c : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) + bilateralBackwardCLM ^ 2 +
      bilateralShiftCLM ^ 2 = algebraMap ℂ (EllTwo →L[ℂ] EllTwo) (c : ℂ) *
        (1 - -((c : ℂ)⁻¹ • (bilateralBackwardCLM ^ 2 + bilateralShiftCLM ^ 2 :
          EllTwo →L[ℂ] EllTwo))) := by
    rw [← Algebra.smul_def, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      add_assoc]
  rw [heq]
  exact ((isUnit_iff_ne_zero.mpr hc0).map _).mul hX

private theorem not_mem_spectrum_half_of_isUnit (coupling θ E : ℝ)
    (h : IsUnit (((2 + (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 - E ^ 2 : ℝ) : ℂ) •
      (1 : EllTwo →L[ℂ] EllTwo) + bilateralBackwardCLM ^ 2 + bilateralShiftCLM ^ 2)) :
    (E : ℂ) ∉ spectrum ℂ (almostMathieuCLM (1 / 2) coupling θ) := by
  have hsq : almostMathieuCLM (1 / 2) coupling θ ^ 2 -
      ((E ^ 2 : ℝ) : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) =
      ((2 + (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 - E ^ 2 : ℝ) : ℂ) •
        (1 : EllTwo →L[ℂ] EllTwo) + bilateralBackwardCLM ^ 2 + bilateralShiftCLM ^ 2 := by
    rw [almostMathieuCLM_half_sq]
    ext u n
    simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_add,
      lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hfac : (almostMathieuCLM (1 / 2) coupling θ - (E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo)) *
      (almostMathieuCLM (1 / 2) coupling θ + (E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo)) =
      almostMathieuCLM (1 / 2) coupling θ ^ 2 -
        ((E ^ 2 : ℝ) : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul, pow_two, Complex.ofReal_mul]
    abel
  have hc1 : Commute (almostMathieuCLM (1 / 2) coupling θ)
      ((E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo)) := (Commute.one_right _).smul_right _
  have hcomm : Commute
      (almostMathieuCLM (1 / 2) coupling θ - (E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo))
      (almostMathieuCLM (1 / 2) coupling θ + (E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo)) :=
    ((Commute.refl _).add_right hc1).sub_left (hc1.symm.add_right (Commute.refl _))
  have hunit : IsUnit
      (almostMathieuCLM (1 / 2) coupling θ - (E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo)) :=
    (hcomm.isUnit_mul_iff.mp (by rw [hfac, hsq]; exact h)).1
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, ← neg_sub]
  exact hunit.neg

/-- **Spectral gap.** If `|E| < |V₀|`, then `E` is not in the spectrum of `H_{1/2, λ, θ}`. -/
theorem not_mem_spectrum_almostMathieuCLM_half_of_abs_lt {coupling θ E : ℝ}
    (hE : |E| < |2 * coupling * Real.cos (2 * Real.pi * θ)|) :
    (E : ℂ) ∉ spectrum ℂ (almostMathieuCLM (1 / 2) coupling θ) := by
  apply not_mem_spectrum_half_of_isUnit
  apply isUnit_smul_one_add_bilateralBackward_sq_add_bilateralShift_sq
  have h1 : E ^ 2 < (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 := sq_lt_sq.mpr hE
  rw [abs_of_pos (by linarith)]
  linarith

/-- **Outer resolvent set.** If `4 + V₀² < E²`, then `E` is not in the spectrum. -/
theorem not_mem_spectrum_almostMathieuCLM_half_of_lt_sq {coupling θ E : ℝ}
    (hE : 4 + (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 < E ^ 2) :
    (E : ℂ) ∉ spectrum ℂ (almostMathieuCLM (1 / 2) coupling θ) := by
  apply not_mem_spectrum_half_of_isUnit
  apply isUnit_smul_one_add_bilateralBackward_sq_add_bilateralShift_sq
  rw [abs_of_neg (by linarith)]
  linarith

private theorem norm_sq_eq_sum_of_forall_not_mem (v : EllTwo) (t : Finset ℤ)
    (hv : ∀ n ∉ t, v n = 0) : ‖v‖ ^ 2 = ∑ n ∈ t, ‖v n‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h1 := lp.norm_rpow_eq_tsum hpos v
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  simp only [h2, Real.rpow_two] at h1
  rw [h1]
  exact tsum_eq_sum (fun n hn => by simp [hv n hn])

private theorem memℓp_window (f : ℤ → ℂ) (t : Finset ℤ) :
    Memℓp (fun n => if n ∈ t then f n else 0) 2 := by
  apply memℓp_gen
  refine summable_of_ne_finset_zero (s := t) fun n hn => ?_
  simp [hn]

/-- Restriction of a sequence to a finite window, as an element of `ℓ²(ℤ, ℂ)`. -/
private noncomputable def windowVec (f : ℤ → ℂ) (t : Finset ℤ) : EllTwo :=
  ⟨fun n => if n ∈ t then f n else 0, memℓp_window f t⟩

private theorem windowVec_apply (f : ℤ → ℂ) (t : Finset ℤ) (n : ℤ) :
    windowVec f t n = if n ∈ t then f n else 0 := rfl

/-- The window `{0, 1, …, 2N - 1} ⊆ ℤ`. -/
private def periodTwoWindow (N : ℕ) : Finset ℤ :=
  (Finset.range (2 * N)).image (fun k : ℕ => (k : ℤ))

private theorem mem_periodTwoWindow {N : ℕ} {n : ℤ} :
    n ∈ periodTwoWindow N ↔ 0 ≤ n ∧ n < 2 * (N : ℤ) := by
  simp only [periodTwoWindow, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h0, h1⟩
    exact ⟨n.toNat, by omega, by omega⟩

private theorem sum_range_two_mul_norm_sq (u : ℤ → ℂ) (c₀ : ℝ)
    (hpair : ∀ k : ℕ, ‖u (2 * (k : ℤ))‖ ^ 2 + ‖u (2 * (k : ℤ) + 1)‖ ^ 2 = c₀) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), ‖u (k : ℤ)‖ ^ 2 = (N : ℝ) * c₀ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih]
    have h := hpair N
    push_cast at h ⊢
    linear_combination h

/-- **Weyl quasimode criterion.** A bounded generalized eigenfunction `u` of `H_{α, λ, θ}` whose
consecutive pairs carry constant mass `c₀ > 0` forces `E` into the spectrum. -/
private theorem mem_spectrum_almostMathieuCLM_of_quasimode {α coupling θ E M c₀ : ℝ}
    (u : ℤ → ℂ) (hc₀ : 0 < c₀) (hM : ∀ n, ‖u n‖ ≤ M)
    (hpair : ∀ k : ℕ, ‖u (2 * (k : ℤ))‖ ^ 2 + ‖u (2 * (k : ℤ) + 1)‖ ^ 2 = c₀)
    (heig : ∀ n, u (n + 1) + u (n - 1) +
      ((almostMathieuPotential α coupling θ n : ℝ) : ℂ) * u n = (E : ℂ) * u n) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
  by_contra hnot
  rw [spectrum.mem_iff, not_not] at hnot
  obtain ⟨U, hU⟩ := hnot
  have hGapp : ∀ (v : EllTwo) (n : ℤ), (U : EllTwo →L[ℂ] EllTwo) v n = (E : ℂ) * v n -
      (v (n + 1) + v (n - 1) + ((almostMathieuPotential α coupling θ n : ℝ) : ℂ) * v n) := by
    intro v n
    rw [hU]
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, almostMathieuCLM_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
    rfl
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hp : ∀ n, ‖((almostMathieuPotential α coupling θ n : ℝ) : ℂ)‖ ≤ 2 * |coupling| := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_almostMathieuPotential_le α coupling θ n
  have key : ∀ N : ℕ, (N : ℝ) * c₀ ≤ ‖((U⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) :
      EllTwo →L[ℂ] EllTwo)‖ ^ 2 * (4 * ((2 + 2 * |coupling| + |E|) * M) ^ 2) := by
    intro N
    have hw : ∀ m, windowVec u (periodTwoWindow N) m =
        if 0 ≤ m ∧ m < 2 * (N : ℤ) then u m else 0 := by
      intro m
      simp only [windowVec_apply, mem_periodTwoWindow]
    have hwM : ∀ m, ‖windowVec u (periodTwoWindow N) m‖ ≤ M := by
      intro m
      rw [hw]
      split_ifs
      · exact hM m
      · rw [norm_zero]; exact hM0
    have hnorm_w : ‖windowVec u (periodTwoWindow N)‖ ^ 2 = (N : ℝ) * c₀ := by
      rw [norm_sq_eq_sum_of_forall_not_mem _ (periodTwoWindow N)
        (fun n hn => by rw [windowVec_apply, ite_eq_right hn])]
      rw [Finset.sum_congr rfl (fun n hn => by rw [windowVec_apply, ite_eq_left hn])]
      rw [periodTwoWindow, Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
      exact sum_range_two_mul_norm_sq u c₀ hpair N
    have hsupp : ∀ n ∉ ({-1, 0, 2 * (N : ℤ) - 1, 2 * (N : ℤ)} : Finset ℤ),
        (U : EllTwo →L[ℂ] EllTwo) (windowVec u (periodTwoWindow N)) n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [hGapp, hw, hw, hw]
      split_ifs <;> first
        | omega
        | linear_combination -(heig n)
        | ring
    have hcoord : ∀ n, ‖(U : EllTwo →L[ℂ] EllTwo) (windowVec u (periodTwoWindow N)) n‖ ≤
        (2 + 2 * |coupling| + |E|) * M := by
      intro n
      rw [hGapp]
      calc _ ≤ ‖(E : ℂ) * windowVec u (periodTwoWindow N) n‖ +
            (‖windowVec u (periodTwoWindow N) (n + 1)‖ +
              ‖windowVec u (periodTwoWindow N) (n - 1)‖ +
              ‖((almostMathieuPotential α coupling θ n : ℝ) : ℂ) *
                windowVec u (periodTwoWindow N) n‖) :=
            (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)))
        _ ≤ |E| * M + (M + M + 2 * |coupling| * M) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left (hwM n) (abs_nonneg E))
              (add_le_add (add_le_add (hwM _) (hwM _))
                (mul_le_mul (hp n) (hwM n) (norm_nonneg _) (by positivity)))
        _ = (2 + 2 * |coupling| + |E|) * M := by ring
    have hGw : ‖(U : EllTwo →L[ℂ] EllTwo) (windowVec u (periodTwoWindow N))‖ ^ 2 ≤
        4 * ((2 + 2 * |coupling| + |E|) * M) ^ 2 := by
      rw [norm_sq_eq_sum_of_forall_not_mem _ _ hsupp]
      calc _ ≤ ({-1, 0, 2 * (N : ℤ) - 1, 2 * (N : ℤ)} : Finset ℤ).card •
            ((2 + 2 * |coupling| + |E|) * M) ^ 2 :=
            Finset.sum_le_card_nsmul _ _ _ fun n _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hcoord n) 2
        _ ≤ 4 • ((2 + 2 * |coupling| + |E|) * M) ^ 2 :=
            nsmul_le_nsmul_left (by positivity) Finset.card_le_four
        _ = 4 * ((2 + 2 * |coupling| + |E|) * M) ^ 2 := by rw [nsmul_eq_mul]; norm_num
    have hinv : ‖windowVec u (periodTwoWindow N)‖ ≤
        ‖((U⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)‖ *
          ‖(U : EllTwo →L[ℂ] EllTwo) (windowVec u (periodTwoWindow N))‖ := by
      have hcomp : ((U⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)
          ((U : EllTwo →L[ℂ] EllTwo) (windowVec u (periodTwoWindow N))) =
            windowVec u (periodTwoWindow N) := by
        rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
      calc ‖windowVec u (periodTwoWindow N)‖ =
          ‖((U⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)
            ((U : EllTwo →L[ℂ] EllTwo) (windowVec u (periodTwoWindow N)))‖ := by rw [hcomp]
        _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
    calc (N : ℝ) * c₀ = ‖windowVec u (periodTwoWindow N)‖ ^ 2 := hnorm_w.symm
      _ ≤ (‖((U⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)‖ *
          ‖(U : EllTwo →L[ℂ] EllTwo) (windowVec u (periodTwoWindow N))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hinv 2
      _ = ‖((U⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)‖ ^ 2 *
          ‖(U : EllTwo →L[ℂ] EllTwo) (windowVec u (periodTwoWindow N))‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGw (sq_nonneg _)
  obtain ⟨N, hN⟩ := exists_nat_gt (‖((U⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) :
      EllTwo →L[ℂ] EllTwo)‖ ^ 2 * (4 * ((2 + 2 * |coupling| + |E|) * M) ^ 2) / c₀)
  have h1 := key N
  rw [div_lt_iff₀ hc₀] at hN
  linarith

/-- The Bloch phase `n ↦ e^{i φ n}`. -/
private noncomputable def periodTwoBlochPhase (φ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (((φ * n : ℝ) : ℂ) * Complex.I)

private theorem norm_periodTwoBlochPhase (φ : ℝ) (n : ℤ) : ‖periodTwoBlochPhase φ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem periodTwoBlochPhase_add_sub (φ : ℝ) (n : ℤ) :
    periodTwoBlochPhase φ (n + 1) + periodTwoBlochPhase φ (n - 1) =
      ((2 * Real.cos φ : ℝ) : ℂ) * periodTwoBlochPhase φ n := by
  simp only [periodTwoBlochPhase]
  have h1 : ((φ * ((n + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
      ((φ * n : ℝ) : ℂ) * Complex.I + (φ : ℂ) * Complex.I := by push_cast; ring
  have h2 : ((φ * ((n - 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
      ((φ * n : ℝ) : ℂ) * Complex.I + -(φ : ℂ) * Complex.I := by push_cast; ring
  have hc : ((2 * Real.cos φ : ℝ) : ℂ) =
      Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    push_cast
    ring
  rw [h1, h2, hc, Complex.exp_add, Complex.exp_add]
  ring

private theorem exists_periodTwo_amplitudes (V₀ E c : ℝ) (hE : E ^ 2 = V₀ ^ 2 + c ^ 2) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ (c : ℂ) * b + (V₀ : ℂ) * a = (E : ℂ) * a ∧
      (c : ℂ) * a - (V₀ : ℂ) * b = (E : ℂ) * b := by
  have hEC : (E : ℂ) ^ 2 = (V₀ : ℂ) ^ 2 + (c : ℂ) ^ 2 := by exact_mod_cast hE
  by_cases hdeg : c = 0 ∧ E + V₀ = 0
  · obtain ⟨hc, hEV⟩ := hdeg
    have hcC : (c : ℂ) = 0 := by simp [hc]
    have hEVC : (E : ℂ) + V₀ = 0 := by exact_mod_cast hEV
    refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_⟩
    · rw [hcC]; ring
    · rw [hcC]; linear_combination -hEVC
  · refine ⟨(E : ℂ) + V₀, c, ?_, ?_, ?_⟩
    · by_contra h
      push Not at h
      exact hdeg ⟨by exact_mod_cast h.2, by exact_mod_cast h.1⟩
    · linear_combination -hEC
    · ring

private theorem mem_spectrum_almostMathieuCLM_half_of_amplitudes {coupling θ E φ : ℝ}
    {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    (h1 : ((2 * Real.cos φ : ℝ) : ℂ) * b +
      ((2 * coupling * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) * a = (E : ℂ) * a)
    (h2 : ((2 * Real.cos φ : ℝ) : ℂ) * a -
      ((2 * coupling * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) * b = (E : ℂ) * b) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM (1 / 2) coupling θ) := by
  refine mem_spectrum_almostMathieuCLM_of_quasimode (M := ‖a‖ + ‖b‖) (c₀ := ‖a‖ ^ 2 + ‖b‖ ^ 2)
    (fun n => periodTwoBlochPhase φ n * (if Even n then a else b)) ?_ ?_ ?_ ?_
  · rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr ha) 2) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hb) 2)
  · intro n
    simp only [norm_mul, norm_periodTwoBlochPhase, one_mul]
    split_ifs
    · linarith [norm_nonneg b]
    · linarith [norm_nonneg a]
  · intro k
    have he : Even (2 * (k : ℤ)) := even_two_mul _
    have ho : ¬ Even (2 * (k : ℤ) + 1) := by
      rw [Int.even_add_one]; exact not_not.mpr he
    simp only [norm_mul, norm_periodTwoBlochPhase, one_mul, ite_eq_left he, ite_eq_right ho]
  · intro n
    rw [almostMathieuPotential_half]
    rcases Int.even_or_odd n with hn | hn
    · have hn1 : ¬ Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr hn
      have hn2 : ¬ Even (n - 1) := by rw [Int.even_sub_one]; exact not_not.mpr hn
      simp only [ite_eq_left hn, ite_eq_right hn1, ite_eq_right hn2, hn.neg_one_zpow, one_mul]
      linear_combination b * periodTwoBlochPhase_add_sub φ n + periodTwoBlochPhase φ n * h1
    · have hne : ¬ Even n := Int.not_even_iff_odd.mpr hn
      have hn1 : Even (n + 1) := by rw [Int.even_add_one]; exact hne
      have hn2 : Even (n - 1) := by rw [Int.even_sub_one]; exact hne
      simp only [ite_eq_left hn1, ite_eq_left hn2, ite_eq_right hne, hn.neg_one_zpow, neg_one_mul,
        Complex.ofReal_neg]
      linear_combination a * periodTwoBlochPhase_add_sub φ n + periodTwoBlochPhase φ n * h2

/-- **Band membership.** Every `E` with `E² = V₀² + 4 cos² φ` lies in the spectrum of the
period-two almost Mathieu operator, witnessed by finite-window period-two Bloch quasimodes. -/
theorem mem_spectrum_almostMathieuCLM_half_of_sq_eq {coupling θ E φ : ℝ}
    (hE : E ^ 2 = (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 + 4 * Real.cos φ ^ 2) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM (1 / 2) coupling θ) := by
  obtain ⟨a, b, hab, h1, h2⟩ := exists_periodTwo_amplitudes
    (2 * coupling * Real.cos (2 * Real.pi * θ)) E (2 * Real.cos φ) (by rw [hE]; ring)
  exact mem_spectrum_almostMathieuCLM_half_of_amplitudes hab h1 h2

/-- **Exact two-band spectrum at `α = 1 / 2`.**
`σ(H_{1/2, λ, θ}) = {E ∈ ℝ | |V₀| ≤ |E| ≤ √(4 + V₀²)}` with `V₀ = 2 λ cos(2 π θ)`. -/
theorem spectrum_almostMathieuCLM_half (coupling θ : ℝ) :
    spectrum ℂ (almostMathieuCLM (1 / 2) coupling θ) =
      (fun x : ℝ => (x : ℂ)) '' {E : ℝ | |2 * coupling * Real.cos (2 * Real.pi * θ)| ≤ |E| ∧
        |E| ≤ Real.sqrt (4 + (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2)} := by
  ext z
  constructor
  · intro hz
    have him := im_eq_zero_of_mem_spectrum_almostMathieuCLM hz
    have hzre : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [him])
    refine ⟨z.re, ⟨?_, ?_⟩, hzre⟩
    · by_contra h
      push Not at h
      exact not_mem_spectrum_almostMathieuCLM_half_of_abs_lt h (hzre ▸ hz)
    · by_contra h
      push Not at h
      have hlt := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (by positivity), sq_abs] at hlt
      exact not_mem_spectrum_almostMathieuCLM_half_of_lt_sq hlt (hzre ▸ hz)
  · rintro ⟨E, ⟨h1, h2⟩, rfl⟩
    have hsq1 : (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 ≤ E ^ 2 := sq_le_sq.mpr h1
    have hsq2 : E ^ 2 ≤ 4 + (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg E) h2 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h
    obtain ⟨c, hc0, hcsq⟩ : ∃ c : ℝ, 0 ≤ c ∧
        c ^ 2 = E ^ 2 - (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2 :=
      ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
    have hc2 : c ≤ 2 := by nlinarith
    have hcos : Real.cos (Real.arccos (c / 2)) = c / 2 :=
      Real.cos_arccos (by linarith) (by linarith)
    apply mem_spectrum_almostMathieuCLM_half_of_sq_eq (φ := Real.arccos (c / 2))
    rw [hcos]
    linear_combination -hcsq

/-- **Two-band membership criterion at `α = 1 / 2`.** -/
theorem mem_spectrum_almostMathieuCLM_half_iff (coupling θ E : ℝ) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM (1 / 2) coupling θ) ↔
      |2 * coupling * Real.cos (2 * Real.pi * θ)| ≤ |E| ∧
        |E| ≤ Real.sqrt (4 + (2 * coupling * Real.cos (2 * Real.pi * θ)) ^ 2) := by
  rw [spectrum_almostMathieuCLM_half]
  constructor
  · rintro ⟨x, hx, hxE⟩
    have hxC : (x : ℂ) = (E : ℂ) := hxE
    have hxE2 : x = E := by exact_mod_cast hxC
    subst hxE2
    exact hx
  · intro h
    exact ⟨E, h, rfl⟩

end PeriodTwo

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
