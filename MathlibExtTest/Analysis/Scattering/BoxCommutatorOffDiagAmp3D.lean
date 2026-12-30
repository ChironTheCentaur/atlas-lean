/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D

/-!
# Tests for `BoxCommutatorOffDiagAmp3D`
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D

/-! ## Smoke tests -/

/-- A nonzero `KernelAmp`: a smooth bump in `x − y`, supported in `|x − y| ≤ 2`. -/
example : ∃ (a : E3 → E3 → ℝ) (a' : E3 → E3 → (E3 →L[ℝ] ℝ)) (A₁ : ℝ),
    KernelAmp a a' 1 A₁ 3 ∧ a 0 0 = 1 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  have hcs : HasCompactSupport (fderiv ℝ b) := b.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hcont : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by norm_num)
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨fun x y => b (x - y), fun x y => fderiv ℝ b (x - y), 2 * B, ?_,
    b.one_of_mem_closedBall (by simp [b])⟩
  refine ⟨three_pos, zero_le_one, by positivity, ?_, fun v => ?_, fun x y _ => ?_, fun x y => ?_,
    fun x y _ => ?_, fun x y h => ?_⟩
  · exact b.continuous.measurable.comp (measurable_fst.sub measurable_snd)
  · exact ((hcont.clm_apply (continuous_const (y := v))).measurable).comp
      (measurable_fst.sub measurable_snd)
  · have h1 : HasFDerivAt (fun x : E3 => x - y) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).sub_const y
    have h2 := (hb.differentiable (by norm_num) (x - y)).hasFDerivAt.comp x h1
    exact h2
  · rw [abs_of_nonneg (b.nonneg)]; exact b.le_one
  · by_cases h : ‖x - y‖ ≤ 2
    · exact mul_le_mul h (hB _) (norm_nonneg _) zero_le_two
    · have : fderiv ℝ b (x - y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => h ?_
        have := b.tsupport_eq ▸ (tsupport_fderiv_subset ℝ hm)
        simpa [b, dist_eq_norm] using this
      rw [this, norm_zero, mul_zero]; positivity
  · have h1 : b (x - y) = 0 := b.zero_of_le_dist (by simp [b, dist_eq_norm]; linarith)
    refine ⟨h1, ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have := b.tsupport_eq ▸ (tsupport_fderiv_subset ℝ hm)
    simp [b, dist_eq_norm] at this
    linarith

/-- The trivial partition `χ = 1` meets the partition hypotheses with `L = G = 0`. -/
example : (∀ x y : E3, ∑ _j : Unit, ((fun (_ : Unit) (_ : E3) => (1 : ℝ)) () x -
      (fun (_ : Unit) (_ : E3) => (1 : ℝ)) () y) ^ 2 ≤ 0 ^ 2 * ‖x - y‖ ^ 2) ∧
    ∀ _x : E3, ∑ _j : Unit, ‖(0 : E3 →L[ℝ] ℝ)‖ ^ 2 ≤ (0 : ℝ) ^ 2 := by
  simp

/-- A partition with `L = G = 1/M` for every `M > 0`: `χ₀ = cos(x₀/M)`, `χ₁ = sin(x₀/M)`. It meets
every hypothesis of `abs_re_inner_boxAmp_le_inv_sq` with `K = 1`, so the `O(1/M²)` bound applies
with `M` free. -/
example {M : ℝ} (hM : 0 < M) :
    let ℓ : E3 →L[ℝ] ℝ := M⁻¹ • EuclideanSpace.proj (0 : Fin 3)
    let χ : Fin 2 → E3 → ℝ := ![fun x => Real.cos (ℓ x), fun x => Real.sin (ℓ x)]
    let χ' : Fin 2 → E3 → (E3 →L[ℝ] ℝ) :=
      ![fun x => -Real.sin (ℓ x) • ℓ, fun x => Real.cos (ℓ x) • ℓ]
    (∀ x, ∑ j, χ j x ^ 2 = 1) ∧ (∀ j, Measurable (χ j)) ∧
      (∀ j x, HasFDerivAt (χ j) (χ' j x) x) ∧ (∀ j v, Measurable fun x => χ' j x v) ∧
      (∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ M⁻¹ ^ 2 * ‖x - y‖ ^ 2) ∧
      ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ M⁻¹ ^ 2 := by
  intro ℓ χ χ'
  have hℓ : ‖ℓ‖ ≤ M⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hM.le) fun x => ?_
    simp only [ℓ, smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (inv_nonneg.2 hM.le)
  refine ⟨fun x => ?_, fun j => ?_, fun j x => ?_, fun j v => ?_, fun x y => ?_, fun x => ?_⟩
  · simp [χ, Fin.sum_univ_two]
  · fin_cases j
    · exact (Real.continuous_cos.comp ℓ.continuous).measurable
    · exact (Real.continuous_sin.comp ℓ.continuous).measurable
  · fin_cases j
    · exact (Real.hasDerivAt_cos (ℓ x)).comp_hasFDerivAt x ℓ.hasFDerivAt
    · exact (Real.hasDerivAt_sin (ℓ x)).comp_hasFDerivAt x ℓ.hasFDerivAt
  · fin_cases j
    · exact ((Real.continuous_sin.comp ℓ.continuous).neg.smul continuous_const).clm_apply
        continuous_const |>.measurable
    · exact ((Real.continuous_cos.comp ℓ.continuous).smul continuous_const).clm_apply
        continuous_const |>.measurable
  · simp only [χ, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ℓ x - ℓ y)
    rw [Real.cos_sub] at h1
    have h2 : |ℓ x - ℓ y| ≤ M⁻¹ * ‖x - y‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _))
    have h3 : (ℓ x - ℓ y) ^ 2 ≤ M⁻¹ ^ 2 * ‖x - y‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [Real.sin_sq_add_cos_sq (ℓ x), Real.sin_sq_add_cos_sq (ℓ y)]
  · simp only [χ', Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, abs_neg]
    have hp2 : ‖ℓ‖ ^ 2 ≤ M⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hℓ 2
    nlinarith [Real.sin_sq_add_cos_sq (ℓ x), sq_nonneg (Real.sin (ℓ x)),
      sq_nonneg (Real.cos (ℓ x))]

/-! ## Controls -/

/-- `norm_sum_sub_smul_le` uses the bound on `Σ |Dχ_j|²`: with `χ = x₀` (a coordinate) the sum is
not `0`, so `G = 0` fails. -/
example : ¬ ∀ _x : E3, ∑ _j : Unit,
    ‖(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ ^ 2 ≤ (0 : ℝ) ^ 2 := by
  intro h
  have h0 := h 0
  simp only [Finset.univ_unique, Finset.sum_singleton] at h0
  have hn : ‖(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ = 0 := by
    nlinarith [norm_nonneg (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)]
  have := congrArg (fun f : E3 →L[ℝ] ℝ => f (EuclideanSpace.single 0 1)) (norm_eq_zero.1 hn)
  simp at this

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D.hasFDerivAt_boxDefect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_boxDefect

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D.norm_sum_sub_smul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_sum_sub_smul_le

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D.offDiagAmplitude_boxAmp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms offDiagAmplitude_boxAmp

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D.abs_re_inner_boxAmp_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_re_inner_boxAmp_le

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D.abs_re_inner_boxAmp_le_inv_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_re_inner_boxAmp_le_inv_sq
