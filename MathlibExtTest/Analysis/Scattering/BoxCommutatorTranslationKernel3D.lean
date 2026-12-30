/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D

/-!
# Tests for `BoxCommutatorTranslationKernel3D`
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D
open MeasureTheory

/-! ## Smoke tests -/

/-- A nonzero `TransAmp`: a smooth bump, supported in `‖z‖ ≤ 2`. -/
example : ∃ (A : E3 → ℝ) (A' : E3 → (E3 →L[ℝ] ℝ)) (A₁ : ℝ), TransAmp A A' 1 A₁ 3 ∧ A 0 = 1 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  have hcs : HasCompactSupport (fderiv ℝ b) := b.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hcont : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by norm_num)
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨b, fderiv ℝ b, 2 * B, ⟨three_pos, zero_le_one, by positivity, b.continuous.measurable,
    fun v => (hcont.clm_apply (continuous_const (y := v))).measurable,
    fun z _ => (hb.differentiable (by norm_num) z).hasFDerivAt, fun z => ?_, fun z _ => ?_,
    fun z h => ?_⟩, b.one_of_mem_closedBall (by simp [b])⟩
  · rw [abs_of_nonneg b.nonneg]; exact b.le_one
  · by_cases h : ‖z‖ ≤ 2
    · exact mul_le_mul h (hB _) (norm_nonneg _) zero_le_two
    · have : fderiv ℝ b z = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => h ?_
        have := b.tsupport_eq ▸ (tsupport_fderiv_subset ℝ hm)
        simpa [b] using this
      rw [this, norm_zero, mul_zero]; positivity
  · refine ⟨b.zero_of_le_dist (by simp [b]; linarith), ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have := b.tsupport_eq ▸ (tsupport_fderiv_subset ℝ hm)
    simp [b] at this
    linarith

/-- A nonzero `TransTail`: the same bump, with profiles `|b|` and `‖Db‖`. -/
example : ∃ (T : E3 → ℝ) (T' : E3 → (E3 →L[ℝ] ℝ)) (τ τ₁ : E3 → ℝ),
    TransTail T T' τ τ₁ ∧ T 0 = 1 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  have hcs : HasCompactSupport (fderiv ℝ b) := b.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hcont : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by norm_num)
  refine ⟨b, fderiv ℝ b, fun z => |b z|, fun z => ‖fderiv ℝ b z‖, ⟨b.continuous.measurable,
    fun v => (hcont.clm_apply (continuous_const (y := v))).measurable,
    fun z => (hb.differentiable (by norm_num) z).hasFDerivAt, fun z => le_rfl, fun z => le_rfl,
    ?_, ?_, ?_⟩, b.one_of_mem_closedBall (by simp [b])⟩
  · exact (continuous_norm.pow 2 |>.mul b.continuous.abs).integrable_of_hasCompactSupport
      b.hasCompactSupport.abs.mul_left
  · exact (continuous_norm.mul b.continuous.abs).integrable_of_hasCompactSupport
      b.hasCompactSupport.abs.mul_left
  · exact (continuous_norm.pow 2 |>.mul hcont.norm).integrable_of_hasCompactSupport
      hcs.norm.mul_left

/-- `yⁿ e^{-y} ≤ 2ⁿ n! e^{-y/2}`. -/
theorem pow_mul_exp_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ n * Real.exp (-y) ≤ 2 ^ n * n.factorial * Real.exp (-(y / 2)) := by
  have h := Real.pow_div_factorial_le_exp (x := y / 2) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ (by positivity)] at h
  have e : Real.exp (-y) * Real.exp (y / 2) = Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have he := Real.exp_pos (-y)
  calc y ^ n * Real.exp (-y) ≤ Real.exp (y / 2) * n.factorial * 2 ^ n * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right h he.le
    _ = 2 ^ n * n.factorial * (Real.exp (-y) * Real.exp (y / 2)) := by ring
    _ = _ := by rw [e]

/-- The Gaussian `e^{-‖z‖²/2}` is integrable on `ℝ³`. -/
theorem integrable_gauss_half : Integrable fun z : E3 => Real.exp (-(‖z‖ ^ 2 / 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E3) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0
  refine (h.norm).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [inner_zero_left, zero_mul, add_zero, Complex.norm_exp]
  congr 1
  have e : ((‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2 := by norm_cast
  simp [e]; ring

/-- Even moments of `e^{-‖z‖²}` are integrable. -/
theorem integrable_pow_mul_gauss (n : ℕ) :
    Integrable fun z : E3 => ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ 2) := by
  refine (integrable_gauss_half.const_mul (2 ^ n * n.factorial)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_mul]
  exact pow_mul_exp_le n (by positivity)

/-- A `TransTail` with a Gaussian tail, which never vanishes: `T = e^{-‖z‖²}`. -/
example : TransTail (fun z : E3 => Real.exp (-‖z‖ ^ 2))
    (fun z => Real.exp (-‖z‖ ^ 2) • -((2 : ℝ) • innerSL ℝ z))
    (fun z => Real.exp (-‖z‖ ^ 2)) (fun z => 2 * ‖z‖ * Real.exp (-‖z‖ ^ 2)) where
  meas := by fun_prop
  meas' v := by
    simp only [smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply]
    fun_prop
  deriv z := by
    refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg).exp.congr_fderiv ?_
    ext v; simp
  le z := by rw [abs_of_pos (Real.exp_pos _)]
  le' z := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_neg, norm_smul,
      innerSL_apply_norm, Real.norm_two]
    ring_nf; exact le_rfl
  int₂ := by simpa using integrable_pow_mul_gauss 1
  int₁ := by
    refine ((integrable_pow_mul_gauss 0).add (integrable_pow_mul_gauss 1)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [mul_zero, pow_zero, one_mul, mul_one, Pi.add_apply]
    nlinarith [Real.exp_pos (-‖z‖ ^ 2), sq_nonneg (‖z‖ - 1), norm_nonneg z]
  int₂' := by
    refine (((integrable_pow_mul_gauss 1).add (integrable_pow_mul_gauss 2)).const_mul 2).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    have hz := norm_nonneg z
    have he := Real.exp_pos (-‖z‖ ^ 2)
    have key := mul_nonneg (mul_nonneg (sq_nonneg ‖z‖) (add_nonneg (sq_nonneg (‖z‖ - 1)) hz)) he.le
    norm_num only at key ⊢
    nlinarith [key]

/-! ## Controls -/

/-- `TransAmp` asks for compact support: the constant amplitude `1` fails it. -/
example : ¬ ∀ z : E3, (3 : ℝ) ≤ ‖z‖ → (1 : ℝ) = 0 := by
  intro h
  have := h (EuclideanSpace.single 0 3) (by simp)
  norm_num at this

/-- `TransTail` asks for integrable moments: the constant profile `1` is not integrable on `ℝ³`. -/
example : ¬ Integrable (fun _ : E3 => (1 : ℝ)) := by
  rw [integrable_const_iff]
  simp only [one_ne_zero, false_or]
  intro h
  exact measure_ne_top (volume : Measure E3) Set.univ
    (measure_univ_of_isAddLeftInvariant (volume : Measure E3))

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D.TransAmp.kernelAmp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TransAmp.kernelAmp

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D.abs_re_inner_transAmp_le_inv_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_re_inner_transAmp_le_inv_sq

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D.TransTail.smoothKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TransTail.smoothKernel

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D.abs_re_inner_transTail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_re_inner_transTail_le

/-- info: 'MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D.abs_re_inner_transTail_le_inv_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_re_inner_transTail_le_inv_sq
