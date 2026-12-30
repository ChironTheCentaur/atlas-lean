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
