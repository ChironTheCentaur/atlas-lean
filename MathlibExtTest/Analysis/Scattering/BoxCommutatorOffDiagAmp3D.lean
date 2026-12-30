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
  refine ⟨fun x y => b (x - y), fun x y => fderiv ℝ b (x - y), 2 * B, ?_, b.one_of_mem_closedBall (by simp [b])⟩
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

/-! ## Controls -/

/-- `norm_sum_sub_smul_le` uses the bound on `Σ |Dχ_j|²`: with `χ = x₀` (a coordinate) the sum is not
`0`, so `G = 0` fails. -/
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
