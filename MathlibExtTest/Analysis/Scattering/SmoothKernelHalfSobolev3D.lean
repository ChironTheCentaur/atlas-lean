/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D

/-!
# Tests for `SmoothKernelHalfSobolev3D`
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D
open MeasureTheory

/-! ## Smoke tests -/

/-- A nonzero `SmoothKernel`: a smooth bump in `x − y`, with profiles `|b|` and `‖Db‖`. -/
example : ∃ (G : E3 → E3 → ℝ) (G' : E3 → E3 → (E3 →L[ℝ] ℝ)) (k k₁ : E3 → ℝ),
    SmoothKernel G G' k k₁ ∧ G 0 0 = 1 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  have hcs : HasCompactSupport (fderiv ℝ b) := b.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hcont : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by norm_num)
  refine ⟨fun x y => b (x - y), fun x y => fderiv ℝ b (x - y), fun z => |b z|,
    fun z => ‖fderiv ℝ b z‖, ⟨?_, fun v => ?_, fun x y => ?_, ?_, ?_, fun x y => le_rfl,
      fun x y => le_rfl⟩, b.one_of_mem_closedBall (by simp [b])⟩
  · exact b.continuous.measurable.comp (measurable_fst.sub measurable_snd)
  · exact ((hcont.clm_apply (continuous_const (y := v))).measurable).comp
      (measurable_fst.sub measurable_snd)
  · exact (hb.differentiable (by norm_num) (x - y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)
  · exact (b.continuous.abs).integrable_of_hasCompactSupport b.hasCompactSupport.abs
  · exact hcont.norm.integrable_of_hasCompactSupport hcs.norm

/-! ## Controls -/

/-- `SmoothKernel` asks for differentiability on the diagonal: the kernel `‖x − y‖` is not
differentiable in `x` at `x = y`, so it is excluded. -/
example : ¬ DifferentiableAt ℝ (fun x : E3 => ‖x‖) 0 := not_differentiableAt_norm_zero E3

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D.SmoothKernel.integral_mul_lineDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SmoothKernel.integral_mul_lineDeriv

/-- info: 'MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D.SmoothKernel.weak_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SmoothKernel.weak_bound

/-- info: 'MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D.SmoothKernel.inner_symm_op_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SmoothKernel.inner_symm_op_self

/-- info: 'MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D.SmoothKernel.abs_re_inner_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SmoothKernel.abs_re_inner_le
