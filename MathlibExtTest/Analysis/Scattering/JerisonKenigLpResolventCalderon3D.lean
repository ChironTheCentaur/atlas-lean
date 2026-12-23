/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D

open MeasureTheory
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.holderTriple_threeHalves_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holderTriple_threeHalves_six

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.norm_mulPot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mulPot_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.norm_cgoOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoOp_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.existsUnique_cgo_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_cgo_fixed

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.exists_split_small_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_split_small_bounded

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.exists_split_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_split_cgo

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.existsUnique_cgo_of_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_cgo_of_half

/-- The smallness hypothesis is sharp: with `‖T‖ = 1` (here `T = id`), `u = f + T u` has no
solution for `f = 1`. -/
example : ¬ ∃ u : ℂ, u = 1 + ContinuousLinearMap.id ℂ ℂ u := by
  rintro ⟨u, hu⟩
  simp only [ContinuousLinearMap.id_apply] at hu
  have : (1 : ℂ) = 0 := by linear_combination -hu
  exact one_ne_zero this

/-- Every resolvent, even the zero one, admits the scale-invariant split. -/
example (q : L32) : ∃ q₁ q₂ : L32, ∃ M : ℝ, q = q₁ + q₂ ∧
    ‖(0 : L65 →L[ℂ] L6)‖ * ‖q₁‖ ≤ 1 / 2 ∧ ∀ᵐ x ∂volume, ‖q₂ x‖ ≤ M :=
  exists_split_cgo 0 q

/-- With `G = 0` the unique solution is the source itself. -/
example (q : L32) (f : L6) : f = f + (0 : L65 →L[ℂ] L6) (mulPot q f) := by simp

-- Rung 3a: the explicit Faddeev kernel bound.

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.abs_sineIntegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sineIntegral_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.abs_integral_quarter_sin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_integral_quarter_sin_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.abs_integral_quarter_cos_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_integral_quarter_cos_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.abs_faddeevAvg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_faddeevAvg_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.abs_faddeevProfile_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_faddeevProfile_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.faddeevProfile_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevProfile_axis

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.norm_faddeevKernel3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevKernel3D_le

/-- Sharpness: on the negative `x₁`-axis, `|g(x)| · |x| = 1/(4π)` exactly, so `1/|x|` is the right
order and the proved constant `8/π` is within a factor `32` of the truth. -/
example : |faddeevProfile 1 (-1) 0| * √((-1 : ℝ) ^ 2 + 0 ^ 2) = (4 * Real.pi)⁻¹ := by
  rw [faddeevProfile_axis (by norm_num)]
  have : (0 : ℝ) < (4 * Real.pi)⁻¹ := by positivity
  norm_num [abs_of_pos this]

/-- The bound applied at a concrete point, `τ = 5`, `x = (1, 0, 0)`. -/
example : ‖faddeevKernel3D 5 (EuclideanSpace.single 0 1)‖ ≤
    8 / (Real.pi * ‖(EuclideanSpace.single 0 1 : R3)‖) :=
  norm_faddeevKernel3D_le (by norm_num) _ (by simp)

-- Rung 2, step S1: heat subordination of the Newton kernel.

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.integral_heatKernel_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_heatKernel_R3

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.laplacian_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_conv

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.hasDerivAt_heatConvolution_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_heatConvolution_time

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.tendsto_heatConvolution_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_heatConvolution_zero

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.integral_laplacian_mul_newton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_laplacian_mul_newton

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.locallyIntegrable_newtonKernel3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locallyIntegrable_newtonKernel3D

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.laplacian_newtonPotential3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_newtonPotential3D

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.integral_gradSq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_gradSq_mul

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.abs_newtonPotential3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_newtonPotential3D_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.toReal_eLpNorm_cutoff_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toReal_eLpNorm_cutoff_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.eLpNorm_newtonPotential3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_newtonPotential3D_le
