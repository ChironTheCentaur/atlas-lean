/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D`
-/

open MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D
open MeasureTheory Real
open scoped FourierTransform InnerProductSpace SchwartzMap

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.measurePreserving_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_shear

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integral_gauss_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_gauss_shift

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integral_sliceGauss_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sliceGauss_shift

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integrable_shearInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_shearInt

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.fourier_eq_zero_of_lineIntegral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_zero_of_lineIntegral_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integrable_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_line

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integral_fderiv_line_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fderiv_line_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.exists_ne_zero_inner_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_zero_inner_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.eq_zero_of_vBlock_lineIntegral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_vBlock_lineIntegral_eq_zero

/-- Smoke test: the zero function satisfies the hypothesis, and the headline returns `0`. -/
example : (0 : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) = 0 :=
  eq_zero_of_vBlock_lineIntegral_eq_zero 0 fun z d e => by simp [vBlock]

/-- The Gaussian section integral at `a = 0`, `c = 1` is `√π`. -/
example : ∫ s : ℝ, Real.exp (-(0 - s * 1) ^ 2) = √π := by
  simpa using integral_gauss_shift 0 1

/-- Every vector of `ℝ³` (here `0`) has a nonzero orthogonal vector. -/
example : ∃ d : EuclideanSpace ℝ (Fin 3), d ≠ 0 ∧ ⟪d, 0⟫_ℝ = 0 :=
  exists_ne_zero_inner_eq_zero 0
