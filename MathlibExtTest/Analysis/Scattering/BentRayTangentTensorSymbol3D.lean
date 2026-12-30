/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D`
-/

open MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open Real

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.hasDerivAt_bentCurve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_bentCurve

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.measurePreserving_reflectPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_reflectPlus

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.tangentBpSymbol_zero_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tangentBpSymbol_zero_shear

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.not_tangent_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_tangent_lower

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.det_fibT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_fibT

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.map_fibT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_fibT

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.fiber_integrand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fiber_integrand_eq

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.integral_gpair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_gpair

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.integrable_gpair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_gpair

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.integrable_gFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_gFun

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.BendBounds.integrable_tangentIntegrand_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.integrable_tangentIntegrand_one

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.BendBounds.tangentBpSymbol_one_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.tangentBpSymbol_one_eq

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.BendBounds.tangentBpSymbol_one_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.tangentBpSymbol_one_re_nonneg

/-- The counterexample applies to a genuinely bent, non-constant bending and a shear frame. -/
example : ¬ ∃ c > 0, ∀ (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ), H.IsSymm →
    c / √(1 + ‖ξ‖ ^ 2) * frob H ≤
      (tangentBpSymbol (fun θ => 2 + Real.cos θ) (fun _ => 1) !![1, 1; 0, 2] ξ H).re +
        mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  have hb : BendBounds 1 3 (fun θ => 2 + Real.cos θ) :=
    ⟨one_pos, by fun_prop, fun θ => by linarith [neg_one_le_cos θ],
      fun θ => by linarith [cos_le_one θ]⟩
  exact not_tangent_lower hb _ _

/-- Control: the counterexample tensor is nonzero, so the failure is not vacuous. -/
example : frob shearH = 2 := frob_shearH

/-- The Gaussian part of the tangent form is nonnegative, for the same bending and frame. -/
example (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ (tangentBpSymbol (fun θ => 2 + Real.cos θ) (fun _ => 1) !![1, 1; 0, 2] ξ H).re := by
  have hb : BendBounds 1 3 (fun θ => 2 + Real.cos θ) :=
    ⟨one_pos, by fun_prop, fun θ => by linarith [neg_one_le_cos θ],
      fun θ => by linarith [cos_le_one θ]⟩
  exact (BendBounds.tangentBpSymbol_one_re_nonneg hb _ ξ H).1

/-! ## T2: the closed form of `G` -/

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.integral_mom0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mom0

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.integral_mom1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mom1

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.integral_mom2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mom2

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.tanL_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanL_eq

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.gFun_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gFun_eq

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.BendBounds.tanG_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.tanG_eq

/-- Instance with `b = -1/4`, `c = 0` (both hypotheses hold): `∫ x² e^{-x²/4} dx = 2 m₀`. -/
example : ∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp ((-1 / 4 : ℂ) * x ^ 2 + 0 * x) =
    2 * mom0 (-1 / 4) 0 := by
  rw [integral_mom2 (by norm_num) (by simp)]
  ring
