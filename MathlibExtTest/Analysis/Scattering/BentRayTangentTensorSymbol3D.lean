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
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.measurePreserving_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_fiber

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.measurePreserving_reflectPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_reflectPlus

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.reflectPlus_reflectPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflectPlus_reflectPlus

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.bpWeight_reflectPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bpWeight_reflectPlus

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.tangentFactor_shearH_reflectPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tangentFactor_shearH_reflectPlus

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
