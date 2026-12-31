/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrameVariationKN3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrameVariationKN3D`
-/

open MathlibExt.Analysis.Scattering.FrameVariationKN3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The zero symbol satisfies the hypotheses (with all constants `0`). -/
example (R : ℝ) (hR : 0 < R) : KNSymbol (fun _ _ : E3 => (0 : ℂ)) R 0 0 := by
  refine ⟨hR, continuous_const, fun _ _ _ => rfl, fun _ _ => by simp, fun ν => ?_⟩
  have h0 : ∀ η : E3, bhat (fun _ _ : E3 => (0 : ℂ)) η ν = 0 := fun η => by
    simp [bhat, Real.fourier_eq]
  simp [h0]

/-- `W = ∫ (1 + |η|²)⁻² dη` is finite and nonnegative. -/
example : 0 ≤ knWConst := knWConst_nonneg

/-- The scaled weight constant is `W / R³`. -/
example (R : ℝ) : ∫ η : E3, (knWs R η)⁻¹ = knWConst / |R| ^ 3 := integral_knWeightS R

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationKN3D.integral_knWeightS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_knWeightS

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationKN3D.knOp_lintegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms knOp_lintegral_le

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationKN3D.knOp_h1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms knOp_h1

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationKN3D.integrable_knWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_knWeight
