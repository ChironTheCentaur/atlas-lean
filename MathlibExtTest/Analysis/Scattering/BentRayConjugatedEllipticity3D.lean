/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D`
-/

open MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open Real Matrix

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.core_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms core_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.det_re_im_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_re_im_ne

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.f_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms f_ne

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.det_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_ne

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.pCa_expand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pCa_expand

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.kernel_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.symbol_add_pen_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symbol_add_pen_pos

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.plus_sign_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plus_sign_zero

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.plus_sign_form_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plus_sign_form_zero

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.threshold_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threshold_zero

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.threshold_form_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threshold_form_zero

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.tP_eq_pC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tP_eq_pC

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.tWt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tWt_eq

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.frameH_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameH_ne

/--
info: 'MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D.tangent_symbol_add_pen_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tangent_symbol_add_pen_pos

/-! ## The Euclidean bend `α ≡ 1/2` with the exact adjoint constant `c = 1/(2π)` -/

theorem euclidBend : BendBounds (1 / 2) (1 / 2) (fun _ => 1 / 2) :=
  ⟨by norm_num, continuous_const, fun _ => le_rfl, fun _ => le_rfl⟩

theorem euclid_cond : ((1 / 2 : ℝ) < 4 * π * (1 / (2 * π)) ∧ 2 * π * (1 / (2 * π)) ≤ 1) ∨
    1 + (1 / 2 : ℝ) ≤ 2 * π * (1 / (2 * π)) := by
  left
  have hpi := Real.pi_pos
  constructor
  · rw [show 4 * π * (1 / (2 * π)) = 2 by field_simp; ring]; norm_num
  · rw [show 2 * π * (1 / (2 * π)) = 1 by field_simp]

/-- The headline fires: the identity tensor, the identity frame, any `ξ`. -/
theorem euclid_identity_pos (ξ : E3) :
    0 < (MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.tangentBpSymbol
        (fun _ => 1 / 2) (fun _ => 1) 1 ξ 1).re +
      nsq ((frameH 1 1).map (↑) *ᵥ penM (1 / (2 * π)) (frameXi 1 ξ)) :=
  tangent_symbol_add_pen_pos euclidBend (by positivity) euclid_cond (by simp) ξ
    (by simp) one_ne_zero

/-- The threshold example violates the hypothesis exactly: `α₁ = 2 = 4πc`. -/
theorem threshold_not_cond : ¬ (((2 : ℝ) < 4 * π * (1 / (2 * π)) ∧ 2 * π * (1 / (2 * π)) ≤ 1) ∨
    1 + (2 : ℝ) ≤ 2 * π * (1 / (2 * π))) := by
  have hpi := Real.pi_pos
  rw [show 4 * π * (1 / (2 * π)) = 2 by field_simp; ring,
    show 2 * π * (1 / (2 * π)) = 1 by field_simp]
  norm_num
