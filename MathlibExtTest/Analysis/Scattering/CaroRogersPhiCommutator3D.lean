/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D.crY_neg_half_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_neg_half_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D.crY_neg_half_lineDeriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_neg_half_lineDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D.norm_fderiv_crSymD_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_crSymD_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D.norm_crComm_comm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_crComm_comm_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D.norm_crComm_neg_half_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_crComm_neg_half_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D.lemma44_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemma44_arith

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D.norm_crPPhi_comm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_crPPhi_comm_le

/-- Lemma 4.4, restated by hand. -/
example {M τ R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hτ : 8 * M * R < τ) (u : 𝓢(R3, ℂ))
    (hu : ∀ x : R3, R < |x 2| → u x = 0) :
    Real.sqrt M * ‖(crPPhi τ M (crMD M τ (-(1 / 2)) u)
      - crMD M τ (-(1 / 2)) (crPPhi τ M u)).toLp 2‖ ≤ 4 * crY M τ (1 / 2) u :=
  norm_crPPhi_comm_le hM hR hτ u hu
