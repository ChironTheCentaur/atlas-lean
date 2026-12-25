/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D

open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D.rpair_lineDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpair_lineDeriv

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D.laplacian_mulX2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mulX2

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D.rpair_crA_crB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpair_crA_crB

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D.norm_crPPhi_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_crPPhi_sq

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D.crY_one_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_one_sq

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D.crY_one_le_crPPhi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_one_le_crPPhi

/-- The Prop 4.1 statement, restated: `‖w‖_{Y¹} ≤ √50 R ‖P_φ w‖`. -/
example (M τ R : ℝ) (hM : 1 ≤ M) (hR : 1 ≤ R) (hτ : 2 * M * R < τ)
    (w : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    (hw : ∀ x : EuclideanSpace ℝ (Fin 3), R < |x 2| → w x = 0) :
    crY M τ 1 w ≤ Real.sqrt 50 * R * ‖(crPPhi τ M w).toLp 2‖ :=
  crY_one_le_crPPhi hM hR hτ w hw
