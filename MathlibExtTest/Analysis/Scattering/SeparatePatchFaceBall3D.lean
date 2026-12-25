/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D

/-! Axiom checks for `SeparatePatchFaceBall3D` (SS4 step d: face data on a patch box gives a small
ball, separate-patch adjacent-face stability). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.front_ball_holder_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.front_ball_holder_local

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Cf

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Exp

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4θ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4θ

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Cap

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Thr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Thr

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Small

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Hc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Hc

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C1

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Exp_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Exp_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4θ_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4θ_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Cap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Cap_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Cf_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Cf_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.one_le_s4Cf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.one_le_s4Cf

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Thr_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Thr_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Small_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Small_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C1_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C_eq_of_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4C_eq_of_one_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Thr_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.s4Thr_facts

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.patch_rate_le_s4Cf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.patch_rate_le_s4Cf

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.abs_face_le_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.abs_face_le_unit

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.ballL2_small_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.ballL2_small_unit

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.ballL2_small_of_face_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D.ballL2_small_of_face_patch
