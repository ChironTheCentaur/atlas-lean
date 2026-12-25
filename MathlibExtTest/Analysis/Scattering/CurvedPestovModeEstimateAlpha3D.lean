/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeEstimateAlpha3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.psuAlphaB_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psuAlphaB_pos

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.psuAlphaA_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psuAlphaA_one

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.psuAlphaB_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psuAlphaB_one

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.psuAlpha_one_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psuAlpha_one_ratio

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.wNormSq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wNormSq_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.setIntegral_add_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_add_add

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.setIntegral_add_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_add_sub

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.setIntegral_pestov_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_pestov_split

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integrable_of_continuous_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_continuous_vanish

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.normSq_covX_vgrad_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_covX_vgrad_mode

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.mode_estimate_alpha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_estimate_alpha

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.mode_estimate_alpha_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_estimate_alpha_div

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.cap_threshold_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_threshold_three
