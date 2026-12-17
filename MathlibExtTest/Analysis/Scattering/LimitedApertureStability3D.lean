/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitedApertureStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LimitedApertureStability3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.LimitedApertureStability3D

open MathlibExt.Analysis.Scattering.LimitedApertureStability3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.holderStep_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holderStep_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.holderStep_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holderStep_mono

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.le_holderStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_holderStep

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.holderStep_holderStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holderStep_holderStep

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.integral_norm_le_of_L2X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_le_of_L2X

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.stripConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stripConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.norm_clm_circle_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_clm_circle_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.dist_circlePt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_circlePt_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.circlePt_mem_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circlePt_mem_cap

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.capExponent_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capExponent_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.capExponent_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capExponent_le_one

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.norm_le_of_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_caps

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.measureUniv_rpow_le_ballVol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measureUniv_rpow_le_ballVol

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.norm_planeWaveL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveL2_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.totalOpBound_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalOpBound_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.norm_physTotalCLM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotalCLM_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.norm_pairCLM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pairCLM_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.exists_obsFunctional_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_obsFunctional_bound

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.exists_incFunctional_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_incFunctional_bound

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.capConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.capRate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capRate_eq

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.norm_farFieldData_sub_le_capRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldData_sub_le_capRate

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.capNoiseThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capNoiseThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.capRate_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capRate_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.capRate_lt_explicitNoiseThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capRate_lt_explicitNoiseThreshold

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureStability3D.norm_sub_le_rate_of_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_caps

end MathlibExtTest.Analysis.Scattering.LimitedApertureStability3D
