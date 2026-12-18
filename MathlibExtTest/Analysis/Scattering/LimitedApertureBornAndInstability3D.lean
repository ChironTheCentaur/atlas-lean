/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.LimitedApertureBornAndInstability3D

open MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.norm_lsResolvent_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsResolvent_le_two

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.bornTotalOpBound_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornTotalOpBound_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.norm_physTotalCLM_le_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotalCLM_le_born

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.isUnit_of_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_of_born

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.exists_obsFunctional_bound_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_obsFunctional_bound_born

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.exists_incFunctional_bound_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_incFunctional_bound_born

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.bornCapConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornCapConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.bornCapRate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornCapRate_eq

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.bornCapRate_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornCapRate_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.norm_farFieldData_sub_le_bornCapRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldData_sub_le_bornCapRate

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.eq_of_caps_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_caps_born

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.norm_sub_le_of_caps_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_caps_born

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.norm_sub_le_holder_of_caps_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_holder_of_caps_born

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.exists_cap_stability_radius_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cap_stability_radius_born

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.norm_capRestrict_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_capRestrict_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.gaussian_cap_mandache_log_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussian_cap_mandache_log_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.no_holder_stability_from_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_holder_stability_from_caps

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D.limitedAperture_born_and_instability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitedAperture_born_and_instability_3D

end MathlibExtTest.Analysis.Scattering.LimitedApertureBornAndInstability3D
