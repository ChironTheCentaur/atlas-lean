/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.lintegral_half_shell_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_half_shell_three

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.lintegral_velocity_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_velocity_band

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.lintegral_faceSlab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_faceSlab

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.santaloMeasure_univ_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloMeasure_univ_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.santaloMass_eq_areaConst_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloMass_eq_areaConst_mul

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.two_div_sqrt_three_mul_areaConst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_div_sqrt_three_mul_areaConst_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.mukhometov_conformal_stability_3D_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_area

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.mukhometov_conformal_stability_3D_area_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_area_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D.mukhometov_conformal_stability_3D_area_flat_vs_bowl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_3D_area_flat_vs_bowl
