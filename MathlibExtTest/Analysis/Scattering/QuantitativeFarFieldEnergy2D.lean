/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D

/-!
# 2D quantitative far-field energy bound: API checks

Every declaration of `QuantitativeFarFieldEnergy2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.integral_norm_mul_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.integral_norm_mul_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.integrable_norm_mul_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.integrable_norm_mul_norm

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.integrable_conj_mul_eta_mul₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.integrable_conj_mul_eta_mul₂

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_integral_conj_mul_eta_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_integral_conj_mul_eta_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.pairing_eq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.pairing_eq_sub

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.lsFarField2D_energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.lsFarField2D_energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.integral_lsFarField2D_sq_le_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.integral_lsFarField2D_sq_le_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_exp_sub_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_exp_sub_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_lsFarField2D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_lsFarField2D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.mem_cone_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.mem_cone_of_mem_ball

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.arc

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.measurableSet_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.measurableSet_arc

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.toSphere_arc_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.toSphere_arc_ge

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.sq_le_or_pow_four_le_of_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.sq_le_or_pow_four_le_of_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.farFieldLip2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.farFieldLip2D

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.pointwise_bound_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.pointwise_bound_aux

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_lsFarField2D_le_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_lsFarField2D_le_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_fourierData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D.norm_fourierData_eq
