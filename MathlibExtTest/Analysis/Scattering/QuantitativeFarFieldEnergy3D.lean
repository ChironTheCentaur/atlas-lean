/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D`

Axiom hygiene checks for the quantitative optical theorem (rung E1 of the explicit resolvent
bound).
-/

namespace MathlibExtTest.Analysis.Scattering.QuantitativeFarFieldEnergy3D

open MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.farField_energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.integral_farField_sq_le_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_farField_sq_le_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.norm_farFieldAmplitude3D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldAmplitude3D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.mem_cone_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_cone_of_mem_ball

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.measurableSet_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_cap

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.toSphere_cap_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toSphere_cap_ge

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.sq_le_or_pow_five_le_of_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_le_or_pow_five_le_of_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.pointwise_bound_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointwise_bound_aux

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D.norm_farFieldAmplitude3D_le_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldAmplitude3D_le_of_passive

end MathlibExtTest.Analysis.Scattering.QuantitativeFarFieldEnergy3D
