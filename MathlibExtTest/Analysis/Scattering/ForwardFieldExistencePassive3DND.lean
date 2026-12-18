/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

/-!
# Axiom-Hygiene Tests for `ForwardFieldExistencePassive3DND`

Verifies that every theorem of the link-1 forward field existence glue module (DT closure link 1, R2 + R3 + R4)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ForwardFieldExistencePassive3DND

open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.helmholtz_volumeRaw_distributional_of_compactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_volumeRaw_distributional_of_compactSupport

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.lintegral_eNorm_sq_helmholtzGreen3D_sub_le_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_eNorm_sq_helmholtzGreen3D_sub_le_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.norm_helmholtzVolumeRaw_le_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeRaw_le_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.aestronglyMeasurable_helmholtzVolumeRaw_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_helmholtzVolumeRaw_volume

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.memLp_helmholtzVolumeRaw_of_farField_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_helmholtzVolumeRaw_of_farField_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.ae_helmholtzVolumeRaw_eq_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_helmholtzVolumeRaw_eq_of_homogeneous

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.helmholtzVolumeRaw_weak_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_weak_of_homogeneous

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.eq_zero_of_homogeneous_of_farField_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_homogeneous_of_farField_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.eq_zero_of_homogeneous_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_homogeneous_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtz3DSystem_G_of_passive_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND.existsUnique_lippmannSchwinger_of_passive_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_lippmannSchwinger_of_passive_of_bounded

end MathlibExtTest.Analysis.Scattering.ForwardFieldExistencePassive3DND
