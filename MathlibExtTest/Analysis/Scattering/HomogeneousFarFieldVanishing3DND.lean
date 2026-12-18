/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND

/-!
# Axiom-Hygiene Tests for `HomogeneousFarFieldVanishing3DND`

Verifies that every theorem of the homogeneous zero-far-field module (DT closure link 1, rung R2)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.HomogeneousFarFieldVanishing3DND

open MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.ae_norm_le_norm_LInfR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_le_norm_LInfR3

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.integrable_and_memLp_scatteredSourceFun_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_and_memLp_scatteredSourceFun_zero

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.integrable_conj_mul_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_conj_mul_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.norm_integral_conj_mul_eta_mul_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_conj_mul_eta_mul_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.integrable_im_eta_mul_norm_sq'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_im_eta_mul_norm_sq'

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.im_integral_conj_mul_eta_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_integral_conj_mul_eta_mul_self

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.norm_fourier_le_integral_norm'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_le_integral_norm'

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.damped_radiation_pairing_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms damped_radiation_pairing_im

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.tendsto_damped_radiation_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_damped_radiation_pairing

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.homogeneous_energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms homogeneous_energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.farFieldAmplitude3D_eq_zero_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_eq_zero_of_homogeneous

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.eq_zero_of_homogeneous_of_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_homogeneous_of_absorbing

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.isUnit_one_sub_helmholtzVolumeBilin_of_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtzVolumeBilin_of_absorbing

/--
info: 'MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_farField_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_farField_uniqueness

end MathlibExtTest.Analysis.Scattering.HomogeneousFarFieldVanishing3DND
