/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND`

Axiom hygiene for every theorem of the photoacoustic initial-pressure tomography module: each one
depends only on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PhotoacousticInitialPressureTomographyND

open MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.freq_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.freq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.freq_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.fourier_laplacian_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_laplacian_apply

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.fourier_waveOperator_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_waveOperator_apply

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.mode_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.modeDeriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeDeriv_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.hasDerivAt_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mode

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.hasDerivAt_modeDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_modeDeriv

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.mode_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_unique

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.waveHat_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms waveHat_solves

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.waveHat_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms waveHat_unique

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.mode_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_energy

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.energy_conserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energy_conserved

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.mode_pythag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_pythag

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.norm_sq_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.plancherel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plancherel

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.norm_mode_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mode_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.norm_modeSin_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_modeSin_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.integral_mode_sq_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mode_sq_add

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.integral_mode_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mode_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.integrable_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.l2_two_data_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2_two_data_identity

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.l2_forward_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2_forward_le

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.recon2_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recon2_exact

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.mode_eq_zero_of_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_eq_zero_of_cos

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.exists_lost_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_lost_mode

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.integral_cos_sq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cos_sq_mul

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.neg_half_le_sinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_half_le_sinc

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.trDenom_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trDenom_ge

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.trDenom_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trDenom_pos

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.integral_cos_mul_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cos_mul_mode

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.trRecon_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trRecon_exact

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.norm_trRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_trRecon_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.photoacoustic_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms photoacoustic_inversion

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.inversion_of_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_of_solution

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.integral_trRecon_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_trRecon_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.l2_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2_stability

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.initialPressure_scale_gamma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initialPressure_scale_gamma

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.initialPressure_scale_fluence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initialPressure_scale_fluence

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.not_injective_gamma_absorption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_injective_gamma_absorption

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.not_injective_absorption_fluence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_injective_absorption_fluence

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.absorption_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absorption_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.absorption_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absorption_unique

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND.photoacoustic_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms photoacoustic_tomography

end MathlibExtTest.Analysis.Scattering.PhotoacousticInitialPressureTomographyND
