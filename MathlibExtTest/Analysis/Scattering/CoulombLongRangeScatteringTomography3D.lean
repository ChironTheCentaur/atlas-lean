/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D

/-!
# Coulomb long-range scattering tomography in 3D: API & axiom checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.CoulombLongRangeScatteringTomography3D

open MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.screenedCoulomb_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms screenedCoulomb_eq

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.fourier_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.fourier_add_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_add_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.fourier_sub_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sub_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.bornAmp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_add

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.integrable_screenedCoulomb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_screenedCoulomb

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.fourier_screenedCoulomb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_screenedCoulomb

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.bornAmp_screenedCoulomb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_screenedCoulomb

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.not_integrable_coulomb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_integrable_coulomb

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.tendsto_bornAmp_screenedCoulomb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornAmp_screenedCoulomb

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.norm_sub_sq_eq_four_sin_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_sq_eq_four_sin_sq

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.rutherford_crossSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rutherford_crossSection

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.screened_crossSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms screened_crossSection

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.norm_rutherfordAmp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rutherfordAmp_neg

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.abs_charge_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_charge_eq

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.hasDerivAt_dollardPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_dollardPhase

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.norm_dollardEvol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dollardEvol

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.hasDerivAt_dollardEvol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_dollardEvol

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.dollardEvol_eq_free_mul_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dollardEvol_eq_free_mul_log

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.not_tendsto_logPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_tendsto_logPhase

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.integral_coulomb_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_coulomb_ray

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.not_integrableOn_coulomb_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_integrableOn_coulomb_ray

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.integrableOn_shortRange_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_shortRange_ray

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.tendsto_bornAmp_screened_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornAmp_screened_add

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.fourier_eq_of_coulombData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_of_coulombData

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.norm_bornAmp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornAmp_le

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.tendsto_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_charge

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.exists_unit_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.exists_unit_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_pair

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.coulomb_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coulomb_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.norm_recon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_recon_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CoulombLongRangeScatteringTomography3D.coulombLongRangeScatteringTomography3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coulombLongRangeScatteringTomography3D

end MathlibExtTest.Analysis.Scattering.CoulombLongRangeScatteringTomography3D
