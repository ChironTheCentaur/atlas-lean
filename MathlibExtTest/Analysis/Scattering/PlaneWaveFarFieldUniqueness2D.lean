/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D

/-!
# 2D plane-wave far-field uniqueness: API checks

Every theorem of `PlaneWaveFarFieldUniqueness2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_mollify_weak_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_mollify_weak_eq

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_weak_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_weak_eq

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_eq_zero_of_veryWeak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_eq_zero_of_veryWeak

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.measurePreserving_toR2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.measurePreserving_toR2

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_comp_toR2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_comp_toR2

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.norm_toR2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.norm_toR2

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.norm_toR2_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.norm_toR2_symm

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.laplacian_comp_linearIsometryEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.laplacian_comp_linearIsometryEquiv

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.measurableSet_ballX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.measurableSet_ballX

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.ballX_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.ballX_subset

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isLipc_exists_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isLipc_exists_bound

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isLipc_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isLipc_memLp

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isLipc_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isLipc_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isLipc_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isLipc_mono

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_bdd

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_passive

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.indicator_contrastLp_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.indicator_contrastLp_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_μD_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_μD_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_weakSol_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_weakSol_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.memLp_bdd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.memLp_bdd_mul

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.memLp_weakSol_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.memLp_weakSol_comp

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_sub_mul_weakSol_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_sub_mul_weakSol_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isUnit_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isUnit_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isBddc_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isBddc_memLp

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isBddc_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isBddc_mono

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.exists_nnreal_bound_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.exists_nnreal_bound_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_ae_eq_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_ae_eq_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_bdd_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_bdd_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_passive_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.contrastLp_passive_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.indicator_contrastLp_ae_eq_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.indicator_contrastLp_ae_eq_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isBddPot_helmholtzPot_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isBddPot_helmholtzPot_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isBddc_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.isBddc_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_weakSol_eq_zero_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_mul_weakSol_eq_zero_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_sub_mul_weakSol_eq_zero_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.integral_sub_mul_weakSol_eq_zero_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isUnit_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isUnit_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D.planeWave_farField_uniqueness2D_of_isBddc
