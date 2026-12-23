/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree

/-!
# Axiom-Hygiene Tests for `PhotoacousticFPRInversionThree`

Verifies that every declaration of the Finch–Patch–Rakesh inversion module (Archimedes' cap law,
Newtonian potential, kernel identity, FPR formula, wave equation for the Kirchhoff pressure)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PhotoacousticFPRInversionThree

open MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms R3

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms R2

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.finrank_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_R3

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.sphere_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphere_mass

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.sliceEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sliceEquiv

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.measurePreserving_sliceEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_sliceEquiv

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.sliceEquiv_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sliceEquiv_fst

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.norm_sq_eq_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_slice

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.slice_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slice_symm

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.integral_ball_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_coord

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.exists_basis_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_first

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.integral_ball_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_inner

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.integral_ball_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_polar

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.hasDerivAt_integral_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_integral_symm

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.integral_Ioo_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioo_slab

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.archimedes_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms archimedes_cont

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.map_inner_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_inner_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.capLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLen

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.volume_Ioi_inter_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_Ioi_inter_Icc

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.sphere_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphere_cap

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.capLen_of_abs_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLen_of_abs_lt

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.lipschitz_capLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lipschitz_capLen

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.newtonKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newtonKernel

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.locallyIntegrable_newtonKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locallyIntegrable_newtonKernel

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.newton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newton

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.newton_eq_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newton_eq_conv

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.hasCompactSupport_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.sphereMean_eq_zero_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMean_eq_zero_of_far

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.sphereMeanD_eq_zero_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMeanD_eq_zero_of_far

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.integral_mul_sphereMean_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_sphereMean_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.laplacian_newton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_newton

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.integral_ball_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.continuous_sphereMean_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_sphereMean_joint

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.continuous_sphereMean_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_sphereMean_comp

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.ballV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballV

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.continuous_ballV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_ballV

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.hasDerivAt_ballV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_ballV

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.norm_smul_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.dist_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_bounds

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.abs_sphereMean_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sphereMean_le

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.hasDerivAt_detector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_detector

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.cutParam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutParam

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.set_cut_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms set_cut_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.kerF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerF

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.detector_eq_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms detector_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.capLen_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLen_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.capLen_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLen_le_two

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.abs_cutParam_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_cutParam_lt

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.integrable_inv_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_inv_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.hasDerivAt_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_kernel

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.detector_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms detector_identity

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.fprData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fprData

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.fprBackProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fprBackProjection

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.fprBackProjection_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fprBackProjection_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.contDiff_newton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_newton

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.fpr_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fpr_inversion

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.continuous_sphereMeanD_t' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_sphereMeanD_t

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.sq_mul_sphereMeanD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_mul_sphereMeanD

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.kirchhoffPressure_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoffPressure_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.ballInd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballInd

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.ballV_eq_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballV_eq_conv

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.locallyIntegrable_ballIndicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locallyIntegrable_ballIndicator

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.laplacian_ballV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_ballV

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.contDiff_ballV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_ballV

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.contDiff_sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.laplacian_kirchhoffPressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_kirchhoffPressure

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.kirchhoffPressure_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoffPressure_wave

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.integral_inner_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_inner_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.deriv_kirchhoffPressure_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_kirchhoffPressure_zero

end MathlibExtTest.Analysis.Scattering.PhotoacousticFPRInversionThree
