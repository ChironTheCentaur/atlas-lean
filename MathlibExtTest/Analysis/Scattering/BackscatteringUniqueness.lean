/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BackscatteringUniqueness

namespace MathlibExtTest.Analysis.Scattering.BackscatteringUniqueness

open MathlibExt.Analysis.Scattering.BackscatteringUniqueness

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.bornBackscatter_eq_neg_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornBackscatter_eq_neg_fourier

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.fourier_eq_neg_bornBackscatter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_eq_neg_bornBackscatter

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.bornBackscatter_exact_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornBackscatter_exact_inversion

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.bornBackscatter_L2_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornBackscatter_L2_isometry

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.bornBackscatter_L2_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornBackscatter_L2_stability

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.bornBackscatter_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornBackscatter_uniqueness

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.bornBackscatter_bandlimited_sobolev_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornBackscatter_bandlimited_sobolev_stability

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.bornBackscatter_limited_band_aperture_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornBackscatter_limited_band_aperture_uniqueness

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.orthoMapFromE3_apply_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms orthoMapFromE3_apply_e3

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.integral_R3_spherical_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_R3_spherical_axis

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.radial_bornBackscatter_eq_sine_transform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radial_bornBackscatter_eq_sine_transform

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.radial_bornBackscatter_exact_inversion_single_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radial_bornBackscatter_exact_inversion_single_dir

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.radial_bornBackscatter_L2_isometry_single_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radial_bornBackscatter_L2_isometry_single_dir

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.norm_schrodingerVolumeOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_schrodingerVolumeOp_le

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerTotalField_eq_ls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms schrodingerTotalField_eq_ls

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerTotalField_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms schrodingerTotalField_unique

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.norm_schrodingerTotalField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_schrodingerTotalField_le

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.norm_schrodingerTotalField_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_schrodingerTotalField_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D_eq_born_add_rem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinearBackscatter3D_eq_born_add_rem

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.norm_nonlinearBackscatterRem3D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_nonlinearBackscatterRem3D_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D_born_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinearBackscatter3D_born_series

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D_radial_indep_theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinearBackscatter3D_radial_indep_theta

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.norm_green_planeWave_integral_le_inv_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_green_planeWave_integral_le_inv_k

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.norm_nonlinearBackscatterRem3D_le_inv_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_nonlinearBackscatterRem3D_le_inv_k

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.norm_fourier_closedBall_le_nonlinearBackscatter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fourier_closedBall_le_nonlinearBackscatter

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D_visible_lipschitz_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinearBackscatter3D_visible_lipschitz_stability

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D_visible_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinearBackscatter3D_visible_uniqueness

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D_sobolev_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinearBackscatter3D_sobolev_stability

/-- info: 'MathlibExt.Analysis.Scattering.BackscatteringUniqueness.backscattering_uniqueness_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms backscattering_uniqueness_capstone

end MathlibExtTest.Analysis.Scattering.BackscatteringUniqueness
