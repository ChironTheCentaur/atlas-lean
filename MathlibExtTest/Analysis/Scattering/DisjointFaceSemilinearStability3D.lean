/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D

open MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D

#check @norm_embH1_botFaceHarm_le
#check @intervalIntegral_mul_dirSine1D_le
#check @polyMajorantNorm_bernsteinPoly_le
#check @abs_eval_bernsteinPoly_sub_le
#check @boxIntegral_mul_dirSine1D_coord1_le
#check @boxIntegral_mul_dirSine1D_coord2_le
#check @integral_abs_rescaled_sinh_kernel_sub_exp_le
#check @abs_sym_plus_freq_diff_sub_rate_le
#check @disjointFace_multilinear_bound_of_DtN
#check @disjointFace_laplace_moment_bound
#check @abs_dirSineCoeff_le_of_laplace_moments
#check @abs_boxIntegral_le_of_dirSineCoeff_bound
#check @disjointFace_poly_semilinear_doubleLog_Hminus1_stability_3D
#check @concrete_disjointFace_poly_semilinear_stability_witness_3D

/--
info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.polyMajorantNorm_bernsteinPoly_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polyMajorantNorm_bernsteinPoly_le

/--
info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.abs_eval_bernsteinPoly_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_eval_bernsteinPoly_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.abs_sym_plus_freq_diff_sub_rate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sym_plus_freq_diff_sub_rate_le

/--
info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.abs_dirSineCoeff_le_of_laplace_moments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_dirSineCoeff_le_of_laplace_moments

/--
info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.abs_boxIntegral_le_of_dirSineCoeff_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_boxIntegral_le_of_dirSineCoeff_bound

/--
info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.disjointFace_poly_semilinear_doubleLog_Hminus1_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disjointFace_poly_semilinear_doubleLog_Hminus1_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.concrete_disjointFace_poly_semilinear_stability_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_disjointFace_poly_semilinear_stability_witness_3D
