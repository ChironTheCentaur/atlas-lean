/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D

open MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D

#check @VanishesOffTopFace
#check @VanishesOffBotFace
#check @topFaceHarm
#check @botFaceHarm
#check @laplacianR_topFaceHarm_eq_zero
#check @laplacianR_botFaceHarm_eq_zero
#check @topFaceHarm_zero_zero_pos
#check @intervalIntegral_mul_dirSine1D_tendsto_zero
#check @dirSine1D_mul_three
#check @rescaled_sinh_kernel_eq
#check @tendsto_symmetric_angle_freq_diff
#check @eq_zero_of_intervalIntegral_mul_exp_eq_zero
#check @disjointFace_laplace_mode_eq_zero
#check @eq_zero_of_disjointFace_harmonic_orth
#check @disjointFace_poly_semilinear_step_uniqueness_3D
#check @disjointFace_poly_semilinear_simultaneous_uniqueness_3D
#check @concrete_disjointFace_poly_semilinear_witness_3D

/-- info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.laplacianR_topFaceHarm_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacianR_topFaceHarm_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.laplacianR_botFaceHarm_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacianR_botFaceHarm_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.tendsto_symmetric_angle_freq_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_symmetric_angle_freq_diff

/-- info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.eq_zero_of_intervalIntegral_mul_exp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eq_zero_of_intervalIntegral_mul_exp_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.disjointFace_laplace_mode_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjointFace_laplace_mode_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.disjointFace_poly_semilinear_simultaneous_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjointFace_poly_semilinear_simultaneous_uniqueness_3D

/-- info: 'MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.concrete_disjointFace_poly_semilinear_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms concrete_disjointFace_poly_semilinear_witness_3D
