/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D

/-!
# Axiom Verification for `SubCubeSolenoidalCounterexample3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.frob_symm_curlMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.frob_symm_curlMat

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.contDiff_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.contDiff_pd

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.continuous_curlMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.continuous_curlMat

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.pd_pd_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.pd_pd_comm

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.integral_pd_mul_pd_mul_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.integral_pd_mul_pd_mul_pd

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.integrable_pd_mul_pd_mul_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.integrable_pd_mul_pd_mul_pd

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.integral_curlMat_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.integral_curlMat_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.memLp_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.memLp_comp

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.continuous_integral_comp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.continuous_integral_comp_mul

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.exists_bound_curlMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.exists_bound_curlMat

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.memLp_curlMat_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.memLp_curlMat_mul

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.curlForm_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.curlForm_eq_sum

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.continuous_curlForm_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.continuous_curlForm_left

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.continuous_curlForm_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.continuous_curlForm_right

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.curlForm_embH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.curlForm_embH1

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.eq_zero_of_sub_mem_H10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.eq_zero_of_sub_mem_H10

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.curlForm_lift_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.curlForm_lift_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.exists_solenoidal_kernel_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.exists_solenoidal_kernel_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.not_subCubeSolenoidalInjectiveNoSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.not_subCubeSolenoidalInjectiveNoSymm

/-- info: 'MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.exists_kernel_not_mem_gaugeClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SubCubeSolenoidalCounterexample3D.exists_kernel_not_mem_gaugeClosure
