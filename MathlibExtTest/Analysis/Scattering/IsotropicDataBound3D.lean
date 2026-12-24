/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicDataBound3D

/-!
# Axiom Verification for `IsotropicDataBound3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.closedBall_subset_openBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.closedBall_subset_openBox

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.norm_sq_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.norm_sq_ambient

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.tendsto_embH1_rmoll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.tendsto_embH1_rmoll

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.exists_radii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.exists_radii

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.exists_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.exists_restrict

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.exists_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.exists_extend

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.bilin_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.bilin_extend

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.harmonic_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.harmonic_restrict

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.continuous_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.continuous_lift

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.tendsto_bilin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.tendsto_bilin

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.pairing_eq_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.pairing_eq_of_tendsto

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.memLp_gradAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.memLp_gradAt

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.h1GradNormSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.h1GradNormSq_eq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.abs_integral_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.abs_integral_sum_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.memLp_mulGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.memLp_mulGrad

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.bilin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.bilin_eq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.lift_sub_grad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.lift_sub_grad_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.abs_bilin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.abs_bilin_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.integral_mulGrad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.integral_mulGrad_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicDataBound3D.dataBound_of_equal_dtn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicDataBound3D.dataBound_of_equal_dtn
