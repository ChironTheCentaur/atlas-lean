/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCGOBox3D

/-!
# Axiom Verification for `NearConstantCGOBox3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_integral_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_integral_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.boxSetND_eq_crBoxSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.boxSetND_eq_crBoxSet

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.face_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.face_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.fderiv_ofReal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.fderiv_ofReal_apply

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.eq_zero_of_forall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.eq_zero_of_forall_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.memLp_indicator_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.memLp_indicator_box

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.box_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.box_identity

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.jetOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.jetOf

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.jetOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.jetOf_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.memLp_smul_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.memLp_smul_single

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.memLp_jetOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.memLp_jetOf

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_sq_jetOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_sq_jetOf

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.toH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.toH1

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.toH1_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.toH1_coe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.embH1_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.embH1_coe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_sq_of_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_sq_of_coe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.h1AnisoBilin_of_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.h1AnisoBilin_of_coe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.box_subset_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.box_subset_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.exists_bound_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.exists_bound_of_box

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.integral_indicator_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.integral_indicator_mul

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.fderiv_eq_zero_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.fderiv_eq_zero_off

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.setIntegral_re_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.setIntegral_re_im

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.weakGrad_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.weakGrad_box

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.weakDiv_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.weakDiv_box

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.weakGrad_box_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.weakGrad_box_parts

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_one_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_one_add_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.memLp_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.memLp_flux

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.weakDiv_box_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.weakDiv_box_parts

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.solution_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.solution_of_tests

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.integrable_bilin_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.integrable_bilin_box

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_le_sqrt_of_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.norm_le_sqrt_of_coe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.re_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.re_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.im_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.im_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.contDiff_fderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.contDiff_fderiv_apply

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.divAnisoOpR_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.divAnisoOpR_parts

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.isAnisoElliptic_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.isAnisoElliptic_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.harmonic_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.harmonic_solution

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.transferLe_of_bilin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCGOBox3D.transferLe_of_bilin
