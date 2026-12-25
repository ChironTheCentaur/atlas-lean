/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D

/-!
# Axiom Verification for `NearConstantGaugedExample3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.iteratedFDeriv_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.iteratedFDeriv_slice

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_slice

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.eventually_small_of_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.eventually_small_of_param

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.prof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.prof

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rot

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotF

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.norm_sq_eq3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.norm_sq_eq3

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.norm_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.norm_rot

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rot_neg_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rot_neg_rot

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotF_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotF_neg

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rot_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_ang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_ang

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_rotF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_rotF

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_rotF_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_rotF_t

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_prof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_prof

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.fderiv_rotF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.fderiv_rotF_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.hasDerivAt_ang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.hasDerivAt_ang

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.angD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.angD

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.single_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.single_add

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.col0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.col0

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.col2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.col2

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.abs_apply_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.abs_apply_le_norm

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.prof_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.prof_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.prof_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.prof_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotF_of_norm_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotF_of_norm_ge

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotF_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotF_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotL

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotL_apply

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.fderiv_rotF_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.fderiv_rotF_core

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotM

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.clmToMat_rotL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.clmToMat_rotL

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.pushforwardMatAt_rotM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.pushforwardMatAt_rotM

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rIn

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rOut

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rIn_sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rIn_sq_lt

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotDiffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotDiffeo

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotDiffeo_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotDiffeo_F

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotDiffeo_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotDiffeo_G

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotDiffeo_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.rotDiffeo_fix

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.norm_rotF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.norm_rotF

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.push_one_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.push_one_core

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.push_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.push_smul_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.jacP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.jacP

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.jacP_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.jacP_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_jacP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_jacP

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.qe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.qe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_qe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_qe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.qe_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.qe_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.qe_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.qe_out

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.eventually_mSmall_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.eventually_mSmall_push

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_prof'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_prof'

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.exists_deriv_prof_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.exists_deriv_prof_ne

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.pushforwardMatAt_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.pushforwardMatAt_ne_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.exists_push_one_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.exists_push_one_ne

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.frobSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.frobSq_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.frobSq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.frobSq_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_qe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_qe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.integral_frobSq_push_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.integral_frobSq_push_pos

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_sq_lt

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.contDiff_bump

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_le_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_rotF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.bump_rotF

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.norm_lt_of_bump_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.norm_lt_of_bump_ne

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gaugedP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gaugedP

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gaugedP_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gaugedP_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.push_one_eq_of_bump_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.push_one_eq_of_bump_ne

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gaugedP_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gaugedP_out

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.symm_push_gaugedP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.symm_push_gaugedP

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.elliptic_of_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.elliptic_of_entries

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gapLe_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gapLe_congr

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_one_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_one_entries

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.hasCompactSupport_bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.hasCompactSupport_bump

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.exists_mSmall_bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.exists_mSmall_bump

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_gaugedP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_gaugedP

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_frobSq_gaugedP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.continuous_frobSq_gaugedP

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gauged_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gauged_family

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.tendsto_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.tendsto_rhs

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gauge_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.gauge_needed

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.push_of_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.push_of_fix

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.log_stability_needs_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D.log_stability_needs_gauge
