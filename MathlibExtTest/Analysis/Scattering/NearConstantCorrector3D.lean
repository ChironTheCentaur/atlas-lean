/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCorrector3D

/-!
# Axiom Verification for `NearConstantCorrector3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_norm_sq_cvec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_norm_sq_cvec

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_sq_cvec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_sq_cvec

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.norm_sq_le_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.norm_sq_le_symbol

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.continuous_perMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.continuous_perMode

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.mFourier_neg_eq_perMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.mFourier_neg_eq_perMode

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.hasSum_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.hasSum_box

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.contDiff_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.contDiff_ew

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.ew_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.ew_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.fderiv_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.fderiv_ew

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.exists_cutoff_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.exists_cutoff_ew

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.coeff_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.coeff_grad

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.coeff_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.coeff_div

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.mode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.mode_bound

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.inner_freq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.inner_freq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.modeVec_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.modeVec_symbol

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.norm_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.norm_half

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.ew_modeVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.ew_modeVec

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.memLp_mul_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.memLp_mul_ew

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.hasSum_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.hasSum_modes

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.linear_estimate_of_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.linear_estimate_of_symbol

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.linear_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.linear_estimate

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_norm_sq_flux_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_norm_sq_flux_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.memLp_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.memLp_flux

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_norm_sq_nullVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_norm_sq_nullVec

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.integrable_frobSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.integrable_frobSq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.absorb_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.absorb_estimate

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.corrector_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.corrector_estimate

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_sq_nullVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.sum_sq_nullVec

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.inv_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.inv_ew

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.isWeakDivFree_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.isWeakDivFree_exp

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.isWeakDivFree_of_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.isWeakDivFree_of_solution

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCorrector3D.solution_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCorrector3D.solution_estimate
