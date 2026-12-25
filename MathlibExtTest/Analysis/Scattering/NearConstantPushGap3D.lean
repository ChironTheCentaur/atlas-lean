/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantPushGap3D

/-!
# Axiom Verification for `NearConstantPushGap3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.dtnGap_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.dtnGap_push

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.gapLe_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.gapLe_push

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.abs_bilin_push_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.abs_bilin_push_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.oneMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.oneMat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.continuous_oneMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.continuous_oneMat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.abs_bilin_push_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.abs_bilin_push_sub_one_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.weak_div_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.weak_div_on

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divFree_push_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divFree_push_on

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divCol

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.continuous_divCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.continuous_divCol

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.sum_integral_eq_neg_divCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.sum_integral_eq_neg_divCol

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divCol_eq_zero_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divCol_eq_zero_on

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divCol_push_sub_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divCol_push_sub_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.integral_gradVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.integral_gradVec_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.integral_divCol_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.integral_divCol_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.coeff_div_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.coeff_div_rhs

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.fderiv_ofReal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.fderiv_ofReal_apply

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.ew_imag_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.ew_imag_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.norm_ew_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.norm_ew_sub_one_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.hasCompactSupport_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.hasCompactSupport_entry

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.entry_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.entry_eventually_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divCol_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.divCol_eq_zero_of_notMem

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.weak_divCol_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.weak_divCol_complex

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.sum_hatH_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.sum_hatH_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.norm_sum_hatH_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.norm_sum_hatH_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantPushGap3D.norm_sum_hatH_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantPushGap3D.norm_sum_hatH_le_of_ball
