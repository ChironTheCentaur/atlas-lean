/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicVanishing3D

/-!
# Axiom Verification for `IsotropicVanishing3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.exists_weak_subseq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.exists_weak_subseq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.continuous_toE9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.continuous_toE9

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.coeFn_fieldL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.coeFn_fieldL2

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.frob_comm'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.frob_comm'

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.inner_fieldL2_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.inner_fieldL2_right

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.inner_fieldL2_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.inner_fieldL2_left

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.inner_fieldL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.inner_fieldL2

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.norm_fieldL2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.norm_fieldL2_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.closedBall_subset_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.closedBall_subset_box

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.norm_sq_fieldL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.norm_sq_fieldL2

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.exists_sup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.exists_sup_bound

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.integral_frobSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.integral_frobSq_pos

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.continuous_testField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.continuous_testField

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.frob_testField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.frob_testField

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.hatH_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.hatH_eq_inner

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.inner_slice_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.inner_slice_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.mem_closure_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.mem_closure_of_weak

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.mem_nearSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.mem_nearSet

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.continuous_sliceField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.continuous_sliceField

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.slice_integral_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.slice_integral_eq_inner

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.convex_nearSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.convex_nearSet

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.smul_mem_nearSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.smul_mem_nearSet

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.nearSet_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.nearSet_mono

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.norm_sq_le_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.norm_sq_le_of_frame

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.exists_lower_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.exists_lower_near

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.exists_isNearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.exists_isNearSlice

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.InGauge.weakGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.InGauge.weakGauge

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.eq_zero_of_unseen_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.eq_zero_of_unseen_weak

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicVanishing3D.eq_zero_of_unseen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicVanishing3D.eq_zero_of_unseen
