/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D

/-!
# Axiom Verification for `IsotropicSliceInjective3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.contDiff_gradVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.contDiff_gradVec

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_mul

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_sub

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_sum

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_comm

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_mul_gradVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_mul_gradVec

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_div_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_div_antisymm

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gaugeDir_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gaugeDir_smul_one

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_gaugeDir_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_gaugeDir_grad

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_mul_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_mul_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.boxSetND_subset_closedBox3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.boxSetND_subset_closedBox3

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.memLp_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.memLp_box

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.Spanning.exists_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.Spanning.exists_lower

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integral_norm_sq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integrable_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.integrable_norm_sq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.sq_sum_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.sq_sum_le_norm

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.norm_sq_E9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.norm_sq_E9

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.exists_field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.exists_field_bound

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.exists_test_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.exists_test_bound

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.exists_field_of_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.exists_field_of_mem_span

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.eq_zero_of_mem_gaugeClosure_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.eq_zero_of_mem_gaugeClosure_of_near

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.InSlice.isNearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.InSlice.isNearSlice

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.eq_zero_of_mem_gaugeClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.eq_zero_of_mem_gaugeClosure

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.hasDerivAt_prodCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.hasDerivAt_prodCoord

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.contDiff_prodCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.contDiff_prodCoord

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_prodCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.gradVec_prodCoord

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.spanning_prodCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.spanning_prodCoord

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.div_prodCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.div_prodCoord

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.eq_zero_of_mem_gaugeClosure_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.eq_zero_of_mem_gaugeClosure_prod

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.slice_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D.slice_injective
