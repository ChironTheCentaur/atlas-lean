/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootCheck
import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootLiteral
import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootTerms

set_option autoImplicit false

set_option Elab.async false

open D4Packing.Scalar.Dep D4Packing.Scalar.Dep.Root

-- Negative controls, run by the kernel on the real data: one lane of slice 3 raised by one, one
-- lane of slice 44 lowered by one, and slice 44 against the terms without their first term
-- (`(0, 1, …)`, which slice 0 does not see), all fail the check.
example : sliceCheck termsLit (rootS 3 + 2 ^ (66 * 5)) 3 = false := by decide +kernel
example : sliceCheck termsLit (rootS 44 - 2 ^ (66 * 3740)) 44 = false := by decide +kernel
example : sliceCheck (termsLit.drop 1) (rootS 44) 44 = false := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.Root.W_pos' does not depend on any axioms
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.W_pos

/--
info: 'D4Packing.Scalar.Dep.Root.mR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.mR_eq

/--
info: 'D4Packing.Scalar.Dep.Root.mB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.mB_eq

/--
info: 'D4Packing.Scalar.Dep.Root.SL_val' does not depend on any axioms
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.SL_val

/--
info: 'D4Packing.Scalar.Dep.Root.termsOK_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.termsOK_spec

/--
info: 'D4Packing.Scalar.Dep.Root.packL_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.packL_eq

/--
info: 'D4Packing.Scalar.Dep.Root.rep_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.rep_one_eq

/--
info: 'D4Packing.Scalar.Dep.Root.getD_map_sg' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.getD_map_sg

/--
info: 'D4Packing.Scalar.Dep.Root.termP_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.termP_eq

/--
info: 'D4Packing.Scalar.Dep.Root.sliceMs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.sliceMs_eq

/--
info: 'D4Packing.Scalar.Dep.Root.natAbs_coef_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.natAbs_coef_lt

/--
info: 'D4Packing.Scalar.Dep.Root.monoP_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.monoP_lt

/--
info: 'D4Packing.Scalar.Dep.Root.monoP_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.monoP_sub

/--
info: 'D4Packing.Scalar.Dep.Root.convS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.convS_eq

/--
info: 'D4Packing.Scalar.Dep.Root.HF_HF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.HF_HF_eq

/--
info: 'D4Packing.Scalar.Dep.Root.bin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.bin_le

/--
info: 'D4Packing.Scalar.Dep.Root.unS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.unS_eq

/--
info: 'D4Packing.Scalar.Dep.Root.bernE_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.bernE_eq

/--
info: 'D4Packing.Scalar.Dep.Root.lanePack_shl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.lanePack_shl

/--
info: 'D4Packing.Scalar.Dep.Root.sliceCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.sliceCheck_sound

/--
info: 'D4Packing.Scalar.Dep.Root.sliceCheck_lt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.sliceCheck_lt
