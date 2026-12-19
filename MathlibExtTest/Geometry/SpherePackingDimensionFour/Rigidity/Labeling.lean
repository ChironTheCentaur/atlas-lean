/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Labeling

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Labeling`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Rigidity.mulVec_dot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.mulVec_dot

/--
info:
'D4Packing.Rigidity.orth_dot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.orth_dot

/--
info:
'D4Packing.Rigidity.orthT_dot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.orthT_dot

/--
info:
'D4Packing.Rigidity.sum_comm3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.sum_comm3

/--
info:
'D4Packing.Rigidity.sum_dot_eq_trace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.sum_dot_eq_trace

/--
info:
'D4Packing.Rigidity.labErr_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.labErr_eq

/--
info:
'D4Packing.Rigidity.labErr_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.labErr_nonneg

/--
info:
'D4Packing.Rigidity.labErr_bdd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.labErr_bdd

/--
info:
'D4Packing.Rigidity.tsig_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.tsig_le

/--
info:
'D4Packing.Rigidity.exists_best'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.exists_best

/--
info:
'D4Packing.Rigidity.tsig_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.tsig_nonneg

/--
info:
'D4Packing.Rigidity.dsq_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dsq_nonneg

/--
info:
'D4Packing.Rigidity.exists_label'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.exists_label

/--
info:
'D4Packing.Rigidity.dsq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dsq_le

/--
info:
'D4Packing.Rigidity.dsq_le_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dsq_le_iff
