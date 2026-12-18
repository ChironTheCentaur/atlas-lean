/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Eig

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Eig`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.apply_eb'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.apply_eb

/--
info:
'D4Packing.Bridge.inner_apply_eq_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inner_apply_eq_sum

/--
info:
'D4Packing.Bridge.norm_sq_eq_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.norm_sq_eq_sum

/--
info:
'D4Packing.Bridge.finrank_eigSpan'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.finrank_eigSpan

/--
info:
'D4Packing.Bridge.eigSpan_coord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.eigSpan_coord

/--
info:
'D4Packing.Bridge.le_eigenvalue_of_subspace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.le_eigenvalue_of_subspace

/--
info:
'D4Packing.Bridge.eigSpan_Iic_rayleigh'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.eigSpan_Iic_rayleigh

/--
info:
'D4Packing.Bridge.eig_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.eig_mono

/--
info:
'D4Packing.Bridge.eig_interlace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.eig_interlace

/--
info:
'D4Packing.Bridge.sq_eq_min_max'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.sq_eq_min_max

/--
info:
'D4Packing.Bridge.seq_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.seq_bound

/--
info:
'D4Packing.Bridge.sum_sq_eig_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.sum_sq_eig_ge
