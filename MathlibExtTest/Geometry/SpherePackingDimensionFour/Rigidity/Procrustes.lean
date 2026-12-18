/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Procrustes

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Procrustes`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Rigidity.refl_transpose'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.refl_transpose

/--
info:
'D4Packing.Rigidity.vecMulVec_mul_vecMulVec''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.vecMulVec_mul_vecMulVec'

/--
info:
'D4Packing.Rigidity.refl_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.refl_mul_self

/--
info:
'D4Packing.Rigidity.refl_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.refl_mem

/--
info:
'D4Packing.Rigidity.trace_vecMulVec_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.trace_vecMulVec_mul

/--
info:
'D4Packing.Rigidity.trace_refl_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.trace_refl_mul

/--
info:
'D4Packing.Rigidity.trace_refl_refl_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.trace_refl_refl_mul

/--
info:
'D4Packing.Rigidity.symm_psd_of_max'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.symm_psd_of_max

/--
info:
'D4Packing.Rigidity.exists_max'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.exists_max

/--
info:
'D4Packing.Rigidity.procrustes'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.procrustes
