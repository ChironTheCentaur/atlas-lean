/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.GramFrame

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.GramFrame`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.inner_ofLp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inner_ofLp

/--
info:
'D4Packing.Bridge.norm_sq_ofLp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.norm_sq_ofLp

/--
info:
'D4Packing.Bridge.tauA_ex'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.tauA_ex

/--
info:
'D4Packing.Bridge.root2_inj'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.root2_inj

/--
info:
'D4Packing.Bridge.tauA_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.tauA_spec

/--
info:
'D4Packing.Bridge.tauA_inj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.tauA_inj

/--
info:
'D4Packing.Bridge.u_tauA'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.u_tauA

/--
info:
'D4Packing.Bridge.lemGramframe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lemGramframe
