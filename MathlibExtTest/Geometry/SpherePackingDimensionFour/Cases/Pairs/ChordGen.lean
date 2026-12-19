/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ChordGen

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ChordGen`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CasePairs.K1_lt_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.K1_lt_of_lt

/--
info:
'D4Packing.CasePairs.close_gen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.close_gen
