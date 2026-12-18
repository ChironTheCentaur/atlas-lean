/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LemmaE1c.InnerLosses

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LemmaE1c.InnerLosses`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CasePairs.inner_loss'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.inner_loss

/--
info:
'D4Packing.CasePairs.concave_gt_of_extreme'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.concave_gt_of_extreme
