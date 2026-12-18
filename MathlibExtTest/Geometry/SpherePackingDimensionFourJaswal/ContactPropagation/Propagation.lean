/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.ContactPropagation.Propagation

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.ContactPropagation.Propagation`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.ContactPropagation.IsFrame.neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.ContactPropagation.IsFrame.neg

/--
info:
'D4Packing.ContactPropagation.propagate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.ContactPropagation.propagate
