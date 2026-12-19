/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.ThirtyThree

/-!
# Proposition 3.8 of Jaswal (2026): statement and axiom pins

`thirtyThreeCheck` proves the check `ThirtyThreeCheck` exactly as BB1-R2 ported it; the soundness
chain it rests on (root binding of a sum of products, the one-variable test, the one-point test
read-back) uses only the standard axioms.
-/

@[expose] public section

open D4Packing.Reduction

example : ThirtyThreeCheck := ThirtyThree.thirtyThreeCheck

/--
info: 'D4Packing.Reduction.ThirtyThree.thirtyThreeCheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ThirtyThree.thirtyThreeCheck

/--
info: 'PackedBernstein.Terms.sound_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PackedBernstein.Terms.sound_box

/--
info: 'D4Packing.Reduction.one_point_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_point_of

/--
info: 'D4Packing.Reduction.oneOK_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oneOK_spec
