/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB

/-!
# Proposition 3.7 (b) of Jaswal (2026): statement and axiom pins

`mixedBCheck` proves the check `MixedBCheck` exactly as BB1-R2 ported it; the pieces it rests on
(the case (b) reader `mixedB_tests_of`, the cap-credit chart `pairB_credit_chart`, the cover by
cut charts `SplitT.mem_leaves`, the pair piece `pairB_piece`) use only the standard axioms.
-/

@[expose] public section

open D4Packing.Reduction

example : MixedBCheck := Mixed.mixedBCheck

/--
info: 'D4Packing.Reduction.Mixed.mixedBCheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.Mixed.mixedBCheck

/--
info: 'D4Packing.Reduction.mixedB_tests_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.mixedB_tests_of

/--
info: 'D4Packing.Reduction.pairB_credit_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.pairB_credit_chart

/--
info: 'D4Packing.Reduction.SplitT.mem_leaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.SplitT.mem_leaves

/--
info: 'D4Packing.Reduction.pairB_piece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.pairB_piece
