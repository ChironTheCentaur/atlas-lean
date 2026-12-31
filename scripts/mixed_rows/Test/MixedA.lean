/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA

/-!
# Proposition 3.7 (a) of Jaswal (2026): statement and axiom pins

`mixedACheck` proves the check `MixedACheck` exactly as BB1-R2 ported it; the pieces it rests on
(the case (a) reader `mixedA_tests_of`, the triple chart `triple_chart_C`, the cover by sorted
charts `tripleTest_of_sorted`, the fast root binding `Terms.acceptsF_accepts`) use only the
standard axioms.
-/

@[expose] public section

open D4Packing.Reduction

example : MixedACheck := Mixed.mixedACheck

/--
info: 'D4Packing.Reduction.Mixed.mixedACheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.Mixed.mixedACheck

/--
info: 'D4Packing.Reduction.mixedA_tests_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.mixedA_tests_of

/--
info: 'D4Packing.Reduction.triple_chart_C' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.triple_chart_C

/--
info: 'D4Packing.Reduction.tripleTest_of_sorted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.tripleTest_of_sorted

/--
info: 'PackedBernstein.Terms.acceptsF_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PackedBernstein.Terms.acceptsF_accepts
