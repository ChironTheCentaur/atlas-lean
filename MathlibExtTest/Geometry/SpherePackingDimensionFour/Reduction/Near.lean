/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Near

/-!
# Proposition 3.5 of Jaswal (2026): statement and axiom pins

`nearCheck` proves the check `NearCheck` exactly as BB1-R2 ported it; the pieces it rests on (the
generic Lemma 3.4 reader `radialCapTests_of`, the cap-credit bound `fM_le_Gc`, the large-layout
root binding `Terms.acceptsD_accepts`) use only the standard axioms.
-/

@[expose] public section

open D4Packing.Reduction

example : NearCheck := Near.nearCheck

/--
info: 'D4Packing.Reduction.Near.nearCheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Near.nearCheck

/--
info: 'D4Packing.Reduction.radialCapTests_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radialCapTests_of

/--
info: 'D4Packing.Reduction.fM_le_Gc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fM_le_Gc

/--
info: 'PackedBernstein.Terms.acceptsD_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PackedBernstein.Terms.acceptsD_accepts
