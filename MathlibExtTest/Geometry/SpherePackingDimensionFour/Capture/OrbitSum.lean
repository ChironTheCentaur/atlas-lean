/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitSum

@[expose] public section

/-!
# Tests for `Capture.OrbitSum`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitSum`: each proved
declaration uses only `propext`, `Classical.choice` and `Quot.sound`. Then a toy instance: the
group `{1, −1}` acting on one coordinate, whose closure condition `decide` checks, and the orbit
sum of `y ↦ y` (an odd monomial) vanishes.
-/

/--
info:
'D4Packing.Capture.OrbitSum.LeftPerm.comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.LeftPerm.comp

/--
info:
'D4Packing.Capture.OrbitSum.leftPerm_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.leftPerm_id

/--
info:
'D4Packing.Capture.OrbitSum.image_comp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.image_comp_eq

/--
info:
'D4Packing.Capture.OrbitSum.sum_comp_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.sum_comp_left

/--
info:
'D4Packing.Capture.OrbitSum.sum_orbit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.sum_orbit

/--
info:
'D4Packing.Capture.OrbitSum.sum_orbit_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.sum_orbit_eq_zero

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.act_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.act_comp

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.act_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.act_injective

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.mem_toFinset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.mem_toFinset

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.leftPerm_of_closed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.leftPerm_of_closed

/--
info:
'D4Packing.Capture.OrbitSum.FamPerm.comp'
depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.FamPerm.comp

/--
info:
'D4Packing.Capture.OrbitSum.famPerm_id'
depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.famPerm_id

/--
info:
'D4Packing.Capture.OrbitSum.sum_fam_comp_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.sum_fam_comp_left

/--
info:
'D4Packing.Capture.OrbitSum.sum_orbit_fam'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.sum_orbit_fam

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.act_id''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.act_id'

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.famPerm_of_table'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.famPerm_of_table

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.OrbitSum

open D4Packing.Capture.OrbitSum

/-- The identity of one coordinate. -/
def one1 : SPerm 1 := ⟨id, fun _ => false⟩

/-- The negation of one coordinate. -/
def neg1 : SPerm 1 := ⟨id, fun _ => true⟩

/-- `{1, −1}` is closed under left composition by `−1`. -/
example : ∀ σ ∈ [one1, neg1], neg1.comp σ ∈ [one1, neg1] := by decide

/-- The witness map `−1` is a left permutation of `{1, −1}`. -/
example : LeftPerm (SPerm.toFinset [one1, neg1]) neg1.act :=
  SPerm.leftPerm_of_closed _ _ Function.surjective_id (by decide)

end MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.OrbitSum
