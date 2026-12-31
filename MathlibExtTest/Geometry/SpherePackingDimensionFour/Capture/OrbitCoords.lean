/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitCoords

@[expose] public section

/-!
# Tests for `Capture.OrbitCoords`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitCoords`: each proved
declaration uses only `propext`, `Classical.choice` and `Quot.sound`. Then three checks: the frame
check of `Yq_act` fails for `sig1` with one sign flipped (so the `decide` in `Yq_gen1` can tell a
wrong signed permutation from the right one), the product of the generators acts by the product
of their signed permutations, and a two-element closure table gives a left permutation.
-/

/--
info:
'D4Packing.Capture.Files.wI_zero'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.wI_zero

/--
info:
'D4Packing.Capture.Files.wI_orth'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.wI_orth

/--
info:
'D4Packing.Capture.Files.WE_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.WE_zero

/--
info:
'D4Packing.Capture.Files.inner_eB_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_eB_left

/--
info:
'D4Packing.Capture.Files.inner_WE'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_WE

/--
info:
'D4Packing.Capture.Files.Yq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_eq

/--
info:
'D4Packing.Capture.Files.oU_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.oU_eq

/--
info:
'D4Packing.Capture.Files.oF_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.oF_zero

/--
info:
'D4Packing.Capture.Files.Yq_root'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_root

/--
info:
'D4Packing.Capture.Files.XBSym.ckI_col'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.ckI_col

/--
info:
'D4Packing.Capture.Files.Yq_gen1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_gen1

/--
info:
'D4Packing.Capture.Files.Yq_gen2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_gen2

/--
info:
'D4Packing.Capture.Files.XBSym.g_WE'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.g_WE

/--
info:
'D4Packing.Capture.Files.XBSym.Yq_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.Yq_act

/--
info:
'D4Packing.Capture.Files.XBSym.M_col'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.M_col

/--
info:
'D4Packing.Capture.Files.XBSym.two_mul_col'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.two_mul_col

/--
info:
'D4Packing.Capture.Files.XBSym.mul_orth'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.mul_orth

/--
info:
'D4Packing.Capture.Files.XBSym.mul_root'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.mul_root

/--
info:
'D4Packing.Capture.Files.XBSym.g_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.g_mul

/--
info:
'D4Packing.Capture.Files.XBSym.mul_perm_symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.mul_perm_symm

/--
info:
'D4Packing.Capture.Files.XBSym.act_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.act_mul

/--
info:
'D4Packing.Capture.Files.XBSym.Yq_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.Yq_mul

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.leftPerm_of_table'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.leftPerm_of_table

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.OrbitCoords

open D4Packing.Capture.Files D4Packing.Capture.OrbitSum

set_option maxRecDepth 100000

/-- `sig1` with the sign of coordinate `0` flipped. -/
def bad1 : SPerm 96 where
  p := sig1.p
  neg c := if c = 0 then !sig1.neg c else sig1.neg c

/-- The frame check of `Yq_act` rejects the corrupted signed permutation. -/
example : ¬ ∀ c k, ∑ m, gen1.M k m * wI (ri (bad1.p c)) (ci (bad1.p c)) m =
    (if bad1.neg c then -2 else 2) * wI (ri c) (ci c) k := by decide

/-- And it also rejects `sig2` for `gen1`. -/
example : ¬ ∀ c k, ∑ m, gen1.M k m * wI (ri (sig2.p c)) (ci (sig2.p c)) m =
    (if sig2.neg c then -2 else 2) * wI (ri c) (ci c) k := by decide

example (x : D4Packing.Capture.Files.XB) :
    Yq ((gen1.mul gen2).act x) = (sig1.comp sig2).act (Yq x) :=
  gen1.Yq_mul gen2 sig1 sig2 Yq_gen1 Yq_gen2 x

/-- The identity on one coordinate. -/
def one1 : SPerm 1 := ⟨id, fun _ => false⟩

/-- The sign change on one coordinate. -/
def neg1 : SPerm 1 := ⟨id, fun _ => true⟩

example : LeftPerm (SPerm.toFinset [one1, neg1]) neg1.act :=
  SPerm.leftPerm_of_table [one1, neg1] neg1 Function.surjective_id ![1, 0] (by decide)

end MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.OrbitCoords
