/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.PackedSubdivision

set_option autoImplicit false

-- One rounded level at `t = 1/4` (`p = 1`, `q = 2`) on `[8, 4]`: `⌊(3·8 + 1·4)/4⌋ = 7`, in both
-- forms; then two levels on `[8, 4, 0]`.
example : Nat.dcN (2 ^ 2 - 1) 1 2 (fun j => [8, 4].getD j 0) 1 = 7 := by decide
example : bernsteinPolynomial.deCasteljauFloor 1 2 (fun j => ([8, 4].getD j 0 : ℤ)) 1 = 7 := by
  decide
example : (Nat.dcN (2 ^ 2 - 1) 1 2 (fun j => [8, 4, 0].getD j 0) 2 : ℤ) =
    bernsteinPolynomial.deCasteljauFloor 1 2 (fun j => ([8, 4, 0].getD j 0 : ℤ)) 2 :=
  Nat.dcN_eq_deCasteljauFloor (by norm_num) 2 _

-- Negative control: the level is rounded down, not up.
example : Nat.dcN (2 ^ 2 - 1) 1 2 (fun j => [8, 5].getD j 0) 1 ≠ 8 := by decide

/--
info: 'Nat.dcN_eq_deCasteljauFloor' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Nat.dcN_eq_deCasteljauFloor

/--
info: 'Nat.lvlF_iterate_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lvlF_iterate_lt

/--
info: 'Nat.dcN_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.dcN_sub_le

/--
info: 'Nat.lanes_halfLP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanes_halfLP

/--
info: 'Nat.lanes_halfRP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanes_halfRP
