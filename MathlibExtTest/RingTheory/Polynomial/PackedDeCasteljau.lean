/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.PackedDeCasteljau

set_option autoImplicit false

open Nat bernsteinPolynomial

/-- Two packed levels on 12-bit lanes equal two list levels. -/
example : (avgPacked 12 5)^[2] (ofLanes 12 [900, 13, 400, 2000, 77]) =
    ofLanes 12 ((avgList)^[2] [900, 13, 400, 2000, 77]) := by decide +kernel

/-- Entry 1 after two levels is the rounded de Casteljau value starting at index 1. -/
example : (((avgList)^[2] [900, 13, 400, 2000, 77]).getD 1 0 : ℤ) =
    deCasteljauFloor 1 1 (fun i => (([900, 13, 400, 2000, 77].getD (i + 1) 0 : ℕ) : ℤ)) 2 :=
  getD_avgList_iterate _ 2 1 (by decide)

/--
info: 'bernsteinPolynomial.lane_avgPacked_iterate_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bernsteinPolynomial.lane_avgPacked_iterate_le

/--
info: 'bernsteinPolynomial.deCasteljauFloor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bernsteinPolynomial.deCasteljauFloor_le

/--
info: 'bernsteinPolynomial.deCasteljauFloor_add_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bernsteinPolynomial.deCasteljauFloor_add_const
