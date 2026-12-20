/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.Lanes

set_option autoImplicit false

open Nat

/-- Three 8-bit lanes pack little-endian. -/
example : ofLanes 8 [1, 2, 3] = 1 + 2 * 256 + 3 * 65536 := by decide +kernel

/-- One packed floor-average level equals the list-level floor averages. -/
example : avgPacked 8 4 (ofLanes 8 [10, 7, 100, 3]) = ofLanes 8 (avgList [10, 7, 100, 3]) := by
  decide +kernel

/-- The list-level averages, with the last lane averaged against `0`. -/
example : avgList [10, 7, 100, 3] = [8, 53, 51, 1] := by decide +kernel

/-- Negative control: a halved instead of averaged level is a different number. -/
example : avgPacked 8 4 (ofLanes 8 [10, 7, 100, 3]) ≠ ofLanes 8 [10, 7, 100, 3] / 2 := by
  decide +kernel

/--
info: 'Nat.avgPacked_ofLanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Nat.avgPacked_ofLanes

/--
info: 'Nat.ofLanes_shiftRight_mod' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Nat.ofLanes_shiftRight_mod
