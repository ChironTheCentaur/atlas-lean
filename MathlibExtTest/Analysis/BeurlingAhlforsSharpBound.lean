/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BeurlingAhlforsSharpBound

/-! Tests for `MathlibExt.Analysis.BeurlingAhlforsSharpBound`. -/

set_option autoImplicit false

namespace MathlibExtTest.BeurlingAhlforsSharpBound

open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsInterpolation
open MathlibExt.Analysis.BeurlingAhlforsSharpBound

/-- Global constant `1.547` strictly improves Bañuelos–Janakiraman's `1.575`. -/
example {p : ℝ} (hp : 1 < p) : beurlingNorm p ≤ (1547 / 1000 : ℝ) * (pstar p - 1) :=
  beurlingNorm_le_sharp hp

/-- At `p = 4`, `‖B‖₄ ≤ 1.547 * 3 = 4.641`. -/
example : beurlingNorm 4 ≤ 4641 / 1000 := by
  have h := beurlingNorm_le_sharp (p := 4) (by norm_num)
  rw [pstar_eq_self (by norm_num)] at h
  norm_num at h ⊢
  exact h

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsSharpBound.isBound_interp_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsSharpBound.isBound_interp_general

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsSharpBound.isBound_sharp_ge_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsSharpBound.isBound_sharp_ge_two

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsSharpBound.isBound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsSharpBound.isBound_sharp

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsSharpBound.beurlingNorm_le_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsSharpBound.beurlingNorm_le_sharp

end MathlibExtTest.BeurlingAhlforsSharpBound
