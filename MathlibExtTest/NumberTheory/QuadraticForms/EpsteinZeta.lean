/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.EpsteinZeta

open MetaMathlibExt

/--
info: 'MetaMathlibExt.epsteinZeta_binary_functionalEquation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms epsteinZeta_binary_functionalEquation

-- At `z = i` the form is `m² + n²`, which vanishes only at the origin.
example (p : ℤ × ℤ) (hp : p ≠ (0, 0)) : 0 < binaryQuadForm Complex.I p :=
  binaryQuadForm_pos (by simp) hp

-- `Z_i(0) = -1`.
example : epsteinZeta Complex.I (by simp) 0 = -1 :=
  epsteinZeta_zero _ _

-- The functional equation at `s = 2` and `s = -1`.
example : epsteinCompleted Complex.I (by simp) (-1) = epsteinCompleted Complex.I (by simp) 2 := by
  have h := epsteinCompleted_one_sub Complex.I (by simp) 2
  norm_num at h
  exact h
