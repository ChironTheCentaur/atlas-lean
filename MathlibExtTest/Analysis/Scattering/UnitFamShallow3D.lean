/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.UnitFamShallow3D

/-!
# Tests for `UnitFamShallow3D` (the (S) row)

Axiom guards; a numeric instance of the algebra; and a **control**: the constant `3/2` of the
row is the cut's own (`x λ² < 3κ`), so it cannot be lowered to `1` (`x = A = 1`, `m = 2`,
`κ = 1`, `λ² = 29/10 < 3`: then `N² = 29/10` but `m x T² = 2`).
-/

namespace MathlibExtTest.UnitFamShallow3D

open MathlibExt.Analysis.Scattering.UnitFamShallow3D

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamShallow3D.shallowS_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shallowS_of_cut

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamShallow3D.shallow_sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shallow_sq_lt

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamShallow3D.norm_tan_launch_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_tan_launch_ge

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamShallow3D.hasDerivAt_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_X

/-- The algebra at `x = A = T = 1`, `m = 2`, `κ = 1`, `λ = 1`, `s = 1`: `1 < 3`. -/
example : (1 * ((1 : ℝ) ^ 2 * 1)) ^ 2 < 3 / 2 * 2 * 1 * (1 * 1) ^ 2 :=
  shallow_sq_lt (κ := 1) (A := 1) one_pos zero_le_one (by norm_num) (by norm_num) (by norm_num)
    one_pos

/-- **Control**: the cut allows `N² = 29/10 > m x T² = 2`, so `3/2` cannot become `1`. -/
example : ∃ x lam κ m A T : ℝ, 0 < x ∧ κ = A ^ 2 * m / 2 ∧ x * A ≤ T ∧ x * lam ^ 2 < 3 * κ ∧
    ¬ (x ^ 2 * lam) ^ 2 < 1 * m * x * T ^ 2 :=
  ⟨1, √(29 / 10), 1, 2, 1, 1, one_pos, by norm_num, by norm_num,
    by rw [Real.sq_sqrt (by norm_num)]; norm_num,
    by rw [show (1 : ℝ) ^ 2 * √(29 / 10) = √(29 / 10) by ring, Real.sq_sqrt (by norm_num)]; norm_num⟩

end MathlibExtTest.UnitFamShallow3D
