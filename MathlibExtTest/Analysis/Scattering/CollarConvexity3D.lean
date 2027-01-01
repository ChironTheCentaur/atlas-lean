/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarConvexity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CollarConvexity3D`
-/

namespace MathlibExtTest.CollarConvexity3D

open Real MathlibExt.Analysis.Scattering.CollarConvexity3D

/-- Doubling at a sample point: `x = 1`, `v = -1`, `m = 1`, `s = 4` (`v² = 1 ≤ 2`, `m s² = 16`). -/
example : 2 * (1 : ℝ) ≤ 1 + (-1) * 4 + 1 / 2 * 4 ^ 2 :=
  doubles_of_far (v := -1) (m := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) le_rfl

/-- Control: the doubling threshold `m s² ≥ 16 x` cannot be lowered to `m s² ≥ 4 x`
(`x = 1`, `m = 1`, `s = 2`, `v = -√2`, i.e. `v² = 2 = 2 m x`): `x + v s + m s²/2 < 2x`. -/
example : (1 : ℝ) + (-√2) * 2 + 1 / 2 * 2 ^ 2 < 2 * 1 := by
  have : (1.4 : ℝ) < √2 := by
    rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.doubles_of_far' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms doubles_of_far

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.far_conj_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms far_conj_le

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.shallow_vel_sq_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shallow_vel_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.stays_out' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stays_out

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.entry_transversal_pos' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_transversal_pos

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.exit_transversal' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exit_transversal

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.chordWindow_of_radial_convex' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chordWindow_of_radial_convex

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.flat_tangent' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flat_tangent

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.reentry_without_convexity' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reentry_without_convexity

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.chordWindow_radialExt' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chordWindow_radialExt

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.incoming_ray_reenters' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms incoming_ray_reenters

/-- info: 'MathlibExt.Analysis.Scattering.CollarConvexity3D.radialExt_norm_ge' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms radialExt_norm_ge

end MathlibExtTest.CollarConvexity3D
