/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D

/-! Axiom guards and checks for `TrueFamFamilyCore3D`. -/

namespace MathlibExtTest.Analysis.Scattering.TrueFamFamilyCore3D

open MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D.hasDerivAt_vel_of_line' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_vel_of_line

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D.clamp_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clamp_right

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D.clamp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clamp_left

/-- The clamp is not the identity: with `[a, b] = [0, 0]`, `δ = 1` it stays below `2`. -/
example : clamp 0 0 1 10 < 2 := by
  simpa using (clamp_right (a := 0) (b := 0) (δ := 1) le_rfl le_rfl one_pos
    (by norm_num : (0 : ℝ) < 10)).2

end MathlibExtTest.Analysis.Scattering.TrueFamFamilyCore3D
