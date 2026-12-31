/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxCurveTaylor3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoxCurveTaylor3D`
-/

namespace MathlibExtTest.BoxCurveTaylor3D

open MathlibExt.Analysis.Scattering.BoxCurveTaylor3D

/-- Control: a constant map has zero third derivative, so its remainder bound is `0`. -/
example (x y c : ℝ) : ‖(fun _ : ℝ => c) (x + y) - taylor2 (fun _ : ℝ => c) x y‖ ≤ 0 / 2 * ‖y‖ ^ 3 :=
  taylor2_remainder_le (fun _ _ => contDiffAt_const) (fun _ _ => by
    simp [iteratedFDeriv_const_of_ne (by norm_num : (3 : ℕ) ≠ 0)])

/-- info:
'MathlibExt.Analysis.Scattering.BoxCurveTaylor3D.taylor2_remainder_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms taylor2_remainder_le

/-- info:
'MathlibExt.Analysis.Scattering.BoxCurveTaylor3D.box_taylor_remainder_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_taylor_remainder_le

end MathlibExtTest.BoxCurveTaylor3D
