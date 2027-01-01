/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchGaussDeriv3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchGaussDeriv3D`
-/

namespace MathlibExtTest.LaunchGaussDeriv3D

open MathlibExt.Analysis.Scattering.LaunchGaussDeriv3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchGaussDeriv3D.launch_gauss_fderiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms launch_gauss_fderiv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchGaussDeriv3D.abs_gaussD_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_gaussD_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchGaussDeriv3D.abs_gaussD_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_gaussD_le

/-- The Gaussian's derivative vanishes at the top. -/
example (c : ℝ) : gaussD c 0 = 0 := by simp [gaussD]

end MathlibExtTest.LaunchGaussDeriv3D
