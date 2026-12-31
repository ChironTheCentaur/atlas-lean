/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchCoordCompare3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchCoordCompare3D`
-/

namespace MathlibExtTest.LaunchCoordCompare3D

open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D

/-- At `λ = 0` the Gaussian bound reads `1 ≤ 2 (1 + c⁻¹)`. -/
example : (1 + |(0 : ℝ)|) ^ 2 * Real.exp (-(1 * 0 ^ 2)) ≤ 2 * (1 + 1⁻¹) :=
  sq_mul_gauss_le one_pos 0

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordCompare3D.launch_lam_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms launch_lam_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordCompare3D.abs_dir_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_dir_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordCompare3D.sq_mul_gauss_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sq_mul_gauss_le

end MathlibExtTest.LaunchCoordCompare3D
