/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D`
-/

namespace MathlibExtTest.LaunchCoordDeriv3D

open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D.launch_cylS_fderiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms launch_cylS_fderiv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D.launch_cylL_fderiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms launch_cylL_fderiv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D.launch_dir_fderiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms launch_dir_fderiv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D.box_launch_lam_fderiv_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_launch_lam_fderiv_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D.norm_lD_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_lD_sub_le

/-- The derivative of `λ` at the point `(λ, 1, 0)`-direction `v = (2, 1, 0)` kills the
azimuthal direction `e₂` (only `v₀` and `s` enter). -/
example : lD (EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = 0 := by
  rw [lD_apply, sD_apply]; simp

end MathlibExtTest.LaunchCoordDeriv3D
