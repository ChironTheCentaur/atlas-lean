/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchAxisCone3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchAxisCone3D`
-/

namespace MathlibExtTest.LaunchAxisCone3D

open MathlibExt.Analysis.Scattering.LaunchAxisCone3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchAxisCone3D.cone_gauss_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_gauss_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchAxisCone3D.cone_true_lam_ge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_true_lam_ge

/-- info:
'MathlibExt.Analysis.Scattering.LaunchAxisCone3D.pow_mul_gauss_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pow_mul_gauss_le

end MathlibExtTest.LaunchAxisCone3D
