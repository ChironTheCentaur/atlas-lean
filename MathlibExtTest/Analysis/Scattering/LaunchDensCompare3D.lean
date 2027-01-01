/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchDensCompare3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchDensCompare3D`
-/

namespace MathlibExtTest.LaunchDensCompare3D

open MathlibExt.Analysis.Scattering.LaunchDensCompare3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchDensCompare3D.box_det_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_det_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchDensCompare3D.abs_det3_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_det3_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchDensCompare3D.det_fderiv_inv_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms det_fderiv_inv_mul

end MathlibExtTest.LaunchDensCompare3D
