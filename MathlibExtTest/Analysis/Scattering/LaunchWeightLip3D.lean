/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchWeightLip3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchWeightLip3D`
-/

namespace MathlibExtTest.LaunchWeightLip3D

open MathlibExt.Analysis.Scattering.LaunchWeightLip3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightLip3D.abs_ownBendWeight_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_ownBendWeight_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightLip3D.abs_launchMoment_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_launchMoment_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightLip3D.abs_kθ_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_kθ_sub_le

end MathlibExtTest.LaunchWeightLip3D
