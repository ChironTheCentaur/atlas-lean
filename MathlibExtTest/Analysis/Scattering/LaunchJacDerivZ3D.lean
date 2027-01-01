/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D`
-/

namespace MathlibExtTest.LaunchJacDerivZ3D

open MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D.boxUZΔ_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boxUZΔ_apply

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D.hasFDerivAt_boxU'_Z'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_boxU'_Z

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D.norm_boxUZΔ_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_boxUZΔ_apply_le

end MathlibExtTest.LaunchJacDerivZ3D
