/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D`
-/

namespace MathlibExtTest.LaunchJacDerivZF3D

open MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D.hasFDerivAt_gamZ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_gamZ

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D.abs_gamZ'_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_gamZ'_apply_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D.frozenV'_own_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozenV'_own_eq

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D.frozenVZΔ_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozenVZΔ_apply

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D.hasFDerivAt_frozenV'_Z'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_frozenV'_Z

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D.norm_frozenVZΔ_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_frozenVZΔ_apply_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D.norm_jacZ_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_jacZ_sub_le

end MathlibExtTest.LaunchJacDerivZF3D
