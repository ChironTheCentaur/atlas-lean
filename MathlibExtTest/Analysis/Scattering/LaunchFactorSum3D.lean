/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchFactorSum3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchFactorSum3D`
-/

namespace MathlibExtTest.LaunchFactorSum3D

open MathlibExt.Analysis.Scattering.LaunchFactorSum3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorSum3D.factor_bounds_of_rels'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms factor_bounds_of_rels

end MathlibExtTest.LaunchFactorSum3D
