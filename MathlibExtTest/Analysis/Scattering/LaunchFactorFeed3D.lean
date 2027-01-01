/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchFactorFeed3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchFactorFeed3D`
-/

namespace MathlibExtTest.LaunchFactorFeed3D

open MathlibExt.Analysis.Scattering.LaunchFactorFeed3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorFeed3D.rel_tensor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_tensor

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorFeed3D.factor_bounds_of_rel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms factor_bounds_of_rel

example : √2 ≤ 2 := sqrt_two_le_two

end MathlibExtTest.LaunchFactorFeed3D
