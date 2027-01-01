/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchWeightConj3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchWeightConj3D`
-/

namespace MathlibExtTest.LaunchWeightConj3D

open MathlibExt.Analysis.Scattering.LaunchWeightConj3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightConj3D.weightConj_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weightConj_eq

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightConj3D.exp_max_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exp_max_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightConj3D.rel_weightConj_of_exp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_weightConj_of_exp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightConj3D.cmp_weightConj_exp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_weightConj_exp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightConj3D.rel_weightConj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_weightConj

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightConj3D.sumExp_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sumExp_self

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightConj3D.sumExp_self_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sumExp_self_le

/-- The frozen summed exponent at `κ = 1`, `μ = 2`, `λ = 1`, `s = 1`, `F = 2`:
`−(2/2)·4 − 2·(1 + 1) = −8`. -/
example : sumExp 2 1 2 1 1 = -8 := by norm_num [sumExp]

end MathlibExtTest.LaunchWeightConj3D
