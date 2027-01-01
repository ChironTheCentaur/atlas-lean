/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchJacDeriv3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchJacDeriv3D`
-/

namespace MathlibExtTest.LaunchJacDeriv3D

open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDeriv3D.box_hess_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_hess_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDeriv3D.hasFDerivAt_boxU''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_boxU'

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDeriv3D.hasFDerivAt_frozenV''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_frozenV'

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacDeriv3D.norm_d2_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_d2_sub_le

/-- The model's second derivative vanishes on the normal direction. -/
example (a₁ a₂ b : ℝ) (h : EuclideanSpace ℝ (Fin 3)) :
    frozenV'' a₁ a₂ b (EuclideanSpace.single 0 1) h = 0 := by
  rw [frozenV''_apply]; simp [MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.bendPol]

end MathlibExtTest.LaunchJacDeriv3D
