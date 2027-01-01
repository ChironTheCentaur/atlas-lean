/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchDensDeriv3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchDensDeriv3D`
-/

namespace MathlibExtTest.LaunchDensDeriv3D

open MathlibExt.Analysis.Scattering.LaunchDensDeriv3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchDensDeriv3D.rel_boxJac_det'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_boxJac_det

/-- info:
'MathlibExt.Analysis.Scattering.LaunchDensDeriv3D.rel_boxJac_entry'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_boxJac_entry

/-- info:
'MathlibExt.Analysis.Scattering.LaunchDensDeriv3D.cmp_boxJac_det_inv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_boxJac_det_inv

/-- The polar form vanishes on the normal direction. -/
example (a₁ a₂ b : ℝ) (h : EuclideanSpace ℝ (Fin 3)) :
    |MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.bendPol a₁ a₂ b 0 h| ≤ 0 := by
  simpa using abs_bendPol_le a₁ a₂ b 0 h

end MathlibExtTest.LaunchDensDeriv3D
