/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchDensRel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchDensRel3D`
-/

namespace MathlibExtTest.LaunchDensRel3D

open MathlibExt.Analysis.Scattering.LaunchDensRel3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchDensRel3D.rel_det3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_det3

/-- info:
'MathlibExt.Analysis.Scattering.LaunchDensRel3D.Rel.toCmp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.toCmp

/-- The identity has determinant `1`. -/
example : det3 (fun i j => if i = j then (1 : ℝ) else 0) = 1 := by simp [det3]

end MathlibExtTest.LaunchDensRel3D
