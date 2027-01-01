/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchBoxFlat3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchBoxFlat3D`
-/

namespace MathlibExtTest.LaunchBoxFlat3D

open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxFlat3D.flat_instance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flat_instance

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxFlat3D.flat_boxHyp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flat_boxHyp

open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D in
/-- The instance feeds `box_coord_cmps` and `box_bend_cmp` (all their hypotheses are met). -/
example : True := by
  obtain ⟨h1, h2, h3⟩ := flat_instance
  have _c := box_coord_cmps h1 h2 h3
  have _b := box_bend_cmp h1 h2 h3
  trivial

end MathlibExtTest.LaunchBoxFlat3D
