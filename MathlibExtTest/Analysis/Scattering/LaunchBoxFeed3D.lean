/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchBoxFeed3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchBoxFeed3D`
-/

namespace MathlibExtTest.LaunchBoxFeed3D

open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.box_coord_cmps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_coord_cmps

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.box_bend_cmp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_bend_cmp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.abs_boxU_dir_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_boxU_dir_le

end MathlibExtTest.LaunchBoxFeed3D
