/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchCoordJoint3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchCoordJoint3D`
-/

namespace MathlibExtTest.LaunchCoordJoint3D

open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordJoint3D.hasFDerivAt_of_partials'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_of_partials

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordJoint3D.hasFDerivAt_jUv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_jUv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordJoint3D.hasFDerivAt_jVv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_jVv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordJoint3D.norm_pair_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_pair_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordJoint3D.joint_coord_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms joint_coord_bounds

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordJoint3D.joint_coord_cmps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms joint_coord_cmps

end MathlibExtTest.LaunchCoordJoint3D
