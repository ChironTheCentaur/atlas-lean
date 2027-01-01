/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchBendJoint3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchBendJoint3D`
-/

namespace MathlibExtTest.LaunchBendJoint3D

open MathlibExt.Analysis.Scattering.LaunchBendJoint3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBendJoint3D.Cmp.refl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmp.refl

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBendJoint3D.cmp_bendVar'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_bendVar

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBendJoint3D.cmp_jointBend'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_jointBend

end MathlibExtTest.LaunchBendJoint3D
