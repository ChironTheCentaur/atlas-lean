/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchJacJoint3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchJacJoint3D`
-/

namespace MathlibExtTest.LaunchJacJoint3D

open MathlibExt.Analysis.Scattering.LaunchJacJoint3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacJoint3D.hasFDerivAt_jU'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_jU

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacJoint3D.frozenV''_lin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozenV''_lin

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacJoint3D.hasFDerivAt_jV'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_jV

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacJoint3D.cmp_jointJac_entry'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_jointJac_entry

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacJoint3D.rel_jointJac_det'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_jointJac_det

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJacJoint3D.cmp_jointJac_det_inv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_jointJac_det_inv

end MathlibExtTest.LaunchJacJoint3D
