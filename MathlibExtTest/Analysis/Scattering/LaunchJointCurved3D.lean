/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchJointCurved3D`
-/

namespace MathlibExtTest.LaunchJointCurved3D

open MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJointCurved3D.curv_diag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms curv_diag

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJointCurved3D.joint_det_instance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms joint_det_instance

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJointCurved3D.joint_coord_instance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms joint_coord_instance

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJointCurved3D.joint_weightConj_instance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms joint_weightConj_instance

/-- info:
'MathlibExt.Analysis.Scattering.LaunchJointCurved3D.joint_tensor_instance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms joint_tensor_instance

end MathlibExtTest.LaunchJointCurved3D
