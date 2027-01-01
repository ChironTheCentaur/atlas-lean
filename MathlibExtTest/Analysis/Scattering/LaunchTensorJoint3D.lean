/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchTensorJoint3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchTensorJoint3D`
-/

namespace MathlibExtTest.LaunchTensorJoint3D

open MathlibExt.Analysis.Scattering.LaunchTensorJoint3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchTensorJoint3D.rel_tensor_of_cmps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_tensor_of_cmps

end MathlibExtTest.LaunchTensorJoint3D
