/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ClassCoVBridge3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ClassCoVBridge3D`

Axiom guards for both theorems of the module.
-/

namespace MathlibExtTest.Analysis.Scattering.ClassCoVBridge3D

/--
info: 'MathlibExt.Analysis.Scattering.ClassCoVBridge3D.uniformCoVOn_of_geodesicFamily'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ClassCoVBridge3D.uniformCoVOn_of_geodesicFamily

/--
info: 'MathlibExt.Analysis.Scattering.ClassCoVBridge3D.classUniformCoVRadius_of_geodesicFamily'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ClassCoVBridge3D.classUniformCoVRadius_of_geodesicFamily

end MathlibExtTest.Analysis.Scattering.ClassCoVBridge3D
