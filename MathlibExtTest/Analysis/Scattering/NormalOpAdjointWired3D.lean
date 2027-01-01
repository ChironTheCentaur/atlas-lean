/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.NormalOpAdjointWired3D

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D.normalKernelCoVAE_ntAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D.normalKernelCoVAE_ntAdj

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D.normalKernelCoV_ntAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D.normalKernelCoV_ntAdj

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D.normalKernelCoVAE_ntPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D.normalKernelCoVAE_ntPsi

end MathlibExtTest.Analysis.Scattering.NormalOpAdjointWired3D
