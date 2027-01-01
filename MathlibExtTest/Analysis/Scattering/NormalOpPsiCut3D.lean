/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalOpPsiCut3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NormalOpPsiCut3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.NormalOpPsiCut3D

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.psiCutWeight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.psiCutWeight_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.psiCutWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.psiCutWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.ntPsi_of_not_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.ntPsi_of_not_good

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.launchOp_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.launchOp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.ntPsi_eq_zero_of_BF_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.ntPsi_eq_zero_of_BF_ae

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.normalKernelCoVAE_ntPsi_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpPsiCut3D.normalKernelCoVAE_ntPsi_body

end MathlibExtTest.Analysis.Scattering.NormalOpPsiCut3D
