/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalOpAdjoint3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NormalOpAdjoint3D`

Axiom guards for every theorem of the module.
-/

namespace MathlibExtTest.Analysis.Scattering.NormalOpAdjoint3D

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.ntAdj_of_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.ntAdj_of_good

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.ntAdj_of_not_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.ntAdj_of_not_good

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.mem_of_curveWeight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.mem_of_curveWeight_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.BF_ae_curveMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.BF_ae_curveMeasure

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.ntAdj_eq_zero_of_BF_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.ntAdj_eq_zero_of_BF_ae

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.normalKernelCoVAE_ntAdj_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.normalKernelCoVAE_ntAdj_body

/--
info: 'MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.starSolBoundOn_zero_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalOpAdjoint3D.starSolBoundOn_zero_false

end MathlibExtTest.Analysis.Scattering.NormalOpAdjoint3D
