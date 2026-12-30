/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12BoxConjSol3D

open MathlibExt.Analysis.Scattering.W12BoxConjSol3D

/--
info: 'MathlibExt.Analysis.Scattering.W12BoxConjSol3D.integrable_physInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_physInt

/--
info: 'MathlibExt.Analysis.Scattering.W12BoxConjSol3D.integral_physInt_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_physInt_sub

/--
info: 'MathlibExt.Analysis.Scattering.W12BoxConjSol3D.physical_zero_of_opT_eq_opSrc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_zero_of_opT_eq_opSrc

/--
info: 'MathlibExt.Analysis.Scattering.W12BoxConjSol3D.integral_inner_weak_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_inner_weak_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.W12BoxConjSol3D.fderiv_div_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_div_cut

/--
info: 'MathlibExt.Analysis.Scattering.W12BoxConjSol3D.integral_inner_physGradR_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_inner_physGradR_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.W12BoxConjSol3D.integral_box_physGradR_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_box_physGradR_eq_zero
