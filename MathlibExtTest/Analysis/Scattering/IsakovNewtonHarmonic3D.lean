/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D

open MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.gradFund_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradFund_apply

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.hasFDerivAt_psi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_psi

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.hasFDerivAt_gradFund_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_gradFund_coord

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.fderiv_gradFund_coord_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_gradFund_coord_single

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.div_gradFund_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div_gradFund_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.continuousAt_gradFund' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_gradFund

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.continuousAt_psi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_psi

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.continuousAt_psiCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_psiCoef

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.integrable_of_continuousOn_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_continuousOn_compact

/--
info: 'MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D.integral_fderiv_gradFund_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fderiv_gradFund_eq_zero
