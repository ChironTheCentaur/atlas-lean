/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeakGradZeroR3

open MathlibExt.Analysis.Scattering.WeakGradZeroR3

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradZeroR3.contDiff_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_translate

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradZeroR3.hasCompactSupport_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_translate

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradZeroR3.ae_eq_zero_of_weakDeriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_weakDeriv_zero

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradZeroR3.ae_eq_of_hasWeakGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_hasWeakGrad

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradZeroR3.ae_eq_exp_of_hasWeakGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_exp_of_hasWeakGrad
