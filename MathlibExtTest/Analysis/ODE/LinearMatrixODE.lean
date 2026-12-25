/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.LinearMatrixODE

set_option autoImplicit false

open MathlibExt.Analysis.ODE.LinearMatrixODE

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.twoSidedLinearODE_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSidedLinearODE_eq_zero

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms peanoBaker_hasDerivAt

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBakerInv_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms peanoBakerInv_hasDerivAt

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBakerInv_mul_peanoBaker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms peanoBakerInv_mul_peanoBaker

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_mul_peanoBakerInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms peanoBaker_mul_peanoBakerInv

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms peanoBaker_cocycle

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms peanoBaker_unitary

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms peanoBaker_gauge

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_quotient_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms peanoBaker_quotient_hasDerivAt

/--
info: 'MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_quotient_sub_one_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms peanoBaker_quotient_sub_one_eq_integral
