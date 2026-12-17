/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger

/-!
# Tests for `MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.SpecialFunctions.PlanarJacobiAnger

open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.norm_expTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_expTerm

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.summable_norm_expTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_norm_expTerm

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.hasSum_expTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_expTerm

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.expTerm_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expTerm_mul_exp

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.I_mul_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms I_mul_cos

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.hasSum_jaTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_jaTerm

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.jaTerm_diagEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jaTerm_diagEquiv

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.hasSum_jacobiAnger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_jacobiAnger

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.jacobiAnger_eq_tsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jacobiAnger_eq_tsum

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.factorial_mul_factorial_le' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms factorial_mul_factorial_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.norm_jaCoeff_term_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_jaCoeff_term_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.summable_norm_jaCoeff_terms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_norm_jaCoeff_terms

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.norm_jaCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_jaCoeff_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger.summable_norm_jaCoeff_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_norm_jaCoeff_mul_exp

end MathlibExtTest.Analysis.SpecialFunctions.PlanarJacobiAnger
