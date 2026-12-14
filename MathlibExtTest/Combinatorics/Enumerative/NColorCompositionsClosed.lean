/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.NColorCompositionsClosed

/-!
# Axiom and regression tests for `NColorCompositionsClosed`
-/

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.ccoAllowedZ_recurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ccoAllowedZ_recurrence

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.ccoAllowed_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ccoAllowed_eq_sum

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.nonempty_equiv_colorCompAllowed_ternary' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonempty_equiv_colorCompAllowed_ternary

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.nonempty_equiv_colorCompAllowed_two_composition_mod_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonempty_equiv_colorCompAllowed_two_composition_mod_three

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.nonempty_equiv_colorCompAllowed_two_twoTypeComp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonempty_equiv_colorCompAllowed_two_twoTypeComp

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.trib_eq_add_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trib_eq_add_sum

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.ccoAllowed_three_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ccoAllowed_three_add

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.ccoProhibitedZ_recurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ccoProhibitedZ_recurrence

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.nonempty_equiv_colorCompProhibited_one_composition_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonempty_equiv_colorCompProhibited_one_composition_mod_four

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.nonempty_equiv_colorCompProhibited_one_palindromic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonempty_equiv_colorCompProhibited_one_palindromic

/--
info: 'MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted.ccoProhibited_one_three_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ccoProhibited_one_three_mul
