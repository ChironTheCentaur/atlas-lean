/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LotkaCharacteristicEquation

/-!
# Tests for the Lotka characteristic equation
-/

open WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted

/--
info: 'WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted.charFun_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charFun_shape

/--
info: 'WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted.existsUnique_charFun_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_charFun_eq_one

/--
info: 'WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted.sign_of_charFun_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sign_of_charFun_eq_one

/--
info: 'WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted.re_lt_of_charFunComplex_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_lt_of_charFunComplex_eq_one
