/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MarginalValue

/-!
# Tests for Charnov's marginal value theorem
-/

namespace DomainsTest.Biology.Ecology.MarginalValue

/--
info: 'WantedExt.Biology.Ecology.MarginalValueWanted.deriv_eq_intakeRate_of_isMaxOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.MarginalValueWanted.deriv_eq_intakeRate_of_isMaxOn

/--
info: 'WantedExt.Biology.Ecology.MarginalValueWanted.isMaxOn_of_deriv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.MarginalValueWanted.isMaxOn_of_deriv_eq

/--
info: 'WantedExt.Biology.Ecology.MarginalValueWanted.eq_of_intakeRate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.MarginalValueWanted.eq_of_intakeRate_eq

end DomainsTest.Biology.Ecology.MarginalValue
