/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.WarOfAttrition

/-!
# Tests for the war of attrition
-/

namespace DomainsTest.Biology.Ecology.WarOfAttrition

/--
info: 'WantedExt.Biology.Ecology.WarOfAttritionWanted.no_pure_ess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.WarOfAttritionWanted.no_pure_ess

/--
info: 'WantedExt.Biology.Ecology.WarOfAttritionWanted.payoffAgainst_exponential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.WarOfAttritionWanted.payoffAgainst_exponential

/--
info: 'WantedExt.Biology.Ecology.WarOfAttritionWanted.stable_against_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.WarOfAttritionWanted.stable_against_pure

end DomainsTest.Biology.Ecology.WarOfAttrition
