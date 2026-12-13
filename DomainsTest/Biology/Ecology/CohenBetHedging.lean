/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.CohenBetHedging

/-!
# Tests for Cohen's bet-hedging germination theorems
-/

namespace DomainsTest.Biology.Ecology.CohenBetHedging

/--
info: 'WantedExt.Biology.Ecology.CohenBetHedgingWanted.full_germination_optimal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.CohenBetHedgingWanted.full_germination_optimal_iff

/--
info: 'WantedExt.Biology.Ecology.CohenBetHedgingWanted.growthRate_strictConcaveOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.CohenBetHedgingWanted.growthRate_strictConcaveOn

end DomainsTest.Biology.Ecology.CohenBetHedging
