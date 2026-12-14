/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FreeProbability.CumulantAdditivity

/-! # Tests for additivity of free cumulants -/

namespace MathlibExtTest.Probability.FreeProbability.CumulantAdditivity

open MathlibExt.Probability.FreeProbability

/-- info: 'MathlibExt.Probability.FreeProbability.mvCumulant_eq_zero_of_mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mvCumulant_eq_zero_of_mixed

/-- info: 'MathlibExt.Probability.FreeProbability.freeCumulant_add_of_areFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms freeCumulant_add_of_areFree

end MathlibExtTest.Probability.FreeProbability.CumulantAdditivity
