/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.KeyfitzEntropy

/-!
# Tests for Keyfitz's life-table entropy formula
-/

namespace DomainsTest.Biology.Ecology.KeyfitzEntropy

/--
info: 'WantedExt.Biology.Ecology.KeyfitzEntropyWanted.hasDerivAt_lifeExpectancy_proportional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.KeyfitzEntropyWanted.hasDerivAt_lifeExpectancy_proportional

end DomainsTest.Biology.Ecology.KeyfitzEntropy
