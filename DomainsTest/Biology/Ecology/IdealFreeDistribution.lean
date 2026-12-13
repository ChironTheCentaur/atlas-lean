/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IdealFreeDistribution

/-!
# Tests for the ideal free distribution ESS theorem
-/

namespace DomainsTest.Biology.Ecology.IdealFreeDistribution

/--
info: 'WantedExt.Biology.Ecology.IdealFreeDistributionWanted.ifd_isESS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.IdealFreeDistributionWanted.ifd_isESS

end DomainsTest.Biology.Ecology.IdealFreeDistribution
