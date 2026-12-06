/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.UStatisticCLT

/-!
# Tests for Hoeffding's U-statistic central limit theorem
-/

namespace MathlibExtTest.Probability.Statistics.UStatisticCLT

/--
info: 'ProbabilityTheory.tendstoInDistribution_uStatistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.tendstoInDistribution_uStatistic

end MathlibExtTest.Probability.Statistics.UStatisticCLT
