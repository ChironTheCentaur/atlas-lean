/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WilcoxonSignedRank

/-!
# Tests for `MathlibExt.Probability.Statistics.WilcoxonSignedRank`
-/

namespace MathlibExtTest.Probability.Statistics.WilcoxonSignedRank

open WantedExt.Probability.Statistics.WilcoxonSignedRankWanted

/--
info: 'WantedExt.Probability.Statistics.WilcoxonSignedRankWanted.measureReal_signedRankStatistic_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measureReal_signedRankStatistic_eq

/--
info: 'WantedExt.Probability.Statistics.WilcoxonSignedRankWanted.measureReal_signedRankStatistic_eq_of_gaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measureReal_signedRankStatistic_eq_of_gaussian

/--
info: 'WantedExt.Probability.Statistics.WilcoxonSignedRankWanted.subsetSum_moments_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subsetSum_moments_symm

/--
info: 'WantedExt.Probability.Statistics.WilcoxonSignedRankWanted.subsetSumCount_examples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subsetSumCount_examples

end MathlibExtTest.Probability.Statistics.WilcoxonSignedRank
