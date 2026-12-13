/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness

/-!
# Tests for `Domains.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness`
-/

namespace DomainsTest.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness

open WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted

/--
info: 'WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted.isTurnedOff_of_isRecurrent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTurnedOff_of_isRecurrent

end DomainsTest.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness
