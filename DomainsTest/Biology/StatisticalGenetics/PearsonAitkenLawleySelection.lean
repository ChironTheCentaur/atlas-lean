/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PearsonAitkenLawleySelection

/-!
# Tests for Pearson–Aitken–Lawley residual preservation under selection
-/

namespace DomainsTest.Biology.StatisticalGenetics.PearsonAitkenLawleySelection

/--
info: 'WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted.indepFun_and_map_residual_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted.indepFun_and_map_residual_selected

end DomainsTest.Biology.StatisticalGenetics.PearsonAitkenLawleySelection
