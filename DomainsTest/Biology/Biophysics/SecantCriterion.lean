/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SecantCriterion

/-!
# Tests for `Domains.Biology.Biophysics.SecantCriterion`
-/

namespace DomainsTest.Biology.Biophysics.SecantCriterion

open WantedExt.Biology.Biophysics.SecantCriterionWanted

/--
info: 'WantedExt.Biology.Biophysics.SecantCriterionWanted.isDiagonallyStable_cyclicMatrix_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isDiagonallyStable_cyclicMatrix_iff

end DomainsTest.Biology.Biophysics.SecantCriterion
