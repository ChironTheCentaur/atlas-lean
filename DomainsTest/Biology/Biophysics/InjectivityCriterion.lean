/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.InjectivityCriterion

/-!
# Tests for `Domains.Biology.Biophysics.InjectivityCriterion`
-/

namespace DomainsTest.Biology.Biophysics.InjectivityCriterion

open WantedExt.Biology.Biophysics.InjectivityCriterionWanted

/--
info: 'WantedExt.Biology.Biophysics.InjectivityCriterionWanted.isInjective_iff_jacobianDet_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isInjective_iff_jacobianDet_ne_zero

/--
info: 'WantedExt.Biology.Biophysics.InjectivityCriterionWanted.isInjective_iff_coeff_jacobianDet_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isInjective_iff_coeff_jacobianDet_nonneg

end DomainsTest.Biology.Biophysics.InjectivityCriterion
