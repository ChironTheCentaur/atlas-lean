/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.MediationFormula

/-!
# Tests for `MathlibExt.Probability.Statistics.MediationFormula`
-/

namespace MathlibExtTest.Probability.Statistics.MediationFormula

open WantedExt.Probability.Statistics.MediationFormulaWanted

/--
info: 'WantedExt.Probability.Statistics.MediationFormulaWanted.mediation_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mediation_formula

end MathlibExtTest.Probability.Statistics.MediationFormula
