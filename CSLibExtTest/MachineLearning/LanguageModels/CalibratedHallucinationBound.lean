/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.CalibratedHallucinationBound

/-! # Tests for the calibrated hallucination lower bound -/

namespace CSLibExtTest.MachineLearning.LanguageModels.CalibratedHallucinationBound

open Cslib.MachineLearning.CalibratedHallucination.Bound

/-- info: 'Cslib.MachineLearning.CalibratedHallucination.Bound.hallucination_rate_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hallucination_rate_lower_bound

end CSLibExtTest.MachineLearning.LanguageModels.CalibratedHallucinationBound
