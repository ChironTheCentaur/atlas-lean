/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.WienerAlgebraInverseNormThresholdAMR22Problem5042Wanted

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Complex.WienerAlgebraInverseThresholdTests

open MathlibExt.Analysis.Complex.WienerAlgebraInverseThreshold

/--
info: 'MathlibExt.Analysis.Complex.WienerAlgebraInverseThreshold.inverseBoundedBy_of_half_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverseBoundedBy_of_half_lt

/--
info: 'MathlibExt.Analysis.Complex.WienerAlgebraInverseThreshold.not_inverseBounded_of_lt_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_inverseBounded_of_lt_half

/--
info: 'MathlibExt.Analysis.Complex.WienerAlgebraInverseThreshold.criticalDeltaIsOneHalf_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms criticalDeltaIsOneHalf_holds

section WantedExtAxioms

open MathlibExt.Analysis

/--
info: 'MathlibExt.Analysis.WienerAlgebraInverseNormThresholdAMR22Problem5042Wanted.criticalDeltaIsOneHalf_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WienerAlgebraInverseNormThresholdAMR22Problem5042Wanted.criticalDeltaIsOneHalf_holds

end WantedExtAxioms

end MathlibExtTest.Analysis.Complex.WienerAlgebraInverseThresholdTests
