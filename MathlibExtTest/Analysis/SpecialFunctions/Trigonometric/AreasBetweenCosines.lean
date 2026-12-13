/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.AreasBetweenCosinesWanted

/-! # Tests for limiting areas between cosine powers and odd-frequency alternating integral sums -/

set_option autoImplicit false

namespace MathlibExtTest.AreasBetweenCosines

/-- info: 'MetaMathlibExt.tendsto_cosPowArea_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MetaMathlibExt.tendsto_cosPowArea_of_odd

/-- info: 'MetaMathlibExt.tendsto_cosPowArea_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MetaMathlibExt.tendsto_cosPowArea_of_even

/-- info: 'MetaMathlibExt.tendsto_sum_integral_cos_sub_cos_odd_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MetaMathlibExt.tendsto_sum_integral_cos_sub_cos_odd_even

end MathlibExtTest.AreasBetweenCosines
