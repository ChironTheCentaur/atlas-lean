/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.Control.FeedbackCapabilityWanted

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Control.FeedbackCapabilityTests

open MathlibExt.Analysis.Control.FeedbackCapabilityWanted

/--
info: 'MathlibExt.Analysis.Control.FeedbackCapabilityWanted.exists_feedback_bddAbove_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_feedback_bddAbove_of_lt

/--
info: 'MathlibExt.Analysis.Control.FeedbackCapabilityWanted.exists_unbounded_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unbounded_of_le

end MathlibExtTest.Analysis.Control.FeedbackCapabilityTests
