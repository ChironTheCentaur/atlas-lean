/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted

namespace MathlibExtTest.Algebra.ForsgardShapiroRefutation

open MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted

example : ¬ forsgardShapiroParityBound :=
  forsgardShapiroParityBound_refuted

/-- info: 'MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted.forsgardShapiroParityBound_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted.forsgardShapiroParityBound_refuted

end MathlibExtTest.Algebra.ForsgardShapiroRefutation
