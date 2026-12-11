/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CommProbClosed

open MathlibExt.GroupTheory.CommProbClosed

/--
info: 'MathlibExt.GroupTheory.CommProbClosed.commProb_closed_of_subseqLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commProb_closed_of_subseqLimit

/--
info: 'MathlibExt.GroupTheory.CommProbClosed.subseqLimit_iff_isClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subseqLimit_iff_isClosed

-- `1 / 6` is a commuting probability (of `Product (reciprocalFactors 6)`).
example : ((1 : ℚ) : ℝ) / 6 ∈ commProbSet := by
  have := div_mem_commProbSet Unit 6
  simpa [commProb_eq_one] using this
