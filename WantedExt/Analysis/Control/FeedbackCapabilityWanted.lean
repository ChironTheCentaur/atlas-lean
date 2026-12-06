/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.FeedbackCapability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The critical uncertainty `3/2 + √2` for feedback stabilisation

Both directions of Xie and Guo's theorem (*How much uncertainty can be dealt with by feedback?*,
IEEE Trans. Automat. Control 45 (2000); Guo, Proc. ICM 2002, Vol. III, arXiv:math/0305011,
Theorem 4.1(i)–(ii)) are proved in `MathlibExt.Analysis.Control.FeedbackCapability` and
re-exported here under the preserved namespace
`MathlibExt.Analysis.Control.FeedbackCapabilityWanted`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Control.FeedbackCapabilityWanted

end MathlibExt.Analysis.Control.FeedbackCapabilityWanted
