/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.WirsingConstantLowerBound

open MathlibExt.Analysis.WirsingConstant
open MathlibExt.Analysis.WirsingConstantWanted

-- The Mayer–Roepstorff lower bound certifies the exact catalogue value 0.30366299.
example : (30366299 / 100000000 : ℝ) ≤ wirsingConstant :=
  mayerRoepstorffLowerBound_wanted

-- In particular, the Wirsing constant is strictly above 3/10 and strictly positive.
example : (3 / 10 : ℝ) < wirsingConstant :=
  lt_of_lt_of_le (by norm_num) mayerRoepstorffLowerBound_wanted

example : 0 < wirsingConstant :=
  lt_of_lt_of_le (by norm_num) mayerRoepstorffLowerBound_wanted

-- Together with the upper bound, the two-sided Mayer–Roepstorff interval holds.
example :
    (30366299 / 100000000 : ℝ) ≤ wirsingConstant ∧
      wirsingConstant ≤ (30366327 / 100000000 : ℝ) :=
  ⟨mayerRoepstorffLowerBound_wanted, mayerRoepstorffUpperBound_wanted⟩
