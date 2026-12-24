/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ParabolicJetStep

@[expose] public section

open Set MathlibExt.Analysis.ODE.ParabolicJetStep

namespace MathlibExtTest.Analysis.ODE.ParabolicJetStep

/-- `κ = 1`: the parabola `t - t²/2` is positive at `t = 1` and negative at `t = 3`. -/
example : 0 < (1 : ℝ) - 1 * 1 ^ 2 / 2 := parabola_pos one_pos ⟨one_pos, by norm_num⟩

example : (3 : ℝ) - 1 * 3 ^ 2 / 2 < 0 := parabola_neg one_pos (by norm_num)

end MathlibExtTest.Analysis.ODE.ParabolicJetStep
