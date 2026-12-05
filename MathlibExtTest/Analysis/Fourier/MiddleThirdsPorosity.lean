/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.MiddleThirdsPorosity
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Fourier.MiddleThirdsPorosity

/-! ### One-dimensional porosity -/

/-- At scale `R = 1/27` around `y = 1/2`, a point within `1/54` of `1/2` is `1/486`-far from `C`. -/
example : ∃ x, |x - 1 / 2| ≤ (1 / 27 : ℝ) / 2 ∧ ∀ c ∈ cantorSet, (1 / 27 : ℝ) / 18 < |x - c| :=
  cantorSet_porous (by norm_num) (by norm_num) _

example (c : ℝ) (hc : c ∈ cantorSet) : c ≤ 1 / 3 ∨ 2 / 3 ≤ c := cantorSet_le_or_ge hc

/-! ### Cohen's hypotheses for `C` and `h⁻¹ C` -/

example : PorousOnBalls (1 / 18) (1 / 1000) 1 (cantorLine 1) :=
  (cantorLine_porousOnBalls one_pos).mono (by norm_num) (by norm_num)

example : PorousOnLines (1 / 18) 1 1000 (cantorLine 1000) :=
  (cantorLine_porousOnLines (by norm_num)).mono (by norm_num) (by norm_num)

/-- The planner's constant `1/6` fails at scale `4/9`. -/
example : ¬ PorousOnBalls (1 / 6) (1 / 1000) 1 (cantorLine 1) :=
  cantorLine_not_porousOnBalls (by norm_num) (by norm_num) (by norm_num)

/-- The bridge: Cohen's theorem in `d = 1` gives a Cantor fractal uncertainty bound. -/
example (H : CohenFUPStatement 1) :=
  middleThirds_fup_of_cohen H

#print axioms MathlibExt.Analysis.Fourier.MiddleThirdsPorosity.cantorSet_porous
#print axioms MathlibExt.Analysis.Fourier.MiddleThirdsPorosity.cantorLine_porousOnBalls
#print axioms MathlibExt.Analysis.Fourier.MiddleThirdsPorosity.cantorLine_porousOnLines
#print axioms MathlibExt.Analysis.Fourier.MiddleThirdsPorosity.cantorLine_not_porousOnBalls
#print axioms MathlibExt.Analysis.Fourier.MiddleThirdsPorosity.middleThirds_fup_of_cohen
