/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.HadamardDivision

@[expose] public section

open MathlibExt.Analysis.Calculus.HadamardDivision

namespace MathlibExtTest.Analysis.Calculus.HadamardDivision

/-- Two vanishing jet coefficients on all of `ℝ` give the factor `x²`. -/
example {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (h : ∀ j < 2, ∀ a ∈ (Set.univ : Set ℝ), jetCoeff F j a = 0) (a x : ℝ) :
    F (a, x) = x ^ 2 • (hdiv^[2] F) (a, x) :=
  eq_pow_smul_of_jetCoeff hF h a (Set.mem_univ a) x

/-- The first jet coefficient is the normal derivative. -/
example (F : ℝ × ℝ → ℝ) (a : ℝ) : jetCoeff F 1 a = fderiv ℝ F (a, 0) (0, 1) := jetCoeff_one F a

end MathlibExtTest.Analysis.Calculus.HadamardDivision
