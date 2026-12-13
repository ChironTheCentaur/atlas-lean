/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBoxRusso

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBoxRusso`

* The increment bound and the Russo–BK bound instantiate on `ℤ²` and `ℤ³`.
* `γ ≥ 1` holds on `ℤ³` with no hypothesis.
* `γ = 1` on `ℤ⁷` needs only the triangle condition and the Aizenman–Newman theorem.
* The box bounds instantiate on `ℤ²` in `Λ_4`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal

namespace MathlibExtTest.Probability.Percolation.TriangleBoxRusso

/-- The increment bound on `ℤ²`. -/
example : tri_ChiIncrementBound 2 := tri_chiIncrementBound (by norm_num)

/-- The Russo–BK bound on `ℤ³`. -/
example : tri_RussoBKBound 3 := tri_russoBKBound (by norm_num)

/-- `γ ≥ 1` on `ℤ³`, unconditionally: within `1/10`. -/
example : ∀ᶠ p in 𝓝[<] (pc 3 : ℝ),
    1 - 1 / 10 ≤ Real.log (tri_chi 3 p) / Real.log (1 / ((pc 3 : ℝ) - p)) :=
  tri_gamma_ge_one_uncond (by norm_num) (by norm_num)

/-- `γ = 1` on `ℤ⁷` from the triangle condition and the Aizenman–Newman theorem. -/
example (hAN : tri_AizenmanNewmanTheorem 7) (hT : tri_TriangleCondition 7) :
    Tendsto (fun p => Real.log (tri_chi 7 p) / Real.log (1 / ((pc 7 : ℝ) - p)))
      (𝓝[<] (pc 7 : ℝ)) (𝓝 1) :=
  tri_gamma_eq_one_of_triangle_AN (by norm_num) hAN hT

/-- The box susceptibility of `Λ_4` on `ℤ²` is at most `χ`. -/
example {p : ℝ} (hp : 0 ≤ p) (hpc : p < pc 2) : tbr_chiBox 2 4 p ≤ tri_chi 2 p :=
  tbr_chiBox_le (by norm_num) hp hpc 4

/-- The integrated box bound on `Λ_4 ⊂ ℤ²`. -/
example {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < pc 2) :
    tbr_chiBox 2 4 q - tbr_chiBox 2 4 p ≤ 2 * 2 * (q - p) * tri_chi 2 q ^ 2 := by
  exact_mod_cast tbr_chiBox_increment (d := 2) (by norm_num) hp hpq hq 4

end MathlibExtTest.Probability.Percolation.TriangleBoxRusso
