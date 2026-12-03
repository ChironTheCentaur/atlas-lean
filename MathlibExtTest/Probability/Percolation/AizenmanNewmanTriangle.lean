/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.AizenmanNewmanTriangle

/-!
# Tests for `MathlibExt.Probability.Percolation.AizenmanNewmanTriangle`

* `χ` is continuous below `p_c` on `ℤ³`, and the neighbour triangle is monotone.
* On `ℤ⁷`, the one-step lower bound and `W(p_c) < 14` give the Aizenman–Newman theorem and
  `γ = 1`.
* The integrated lower bound instantiates on a toy function.
* Box susceptibilities are monotone in `t` and `n`; the box inequality gives the one-step bound
  and, with `W(p_c) < 2d`, `γ = 1`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.AizenmanNewmanTriangle

/-- `χ` is continuous on `[0, q]` for `q < p_c` on `ℤ³`. -/
example {q : ℝ} (hq : q < pc 3) : ContinuousOn (tri_chi 3) (Icc 0 q) :=
  anT_continuousOn_chi (by norm_num) le_rfl hq

/-- The neighbour triangle is nondecreasing on `ℤ²`. -/
example : anT_nbrTriangle 2 (1 / 4) ≤ anT_nbrTriangle 2 (1 / 2) :=
  anT_nbrTriangle_mono (by norm_num) (by norm_num)

/-- The perturbative Aizenman–Newman theorem on `ℤ⁷`. -/
example (hI : anT_IncrementLowerBound 7) (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) :
    tri_AizenmanNewmanTheorem 7 :=
  anT_aizenmanNewmanTheorem_of_small (by norm_num) hI (by exact_mod_cast hW)

/-- `γ = 1` on `ℤ⁷` from the one-step lower bound and a small neighbour triangle. -/
example (hI : anT_IncrementLowerBound 7) (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) :
    Tendsto (fun p => Real.log (tri_chi 7 p) / Real.log (1 / ((pc 7 : ℝ) - p)))
      (𝓝[<] (pc 7 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_small (by norm_num) hI (by exact_mod_cast hW)

/-- The Dini comparison on `f(t) = 1 / (1 - t)`, which satisfies `f' = f²` on `[0, 1)`. -/
example {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1)
    (hinc : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q < 1 →
      (q - p) * (1 * (1 - p)⁻¹ ^ 2 - 0 * (1 - q)⁻¹ ^ 2) ≤ (1 - q)⁻¹ - (1 - p)⁻¹) :
    (1 - 0) * (q - p) ≤ ((1 - p)⁻¹)⁻¹ - ((1 - q)⁻¹)⁻¹ :=
  anT_le_inv_sub_inv_of_increment (f := fun t => (1 - t)⁻¹)
    (fun _ ht => inv_pos.mpr (sub_pos.mpr ht.2))
    (fun _ _ _ hq => (continuousOn_const.sub continuousOn_id).inv₀ fun _ ht =>
      (sub_pos.mpr (ht.2.trans_lt hq)).ne')
    hinc hp hpq hq

/-- `χ_n` on `ℤ²` grows with the box. -/
example : tbr_chiBox 2 3 (1 / 4) ≤ tbr_chiBox 2 5 (1 / 4) :=
  anT_chiBox_mono (by norm_num) (by norm_num) (by norm_num)

/-- `χ_n` on `ℤ²` grows with `t`. -/
example : tbr_chiBox 2 3 (1 / 4) ≤ tbr_chiBox 2 3 (1 / 2) :=
  anT_chiBox_monotoneOn 3 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- The box inequality gives the one-step lower bound on `ℤ³`. -/
example (hB : anT_BoxDerivLowerBound 3) : anT_IncrementLowerBound 3 :=
  anT_incrementLowerBound_of_box (by norm_num) hB

/-- `γ = 1` on `ℤ⁷` from the box inequality and a small neighbour triangle. -/
example (hB : anT_BoxDerivLowerBound 7) (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) :
    Tendsto (fun p => Real.log (tri_chi 7 p) / Real.log (1 / ((pc 7 : ℝ) - p)))
      (𝓝[<] (pc 7 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_box (by norm_num) hB (by exact_mod_cast hW)

end MathlibExtTest.Probability.Percolation.AizenmanNewmanTriangle
