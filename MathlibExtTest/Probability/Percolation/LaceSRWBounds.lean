/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceSRWBounds

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceSRWBounds`

* The SRW Fourier integrals at `r = m = 3`, `d = 24`, and the normalized `O(d^{-r})` form.
* Cosine splitting on two terms.
* `f₃(0) = 0` and continuity of `f₃` at `d = 7`.
* The three-function bootstrap on toy functions.
* The restated lace input ⇒ triangle condition, and the eventual form.
-/

@[expose] public section

open StatMech StatMech.Percolation StatMech.Lattice Real

namespace MathlibExtTest.Probability.Percolation.LaceSRWBounds

/-- `∫ D̂^6 / (1 - D̂)^3 ≤ C_{3,3} (2π)^{24} / 24^3`. -/
example : ∫ k, htc_Dhat k ^ (2 * 3) / (1 - htc_Dhat k) ^ 3 ∂htc_torus 24 ≤
    (2 * π) ^ 24 * lsb_C 3 3 / ((24 : ℕ) : ℝ) ^ 3 :=
  (lsb_integral_Dhat_pow_div_le (by norm_num) 3 3 (by norm_num)).2

/-- The normalized bound at `r = 1`, `m = 2`, `d = 16`. -/
example : ((2 * π) ^ 16)⁻¹ * ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 2 ∂htc_torus 16 ≤
    lsb_C 1 2 / ((16 : ℕ) : ℝ) ^ 1 :=
  lsb_avg_Dhat_pow_div_le (by norm_num) 1 2 (by norm_num)

/-- Cosine splitting for two angles. -/
example (a b : ℝ) : 1 - Real.cos (a + b) ≤ 2 * ((1 - Real.cos a) + (1 - Real.cos b)) := by
  have h := lsb_one_sub_cos_sum_le (Finset.univ : Finset (Fin 2)) ![a, b]
  simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin] at h
  simpa using h

example : lsb_f3 7 0 = 0 := lsb_f3_zero

example {r : ℝ} (hr : r < pc 7) : ContinuousOn (lsb_f3 7) (Set.Icc 0 r) :=
  lsb_continuousOn_f3 (by norm_num) hr

/-- The bootstrap on constant toy functions. -/
example : ∀ p : ℝ, 0 ≤ p → p < 1 →
    (fun _ : ℝ => (0 : ℝ)) p ≤ 1 ∧ (fun _ : ℝ => (1 : ℝ)) p ≤ 1 ∧ (fun _ : ℝ => (2 : ℝ)) p ≤ 2 :=
  lsb_bootstrap3 (b₁ := 2) (b₂ := 2) (b₃ := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩)
    ⟨by norm_num, le_rfl, le_rfl⟩ (fun _ _ _ _ _ _ => ⟨by norm_num, le_rfl, le_rfl⟩)

example (h : lsb_LaceInput 7 4) : tri_TriangleCondition 7 :=
  lsb_triangleCondition_of_laceInput (by norm_num) (by norm_num) h

example (h : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧ lsb_LaceInput d K) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, tri_TriangleCondition d :=
  lsb_eventually_triangleCondition h

end MathlibExtTest.Probability.Percolation.LaceSRWBounds
