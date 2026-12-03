/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleNuHalfLower

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleNuHalfLower`

* Hölder: `χ³ ≤ B (K_3 (2/c)³)²` on `ℤ³`.
* The bubble is at most the triangle; the triangle condition gives the bubble condition.
* `ν ≥ 3/(2d)` on `ℤ⁴` under a finite critical bubble.
* `χ ≤ K c⁻²` gives `ν ≥ 1/2` on `ℤ⁵`; `ν ≥ 1/2` on `ℤ³` under the triangle condition.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleNuHalfLower

/-- Hölder on `ℤ³`. -/
example {p : ℝ} (hp : p < pc 3) (hp' : p.toNNReal ≤ 1) {c C B : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hdec : ∀ n, crossProb 3 p.toNNReal hp' n ≤ C * Real.exp (-c * n))
    (hB : ∀ u : Finset (Site 3), ∑ x ∈ u, tri_conn 3 p (origin 3) x ^ 2 ≤ B) :
    tri_chi 3 p ^ 3 ≤ B * (tne_K 3 / (c / 2) ^ 3) ^ 2 :=
  tnh_chi_cube_le (by norm_num) hp hp' hc0 hc1 hdec hB

/-- The bubble is at most the triangle at `p_c` on `ℤ⁷`. -/
example : tnh_bubble 7 (pc 7) ≤ tri_triangle 7 (pc 7) :=
  tnh_bubble_le_triangle (tri_pc_le_one 7)

/-- The triangle condition gives the bubble condition on `ℤ⁷`. -/
example (h : tri_TriangleCondition 7) : tnh_BubbleCondition 7 :=
  tnh_bubbleCondition_of_triangle h

/-- `ν ≥ 3/8` on `ℤ⁴` under a finite critical bubble. -/
example (h : tnh_BubbleCondition 4) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc 4)
    (hp' : p.toNNReal ≤ 1) {c C : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdec : ∀ n, crossProb 4 p.toNNReal hp' n ≤ C * Real.exp (-c * n)) :
    c ^ (2 * 4) ≤ (tnh_bubble 4 (pc 4)).toReal * (2 ^ 4 * tne_K 4) ^ 2 *
      (2 * (4 : ℕ) * ((pc 4 : ℝ) - p)) ^ 3 :=
  tnh_rate_pow_le_of_bubble (by norm_num) h hp0 hp hp' hc0 hc1 hdec

/-- The reduction on `ℤ⁵`. -/
example (h : tnh_ChiRateSq 5) : tne_MeanFieldCorrLength 5 :=
  tnh_meanFieldCorrLength_of_chiRateSq (by norm_num) h

/-- `χ ≤ K c⁻²` on `ℤ²` with no hypothesis. -/
example : tnh_ChiRateSq 2 := tnh_chiRateSq_two

/-- `ν ≥ 1/2` on `ℤ³` under the triangle condition. -/
example (h : tri_TriangleCondition 3) : tne_MeanFieldCorrLength 3 :=
  tnh_meanFieldCorrLength_three h

end MathlibExtTest.Probability.Percolation.TriangleNuHalfLower
