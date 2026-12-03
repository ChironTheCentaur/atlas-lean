/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceZdDiagramSumsProof

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceZdDiagramSumsProof`

* The neighbour character sum at `k = 0` is `2d`.
* The open bubble bound instantiates under the two-sided bootstrap hypothesis.
* The reduction gives `lzd_ZdDiagramSums_abs`, and its two open pieces are implied by it.
* The capstone instantiates at `K = 1000`, `A = 256`.
-/

@[expose] public section

namespace StatMech.Percolation

/-- At `k = 0` every character is `1`, so the neighbour sum is `2d · D̂(0) = 2d`. -/
example {d : ℕ} (hd : 0 < d) :
    ∑ j : Fin d × Bool, htc_e (0 : Fin d → ℝ) (lzs_nb j) = ((2 * d : ℝ) : ℂ) := by
  rw [lzs_sum_e_nb hd, htc_Dhat_zero hd, mul_one]

example {d : ℕ} (hd : 16 ≤ d) (hFB : lzs_FirstBond d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) (n : ℕ) :
    ∑ x : lbc_Box d n, (1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2 ≤
      256 * lbc_beta d :=
  lzs_bubble hd hFB hp0 hp h1 h2 n

example {d : ℕ} (hd : 16 ≤ d) {K : ℝ} (hFB : lzs_FirstBond d)
    (hW : lzs_WeightedBubble d K 256) (hN : lzs_DiagramSumsN d K 256) :
    lzd_ZdDiagramSums_abs d K 256 :=
  lzs_zdDiagramSums_abs hd le_rfl hFB hW hN

/-- The two open diagram `Prop`s are no stronger than the one they replace. -/
example {d : ℕ} {K A : ℝ} (h : lzd_ZdDiagramSums_abs d K A) :
    lzs_WeightedBubble d K A ∧ lzs_DiagramSumsN d K A :=
  ⟨lzs_weightedBubble_of h, lzs_diagramSumsN_of h⟩

example {d₀ : ℕ} (h : ∀ d ≥ d₀, lzs_LaceProps d 1000 256) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lzs_highDimPercolation le_rfl le_rfl h

end StatMech.Percolation
