/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceZdDiagramSumsProof2

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceZdDiagramSumsProof2`

* The first-bond inequality instantiates at any `0 ≤ p ≤ 1` and `x ≠ 0`.
* Rung 1's open bubble now needs no first-bond hypothesis.
* The reduction and capstone instantiate at `K = 1000`, `A = 256`.
* The re-spec'd `μ`-weighted `Prop`s follow from the old ones with `A` doubled.
-/

@[expose] public section

namespace StatMech.Percolation

open StatMech.Lattice

example {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x : Site d} (hx : x ≠ 0) :
    tri_conn d p (origin d) x ≤ p * ∑ j : Fin d × Bool, tri_conn d p (lzs_nb j) x :=
  lz2_firstBond p hp0 hp1 x hx

/-- The open bubble, unconditionally on the first bond. -/
example {d : ℕ} (hd : 16 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) (n : ℕ) :
    ∑ x : lbc_Box d n, (1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2 ≤
      256 * lbc_beta d :=
  lzs_bubble hd lz2_firstBond hp0 hp h1 h2 n

example {d : ℕ} (hd : 16 ≤ d) {K : ℝ} (hW : lzs_WeightedBubble d K 256)
    (hN : lzs_DiagramSumsN d K 256) : lzd_ZdDiagramSums_abs d K 256 :=
  lz2_zdDiagramSums_abs hd le_rfl hW hN

example {d₀ : ℕ} (h : ∀ d ≥ d₀, lz2_LaceProps d 1000 256) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lz2_highDimPercolation le_rfl le_rfl h

example {d : ℕ} (hd : 0 < d) {K : ℝ} (hW : lzs_WeightedBubble d K 256)
    (hN : lzs_DiagramSumsN d K 256) :
    lz2_WeightedBubbleMu d K (2 * 256) ∧ lz2_DiagramSumsNMu d K (2 * 256) :=
  ⟨lz2_weightedBubbleMu_of hd (by norm_num) hW, lz2_diagramSumsNMu_of hd (by norm_num) hN⟩

/-- At `μ = 1` the two prefactors agree up to the factor `2`. -/
example (D : ℝ) (h1 : D ≤ 1) (h2 : -1 ≤ D) : 1 - D ≤ 2 * (1 - 1 * D) :=
  lz2_one_sub_le_two_mul zero_le_one le_rfl h1 h2

end StatMech.Percolation
