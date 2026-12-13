/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBALemma32

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBALemma32`

* The L-shaped path in `ℤ²` has `2R + 1` sites and its ends are `x + R e₀`, `x`, `x + R e₁`.
* `⟪[|G| ≥ 2]⟫_σ ≤ (|σ| γ)²`.
* Lemma 3.2 summed over `x` in a box of `ℤ²`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleBALemma32

example : tbl_path (0 : Site 2) 0 1 3 0 = ![3, 0] := by
  rw [tbl_path_zero]; decide

example : tbl_path (0 : Site 2) 0 1 3 6 = ![0, 3] := by
  rw [tbl_path_two]; decide

example : tbl_path (0 : Site 2) 0 1 3 4 = ![0, 1] := by decide

example (x : Site 2) : (tsg_sites (tbl_path x 0 1 3) (2 * 3)).card = 7 :=
  tbl_card_sites_path (by decide) 3

example (σ : Finset (Site 2)) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    tbg_gAvg σ γ (fun H => if 2 ≤ H.card then 1 else 0) ≤ (σ.card * γ) ^ 2 :=
  tbl_twoGreen_le σ h0 h1

/-- Lemma 3.2 summed over `x`, at `p = 1/2`, in the box of radius `5` in `ℤ²`. -/
example (R : ℕ) (X : Finset (Site 2))
    (hX : ∀ x ∈ X, tsg_sites (tbl_path x 0 1 R) (2 * R) ⊆ boxFinset 2 5) {γ : ℝ} (h0 : 0 ≤ γ)
    (h1 : γ ≤ 1) :
    min ((1 / 2 : ℝ≥0) : ℝ) (1 - (1 / 2 : ℝ≥0)) ^ ((2 * R + 1) * (2 * 2)) * (1 - γ) ^ (2 * R + 1) *
        ∑ x ∈ X, tbs_PEs (1 / 2) (by norm_num) (boxFinset 2 5) γ x (x + Pi.single 0 (R : ℤ))
          (x + Pi.single 1 (R : ℤ)) ≤
      2 ^ ((2 * R + 1) * (2 * 2)) * (2 * (R : ℝ) + 1) *
          tbg_gAvg (boxFinset 2 5) γ (fun G =>
            (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2) (by norm_num)).real
              (tbb_twoGreen (boxFinset 2 5) G)) +
        (2 * (R : ℝ) + 1) * γ * ∑ x ∈ X, (tbs_mJ (1 / 2) (by norm_num) (boxFinset 2 5) γ
            (x + Pi.single 0 (R : ℤ)) +
          tbs_mJ (1 / 2) (by norm_num) (boxFinset 2 5) γ (x + Pi.single 1 (R : ℤ))) *
            tbs_tau2 (1 / 2) (by norm_num) (boxFinset 2 5) γ x x +
        ((2 * (R : ℝ) + 1) * γ) ^ 2 *
          ∑ x ∈ X, tbs_tau2 (1 / 2) (by norm_num) (boxFinset 2 5) γ x x :=
  tbl_lemma32_sum _ _ (by simpa using tmb_origin_mem_boxFinset (d := 2) 5) (by decide) R X hX
    h0 h1

end MathlibExtTest.Probability.Percolation.TriangleBALemma32
