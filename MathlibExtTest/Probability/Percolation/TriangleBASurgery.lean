/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBASurgery

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBASurgery`

* The median of three indices.
* At most `2d` lattice edges per site.
* The `K = 0` part of Lemma 3.2 for a path inside the box of radius `3` in `ℤ²`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleBASurgery

example : tsg_med 0 5 3 = 3 := rfl
example : tsg_med 4 1 9 = 4 := rfl

example (σ : Finset (Site 2)) : (tsg_edgesAt σ).card ≤ σ.card * 4 :=
  tsg_card_edgesAt σ

/-- Lemma 3.2, `K = 0`, along any self-avoiding path through `x, y, z` in the box. -/
example (G : Finset (Site 2)) (P : ℕ → Site 2) (N : ℕ)
    (hPinj : ∀ i ≤ N, ∀ j ≤ N, P i = P j → i = j)
    (hPadj : ∀ i < N, (hypercubicLattice 2).Adj (P i) (P (i + 1)))
    (hσS : tsg_sites P N ⊆ boxFinset 2 3) (hσG : Disjoint (tsg_sites P N) G) (hN : 2 ≤ N) :
    min ((1 / 2 : ℝ≥0) : ℝ) (1 - (1 / 2 : ℝ≥0)) ^ (tsg_edgesAt (tsg_sites P N)).card *
        (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2) (by norm_num)).real
          (tbs_Es ((boxFinset 2 3 : Finset (Site 2)) : Set (Site 2)) G (P 1) (P 0) (P N)) ≤
      2 ^ (tsg_edgesAt (tsg_sites P N)).card * ∑ c ∈ tsg_sites P N,
        (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2) (by norm_num)).real
          (tbb_branch (boxFinset 2 3) G c) :=
  tsg_Es_le_branch _ _ hPinj hPadj hσS hσG (by
    have := tmb_origin_mem_boxFinset (d := 2) 3
    simpa using this) (by omega) (by omega) le_rfl

end MathlibExtTest.Probability.Percolation.TriangleBASurgery
