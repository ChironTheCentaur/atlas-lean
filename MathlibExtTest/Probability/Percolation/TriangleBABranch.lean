/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBABranch

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBABranch`

* Branch-point events at two different sites of the box of radius `2` in `ℤ²` are disjoint.
* Their probabilities sum to at most the probability of two green sites in the cluster.
* Finite energy: a reset of one edge costs at most a factor `2 / min(p, 1 - p)`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleBABranch

/-- Two different branch points cannot occur together. -/
example (G : Finset (Site 2)) (c c' : Site 2) (h : c ≠ c') :
    Disjoint (tbb_branch (boxFinset 2 2) G c) (tbb_branch (boxFinset 2 2) G c') :=
  tbb_branch_disjoint _ G h

/-- The branch points over the whole box are counted at most once. -/
example (G : Finset (Site 2)) :
    ∑ c ∈ boxFinset 2 2,
        (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2) (by norm_num)).real
          (tbb_branch (boxFinset 2 2) G c) ≤
      (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2) (by norm_num)).real
        (tbb_twoGreen (boxFinset 2 2) G) :=
  tbb_sum_branch_le _ _ _ G _

/-- Cut vertices split connections: `u ↔ v` but not off `w` gives `u ↔ w` off `v`. -/
example {T : Set (Site 2)} {u v w : Site 2} {ω : ConfigSpace (Sym2 (Site 2))}
    (h : ω ∈ withinConnEvent 2 T u v) (hnot : ω ∉ withinConnEvent 2 (T \ {w}) u v)
    (hwu : w ≠ u) (hwv : w ≠ v) : ω ∈ withinConnEvent 2 (T \ {v}) u w :=
  tbb_conn_split h hnot hwu hwv

end MathlibExtTest.Probability.Percolation.TriangleBABranch
