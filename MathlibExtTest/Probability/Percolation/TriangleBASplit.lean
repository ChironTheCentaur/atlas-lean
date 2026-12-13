/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBASplit

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBASplit`

* Ghost averages: no green site, some green site, independence on disjoint windows.
* Barsky–Aizenman Lemma 3.4 per site in the box of radius `2` in `ℤ²`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal

namespace MathlibExtTest.Probability.Percolation.TriangleBASplit

/-- No green site among three, at density `1/2`: probability `1/8`. -/
example : tbg_gAvg ({0, 1, 2} : Finset ℕ) (1 / 2) (fun H => if H = ∅ then 1 else 0) = 1 / 8 := by
  rw [tbs_gAvg_empty]; norm_num

/-- Some green site among two, at density `1/3`: probability `1 - (2/3)² = 5/9`. -/
example : tbg_gAvg ({0, 1} : Finset ℕ) (1 / 3) (fun H => if H = ∅ then 0 else 1) = 5 / 9 := by
  rw [tbs_gAvg_nonempty]; norm_num

/-- The green field is independent on the disjoint windows `{0}` and `{1, 2}`. -/
example (f g : Finset ℕ → ℝ) :
    tbg_gAvg ({0} ∪ {1, 2} : Finset ℕ) (1 / 4) (fun G => f (G ∩ {0}) * g (G ∩ {1, 2})) =
      tbg_gAvg ({0} : Finset ℕ) (1 / 4) f * tbg_gAvg ({1, 2} : Finset ℕ) (1 / 4) g :=
  tbs_gAvg_mul (by decide) _ f g

/-- Lemma 3.4 per site in the box of radius `2` in `ℤ²` at bond density `1/2` and green density
`1/3`, with `y = z = 0`. -/
example (x : Site 2) :
    tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) (origin 2) *
          tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) (origin 2) *
          tbs_tau2 (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) x x -
        tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) (origin 2) *
          ∑ u ∈ boxFinset 2 2, (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2 : ℝ≥0)
            (by norm_num)).real (withinConnEvent 2 (boxFinset 2 2 : Set (Site 2)) (origin 2) u) *
            tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) u *
            tbs_tau2 (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) x u -
        tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) (origin 2) *
          ∑ u ∈ boxFinset 2 2, (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2 : ℝ≥0)
            (by norm_num)).real (withinConnEvent 2 (boxFinset 2 2 : Set (Site 2)) (origin 2) u) *
            tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) u *
            tbs_tau2 (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) x u -
        tbs_tau2 (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) x x *
          ∑ u ∈ boxFinset 2 2, (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2 : ℝ≥0)
            (by norm_num)).real (withinConnEvent 2 (boxFinset 2 2 : Set (Site 2)) (origin 2) u) *
            tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) u *
            ∑ v ∈ boxFinset 2 2, (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2 : ℝ≥0)
              (by norm_num)).real
                (withinConnEvent 2 (boxFinset 2 2 : Set (Site 2)) (origin 2) v) *
              (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2 : ℝ≥0) (by norm_num)).real
                (withinConnEvent 2 (boxFinset 2 2 : Set (Site 2)) v u) *
              tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) v ≤
      tbs_PEs (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) x (origin 2) (origin 2) :=
  tbs_lemma34_box _ _ (tmb_origin_mem_boxFinset 2)
    (Finset.mem_coe.mp (tmb_origin_mem_boxFinset 2)) x (origin 2) (by norm_num) (by norm_num)

end MathlibExtTest.Probability.Percolation.TriangleBASplit
