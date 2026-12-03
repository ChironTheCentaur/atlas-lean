/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBAGhost

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBAGhost`

* Ghost averages on explicit sets: total mass, binomial counts, two green sites.
* `(e^h - 1) ∂_h M_n ≤ M_n` on `ℤ³`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleBAGhost

/-- On a two-point set the probability of two green sites is `γ²`: here `γ = 1/2`. -/
example : tbg_gAvg ({0, 1} : Finset ℕ) (1 / 2) (fun G => if 2 ≤ G.card then 1 else 0) =
    1 / 4 := by
  rw [tbg_gAvg_two_le]; norm_num

/-- On a three-point set exactly one green site has probability `3 γ (1 - γ)²`. -/
example : tbg_gAvg ({0, 1, 2} : Finset ℕ) (1 / 3) (fun G => if G.card = 1 then 1 else 0) =
    4 / 9 := by
  rw [tbg_gAvg_card_eq]; norm_num

/-- A function of the green set inside `{0}` averages over `{0, 1, 2}` as over `{0}`. -/
example (f : Finset ℕ → ℝ) :
    tbg_gAvg ({0, 1, 2} : Finset ℕ) (1 / 5) (fun G => f (G ∩ {0})) =
      tbg_gAvg ({0} : Finset ℕ) (1 / 5) f :=
  tbg_gAvg_inter (by decide) _ f

/-- `(e^h - 1) ∂_h M_n ≤ M_n` on `ℤ³` in the box of radius `4` at `t = 1/3`, `h = 2`. -/
example : (Real.exp 2 - 1) * tmb_magBoxH 3 4 (1 / 3) 2 ≤ tmb_magBox 3 4 (1 / 3) 2 :=
  tbg_magBoxH_le (by norm_num) (by norm_num) 4 (by norm_num)

end MathlibExtTest.Probability.Percolation.TriangleBAGhost
