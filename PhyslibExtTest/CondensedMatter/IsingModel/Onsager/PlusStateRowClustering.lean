/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PlusStateRowClustering
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.PlusStateRowClustering`

* `PlusStateRowClustering β` at `β = 0`, `β = 1` and at `β_c` itself, with no hypothesis.
* The axis clustering in dimension `3`.
* The bridge of PR #36 with only strong Szegő and the McCoy–Wu identity assumed.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.PlusStateRowClustering

open StatMech.Onsager StatMech.Ising Filter Topology MeasureTheory

-- Clustering holds at every `β ≥ 0`, including high temperature and the critical point.
example : PlusStateRowClustering 0 := plusStateRowClustering le_rfl
example : PlusStateRowClustering 1 := plusStateRowClustering zero_le_one
example : PlusStateRowClustering ons_betaC := plusStateRowClustering ons_betaC_pos.le

-- The axis version in `ℤ³`.
example (β : ℝ) (hβ : 0 ≤ β) :
    Tendsto (fun N : ℕ => ∫ ω, spin ω (StatMech.Percolation.origin 3)
        * spin ω (axisSite (d := 3) (by norm_num) N)
        ∂(plusState 3 β 0 : Measure (StatMech.ConfigSpace (StatMech.Lattice.Site 3)))) atTop
      (𝓝 (magnetization 3 β ^ 2)) :=
  plusState_axisTwoPoint_tendsto (by norm_num) hβ

-- The bridge needs only the two remaining named `Prop`s.
example (β : ℝ) (hβ : ons_betaC < β) (hS : StrongSzegoTheorem)
    (hT : McCoyWuToeplitzIdentity β) : magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_szego hβ hS hT

example (H : YangLatticeHypotheses') :
    Tendsto (fun β => magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
      (𝓝[>] ons_betaC) (𝓝 yangAmplitude) :=
  ising2D_magnetization_div_rpow_tendsto (yangLatticeHypotheses_of H)

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.PlusStateRowClustering
