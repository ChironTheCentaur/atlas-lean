/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.StrongSzegoFredholm
public import PhyslibExtTest.CondensedMatter.IsingModel.Onsager.StrongSzegoKreinAlgebra

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.StrongSzegoFredholm`

* `FredholmSzegoIdentity` holds; at the zero symbol the Szegő constant is `1`.
* McCoy–Wu's row Toeplitz determinants at `β = 1` converge to `M(1)²` with no hypothesis.
* PR #36's hypothesis bundle reduces to McCoy–Wu and row clustering.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.StrongSzegoFredholm

open StatMech StatMech.Onsager StatMech.Onsager.Szego Filter Topology

example : FredholmSzegoIdentity := fredholmSzegoIdentity

example : Tendsto (cornerDet (szegoK fun _ => 0)) atTop (𝓝 1) := by
  have h := fredholmSzegoIdentity _
    PhyslibExtTest.CondensedMatter.IsingModel.Onsager.StrongSzegoKreinAlgebra.geomLog_zero
  simpa [szegoConstant] using h

example : Tendsto (fun N : ℕ => toeplitzDet (yangSymbol 1) N) atTop
    (𝓝 ((yangMagnetization 1 ^ 2 : ℝ) : ℂ)) :=
  tendsto_toeplitzDet_yangSymbol
    PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge.one_gt_betaC

example (H : ∀ β, ons_betaC < β → McCoyWuToeplitzIdentity β ∧ PlusStateRowClustering β) :
    Tendsto (fun β => Ising.magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
      (𝓝[>] ons_betaC) (𝓝 yangAmplitude) :=
  ising2D_magnetization_div_rpow_tendsto_of_fredholm (yangLatticeHypothesesF_iff.2 H)

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.StrongSzegoFredholm
