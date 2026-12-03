/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.FreeRowPlusAgreement
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.FreeRowPlusAgreement`

* Above `β_c`, the free and wired `q = 2` random-cluster measures on `ℤ²` agree, no hypothesis.
* Above `β_c`, the free and plus nearest-neighbour correlations agree, no hypothesis.
* Free–plus row agreement, the McCoy–Wu identity and Yang's magnetization from
  `PlusRowWiredConnBound`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.FreeRowPlusAgreement

open StatMech.Onsager StatMech.Ising StatMech.FK StatMech.Lattice StatMech.IsingFK MeasureTheory

-- `φ⁰ = φ¹` above `β_c`.
example (β : ℝ) (hβ : ons_betaC < β) (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1) :
    (freeInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (StatMech.ConfigSpace (Sym2 (Site 2)))) =
      (wiredInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (StatMech.ConfigSpace (Sym2 (Site 2)))) :=
  frp_freeIV_eq_wiredIV hβ hp hp1

-- Free and plus nearest-neighbour correlations agree above `β_c`.
example (β : ℝ) (hβ : ons_betaC < β) (x y : Site 2) (hadj : (hypercubicLattice 2).Adj x y) :
    ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(freeState 2 β 0 : Measure (StatMech.ConfigSpace (Site 2))) =
      ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(plusState 2 β 0 : Measure (StatMech.ConfigSpace (Site 2))) :=
  frp_nn_free_eq_plus hβ hadj

-- The packet's named `Prop` from the wired Edwards–Sokal two-point bound.
example (β : ℝ) (hβ : ons_betaC < β) (h : PlusRowWiredConnBound β) : FreeRowPlusAgreement β :=
  freeRowPlusAgreement_of_plusRowWiredConnBound hβ h

example (β : ℝ) (hβ : ons_betaC < β) (h1 : PlusRowWiredConnBound β)
    (h2 : TorusPfaffianToeplitzLimit β) : McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_plusRowWiredConnBound hβ h1 h2

example (β : ℝ) (hβ : ons_betaC < β) (h1 : PlusRowWiredConnBound β)
    (h2 : TorusPfaffianToeplitzLimit β) : magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_plusRowWiredConnBound hβ h1 h2

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.FreeRowPlusAgreement
