/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PlusRowWiredConnBound
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.PlusRowWiredConnBound`

* The wired Edwards–Sokal upper bound on plus-state two-point functions, every `d ≥ 1`.
* Above `β_c`, `PlusRowWiredConnBound β` and `FreeRowPlusAgreement β` with no hypothesis.
* The McCoy–Wu identity and Yang's magnetization from the Pfaffian-to-Toeplitz limit alone.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.PlusRowWiredConnBound

open StatMech.Onsager StatMech.Ising StatMech.FK StatMech.Lattice StatMech.IsingFK
open StatMech.Percolation MeasureTheory

-- `⟨σ_xσ_y⟩⁺ ≤ φ¹(x ↔ y) + φ¹(at least two infinite clusters)`, every `d ≥ 1`.
example (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 ≤ β) (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1)
    (x y : Site d) (hxy : x ≠ y) :
    ∫ s, spinProd ({x, y} : Finset (Site d)) s
        ∂(plusState d β 0 : Measure (StatMech.ConfigSpace (Site d))) ≤
      infiniteTwoPointReal (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (StatMech.ConfigSpace (Sym2 (Site d)))) x y +
        (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (StatMech.ConfigSpace (Sym2 (Site d)))).real (atLeastTwoInfinite d) :=
  prw_plusState_twoPoint_le hd hβ hp hp1 hxy

-- The packet's named `Prop`, proved above `β_c`.
example (β : ℝ) (hβ : ons_betaC < β) : PlusRowWiredConnBound β :=
  plusRowWiredConnBound_of_gt hβ

example (β : ℝ) (hβ : ons_betaC < β) : FreeRowPlusAgreement β :=
  freeRowPlusAgreement_of_gt hβ

example (β : ℝ) (hβ : ons_betaC < β) (h : TorusPfaffianToeplitzLimit β) :
    McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_torusPfaffianToeplitzLimit hβ h

example (β : ℝ) (hβ : ons_betaC < β) (h : TorusPfaffianToeplitzLimit β) :
    magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_torusPfaffianToeplitzLimit hβ h

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.PlusRowWiredConnBound
