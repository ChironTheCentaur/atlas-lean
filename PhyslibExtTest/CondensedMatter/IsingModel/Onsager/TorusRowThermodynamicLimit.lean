/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusRowThermodynamicLimit
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusRowThermodynamicLimit`

* The sandwich `free Λ_2 ≤ torus T_7 ≤ plus Λ_2` for the row pair at distance `2`, no hypothesis.
* Free row correlations never exceed plus row correlations.
* The torus limit, the McCoy–Wu identity and Yang's magnetization from `FreeRowPlusAgreement`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.TorusRowThermodynamicLimit

open StatMech.Onsager StatMech.Ising Filter Topology

-- The sandwich at `n = N = 2`, `L = 7 = 2n + 3`, `β = 1`.
example : trlFreeBoxRow 1 2 2 ≤ torusRowTwoPointSeq 1 2 7 ∧
    torusRowTwoPointSeq 1 2 7 ≤ trlPlusBoxRow 1 2 2 :=
  torusRowTwoPointSeq_sandwich one_pos (by norm_num) le_rfl (by norm_num)

-- Free row correlations are bounded by plus row correlations.
example (β : ℝ) (hβ : 0 < β) : freeRowTwoPoint β 5 ≤ plusRowTwoPoint β 5 :=
  freeRowTwoPoint_le_plusRowTwoPoint hβ (by norm_num)

-- #68's torus limit from free–plus agreement.
example (β : ℝ) (hβ : 0 < β) (h : FreeRowPlusAgreement β) : TorusRowThermodynamicLimit β :=
  torusRowThermodynamicLimit_of_freeRowPlusAgreement hβ h

example (β : ℝ) (hβ : 0 < β) (h1 : FreeRowPlusAgreement β)
    (h2 : TorusPfaffianToeplitzLimit β) : McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_freeRowPlusAgreement hβ h1 h2

example (β : ℝ) (hβ : ons_betaC < β) (h1 : FreeRowPlusAgreement β)
    (h2 : TorusPfaffianToeplitzLimit β) : magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_freeRowPlusAgreement hβ h1 h2

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.TorusRowThermodynamicLimit
