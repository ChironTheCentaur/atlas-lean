/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationUncond
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationUncond`

* The C2b limit `tssSquareLimitValue` is the C2c determinant `mwDefectDet`.
* `TorusPfaffianToeplitzLimit β` and the McCoy–Wu identity above `β_c`, no hypothesis.
* The lattice magnetization equals Yang's formula, and `β = 1/8` with amplitude `2^{7/16}`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationUncond

open StatMech.Onsager StatMech.Ising Filter Topology

-- The bridge between the two defect determinants, for every `β` and `N`.
example (β : ℝ) (N : ℕ) : tssSquareLimitValue β N = mwDefectDet β N :=
  tssSquareLimitValue_eq_mwDefectDet β N

-- The Pfaffian-to-Toeplitz limit, above `β_c`.
example (β : ℝ) (hβ : ons_betaC < β) : TorusPfaffianToeplitzLimit β :=
  torusPfaffianToeplitzLimit_of_gt hβ

-- `⟨σ_{0,0} σ_{N,0}⟩⁺ = D_N(φ_β)`.
example (β : ℝ) (hβ : ons_betaC < β) (N : ℕ) :
    ((plusRowTwoPoint β N : ℝ) : ℂ) = toeplitzDet (yangSymbol β) N :=
  mcCoyWuToeplitzIdentity_of_gt hβ N

-- Yang's formula.
example (β : ℝ) (hβ : ons_betaC < β) : StatMech.Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_uncond hβ

-- `β = 1/8` with amplitude `2^{7/16}`.
example : Tendsto (fun β => StatMech.Ising.magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
    (𝓝[>] ons_betaC) (𝓝 ((2 : ℝ) ^ (7 / 16 : ℝ))) :=
  ising2D_magnetization_div_rpow_tendsto_uncond

example : Tendsto (fun β => Real.log (StatMech.Ising.magnetization 2 β) / Real.log (β - ons_betaC))
    (𝓝[>] ons_betaC) (𝓝 (1 / 8)) :=
  ising2D_magnetization_log_div_log_tendsto_uncond

example : StatMech.Ising.betaC 2 ≤ ons_betaC := ising2D_betaC_le_ons_betaC_uncond

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationUncond
