/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeWickNoChiLower
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeWickNoChiLower`

* Rows are uniformly bounded by the ball susceptibility, which grows at least linearly.
* The row power sums scale as `r⁸ χ_R²` and `r⁸ χ_R`.
* The block Wick headline holds from `InfVol4SingleAnnulusIntersection c` alone (`c > 0`).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeWickNoChiLower

open StatMech.Ising.Triviality Filter

example (u : StatMech.Lattice.Site 4) : ivRow 3 u ≤ 16 * 32 ^ 8 * ivChi 3 :=
  ivRow_le_ivChi (by norm_num) u

example : ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, c * ((R : ℝ) + 1) ≤ ivChi R := ivChi_ge_linear

example : ∃ K4 K3 : ℝ, 0 ≤ K4 ∧ 0 ≤ K3 ∧ ∀ R : ℕ, 2 ≤ R → ∀ S : Finset (StatMech.Lattice.Site 4),
    ∑ u ∈ S, ivRow R u ^ 4 ≤ K4 * ((2 * R + 1 : ℝ) ^ 8 * ivChi R ^ 2) ∧
      ∑ u ∈ S, ivRow R u ^ 3 ≤ K3 * ((2 * R + 1 : ℝ) ^ 8 * ivChi R) :=
  ivRow_power_sums_le_chi

example {c : ℝ} (hc : 0 < c) (h : InfVol4SingleAnnulusIntersection c) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_singleAnnulus_noChi hc h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeWickNoChiLower
