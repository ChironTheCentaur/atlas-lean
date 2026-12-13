/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCNearBufferUncond
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCNearBufferUncond`

* The block gaps on the first geometric block at `m = 4`.
* The centre-term factor at sample values.
* Indicators of equivalent events agree across decidability instances.
* The near-source Prop is discharged with an explicit `ε' → 0`, and the headline needs no
  near-source hypothesis.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCNearBufferUncond

open StatMech.Ising.Triviality Filter

example : 4 ≤ ivGeoLo 4 0 ∧ ivGeoLo 4 0 ≤ ivGeoHi 4 0 ∧ 4 ≤ ivGeoHi 4 0 ∧
    ivGeoHi 4 0 + 1 < ivGeoOut 4 0 ∧ ivGeoHi 4 0 ^ 4 ≤ ivGeoOut 4 0 ∧
    ivGeoLo 4 0 ^ 7 ≤ ivGeoOut 4 0 :=
  ivGeo_near_gaps (by norm_num) 0

example : 8 * (2 * ((4 : ℝ) ^ 7 - 1) + 1) ^ 3 * (1 / ((4 : ℝ) ^ 7 - 1 - 4) ^ 2) ^ 2 ≤
    nearConstA 1 1 / 4 * (1 / 2 * (1 / (4 * 4) ^ 3)) ^ 2 :=
  nearFactor_le (by norm_num) (by norm_num) le_rfl

example (P : Prop) : @ite ℝ (P ∧ True) (Classical.propDecidable _) 1 0 =
    @ite ℝ P (Classical.propDecidable _) 1 0 :=
  ite_one_zero_congr ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

example : ∃ ε : ℕ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (nhds 0) ∧
    InfVol4NearBufferTwoDisjointCrossings
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε :=
  infVol4NearBufferTwoDisjointCrossings_uncond

/-- The near-source Prop also gives #137's near single-current mixing. -/
example : ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
    InfVol4NearSingleCurrentBoxMixing
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε := by
  obtain ⟨ε, -, hε, h⟩ := infVol4NearBufferTwoDisjointCrossings_uncond
  exact ⟨ε, hε, nearSingleCurrentBoxMixing_of_twoCrossings
    (fun R j => ivGeoHi_le_out (le_trans (by norm_num) (four_le_ivGrowM _)) j) h⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCNearBufferUncond
