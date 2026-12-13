/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSubAnnulusMergeReduction
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSubAnnulusMergeReduction`

* The sub-radii of #134's blocks lie inside the buffer.
* The merge Prop holds trivially with `η = c₀ M`, and the reduction runs on it.
* `ε → 0` for a constant `c₀ ∈ (0, 1]` with `M → ∞`, `η → 0`.
* Restriction to a smaller buffer on a concrete path graph.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSubAnnulusMergeReduction

open StatMech.Ising.Triviality Filter

example : ivGeoHi 4 0 ≤ ivSubR (fun _ => 4) 0 0 1 := ivGeoHi_le_ivSubR (fun _ => 4) 0 0 1

example : ivSubR (fun _ => 4) 0 0 (0 + 1) ≤ ivGeoOut ((fun _ => 4) 0) 0 :=
  ivSubR_succ_le_out (m := fun _ => 4) (fun _ => by norm_num) 0 0 0 (by decide)

example : ivSubM (fun _ => 16) 0 = 2 := by decide

example (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (r : ℕ → ℕ → ℕ → ℕ) :
    InfVol4SubAnnulusCondMerge T ρout M r (1 / 2) fun R => 1 / 2 * M R :=
  subAnnulusCondMerge_trivial T ρout M r (by norm_num)

/-- The reduction applied to the trivial value gives a (trivially true) crossing bound. -/
example (T : ℕ → Finset ℕ) :
    InfVol4BufferTwoDisjointCrossings T (fun _ j => ivGeoHi 4 j) (fun _ j => ivGeoOut 4 j)
      fun R => (1 - 1 / 2) ^ ivSubM (fun _ => 4) R + 1 / 2 * ivSubM (fun _ => 4) R :=
  bufferTwoCrossings_geo_of_subAnnulusCondMerge (m := fun _ => 4) (fun _ => by norm_num)
    (by norm_num) (by norm_num) (subAnnulusCondMerge_trivial _ _ _ _ (by norm_num))

example : Tendsto (fun R : ℕ => (1 - (1 / 3 : ℝ)) ^ R + (1 : ℝ) / (R + 1)) atTop (nhds 0) :=
  tendsto_subMerge_eps (by norm_num) (by norm_num) tendsto_id
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Restriction is monotone in the buffer: `Pin ≤ Pin'`, `Pext ≤ Pext'`. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ↥G.edgeFinset → ℕ) (h : TwoDisjointBufferCrossings G (fun _ => False) (fun _ => False) m) :
    TwoDisjointBufferCrossings G (fun _ => False) (fun _ => False) m :=
  twoDisjointBufferCrossings_mono G (fun _ h => h) (fun _ h => h) h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSubAnnulusMergeReduction
