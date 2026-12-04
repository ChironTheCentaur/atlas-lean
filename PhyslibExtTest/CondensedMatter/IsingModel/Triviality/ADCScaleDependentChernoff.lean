/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCScaleDependentChernoff
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCScaleDependentChernoff`

* Telescoping of the rank weights and the exponential bound on their product.
* The harmonic sum over the logarithmically sparse scales diverges at `L R = ⌊R^{1/4}⌋`, and so
  does `Σ c² / (C (k + 1))`.
* The headline from #117's two named inputs at `K k = C (k + 1)`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCScaleDependentChernoff

open StatMech StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Lattice StatMech.Percolation

example (c : ℕ → ℝ) (a : ℝ) (I : Finset ℕ) :
    ∑ k ∈ I, c k * a * chernoffRankWeight c a I k = 1 - ∏ k ∈ I, (1 - c k * a) :=
  sum_mul_chernoffRankWeight c a I

/-- A concrete rank weight: below `2` in `{0, 1, 2}` with `c ≡ 1/2`, `a = 1`. -/
example : chernoffRankWeight (fun _ => (1 : ℝ) / 2) 1 {0, 1, 2} 2 = 1 / 4 := by
  unfold chernoffRankWeight
  rw [show (({0, 1, 2} : Finset ℕ).filter (· < 2)) = {0, 1} by decide]
  norm_num

example : Tendsto (fun R => ∑ k ∈ ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R)),
    1 / ((k : ℝ) + 1)) atTop atTop :=
  tendsto_sum_inv_ivLogSparseScaleSet (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)

example : Tendsto (fun R => ivLogSparseGap (Nat.sqrt (Nat.sqrt R))) atTop atTop :=
  tendsto_ivLogSparseGap (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)

example : Tendsto (fun R => ∑ k ∈ ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R)),
    (1 : ℝ) ^ 2 / ivLinearK 2 k) atTop atTop :=
  tendsto_sum_div_ivLinearK (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop) one_pos two_pos

example {ηL η₂ : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hη₂ : ∀ R, 0 ≤ η₂ R)
    (hηLt : Tendsto ηL atTop (nhds 0))
    (hη₂t : Tendsto (fun R => (ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))).card * η₂ R)
      atTop (nhds 0))
    (hD : ∀ n : ℕ, AdcTwoTargetDecoupling (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))))
    (hdiag : InfVol4ThreeVertexDiagramBound (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) (ivLinearK 1))
    (hL : InfVol4ReRootedFirstMomentLower (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) 1 ηL)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_twoTarget_of_diagram_logSparse one_pos
    one_pos (by norm_num) hηL hη₂ hηLt hη₂t hD hdiag hL hmix

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCScaleDependentChernoff
