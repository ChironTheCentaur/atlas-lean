/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusScaleAmplification
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusScaleAmplification`

* At least half of the scales of the infinite-volume ball susceptibility are regular.
* The single-annulus Prop holds trivially at `c = 0` and is antitone in `c`.
* A single-annulus bound with `c > 0` gives `InfVol4ImprovedTreeDiagram` with `M_R → ∞` for
  `L_R = ⌊√R⌋`, and hence the P34-B block Wick headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusScaleAmplification

open StatMech.Ising.Triviality Filter

example : ∃ N₀ : ℕ, ∀ N : ℕ,
    N ≤ 2 * ((Finset.range N).filter IvRegularScale).card + N₀ :=
  ivChi_regular_scales_ge

example : InfVol4SingleAnnulusIntersection 0 := infVol4SingleAnnulusIntersection_zero

example (h : InfVol4SingleAnnulusIntersection 1) : InfVol4SingleAnnulusIntersection (1 / 2) :=
  h.mono (by norm_num)

example {c : ℝ} (hc : 0 < c) (h : InfVol4SingleAnnulusIntersection c) :
    InfVol4ImprovedTreeDiagram Nat.sqrt (ivAmpMult c Nat.sqrt) ∧
      Tendsto (ivAmpMult c Nat.sqrt) atTop atTop :=
  ⟨infVol4ImprovedTreeDiagram_of_singleAnnulus hc h _,
    tendsto_ivAmpMult hc tendsto_nat_sqrt_atTop⟩

example {c : ℝ} (hc : 0 < c) (h : InfVol4SingleAnnulusIntersection c)
    (hχ : InfVol4BallSusceptibilityLowerBound) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_singleAnnulus hc h hχ

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusScaleAmplification
