/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRegularScales4D
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRegularScales4D`

* Positive density of regular axis scales at `β_c(4)`.
* The Harnack ratio bound at a regular scale.
* The source buffer weight from the two-point Harnack Prop.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCRegularScales4D

open Filter StatMech StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Triviality

example : ∃ t : ℕ, ∀ A B : ℕ, A ≤ B → 3 * B ≤ 6 * (regularScales4 A B).card + 4 * A + t :=
  regularScales4_card_ge

example (A : ℕ) : Tendsto (fun B => (regularScales4 A B).card) atTop atTop :=
  tendsto_card_regularScales4 A

example {k : ℕ} (hk : AxisRegularScale4 k) (z z' : Lattice.Site 4) (i : Fin 4)
    (hz : ((4 ^ k : ℕ) : ℤ) ≤ |z i|) (hz' : ∀ j, |z' j| ≤ ((4 ^ k : ℕ) : ℤ)) :
    freePhysTwoPoint 4 (Ising.betaC 4) z ≤ regRatio4 * freePhysTwoPoint 4 (Ising.betaC 4) z' :=
  harnack_of_axisRegularScale4 hk z z' i hz hz'

example {L : ℕ → ℕ} {T : ℕ → Finset ℕ} {ρout s : ℕ → ℕ → ℕ} {H κ : ℕ → ℝ}
    (hH : ∀ R, 0 ≤ H R) (hκ : ∀ R, 0 ≤ κ R) (h : InfVol4BufferTwoPointHarnack L T ρout s H κ) :
    InfVol4SourceBufferWeight L T ρout fun R => 4 * H R ^ 3 * κ R :=
  sourceBufferWeight_of_twoPointHarnack hH hκ h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCRegularScales4D
