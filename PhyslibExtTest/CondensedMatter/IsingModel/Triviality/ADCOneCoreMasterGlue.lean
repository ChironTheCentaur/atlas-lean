/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterGlue
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterGlue`

* #125's far single-current Prop on tower 2 gives the good-source Prop, and then the clean sum
  box mixing with the bad tree as additive error.
* The trivial `ε ≡ 1` bound feeds the same chain.
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterGlue

open StatMech.Ising StatMech.Ising.Triviality

/-- #125's far Prop on tower 2, through the good-source Prop, gives clean sum box mixing with
`δ = 4 ε` and the bad tree of `GoodHarnack4Box` as additive error. -/
example {ρin : ℕ → ℕ → ℕ} {ε : ℕ → ℝ} (hε : ∀ R, 0 ≤ ε R)
    (h : InfVol4SingleCurrentBoxMixing t2T ρin (fun _ j => t2Out j) ε) :
    InfVol4ReRootedSumBoxMixingCleanAdd adL t2T (fun _ j => t2Rlo j) ρin (fun _ j => t2Out j)
      (fun R => 4 * ε R)
      (fun R n x₁ x₂ x₃ x₄ =>
        ivZ0 n ^ 4 * ivBadTree5 (fun R _ => GoodHarnack4Box R) R n x₁ x₂ x₃ x₄) :=
  sumBoxMixingCleanAdd_of_singleCurrentGood (Good₁ := t2Good1) hε
    (fun _ _ _ _ _ _ _ hg => t2Good1_of_goodHarnack4Box hg) (singleCurrentBoxMixingGood_t2_of_far h)

/-- The `ε ≡ 1` bound gives clean outer mixing with `η = 8` and error `2 Z(∅)⁴ · bad`. -/
example {T : ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρin ρout : ℕ → ℕ → ℕ}
    (hloc : IvEvSumLocal T Ev ρin ρout) :
    InfVol4EvOuterMixingCleanAdd adL T Ev rlo ρout (fun _ => 2 * (4 * 1))
      (fun R n x₁ x₂ x₃ x₄ =>
        2 * (ivZ0 n ^ 4 * ivBadTree5 (fun R _ => GoodHarnack4Box R) R n x₁ x₂ x₃ x₄)) :=
  evOuterMixingCleanAdd_of_sumBoxMixingCleanAdd hloc
    (sumBoxMixingCleanAdd_of_singleCurrentGood (Good₁ := t2Good1) (fun _ => zero_le_one)
      (fun _ _ _ _ _ _ _ hg => t2Good1_of_goodHarnack4Box hg)
      (singleCurrentBoxMixingGood_one T ρin ρout t2Good1))

#print axioms InfVol4SingleCurrentBoxMixingGood
#print axioms singleCurrentBoxMixingGood_one
#print axioms t2Good1
#print axioms t2Good1_of_goodHarnack4Box
#print axioms singleCurrentBoxMixingGood_t2_of_far
#print axioms InfVol4T2ShellOneSided5
#print axioms InfVol4ReRootedSumBoxMixingCleanAdd
#print axioms InfVol4EvOuterMixingCleanAdd
#print axioms sumBoxMixingCleanAdd_of_singleCurrentGood
#print axioms evOuterMixingCleanAdd_of_sumBoxMixingCleanAdd
#print axioms infVol4ReRootedClusteringAddOn_of_blockEv_cleanAdd
#print axioms exists_reRootedClusteringAddOn_of_blockEv_cleanAdd
#print axioms adc_4d_master_of_derivZero_oneSided_singleMix

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterGlue
