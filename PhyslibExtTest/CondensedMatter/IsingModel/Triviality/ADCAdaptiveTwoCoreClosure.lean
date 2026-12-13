/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreClosure
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreClosure`

* The merge error with no sub-annuli is `1`, and it is nonnegative.
* The adaptive tower has room for the inner and outer crossing annuli.
* #157's one-sided Prop is the instance of the generic one on the adaptive tower.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreClosure

open Filter Finset
open StatMech.Ising.Triviality

/-- With no sub-annuli the merge error is `1`. -/
example (c : ℝ) (δ ε₁ ε₂ : ℕ → ℝ) : mergeErr c 0 δ ε₁ ε₂ = 1 := by
  simp [mergeErr]

/-- The merge error is nonnegative at `c₁ = 1/2` with zero slacks. -/
example (M : ℕ) : 0 ≤ mergeErr (1 / 2) M (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  mergeErr_nonneg (by norm_num) (by norm_num) M (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => le_rfl)

/-- Room for the two crossing annuli on block `0`. -/
example : adRlo 0 + 2 ≤ adWlo 0 ∧ adWhi 0 + 2 ≤ adRhi 0 :=
  ⟨adRlo_add_two_le_adWlo 0, adWhi_add_two_le_adRhi 0⟩

/-- #157's Prop is the generic one on the adaptive tower. -/
example (Good : IvGoodPoint5) (θ : ℕ → ℝ) :
    InfVol4AdShellOneSided5 Good θ ↔
      InfVol4ShellOneSidedOn adL adT adRlo adWlo adWhi adRhi Good θ :=
  infVol4AdShellOneSided5_iff Good θ

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreClosure
