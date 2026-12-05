/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZEx
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZEx`

* The window hypothesis of #164's `pzMoments2_of_crossVertUniform` fails on the first inner
  tower-2 window for every positive mean.
* The shared-mean moment Prop implies the per-exterior one, which gives Core 3b.
* The axioms of the new reductions and of the two masters.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZEx

open StatMech.Ising StatMech.Ising.Triviality

/-- No positive mean is bounded by the first inner tower-2 window sums on every box. -/
example (j : ℕ) (g : (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ) :
    ¬ ∀ n u, (1 : ℝ) ≤ ∑ v ∈ ivWindow n u (t2SubWlo (t2A j + 1) 0) (t2SubWhi (t2A j + 1) 0),
      g n u v ^ 2 :=
  not_window_mass_t2 _ 0 one_pos g

/-- The shared-mean Prop, through the per-exterior Prop, gives Core 3b with `c₁ = 1/2`. -/
example {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ} {r wlo whi : ℕ → ℕ → ℕ → ℕ}
    {δm : ℕ → ℕ → ℝ} (h : InfVol4BallPZMoments2 T ρout M r wlo whi (fun _ _ => 1) 2 δm) :
    InfVol4BallInterMixing2 T ρout M r (1 / 2) (fun _ _ => 0) δm :=
  ballInterMixing2_of_pzMomentsEx two_pos (pzMoments2Ex_of_pzMoments (fun _ _ => one_pos) h)

#print axioms ivWindow_zero_eq_empty
#print axioms not_window_mass_all
#print axioms not_window_mass_t2
#print axioms pzMoments2Ex_of_pzMoments
#print axioms ballInterMixing2_of_pzMomentsEx
#print axioms pzMoments2Ex_of_crossVertGood
#print axioms adc_4d_two_core_master_of_derivZero_pzEx
#print axioms adc_4d_two_core_master_of_derivZero_crossVertGood

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZEx
