/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCore2OnlyMaster
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCore2OnlyMaster`

* The master's statement on `K3Perm6Bound C₃`, with Core 2 as its only hypothesis.
* The `K3Perm6BoundHyp` form at a constant other than `1` (from `K3Perm6BoundHyp.mono`).
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCCore2OnlyMaster

open Filter Topology
open StatMech.Ising StatMech.Ising.Triviality

/-- The headline, stated with the Core 2 hypothesis quantified over every `C₃ ≥ 0`. -/
example : ∀ {C₃ : ℝ}, 0 ≤ C₃ → K3Perm6Bound C₃ →
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  fun hC₃ hk3 => adc_4d_master_of_k3Perm6 hC₃ hk3

/-- Core 2 with constant `1` gives the master through the constant `7`. -/
example (hk : K3Perm6BoundHyp 1) : Tendsto ivBlockM2 atTop atTop :=
  (adc_4d_master_of_k3Hyp (by norm_num : (0 : ℝ) ≤ 7) (hk.mono (by norm_num))).2

#print axioms adc_4d_master_of_k3Hyp
#print axioms adc_4d_master_of_k3Perm6
#print axioms adc_4d_master_of_fourCurrDom
#print axioms adc_4d_master_of_derivZero

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCCore2OnlyMaster
