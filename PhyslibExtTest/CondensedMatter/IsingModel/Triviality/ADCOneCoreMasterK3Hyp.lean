/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterK3Hyp
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterK3Hyp`

* The polymorphic master at a constant other than `1` (from `K3Perm6BoundHyp.mono`).
* `FourCurrClusterDom2` feeds the master through `K3Perm6Bound 1`.
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterK3Hyp

open Filter Topology
open StatMech.Ising StatMech.Ising.Triviality

/-- Core 2 with constant `1` gives the master through the constant `7`. -/
example (hk : K3Perm6BoundHyp 1) {θ ε : ℕ → ℝ} (hθ : ∀ R, 0 ≤ θ R)
    (hθt : Tendsto θ atTop (𝓝 0)) (hε : ∀ R, 0 ≤ ε R) (hεt : Tendsto ε atTop (𝓝 0))
    (hOS : InfVol4T2ShellOneSided5 θ)
    (hSM : InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j)
      t2Good1 ε) :
    Tendsto ivBlockM2 atTop atTop :=
  (adc_4d_master_of_k3Hyp_oneSided_singleMix (by norm_num : (0 : ℝ) ≤ 7)
    (hk.mono (by norm_num)) hθ hθt hε hεt (fun _ => hOS) (fun _ => hSM)).2

/-- Four-current domination gives Core 2 in the master's form. -/
example (hD : FourCurrClusterDom2) : K3Perm6BoundHyp 1 :=
  (k3Perm6BoundHyp_iff_k3Perm6Bound 1).mpr (k3Perm6Bound_one_of_fourCurrDom hD)

#print axioms adc_4d_master_of_k3Hyp_oneSided_singleMix
#print axioms adc_4d_master_of_k3Perm6_oneSided_singleMix
#print axioms adc_4d_master_of_derivZero_oneSided_singleMix_viaK3
#print axioms fourCurrClusterUnionSum
#print axioms FourCurrClusterDom2
#print axioms ind_union_four_le
#print axioms fourCurrClusterUnion_le_perm6
#print axioms k3Perm6Bound_one_of_fourCurrDom
#print axioms adc_4d_master_of_fourCurrDom_oneSided_singleMix

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterK3Hyp
