/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3Perm6Bound3
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3Perm6Bound3`

* Core 2 with constant `3`, unfolded on a concrete graph type, including coinciding vertices.
* The 4D triviality headline with no hypotheses.
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK3Perm6Bound3

open Filter Topology
open StatMech.Ising StatMech.Ising.Triviality
open StatMech.Sharpness StatMech.Sharpness.RandomCurrent

open Classical in
/-- `K3Perm6Bound 3` at `x = y = u` on the complete graph on `Fin 3`. -/
example (β : ℝ) (hβ : 0 ≤ β) (J : Sym2 (Fin 3) → ℝ)
    (hJ : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, 0 ≤ J e) :
    doubleCurrentEventSum (⊤ : SimpleGraph (Fin 3)) β J (pairSrc 0 0) (pairSrc 0 0)
        (fun m => CurrentConnected (⊤ : SimpleGraph (Fin 3)) m 0 1 ∧
          CurrentConnected (⊤ : SimpleGraph (Fin 3)) m 0 2) ≤
      3 * (currentSum (⊤ : SimpleGraph (Fin 3)) β J ∅ ^ 2 *
        mpPerm6 (⊤ : SimpleGraph (Fin 3)) β J 0 0 0 1 2) := by
  exact k3b_k3_le_three_perm6 _ hβ hJ 0 0 0 1 2

/-- The headline: 4D critical Ising triviality, with no hypotheses. -/
example :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_ising_triviality_uncond

#print axioms k3b_symmDiff_eq_iff
#print axioms k3b_copySum_eq
#print axioms k3b_card_switch
#print axioms k3b_dce_switch2
#print axioms k3b_gks2
#print axioms k3bOff
#print axioms k3bNu
#print axioms k3bNu_nonneg
#print axioms k3b_sum_nu
#print axioms k3b_cluster_eq
#print axioms k3b_off_eq_sum
#print axioms k3b_sum_one_ge
#print axioms k3b_off_ge
#print axioms k3b_dce_add_le
#print axioms k3b_perm6_identity
#print axioms k3b_disjoint_le
#print axioms k3b_k3_le_three_perm6
#print axioms k3Perm6Bound_three
#print axioms adc_4d_ising_triviality_uncond

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK3Perm6Bound3
