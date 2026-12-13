/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3CovExcessAttack
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3CovExcessAttack`

* The exact `k = 3` identity and the cluster bridge hold on any finite graph.
* `K3ClusterSlack` is equivalent to the averaged slack inequality.
* Core 2 (`K3Perm6Bound 1`, `K3CovExcess 1`) from the `k = 2` named Prop.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK3CovExcessAttack

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice
open scoped symmDiff

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)

open Classical in
/-- The exact `k = 3` identity, with no hypothesis. -/
example (x y u v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) =
      mpK3Majorant G β J x y u v w -
        (k3SlackSum G β J x u y w -
          ∑ S : Finset V, if K3Good S x u y w then
            mpMu G β J v S * k2SlackRestr G β J S x u y w else 0) :=
  dce_k3_eq_majorant_sub G β J x y u v w

open Classical in
/-- The cluster bridge. -/
example (S : Finset V) (x u y v w : V) (hv : v ∉ S) (hx : x ∈ S) (hu : u ∈ S) (hy : y ∈ S) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u w ∧ notConnComp G m v = S) *
        currentSum G β (couplingIn J S) ∅ ^ 2 =
      doubleCurrentEventSum G β (couplingIn J S) (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u w) * mpMu G β J v S :=
  dce_conn_cluster_bridge G β J S x u y v w hv hx hu hy

/-- `K3ClusterSlack` is exactly the averaged slack inequality. -/
example (x y u v w : V) : K3ClusterSlack G β J x y u v w ↔ K2SlackClusterAvg G β J x y u v w :=
  k3ClusterSlack_iff_avg G β J x y u v w

include hβ hJ in
/-- The named Prop gives the averaged inequality on every instance. -/
example (hM : K2SlackRestrictMono) (x y u v w : V) : K2SlackClusterAvg G β J x y u v w :=
  k2SlackClusterAvg_of_restrictMono G hM hβ hJ x y u v w

end FiniteGraph

/-- Core 2 with constant `1`, and the #156 form, from the `k = 2` named Prop. -/
example (hM : K2SlackRestrictMono) : K3Perm6Bound 1 ∧ K3CovExcess 1 :=
  ⟨k3Perm6Bound_one_of_slackRestrictMono hM, k3CovExcess_of_slackRestrictMono hM⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK3CovExcessAttack
