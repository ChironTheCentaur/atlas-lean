/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3ConnectivityProof
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3ConnectivityProof`

* The exact two-cluster decomposition and the single-pair `k = 3` tree bound.
* Core 2 from the covariance excess, and back.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK3ConnectivityProof

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice
open scoped symmDiff

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)

open Classical in
/-- The exact decomposition holds on any finite graph, with no hypothesis. -/
example (x u y v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) =
      twoPt G β J u y * doubleCurrentEventSum G β J (pairSrc x u) ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) +
        twoPt G β J x u * doubleCurrentEventSum G β J (pairSrc y u) ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) +
        k3CovSum G β J x u y v w - k3SlackSum G β J x u y v - k3SlackSum G β J x u y w :=
  dce_k3_eq_decomp G β J x u y v w

include hβ hJ in
open Classical in
/-- The single-pair `k = 3` tree bound. -/
example (x u v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) ∅
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) ≤
      currentSum G β J ∅ ^ 2 * (twoPt G β J x v * twoPt G β J v w * twoPt G β J w u +
        twoPt G β J x w * twoPt G β J w v * twoPt G β J v u) :=
  dce_k3_single_le G hβ hJ x u v w

include hβ hJ in
/-- The `k = 2` slack is nonnegative, i.e. the `k = 2` bound. -/
example (x u y v : V) : 0 ≤ k3SlackSum G β J x u y v := k3SlackSum_nonneg G hβ hJ x u y v

include hβ hJ in
/-- Both diagonals of the covariance excess. -/
example (x y u v : V) :
    k3CovSum G β J x u y v u ≤ k3SlackSum G β J x u y v + k3SlackSum G β J x u y u +
      1 * (currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v u) :=
  k3CovExcess_right_self G hβ hJ x y u v

end FiniteGraph

/-- Core 2 from the named Prop, with constant `1 + C`. -/
example {C : ℝ} (h : K3CovExcess C) : K3Perm6Bound (1 + C) := k3Perm6Bound_of_covExcess h

/-- The named Prop from Core 2. -/
example {C : ℝ} (h : K3Perm6Bound C) : K3CovExcess C := k3CovExcess_of_perm6Bound h

/-- Round trip: Core 2 with constant `C` gives Core 2 with constant `1 + C`. -/
example {C : ℝ} (h : K3Perm6Bound C) : K3Perm6Bound (1 + C) :=
  k3Perm6Bound_of_covExcess (k3CovExcess_of_perm6Bound h)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK3ConnectivityProof
