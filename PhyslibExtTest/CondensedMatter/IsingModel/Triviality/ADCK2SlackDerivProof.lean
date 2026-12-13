/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK2SlackDerivProof
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK2SlackDerivProof`

* Restriction is a sequence of single-coupling deletions.
* `K2SlackRestrictMono` and Core 2 from the one-edge named Prop.
* The one-edge step from the cluster domination and the fixed-law gain; the gain is pointwise off
  the clusters holding the edge.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK2SlackDerivProof

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)

/-- `J|T` is `J` with the couplings off `T` set to `0`. -/
example (T : Finset V) :
    couplingIn J T = zeroOn J (Finset.univ.filter fun e => ¬ edgeInside T e) :=
  couplingIn_eq_zeroOn J T

/-- Deleting one more coupling. -/
example (F : Finset (Sym2 V)) (e : Sym2 V) :
    zeroOn J (insert e F) = zeroOn (Function.update J e 0) F :=
  zeroOn_insert J F e

/-- The normalized slack is the cluster average of `F_J`. -/
example (x u y w : V) :
    k2NSlack G β J x u y w = wClusterAvg G β J w (slackF G β J x u y) :=
  k2NSlack_eq_clusterAvg G β J x u y w

include hβ hJ in
/-- `F_J` is antitone in the cluster complement. -/
example (x u y : V) {S S' : Finset V} (h : S ⊆ S') :
    slackF G β J x u y S' ≤ slackF G β J x u y S :=
  slackF_antitone G hβ hJ x u y h

include hβ hJ in
/-- Deleting a coupling lowers every correlation. -/
example (e : Sym2 V) (A : Finset V) :
    expectationJ G β (Function.update J e 0) A ≤ expectationJ G β J A :=
  expectationJ_update_zero_le G hβ hJ e A

include hβ hJ in
/-- The fixed-law gain is pointwise when `e` is not inside `S`. -/
example (x u y : V) {S : Finset V} {e : Sym2 V} (he : ¬ edgeInside S e) :
    slackF G β (Function.update J e 0) x u y S ≤ slackF G β J x u y S :=
  slackF_update_le_of_not_inside G hβ hJ x u y he

end FiniteGraph

/-- `K2SlackRestrictMono` from the one-edge named Prop. -/
example (hM : K2SlackEdgeDelMono) : K2SlackRestrictMono := k2SlackRestrictMono_of_edgeDel hM

/-- Core 2 from the one-edge named Prop. -/
example (hM : K2SlackEdgeDelMono) : K3Perm6Bound 1 := k3Perm6Bound_one_of_edgeDel hM

/-- The one-edge named Prop from the two pieces. -/
example (hD : WClusterEdgeDom) (hF : K2SlackFixedClusterGain) : K2SlackEdgeDelMono :=
  k2SlackEdgeDelMono_of_dom_gain hD hF

/-- Core 2 from the two pieces. -/
example (hD : WClusterEdgeDom) (hF : K2SlackFixedClusterGain) : K3Perm6Bound 1 :=
  k3Perm6Bound_one_of_dom_gain hD hF

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK2SlackDerivProof
