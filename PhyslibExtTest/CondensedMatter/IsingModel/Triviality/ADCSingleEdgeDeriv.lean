/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSingleEdgeDeriv
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSingleEdgeDeriv`

* The single-edge closed form of a double-current event sum and its derivative.
* The cluster weights and the normalized `k = 2` slack are differentiable in one coupling.
* `K2SlackEdgeDelMono` and Core 2 from the derivative Prop.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSingleEdgeDeriv

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed form at an edge, for the cluster event of `mpMu`. -/
example (β s : ℝ) (J : Sym2 V → ℝ) (e₀ : ↥G.edgeFinset) (w : V) (S : Finset V) :
    mpMu G β (Function.update J e₀.1 s) w S =
      edgeRestCoeff G β J ∅ ∅ (fun m => notConnComp G m w = S) e₀ 0 0 +
        edgeRestCoeff G β J ∅ ∅ (fun m => notConnComp G m w = S) e₀ 2 0 *
          (Real.cosh (β * s) ^ 2 - 1) +
        (edgeRestCoeff G β J ∅ ∅ (fun m => notConnComp G m w = S) e₀ 1 0 +
            edgeRestCoeff G β J ∅ ∅ (fun m => notConnComp G m w = S) e₀ 0 1) *
          (Real.sinh (β * s) * Real.cosh (β * s)) +
        edgeRestCoeff G β J ∅ ∅ (fun m => notConnComp G m w = S) e₀ 1 1 *
          Real.sinh (β * s) ^ 2 :=
  dce_update_closedForm G β s J ∅ ∅ _ e₀ (edgeSupportInv_notConnComp G e₀.1 w S)

/-- The derivative of the closed form. -/
example (β C00 Cee Coe Ceo Coo s : ℝ) :
    HasDerivAt (edgeClosedForm β C00 Cee Coe Ceo Coo)
      (β * (2 * Cee * Real.cosh (β * s) * Real.sinh (β * s) +
        (Coe + Ceo) * (Real.cosh (β * s) ^ 2 + Real.sinh (β * s) ^ 2) +
        2 * Coo * Real.sinh (β * s) * Real.cosh (β * s))) s :=
  hasDerivAt_edgeClosedForm β C00 Cee Coe Ceo Coo s

/-- The normalized slack is differentiable in the coupling of an edge. -/
example (β : ℝ) (J : Sym2 V → ℝ) (e₀ : ↥G.edgeFinset) (x u y w : V) :
    Differentiable ℝ fun s => k2NSlack G β (Function.update J e₀.1 s) x u y w :=
  differentiable_k2NSlack_update G β J e₀ x u y w

end FiniteGraph

/-- The reduction. -/
example (hD : K2SlackDerivZeroNonneg) : K2SlackEdgeDelMono := k2SlackEdgeDelMono_of_derivZero hD

/-- Core 2 from the derivative Prop. -/
example (hD : K2SlackDerivZeroNonneg) : K3Perm6Bound 1 := k3Perm6Bound_one_of_derivZero hD

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSingleEdgeDeriv

#print axioms StatMech.Ising.Triviality.dce_update_closedForm
#print axioms StatMech.Ising.Triviality.hasDerivAt_dce_update
#print axioms StatMech.Ising.Triviality.differentiable_k2NSlack_update
#print axioms StatMech.Ising.Triviality.k2SlackEdgeDelMono_of_derivZero
#print axioms StatMech.Ising.Triviality.k3Perm6Bound_one_of_derivZero
