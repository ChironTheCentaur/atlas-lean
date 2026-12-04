/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingTorusLimitSubcritical
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingTorusLimitSubcritical`

* The one-edge and box-to-graph comparisons on a finite graph.
* The averaged box-to-torus bound and the subcritical torus limit.
* The named Prop of `IsingGradientRegularity4D`, discharged.
* The unconditional gradient bounds at `β_c(d)` and `β_c(4)`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingTorusLimitSubcritical

open StatMech StatMech.Sharpness StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Triviality

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) (T : Finset V) {a b : V} (ha : a ∈ T) :
    edgeCorr G.edgeFinset β (sourcePair a b) - edgeCorr (edgesInside G T) β (sourcePair a b) ≤
      ∑ e ∈ edgesCrossing G T,
        Sym2.lift ⟨fun u v => edgeCorr G.edgeFinset β (sourcePair a u) +
          edgeCorr G.edgeFinset β (sourcePair a v), fun _ _ => add_comm _ _⟩ e :=
  edgeCorr_full_sub_inside_le G hβ T ha

example {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (T : Finset V) (hE : ∀ e ∈ E, ∀ w ∈ e, ∀ w' ∈ e, (w ∈ T ↔ w' ∈ T))
    {p q : V} (hp : p ∈ T) (hq : q ∉ T) :
    expJ E J (fun _ => 0) (Ising.spinProd (sourcePair p q)) = 0 :=
  expJ_sourcePair_eq_zero_of_noCrossing E J T hE hp hq

example {β : ℝ} (hβ : 0 ≤ β) {x : Lattice.Site 4} (hx0 : x ≠ Percolation.origin 4)
    {R : ℕ} (hxR : x ∈ Lattice.box 4 R) (N : ℕ)
    (hside : 2 * (R + N + 1) < isingDyadicSide 5) :
    (N : ℝ) * (isingTorusTwoPoint β 0 (isingSiteToDyadicTorus 5 x) -
        freeTwoPoint 4 β (Percolation.origin 4) x) ≤
      4 * (4 : ℕ) * ∑ w : IsingDyadicTorus 4 5, isingTorusTwoPoint β 0 w :=
  isingTorusTwoPoint_sub_freeTwoPoint_mul_le hβ hx0 hxR N hside

example {β : ℝ} (hβ : 0 ≤ β) (hlt : β < IsingFK.betaC (Ising.magnetization 3)) :
    IsingTorusTwoPointLimit 3 β :=
  isingTorusTwoPoint_tendsto_freePhysTwoPoint (by norm_num) hβ hlt

example : IsingTorusTwoPointLimitBelow 4 (Ising.betaC 4) :=
  isingTorusTwoPointLimitBelow_betaC (by norm_num)

example (i : Fin 3) (y : Lattice.Site 3) (hy : y i = 0) :
    |freePhysTwoPoint 3 (Ising.betaC 3) (axisPoint i 4 + y) -
        freePhysTwoPoint 3 (Ising.betaC 3) (axisPoint i (4 + 1) + y)| ≤
      (2 / (4 : ℝ)) * freePhysTwoPoint 3 (Ising.betaC 3) (axisPoint i (4 / 2)) :=
  freePhysTwoPoint_critical_gradient_le (by norm_num) i y hy (by norm_num)

example :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 4) (y : Lattice.Site 4), y i = 0 → ∀ r : ℕ, 2 ≤ r →
      |freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i r + y) -
          freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i (r + 1) + y)| ≤ C / (r : ℝ) ^ 3 :=
  ising4d_critical_gradient_le_uncond

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingTorusLimitSubcritical
