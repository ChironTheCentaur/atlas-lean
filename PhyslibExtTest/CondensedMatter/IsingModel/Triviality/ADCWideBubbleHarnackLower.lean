/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideBubbleHarnackLower
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideBubbleHarnackLower`

* The finite-graph bubble lower bound under a Harnack comparison, including `c = 1` on `W = {u}`.
* Shell exit on a path graph, and the one-sided dichotomy.
* The decomposition of the global count and the combined lower bound.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCWideBubbleHarnackLower

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Ising StatMech.Lattice

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
include hβ hJ

open Classical in
example (x₁ x₂ x₃ x₄ u : V) (W : Finset V) (c₁ c₃ : ℝ) (hc₃ : 0 ≤ c₃)
    (h₁ : ∀ v ∈ W, c₁ * twoPt G β J x₁ u ≤ twoPt G β J x₁ v)
    (h₃ : ∀ v ∈ W, c₃ * twoPt G β J x₃ u ≤ twoPt G β J x₃ v) :
    c₁ * c₃ * (∑ v ∈ W, twoPt G β J u v ^ 2) *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) ≤
      wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) :=
  reRooted_pairConnCount_ge_of_harnack G hβ hJ x₁ x₂ x₃ x₄ u W hc₃ h₁ h₃

open Classical in
/-- `W = {u}`, `c = 1`: the comparison holds trivially, giving `G(u,u)² Z_u[1] ≤ Z_u[N_{u}]`. -/
example (x₁ x₂ x₃ x₄ u : V) :
    1 * 1 * (∑ v ∈ ({u} : Finset V), twoPt G β J u v ^ 2) *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) ≤
      wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G {u} u (pairSum G q.1) (pairSum G q.2)) :=
  reRooted_pairConnCount_ge_of_harnack G hβ hJ x₁ x₂ x₃ x₄ u {u} zero_le_one
    (fun v hv => by rw [Finset.mem_singleton.1 hv, one_mul])
    (fun v hv => by rw [Finset.mem_singleton.1 hv, one_mul])

end FiniteGraph

/-- Shell exit on the path `0 - 1 - 2 - 3` with height `f = id`: from `2` to `0`, the restricted
current reaches height `1` or `3`. -/
example (m : StatMech.Sharpness.Current (Fin 4))
    (h : StatMech.Sharpness.CurrentConnected (SimpleGraph.pathGraph 4) m 2 0) :
    ∃ a : Fin 4, ((a : ℕ) = 1 ∨ (a : ℕ) + 1 = 4) ∧
      StatMech.Sharpness.CurrentConnected (SimpleGraph.pathGraph 4)
        (restrictCurrent (fun e => ∀ x ∈ e, 1 ≤ (x : ℕ) ∧ (x : ℕ) < 4) m) 2 a :=
  exists_shellExit (SimpleGraph.pathGraph 4) (fun a : Fin 4 => (a : ℕ))
    (fun a b hab => by
      rcases (SimpleGraph.pathGraph_adj).1 hab with h | h <;> omega)
    m (by simp) h (by simp) (by simp)

example {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ}
    (m : StatMech.Sharpness.Current {v // v ∈ boxFinset 4 n}) {v : {v // v ∈ boxFinset 4 n}}
    (hconn : StatMech.Sharpness.CurrentConnected (graphS 4 (boxFinset 4 n)) m u v)
    (h₁ : r₁ ≤ supDist u.1 v.1) (h₂ : supDist u.1 v.1 < r₂)
    (hx : ¬ ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m) v) :
    ivShellOneSided n u r₁ r₂ m v :=
  ivShellOneSided_of_not_crosses u m hconn h₁ h₂ hx

example {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) (W : Finset {v // v ∈ boxFinset 4 n})
    (B : Finset ℕ) (r₁ r₂ : ℕ) (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    pairConnCount (graphS 4 (boxFinset 4 n)) W u (pairSum (graphS 4 (boxFinset 4 n)) q.1)
        (pairSum (graphS 4 (boxFinset 4 n)) q.2) ≤
      ivWideShellCount n u B r₁ r₂ q +
        ivShellBoundaryErr n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) +
        ivShellBoundaryErr n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2) :=
  pairConnCount_le_wideShell_add_err u W B r₁ r₂ hWB hWr q

/-- The combined statement is available for every `M`. -/
example (M : ℕ) := ivRW_wideShell_add_err_ge_of_harnack M

/-- The regular-run form. -/
example (M : ℕ) {k j : ℕ} (hj : 1 ≤ j) (hreg : ∀ l, k ≤ l → l < k + j → AxisRegularScale4 l) :=
  ivRW_pairConnCount_ge_of_regularRuns M hj hj hreg hreg

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCWideBubbleHarnackLower
