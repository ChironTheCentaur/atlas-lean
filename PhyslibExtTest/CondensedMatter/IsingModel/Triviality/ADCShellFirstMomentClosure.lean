/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentClosure
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentClosure`

* (M1) and (M2) under the named Prop, with `S = univ` in (M2).
* The exact shell lower bound (b) with `S = T`.
* The box form (c) and its crossing lemma.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentClosure

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Ising StatMech.Lattice
open scoped symmDiff

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
include hβ hJ

open Classical in
/-- (M1): dropping a source pair costs at most its two-point function. -/
example (hSM : DoubleCurrentSourceMono) (A : Finset V) (x y a b : V) :
    twoPt G β J x y * doubleCurrentEventSum G β J A ∅ (fun m => ConnIn G Finset.univ m a b) ≤
      doubleCurrentEventSum G β J A (pairSrc x y) (fun m => ConnIn G Finset.univ m a b) :=
  dce_sourceMono_pairSrc G hSM hβ hJ A x y _ (connIn_traceMonotone G _ a b)

open Classical in
/-- (M2) with `S = univ`. -/
example (hSM : DoubleCurrentSourceMono) (A : Finset V) (a b : V) :
    currentSum G β J (A ∆ pairSrc a b) * currentSum G β J ∅ *
        twoPt G β (couplingIn J Finset.univ) a b ≤
      doubleCurrentEventSum G β J A ∅ (fun m => ConnIn G Finset.univ m a b) :=
  dce_connIn_ge G hSM hβ hJ Finset.univ A a b

open Classical in
/-- (b) with `S = T`. -/
example (hSM : DoubleCurrentSourceMono) (S : Finset V) (x₁ u v x₂ : V) :
    (currentSum G β J ∅) ^ 2 * twoPt G β J u x₂ *
        (twoPt G β J x₁ v * twoPt G β J u v -
          twoPt G β J x₁ v * (twoPt G β J u v - twoPt G β (couplingIn J S) u v) -
          (twoPt G β J x₁ v - twoPt G β (couplingIn J S) x₁ v) * twoPt G β J u v) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => ConnIn G S m u v ∧ ConnIn G S m v x₁) :=
  dce_shell_lower G hSM hβ hJ S S x₁ u v x₂

end FiniteGraph

/-- The elementary square bound behind (c). -/
example : (2 : ℝ) ^ 2 * 3 ^ 2 - 2 * 2 * 5 * 3 ≤ max (2 * 3 - 5) 0 ^ 2 :=
  sq_sub_le_max_sq (by norm_num) (by norm_num)

/-- The shell pair event forces a shell crossing. -/
example {n : ℕ} (u x v : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ)
    (m : _) (h : ivShellPairEvent n u r₁ r₂ x v m)
    (hx : r₂ ≤ supDist u.1 x.1 + 1) (h₁ : r₁ ≤ supDist u.1 v.1) (h₂ : supDist u.1 v.1 < r₂) :
    ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m) v :=
  ivShellCrosses_of_pairEvent u m h hx h₁ h₂

/-- (c), box form. -/
example (hSM : DoubleCurrentSourceMono) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
      (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ) (M cH MH : ℝ),
      2 ≤ r₁ → 2 ≤ r₂ → W ⊆ (B.biUnion fun k => ivAnnulus n u.1 k) →
      (∀ v ∈ W, r₁ ^ 2 ≤ supDist u.1 v.1 ∧ 2 * supDist u.1 v.1 ≤ r₂) →
      (∀ x, x = x₁ ∨ x = x₃ → r₁ ≤ supDist u.1 x.1 ∧ r₂ ≤ supDist u.1 x.1 + 1) →
      0 ≤ M → 0 ≤ MH →
      (∀ x, x = x₁ ∨ x = x₃ → ∀ y : {v // v ∈ boxFinset 4 n}, supDist u.1 y.1 < r₁ →
        ivG n y x ≤ M * ivG n u x) →
      (∀ x, x = x₁ ∨ x = x₃ → ∀ v ∈ W, cH * ivG n u x ≤ ivG n v x ∧ ivG n v x ≤ MH * ivG n u x) →
      0 ≤ cH - C₂ * M / r₁ →
      ((cH - C₂ * M / r₁) ^ 2 * ∑ v ∈ W, ivG n u v ^ 2 -
          2 * (cH - C₂ * M / r₁) * (MH * C₁ / r₂) * ∑ v ∈ W, ivG n u v) *
          wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) :=
  box_shellFirstMoment_ge hSM

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentClosure
