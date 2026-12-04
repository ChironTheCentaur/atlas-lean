/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentBridge
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentBridge`

* The product-event factorization and the partner bound on a finite graph.
* The partner-preserving error is below #141's error, and the integrated decomposition.
* The walk lemmas: the inner hit on the height `id` of a path graph, and the one-sided split.
* The pendant ghost at coupling `0` decouples; the Simon–Lieb difference bound and its box forms.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentBridge

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Ising StatMech.Lattice

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
include hβ hJ

open Classical in
example (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairEventCount W (fun v m => CurrentConnected G m u v)
          (fun v m => CurrentConnected G m u v) (pairSum G q.1) (pairSum G q.2)) =
      ∑ v ∈ W, doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => CurrentConnected G m u v) *
        doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
          (fun m => CurrentConnected G m u v) :=
  wInt_reRooted_pairEventCount_eq G hβ hJ x₁ x₂ x₃ x₄ u W _ _

open Classical in
/-- With `P₁ = P₂ = (u ↔ ·)` the product-event count is #138's `pairConnCount`. -/
example (W : Finset V) (u : V) (m₁ m₂ : StatMech.Ising.Current V) :
    pairEventCount W (fun v m => CurrentConnected G m u v) (fun v m => CurrentConnected G m u v)
      m₁ m₂ = pairConnCount G W u m₁ m₂ := rfl

open Classical in
example (x₃ x₄ u v : V) :
    doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
        (fun m => CurrentConnected G m u v) / (currentSum G β J ∅) ^ 2 ≤
      ∑ w : V, twoPt G β J x₃ w * twoPt G β J w u * twoPt G β J w v *
        (twoPt G β J u x₄ * twoPt G β J v w + twoPt G β J u v * twoPt G β J x₄ w +
          twoPt G β J u w * twoPt G β J x₄ v) :=
  dce_partner_le G hβ hJ x₃ x₄ u v

end FiniteGraph

section Box

example {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) (W : Finset {v // v ∈ boxFinset 4 n})
    (r₁ r₂ : ℕ) (m₁ m₂ : StatMech.Ising.Current {v // v ∈ boxFinset 4 n}) :
    ivShellBoundaryErrPair₁ n u W r₁ r₂ m₁ m₂ ≤ ivShellBoundaryErr n u W r₁ r₂ m₁ :=
  ivShellBoundaryErrPair₁_le n u W r₁ r₂ m₁ m₂

open Classical in
example {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
          (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2)) ≤
      wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) +
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
          (fun q => ivShellBoundaryErrPair₁ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
            (pairSum (graphS 4 (boxFinset 4 n)) q.2)) +
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
          (fun q => ivShellBoundaryErrPair₂ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
            (pairSum (graphS 4 (boxFinset 4 n)) q.2)) :=
  wInt_ivRW_pairConnCount_le_errPair x₁ x₂ x₃ x₄ u W B r₁ r₂ hWB hWr

example {n : ℕ} (u x₁ v : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ}
    (m : StatMech.Ising.Current {v // v ∈ boxFinset 4 n})
    (hconn : CurrentConnected (graphS 4 (boxFinset 4 n)) m u v)
    (hos : ivShellOneSided n u r₁ r₂ m v) (h₁ : r₁ ≤ supDist u.1 v.1)
    (h₂ : supDist u.1 v.1 < r₂) (hx : r₂ ≤ supDist u.1 x₁.1 + 1) :
    ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) (restrictCurrent (ivBallEdge n u r₂) m) u v ∨
      ¬ CurrentConnected (graphS 4 (boxFinset 4 n))
        (restrictCurrent (ivExtEdge n u r₁) m) v x₁ :=
  (ivShellOneSided_split u x₁ m hconn hos h₁ h₂ hx).imp And.right And.right

example (n : ℕ) (u v : {v // v ∈ boxFinset 4 n}) {r₂ : ℕ} (hr : 0 < r₂)
    (hv : supDist u.1 v.1 < r₂) :
    twoPointJ (graphS 4 (boxFinset 4 n)) (betaC 4)
        (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivBallSet n u r₂)) u v ≤
      twoPointJ (graphS 4 (boxFinset 4 n)) (betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u v :=
  sub_nonneg.1 (box_twoPoint_sub_ball_le n u v hr hv).1

end Box

section Walk

/-- The path graph `0 - 1 - 2 - 3` on `Fin 4`. -/
def path4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a.val + 1 = b.val

instance : DecidableRel path4.Adj := fun a b => by
  unfold path4; simp only [SimpleGraph.fromRel_adj]; infer_instance

/-- The current with `1` on every edge. -/
def ones : StatMech.Ising.Current (Fin 4) := fun _ => 1

lemma path4_lip : ∀ a b : Fin 4, path4.Adj a b →
    (fun x : Fin 4 => x.val) b ≤ (fun x : Fin 4 => x.val) a + 1 ∧
      (fun x : Fin 4 => x.val) a ≤ (fun x : Fin 4 => x.val) b + 1 := by
  intro a b h
  simp only [path4, SimpleGraph.fromRel_adj] at h
  show b.val ≤ a.val + 1 ∧ a.val ≤ b.val + 1
  omega

lemma path4_conn (a b : Fin 4) (P : Sym2 (Fin 4) → Prop) (hP : ∀ e, P e) :
    CurrentConnected path4 (restrictCurrent P ones) a b := by
  have step : ∀ x y : Fin 4, x.val + 1 = y.val →
      CurrentConnected path4 (restrictCurrent P ones) x y := by
    intro x y hxy
    refine SimpleGraph.Adj.reachable (restrictCurrent_adj_of path4 ?_ (hP _) (by simp [ones]))
    simp only [path4, SimpleGraph.fromRel_adj]
    exact ⟨fun h => by subst h; omega, Or.inl hxy⟩
  have h01 := step 0 1 rfl
  have h12 := step 1 2 rfl
  have h23 := step 2 3 rfl
  have h02 := CurrentConnected.trans path4 h01 h12
  have h03 := CurrentConnected.trans path4 h02 h23
  have h13 := CurrentConnected.trans path4 h12 h23
  have key : ∀ x : Fin 4, CurrentConnected path4 (restrictCurrent P ones) 0 x := by
    intro x
    fin_cases x
    · exact CurrentConnected.refl path4 _ _
    · exact h01
    · exact h02
    · exact h03
  exact CurrentConnected.trans path4 (CurrentConnected.symm path4 (key a)) (key b)

/-- The inner hit on a path graph: from `2` to `0` below height `4`, the shell `[1, 4)` is hit
at height `1`. -/
example : ∃ a : Fin 4, a.val = 1 ∧
    CurrentConnected path4
      (restrictCurrent (fun e => ∀ x ∈ e, 1 ≤ (x : Fin 4).val ∧ x.val < 4) ones) 2 a :=
  exists_innerHit path4 (fun x => x.val) path4_lip ones (w := 0) (by decide)
    (path4_conn 2 0 _ fun e x _ => x.isLt) (by decide) (by decide)

end Walk

section Ghost

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At coupling `0` the pendant ghost decouples. -/
example (β : ℝ) (J : Sym2 V → ℝ) (z a : V) :
    twoPointJ (withGhost G) β (vertexGhostCoupling J (pointField z 0)) (some a) none = 0 := by
  rw [ghost_twoPoint_pendant]
  simp

example (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 < β) (hJ : ∀ e, 0 ≤ J e) (S : Finset V) (o z : V)
    (ho : o ∈ S) (hz : z ∈ S) :
    twoPointJ G β J o z ≤ twoPointJ G β (couplingIn J S) o z +
      ∑ x ∈ S, ∑ y ∈ (Finset.univ \ S),
        Real.tanh (β * J s(x, y)) * twoPointJ G β (couplingIn J S) o x *
          twoPointJ G β J y z := by
  have := twoPointJ_sub_couplingIn_le G β J hβ hJ S o z ho hz
  linarith

end Ghost

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentBridge
