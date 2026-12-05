/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3CovExcessAttack

/-!
# The `k = 2` slack under single-edge deletion (P35-C21b)

Wave 33 packet. #160 reduced Core 2 (`K3Perm6Bound 1`) to the named Prop `K2SlackRestrictMono`:
the normalized `k = 2` slack
`s(J) / Z_J(∅)² = E^{∅,∅}_J[(G(x,u) - G_S(x,u)) (G(u,y) - G_S(u,y))]`, `S = V ∖ C(w)`,
does not increase when `J` is restricted to a vertex set `T`. This file localizes it to one edge
and splits the one-edge step into a statement about the cluster law and a statement at a fixed
cluster law.

## What is proved (no named hypothesis unless stated)

* **Restriction is a sequence of edge deletions** (`couplingIn_eq_zeroOn`, `zeroOn_insert`):
  `J|T` is `J` with the couplings of the (finitely many) pairs not inside `T` set to `0`, one at a
  time.
* **Restriction monotonicity from edge-deletion monotonicity** (`k2SlackRestrictMono_of_edgeDel`):
  the named Prop `K2SlackEdgeDelMono` (deleting one coupling does not increase the normalized
  slack) gives `K2SlackRestrictMono`, hence Core 2 (`k3Perm6Bound_one_of_edgeDel`).
* **The normalized slack is a cluster average** (`k2NSlack_eq_clusterAvg`) of
  `F_J(S) = (G(x,u) - G_S(x,u)) (G(u,y) - G_S(u,y))`, and `F_J` is antitone in `S` (Griffiths II,
  `slackF_antitone`).
* **Edge deletion from two pieces** (`k2SlackEdgeDelMono_of_dom_gain`): writing `J₀` for `J` with
  coupling `e` set to `0`,
  `E_{J₀}[F_{J₀}] ≤ E_{J₀}[F_J]` (named Prop `K2SlackFixedClusterGain`, the effect of `e` on the
  two-point drops at a fixed cluster law) and `E_{J₀}[F_J] ≤ E_J[F_J]` (named Prop
  `WClusterEdgeDom`: the complement `V ∖ C(w)` of the cluster of `w` in a sourceless double current
  is stochastically non-increasing in each coupling, tested on antitone functions).
* **The gain is pointwise off the clusters that contain `e`**
  (`slackF_update_le_of_not_inside`): if `e` is not inside `S`, then `F_{J₀}(S) ≤ F_J(S)`.

## Numerics (floats, evidence only; `numerics/` in the packet folder)

On 4-6 vertex graphs, couplings `βJ_e ≤ 5`, all edges: the single-edge derivative of the
normalized slack is `≥ 0` (0 negatives in 1,979 edge cases, minimum `-5.55e-11`); both derivative
pieces (fixed-law and law-change) are separately `≥ 0`; the discrete pieces of both orders are
`≥ 0` (0 negatives in 604 deletions); stochastic domination of `V ∖ C(w)` holds on all 33,116
principal and random down-set tests (the reverse direction fails in 4,056 of the 6,862 tests of
one seed: control). The gain is NOT pointwise when `e` lies inside `S` (73 of 3,880
(edge, `S`) pairs drop), so `K2SlackFixedClusterGain` needs the average.

## Not proved

`WClusterEdgeDom` and `K2SlackFixedClusterGain`. The derivative route of the packet (items (b),
(c)) was not formalized: the random-current sums here are `tsum`s over currents, and no
differentiability in a single coupling is in the tree.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. Restriction as a sequence of edge deletions -/

/-- `J` with the couplings of the pairs in `F` set to `0`. -/
noncomputable def zeroOn (J : Sym2 V → ℝ) (F : Finset (Sym2 V)) : Sym2 V → ℝ :=
  fun e => if e ∈ F then 0 else J e

omit [Fintype V] in
lemma zeroOn_empty (J : Sym2 V → ℝ) : zeroOn J ∅ = J := by
  funext e; simp [zeroOn]

omit [Fintype V] in
lemma zeroOn_insert (J : Sym2 V → ℝ) (F : Finset (Sym2 V)) (e : Sym2 V) :
    zeroOn J (insert e F) = zeroOn (Function.update J e 0) F := by
  funext f
  unfold zeroOn
  by_cases hf : f = e
  · subst hf; simp
  · simp [hf]

lemma update_zero_nonneg {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (e : Sym2 V) :
    ∀ f ∈ G.edgeFinset, 0 ≤ Function.update J e 0 f := by
  intro f hf
  by_cases h : f = e
  · subst h; simp
  · rw [Function.update_of_ne h]; exact hJ f hf

/-- The restriction `J|T` sets to `0` exactly the couplings of the pairs not inside `T`. -/
lemma couplingIn_eq_zeroOn (J : Sym2 V → ℝ) (T : Finset V) :
    couplingIn J T = zeroOn J (univ.filter fun e => ¬ edgeInside T e) := by
  funext e
  unfold couplingIn zeroOn
  by_cases h : edgeInside T e <;> simp [h]

/-! ## B. The normalized slack and the one-edge named Prop -/

/-- The normalized `k = 2` slack `s(J) / Z_J(∅)²` at `w`. -/
noncomputable def k2NSlack (β : ℝ) (J : Sym2 V → ℝ) (x u y w : V) : ℝ :=
  k3SlackSum G β J x u y w / currentSum G β J ∅ ^ 2

end FiniteGraph

/-- **Named Prop (P35-C21b): deleting one coupling does not increase the normalized `k = 2`
slack.** On every finite ferromagnetic graph, for every pair `e`, with `J₀ = J` except `J₀(e) = 0`,
`s(J₀) / Z_{J₀}(∅)² ≤ s(J) / Z_J(∅)²`. -/
def K2SlackEdgeDelMono : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (x u y w : W) (e : Sym2 W),
      k2NSlack H β (Function.update J e 0) x u y w ≤ k2NSlack H β J x u y w

section Reduction

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Deleting any finite set of couplings, one at a time. -/
theorem k2NSlack_zeroOn_le (hM : K2SlackEdgeDelMono) {β : ℝ} (hβ : 0 ≤ β) (x u y w : V)
    (F : Finset (Sym2 V)) :
    ∀ J : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ J e) →
      k2NSlack G β (zeroOn J F) x u y w ≤ k2NSlack G β J x u y w := by
  induction F using Finset.induction_on with
  | empty => intro J _; rw [zeroOn_empty]
  | insert e F _ ih =>
    intro J hJ
    rw [zeroOn_insert]
    exact (ih _ (update_zero_nonneg G hJ e)).trans (hM V G β J hβ hJ x u y w e)

/-- **`K2SlackRestrictMono` from the one-edge named Prop (0 further Props).** -/
theorem k2SlackRestrictMono_of_edgeDel (hM : K2SlackEdgeDelMono) : K2SlackRestrictMono := by
  intro W _ _ H _ β J hβ hJ x u y w T _ _ _ _
  have h := k2NSlack_zeroOn_le H hM hβ x u y w (univ.filter fun e => ¬ edgeInside T e) J hJ
  rw [← couplingIn_eq_zeroOn] at h
  unfold k2NSlack at h
  have hZT : 0 < currentSum H β (couplingIn J T) ∅ ^ 2 :=
    pow_pos (currentSum_empty_pos H β (couplingIn J T)) 2
  have hZ : 0 < currentSum H β J ∅ ^ 2 := pow_pos (currentSum_empty_pos H β J) 2
  rwa [div_le_div_iff₀ hZT hZ] at h

/-- **Core 2 (`K3Perm6Bound 1`) from the one-edge named Prop.** -/
theorem k3Perm6Bound_one_of_edgeDel (hM : K2SlackEdgeDelMono) : K3Perm6Bound 1 :=
  k3Perm6Bound_one_of_slackRestrictMono (k2SlackRestrictMono_of_edgeDel hM)

/-- **`K3CovExcess 1` from the one-edge named Prop.** -/
theorem k3CovExcess_one_of_edgeDel (hM : K2SlackEdgeDelMono) : K3CovExcess 1 :=
  k3CovExcess_of_slackRestrictMono (k2SlackRestrictMono_of_edgeDel hM)

end Reduction

section FiniteGraph2

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## C. The slack as a cluster average -/

/-- The average `E^{∅,∅}_J[φ(V ∖ C(w))]` over the cluster of `w` in a sourceless double current. -/
noncomputable def wClusterAvg (β : ℝ) (J : Sym2 V → ℝ) (w : V) (φ : Finset V → ℝ) : ℝ :=
  (∑ S : Finset V, mpMu G β J w S * φ S) / currentSum G β J ∅ ^ 2

/-- The product of the two-point drops `F_K(S) = (G(x,u) - G_S(x,u)) (G(u,y) - G_S(u,y))`. -/
noncomputable def slackF (β : ℝ) (K : Sym2 V → ℝ) (x u y : V) (S : Finset V) : ℝ :=
  (twoPt G β K x u - mpG G β K S x u) * (twoPt G β K u y - mpG G β K S u y)

lemma k2NSlack_eq_clusterAvg (β : ℝ) (J : Sym2 V → ℝ) (x u y w : V) :
    k2NSlack G β J x u y w = wClusterAvg G β J w (slackF G β J x u y) := rfl

/-- `G_S(a,b)` is monotone in `S` (Griffiths II). -/
lemma mpG_mono_set {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    {S S' : Finset V} (hS : S ⊆ S') (a b : V) : mpG G β J S a b ≤ mpG G β J S' a b := by
  unfold mpG
  by_cases h : a ∈ S ∧ b ∈ S
  · rw [ite_eq_left h, ite_eq_left ⟨hS h.1, hS h.2⟩]
    exact expectationJ_couplingIn_mono G hβ hJ hS (pairSrc a b)
  · rw [ite_eq_right h]
    split_ifs
    · exact mp_twoPt_nonneg G hβ (mp_couplingIn_nonneg G hJ S') a b
    · exact le_rfl

/-- `F_J` is antitone in `S`. -/
lemma slackF_antitone {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x u y : V) {S S' : Finset V} (hS : S ⊆ S') :
    slackF G β J x u y S' ≤ slackF G β J x u y S := by
  unfold slackF
  have h1 := mpG_mono_set G hβ hJ hS x u
  have h2 := mpG_mono_set G hβ hJ hS u y
  have h1' := sub_nonneg.mpr (mpG_le G hβ hJ S' x u)
  have h2' := sub_nonneg.mpr (mpG_le G hβ hJ S' u y)
  exact mul_le_mul (by linarith) (by linarith) h2' (by linarith [mpG_le G hβ hJ S x u])

/-- Deleting one coupling does not increase any correlation (Griffiths II). -/
lemma expectationJ_update_zero_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (e : Sym2 V) (A : Finset V) :
    expectationJ G β (Function.update J e 0) A ≤ expectationJ G β J A := by
  classical
  have hbridge : ∀ p : Sym2 V → Prop, ∀ [DecidablePred p], ∀ K : Sym2 V → ℝ,
      (∀ f ∈ G.edgeFinset, K f = if p f then J f else 0) →
      expectationJ G β K A = expJ (G.edgeFinset.filter p) (fun f => β * J f) 0 (spinProd A) := by
    intro p _ K hK
    have hboltz : ∀ s : ConfigSpace V,
        boltzmannJ G β K s = wJ (G.edgeFinset.filter p) (fun f => β * J f) 0 s := by
      intro s
      unfold boltzmannJ wJ
      congr 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [hK f hf]
      by_cases hi : p f
      · simp only [ite_eq_left hi]; ring
      · simp only [ite_eq_right hi, zero_mul, mul_zero]
    unfold expectationJ partitionJ expJ ZJ
    simp_rw [hboltz]
  rw [hbridge (fun f => f ≠ e) (Function.update J e 0) (fun f _ => by
      by_cases h : f = e
      · subst h; simp
      · simp [h]),
    hbridge (fun _ => True) J (fun f _ => by simp)]
  refine griffiths_mono (G.edgeFinset.filter fun f => f ≠ e)
    (G.edgeFinset.filter fun _ => True) (fun f => β * J f) 0 ?_ ?_ (fun _ => le_rfl) ?_ A
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨hf.1, trivial⟩
  · intro f hf
    rw [Finset.mem_filter] at hf
    exact mul_nonneg hβ (hJ f hf.1)
  · intro f hf _
    rw [Finset.mem_filter] at hf
    exact G.not_isDiag_of_mem_edgeFinset hf.1

/-- Restricting to `S` commutes with deleting a coupling that is not inside `S`. -/
lemma couplingIn_update_of_not_inside (J : Sym2 V → ℝ) {S : Finset V} {e : Sym2 V}
    (he : ¬ edgeInside S e) : couplingIn (Function.update J e 0) S = couplingIn J S := by
  funext f
  unfold couplingIn
  by_cases hf : f = e
  · subst hf; simp [he]
  · simp [Function.update_of_ne hf]

/-- **The gain is pointwise off the clusters that hold `e`:** if `e` is not inside `S`, deleting
`e` does not increase `F(S)`. -/
lemma slackF_update_le_of_not_inside {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x u y : V) {S : Finset V} {e : Sym2 V}
    (he : ¬ edgeInside S e) :
    slackF G β (Function.update J e 0) x u y S ≤ slackF G β J x u y S := by
  have hJ0 := update_zero_nonneg G hJ e
  have hG : ∀ a b, mpG G β (Function.update J e 0) S a b = mpG G β J S a b := fun a b => by
    unfold mpG; rw [couplingIn_update_of_not_inside J he]
  have hT : ∀ a b, twoPt G β (Function.update J e 0) a b ≤ twoPt G β J a b := fun a b =>
    expectationJ_update_zero_le G hβ hJ e (pairSrc a b)
  unfold slackF
  rw [hG, hG]
  have h1 := sub_nonneg.mpr (mpG_le G hβ hJ0 S x u)
  have h2 := sub_nonneg.mpr (mpG_le G hβ hJ0 S u y)
  rw [hG] at h1 h2
  exact mul_le_mul (by linarith [hT x u]) (by linarith [hT u y]) h2 (by linarith [hT x u])

end FiniteGraph2

/-! ## D. The one-edge step from a domination and a fixed-law gain -/

/-- **Named Prop (P35-C21b): the cluster of `w` grows with each coupling.** In a sourceless double
current, `V ∖ C(w)` is stochastically non-increasing in each coupling: deleting one coupling does
not increase the average of any antitone function of `V ∖ C(w)`. -/
def WClusterEdgeDom : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (w : W) (e : Sym2 W) (φ : Finset W → ℝ), (∀ S S' : Finset W, S ⊆ S' → φ S' ≤ φ S) →
      wClusterAvg H β (Function.update J e 0) w φ ≤ wClusterAvg H β J w φ

/-- **Named Prop (P35-C21b): at the cluster law of `J₀`, the coupling `e` does not decrease the
average product of the two-point drops.** -/
def K2SlackFixedClusterGain : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (x u y w : W) (e : Sym2 W),
      wClusterAvg H β (Function.update J e 0) w (slackF H β (Function.update J e 0) x u y) ≤
        wClusterAvg H β (Function.update J e 0) w (slackF H β J x u y)

/-- **The one-edge step from the two pieces (0 further Props).** -/
theorem k2SlackEdgeDelMono_of_dom_gain (hD : WClusterEdgeDom) (hF : K2SlackFixedClusterGain) :
    K2SlackEdgeDelMono := by
  intro W _ _ H _ β J hβ hJ x u y w e
  rw [k2NSlack_eq_clusterAvg, k2NSlack_eq_clusterAvg]
  exact (hF W H β J hβ hJ x u y w e).trans
    (hD W H β J hβ hJ w e _ fun S S' hS => slackF_antitone H hβ hJ x u y hS)

/-- **Core 2 (`K3Perm6Bound 1`) from the cluster domination and the fixed-law gain.** -/
theorem k3Perm6Bound_one_of_dom_gain (hD : WClusterEdgeDom) (hF : K2SlackFixedClusterGain) :
    K3Perm6Bound 1 :=
  k3Perm6Bound_one_of_edgeDel (k2SlackEdgeDelMono_of_dom_gain hD hF)

end Triviality
end Ising
end StatMech
