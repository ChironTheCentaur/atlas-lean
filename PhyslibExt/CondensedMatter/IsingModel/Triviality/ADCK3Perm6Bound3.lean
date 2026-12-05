/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCore2OnlyMaster
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3ConnectivityProof
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCPaleyZygmundAnnulus

/-!
# Core 2 with constant `3`, and 4D triviality with no hypotheses (P35-C25)

On every finite ferromagnetic graph,
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ 3 Z(∅)² Σ_{π ∈ S₃(u,v,w)} G(x,π₁) G(π₁,π₂) G(π₂,π₃) G(π₃,y)`
(#155's `K3Perm6Bound 3`). Plugged into #177's `adc_4d_master_of_k3Perm6`, this gives
`(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` for the 4D critical block spins with no named Props.
Reference: Aizenman-Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
and φ⁴₄ models* (Ann. Math. 2021).

## The proof (all vertices, no case split)

With `p = vw`, `S₁ = xu ∆ vw`, `S₂ = uy ∆ vw` (`Z` = `currentSum`, `G` = `twoPt`):

1. **Two-sided switching** (`k3b_dce_switch2`): on `{v ↔ w}`, moving the pair `vw` into both
   currents preserves the weight, so `Z^{xu,uy}[k3] = Z^{S₁,S₂}[k3]`.
2. **Disjoint events**: `k3` and the three events `F_a = {b₁ ↔ b₂, b₁ ↮ a, x, y}`, for
   `(a, b₁, b₂) = (u,v,w), (v,u,w), (w,u,v)`, are pairwise disjoint, so
   `Z^{S₁,S₂}[k3] ≤ Z(S₁) Z(S₂) - Σ_a Z^{S₁,S₂}[F_a]`.
3. **Lebowitz** on `Z(S₁) = Z(∅) ⟨σ_x σ_u σ_v σ_w⟩` and on `Z(S₂)`.
4. **Cluster of `b₁`** (`k3b_off_ge`): switching `b₁b₂` back, `Z^{S₁,S₂}[F_a] = Z^{xa,ay}[F_a]
   = Σ_S G_S(x,a) G_S(a,y) ν(S)` with `ν(S) = Z^{∅,∅}[b₁ ↔ b₂, V ∖ C(b₁) = S]`,
   `Σ_S ν = Z(∅)² G(b₁,b₂)²`. The one-pair sums `Σ_S G_S(x,a) ν(S)` are
   `Z^{xa,∅}[b₁ ↔ b₂] - Z^{xa,∅}[b₁ ↔ b₂ ∧ b₁ ↔ x]`; Griffiths II bounds the first from below
   and #156's `dce_k3_single_le` bounds the second by two trees.
5. The six cross terms of the Lebowitz product are `mpPerm6`; the three diagonal terms cancel
   against step 4, whose 12 trees are `2 · mpPerm6`. Total `1 + 2 = 3`.

## Planner claims checked (spec of 2026-12-05 09:16 PST, review R-C2 skipped)

* The math holds. Two simplifications: the exact 4-way parity partition is not needed (pairwise
  disjointness gives the needed inequality), and the coinciding-vertex cases need no separate
  treatment (every step holds for all `x y u v w`, including `x = y`).
* The split-left factorization generalizing `doubleCurrentEventSum_factor_rightB` is not needed:
  switching `b₁b₂` back to `(xa, ay)` puts every source inside `S`, where #155's
  `dce_cluster_factor_ws` applies.
* Two-sided switching is new here (`k3b_card_switch`, `k3b_dce_switch2`): the
  `S ↦ S ∆ P` copy bijection of `RandomCurrent.switching_card` for any source set.
-/

@[expose] public section

open Finset SimpleGraph BigOperators Filter Topology
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Criticality
open StatMech.Sharpness StatMech.Sharpness.FluxEdgeCopy StatMech.Sharpness.RandomCurrent

section K3Bound3

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### A. Two-sided switching -/

omit [Fintype V] in
lemma k3b_symmDiff_eq_iff (X A B : Finset V) : X ∆ A = B ↔ X = A ∆ B := by
  constructor
  · rintro rfl; ext z; simp only [Finset.mem_symmDiff]; tauto
  · rintro rfl; ext z; simp only [Finset.mem_symmDiff]; tauto

open Classical in
/-- The copy sum of `doubleCurrentEventSum_eq_edgecopy` is a count times a source indicator. -/
lemma k3b_copySum_eq (m : ↥G.edgeFinset → ℕ) (A B : Finset V) :
    (∑ S : Finset (Copy G m),
      (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
        * (if RandomCurrent.sources (endsM G m) (univ \ S) = B then 1 else 0)) =
      ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
          RandomCurrent.sources (endsM G m) S = A).card : ℝ) *
        (if RandomCurrent.sources (endsM G m) univ = A ∆ B then 1 else 0) := by
  rw [Finset.powerset_univ, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hc : RandomCurrent.sources (endsM G m) (univ \ S) =
      RandomCurrent.sources (endsM G m) univ ∆ RandomCurrent.sources (endsM G m) S := by
    have heq : (univ \ S : Finset (Copy G m)) = univ ∆ S := by
      ext z; simp [Finset.mem_symmDiff]
    rw [heq, RandomCurrent.sources_symmDiff]
  rw [hc]
  by_cases hS : RandomCurrent.sources (endsM G m) S = A
  · rw [hS]
    by_cases h : RandomCurrent.sources (endsM G m) univ = A ∆ B
    · simp [h]
    · simp [h, mt (k3b_symmDiff_eq_iff _ _ _).mp h]
  · simp [hS]

open Classical in
/-- **Copy switching for any source set:** if `u ↔ v` in `m`, the copy subsets with sources `A`
and with sources `A ∆ uv` are equinumerous (`S ↦ S ∆ P` for a copy path `P` from `u` to `v`). -/
lemma k3b_card_switch (m : ↥G.edgeFinset → ℕ) (A : Finset V) {u v : V}
    (hc : RandomCurrent.connK (endsM G m) univ u v) :
    (Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
        RandomCurrent.sources (endsM G m) S = A ∆ pairSrc u v).card =
      (Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
        RandomCurrent.sources (endsM G m) S = A).card := by
  by_cases huv : u = v
  · subst huv
    rw [pairSrc_self, show A ∆ (∅ : Finset V) = A from by ext z; simp [Finset.mem_symmDiff]]
  obtain ⟨P, -, hPsrc⟩ := RandomCurrent.exists_conn_set (endsM G m) univ hc huv
  rw [← pairSrc_of_ne huv] at hPsrc
  refine Finset.card_nbij' (fun K => K ∆ P) (fun K => K ∆ P) ?_ ?_ ?_ ?_
  · intro K hK
    simp only [Finset.coe_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Set.mem_ofPred_eq] at hK ⊢
    rw [RandomCurrent.sources_symmDiff, hK, hPsrc, symmDiff_symmDiff_cancel_right]
  · intro K hK
    simp only [Finset.coe_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Set.mem_ofPred_eq] at hK ⊢
    rw [RandomCurrent.sources_symmDiff, hK, hPsrc]
  · intro K _; exact symmDiff_symmDiff_cancel_right P K
  · intro K _; exact symmDiff_symmDiff_cancel_right P K

open Classical in
/-- **Two-sided switching:** on `{u ↔ v}`, moving the pair `uv` into both currents preserves the
weight: `Z^{A ∆ uv, B ∆ uv}[P ∧ u ↔ v] = Z^{A,B}[P ∧ u ↔ v]`, for all source sets `A, B`. -/
theorem k3b_dce_switch2 (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (u v : V)
    (P : Current V → Prop) [DecidablePred P] :
    doubleCurrentEventSum G β J (A ∆ pairSrc u v) (B ∆ pairSrc u v)
        (fun m => P m ∧ CurrentConnected G m u v) =
      doubleCurrentEventSum G β J A B (fun m => P m ∧ CurrentConnected G m u v) := by
  rw [doubleCurrentEventSum_eq_edgecopy, doubleCurrentEventSum_eq_edgecopy]
  refine tsum_congr fun m => ?_
  rw [k3b_copySum_eq, k3b_copySum_eq]
  have hAB : (A ∆ pairSrc u v) ∆ (B ∆ pairSrc u v) = A ∆ B := by
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
  rw [hAB]
  by_cases hc : CurrentConnected G (ofEdgeFun G m) u v
  · rw [k3b_card_switch G m A ((connK_univ_iff G m u v).mpr hc)]
  · simp [hc]

/-! ### B. Griffiths II for `expectationJ` -/

/-- **Griffiths II:** `⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_{A ∆ B}⟩` on a finite ferromagnetic graph. -/
theorem k3b_gks2 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A B : Finset V) :
    expectationJ G β J A * expectationJ G β J B ≤ expectationJ G β J (A ∆ B) := by
  classical
  have hbridge : ∀ C : Finset V,
      expectationJ G β (couplingIn J univ) C =
        expJ (G.edgeFinset.filter (edgeInside univ)) (fun e => β * J e) 0 (spinProd C) := by
    intro C
    have hboltz : ∀ s : ConfigSpace V,
        boltzmannJ G β (couplingIn J univ) s =
          wJ (G.edgeFinset.filter (edgeInside univ)) (fun e => β * J e) 0 s := by
      intro s
      unfold boltzmannJ wJ couplingIn
      congr 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hi : edgeInside (univ : Finset V) e
      · simp only [ite_eq_left hi]; ring
      · simp only [ite_eq_right hi, zero_mul, mul_zero]
    unfold expectationJ partitionJ expJ ZJ
    simp_rw [hboltz]
  have hb : ∀ C : Finset V, expectationJ G β J C =
      expJ (G.edgeFinset.filter (edgeInside univ)) (fun e => β * J e) 0 (spinProd C) := by
    intro C
    have h := hbridge C
    rwa [mp_couplingIn_univ] at h
  rw [hb, hb, hb]
  refine gks_second_J _ _ 0 (fun e he => ?_) (fun _ => le_rfl) A B
  rw [Finset.mem_filter] at he
  exact mul_nonneg hβ (hJ e he.1)

/-! ### C. The off-cluster events and their cluster sums -/

/-- The event `F = {b₁ ↔ b₂, b₁ ↮ a, b₁ ↮ x, b₁ ↮ y}`. -/
def k3bOff (b₁ b₂ a x y : V) (m : Current V) : Prop :=
  CurrentConnected G m b₁ b₂ ∧ ¬ CurrentConnected G m b₁ a ∧ ¬ CurrentConnected G m b₁ x ∧
    ¬ CurrentConnected G m b₁ y

open Classical in
/-- The cluster weight `ν(S) = Z^{∅,∅}[b₁ ↔ b₂, V ∖ C(b₁) = S]`. -/
noncomputable def k3bNu (β : ℝ) (J : Sym2 V → ℝ) (b₁ b₂ : V) (S : Finset V) : ℝ :=
  doubleCurrentEventSum G β J ∅ ∅
    (fun m => CurrentConnected G m b₁ b₂ ∧ notConnComp G m b₁ = S)

open Classical in
lemma k3bNu_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (b₁ b₂ : V) (S : Finset V) : 0 ≤ k3bNu G β J b₁ b₂ S :=
  doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _

open Classical in
/-- `Σ_S ν(S) = Z(b₁b₂)²`. -/
lemma k3b_sum_nu (β : ℝ) (J : Sym2 V → ℝ) (b₁ b₂ : V) :
    ∑ S : Finset V, k3bNu G β J b₁ b₂ S = currentSum G β J (pairSrc b₁ b₂) ^ 2 := by
  unfold k3bNu
  rw [mp_dce_partition G β J ∅ ∅ (fun m => CurrentConnected G m b₁ b₂) b₁,
    dce_conn_eq_ws, show (∅ : Finset V) ∆ pairSrc b₁ b₂ = pairSrc b₁ b₂ from bot_symmDiff _, sq]

open Classical in
/-- **Cluster identity:** `Z^{xa,ay}[F ∧ V ∖ C(b₁) = S] = G_S(x,a) G_S(a,y) ν(S)`. -/
theorem k3b_cluster_eq (β : ℝ) (J : Sym2 V → ℝ) (b₁ b₂ a x y : V) (S : Finset V) :
    doubleCurrentEventSum G β J (pairSrc x a) (pairSrc a y)
        (fun m => k3bOff G b₁ b₂ a x y m ∧ notConnComp G m b₁ = S) =
      mpG G β J S x a * mpG G β J S a y * k3bNu G β J b₁ b₂ S := by
  by_cases hb1 : b₁ ∈ S
  · have h0 : k3bNu G β J b₁ b₂ S = 0 :=
      mp_dce_eq_zero G β J _ _ _ fun m h => mp_not_mem_notConnComp_self G m b₁ (h.2 ▸ hb1)
    rw [h0, mul_zero]
    exact mp_dce_eq_zero G β J _ _ _ fun m h => mp_not_mem_notConnComp_self G m b₁ (h.2 ▸ hb1)
  by_cases hb2 : b₂ ∈ S
  · have hno : ∀ m : Current V, CurrentConnected G m b₁ b₂ → notConnComp G m b₁ = S → False :=
      fun m hc hS => (mem_notConnComp G).mp (hS ▸ hb2) hc
    have h0 : k3bNu G β J b₁ b₂ S = 0 :=
      mp_dce_eq_zero G β J _ _ _ fun m h => hno m h.1 h.2
    rw [h0, mul_zero]
    exact mp_dce_eq_zero G β J _ _ _ fun m h => hno m h.1.1 h.2
  have hconn : ∀ m : Current V, notConnComp G m b₁ = S → CurrentConnected G m b₁ b₂ := by
    intro m hS
    have h : b₂ ∉ notConnComp G m b₁ := hS ▸ hb2
    rw [mem_notConnComp, not_not] at h
    exact h
  have hnu : k3bNu G β J b₁ b₂ S =
      doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m b₁ = S) :=
    dce_congr_ws G β J _ _ fun m => ⟨fun h => h.2, fun h => ⟨hconn m h, h⟩⟩
  by_cases hall : x ∈ S ∧ a ∈ S ∧ y ∈ S
  · have hA : pairSrc x a ⊆ S := pairSrc_subset_ws hall.1 hall.2.1
    have hB : pairSrc a y ⊆ S := pairSrc_subset_ws hall.2.1 hall.2.2
    have hev : doubleCurrentEventSum G β J (pairSrc x a) (pairSrc a y)
        (fun m => k3bOff G b₁ b₂ a x y m ∧ notConnComp G m b₁ = S) =
        doubleCurrentEventSum G β J (pairSrc x a) (pairSrc a y)
          (fun m => notConnComp G m b₁ = S) := by
      refine dce_congr_ws G β J _ _ fun m => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have hmem : ∀ z ∈ S, ¬ CurrentConnected G m b₁ z := fun z hz =>
        (mem_notConnComp G).mp (h ▸ hz)
      exact ⟨hconn m h, hmem a hall.2.1, hmem x hall.1, hmem y hall.2.2⟩
    rw [hev, dce_cluster_factor_ws G β J S (pairSrc x a) (pairSrc a y) b₁ hb1 hA hB, hnu]
    unfold mpG twoPt
    rw [ite_eq_left ⟨hall.1, hall.2.1⟩, ite_eq_left ⟨hall.2.1, hall.2.2⟩]
  · have hzero : mpG G β J S x a * mpG G β J S a y = 0 := by
      by_cases hx : x ∈ S
      · by_cases ha : a ∈ S
        · rw [mpG_of_not_mem_right G β J (fun hy => hall ⟨hx, ha, hy⟩), mul_zero]
        · rw [mpG_of_not_mem_right G β J ha, zero_mul]
      · rw [mpG_of_not_mem_left G β J hx, zero_mul]
    rw [hzero, zero_mul]
    refine mp_dce_eq_zero G β J _ _ _ fun m h => hall ?_
    have key : ∀ z, ¬ CurrentConnected G m b₁ z → z ∈ S := fun z hz => by
      rw [← h.2, mem_notConnComp]; exact hz
    exact ⟨key x h.1.2.2.1, key a h.1.2.1, key y h.1.2.2.2⟩

open Classical in
/-- **Cluster sum:** `Z^{xa,ay}[F] = Σ_S G_S(x,a) G_S(a,y) ν(S)`. -/
theorem k3b_off_eq_sum (β : ℝ) (J : Sym2 V → ℝ) (b₁ b₂ a x y : V) :
    doubleCurrentEventSum G β J (pairSrc x a) (pairSrc a y) (k3bOff G b₁ b₂ a x y) =
      ∑ S : Finset V, mpG G β J S x a * mpG G β J S a y * k3bNu G β J b₁ b₂ S := by
  rw [← mp_dce_partition G β J (pairSrc x a) (pairSrc a y) (k3bOff G b₁ b₂ a x y) b₁]
  exact Finset.sum_congr rfl fun S _ => k3b_cluster_eq G β J b₁ b₂ a x y S

open Classical in
/-- **One-pair cluster sum (lower bound):**
`Σ_S G_S(x,a) ν(S) ≥ Z(∅)² (G(x,a) G(b₁,b₂)² - T_x)`, with
`T_x = G_{ab₁} G_{b₁b₂} G_{b₂x} + G_{ab₂} G_{b₂b₁} G_{b₁x}`.
It equals `Z^{xa,∅}[b₁ ↔ b₂] - Z^{xa,∅}[b₁ ↔ b₂ ∧ b₁ ↔ x]`; Griffiths II and #156's
`dce_k3_single_le` bound the two terms. -/
theorem k3b_sum_one_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (b₁ b₂ a x : V) :
    currentSum G β J ∅ ^ 2 * (twoPt G β J x a * twoPt G β J b₁ b₂ ^ 2 -
        (twoPt G β J a b₁ * twoPt G β J b₁ b₂ * twoPt G β J b₂ x +
          twoPt G β J a b₂ * twoPt G β J b₂ b₁ * twoPt G β J b₁ x)) ≤
      ∑ S : Finset V, mpG G β J S x a * k3bNu G β J b₁ b₂ S := by
  -- the sum is the `y = a` instance of the cluster sum
  have h1 : ∑ S : Finset V, mpG G β J S x a * k3bNu G β J b₁ b₂ S =
      doubleCurrentEventSum G β J (pairSrc x a) ∅ (k3bOff G b₁ b₂ a x a) := by
    rw [← pairSrc_self a, k3b_off_eq_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases ha : a ∈ S
    · rw [mpG_self G β J ha, mul_one]
    · rw [mpG_of_not_mem_right G β J ha, mpG_of_not_mem_right G β J ha, zero_mul, zero_mul,
        zero_mul]
  -- `x ↔ a` holds, so `F` is `b₁ ↔ b₂ ∧ b₁ ↮ x`
  have h2 : doubleCurrentEventSum G β J (pairSrc x a) ∅ (k3bOff G b₁ b₂ a x a) =
      doubleCurrentEventSum G β J (pairSrc x a) ∅
        (fun m => CurrentConnected G m b₁ b₂ ∧ ¬ CurrentConnected G m b₁ x) := by
    rw [dce_add_sourceConn_ws G β J ∅ x a,
      dce_add_sourceConn_ws G β J ∅ x a
        (fun m => CurrentConnected G m b₁ b₂ ∧ ¬ CurrentConnected G m b₁ x)]
    refine dce_congr_ws G β J _ _ fun m => ⟨fun h => ⟨⟨h.1.1, h.1.2.2.1⟩, h.2⟩, fun h => ?_⟩
    refine ⟨⟨h.1.1, fun hba => h.1.2 ?_, h.1.2, fun hba => h.1.2 ?_⟩, h.2⟩ <;>
      exact CurrentConnected.trans G hba (CurrentConnected.symm G h.2)
  have h3 := dce_split_ws G β J (pairSrc x a) ∅ (fun m => CurrentConnected G m b₁ b₂)
    (fun m => CurrentConnected G m b₁ x)
  have h4 := dce_conn_eq_ws G β J (pairSrc x a) b₁ b₂
  -- the connected part: two trees
  have h5 : doubleCurrentEventSum G β J (pairSrc x a) ∅
      (fun m => CurrentConnected G m b₁ b₂ ∧ CurrentConnected G m b₁ x) ≤
      currentSum G β J ∅ ^ 2 * (twoPt G β J a b₁ * twoPt G β J b₁ b₂ * twoPt G β J b₂ x +
        twoPt G β J a b₂ * twoPt G β J b₂ b₁ * twoPt G β J b₁ x) := by
    have hk := dce_k3_single_le G hβ hJ a x b₁ b₂
    rw [pairSrc_comm a x] at hk
    refine le_of_eq_of_le (dce_congr_ws G β J _ _ fun m => ?_) hk
    exact ⟨fun h => ⟨CurrentConnected.symm G h.2,
        CurrentConnected.trans G (CurrentConnected.symm G h.2) h.1⟩,
      fun h => ⟨CurrentConnected.trans G (CurrentConnected.symm G h.1) h.2,
        CurrentConnected.symm G h.1⟩⟩
  -- Griffiths II on the full part
  have h6 := k3b_gks2 G hβ hJ (pairSrc x a) (pairSrc b₁ b₂)
  have hZ1 := currentSum_eq_expectationJ_mul_ws G β J (pairSrc x a ∆ pairSrc b₁ b₂)
  have hZ2 := currentSum_pairSrc_eq G β J b₁ b₂
  have hZ := (currentSum_empty_pos G β J).le
  have hGp := twoPt_nonneg_fm G hβ hJ b₁ b₂
  change twoPt G β J x a * twoPt G β J b₁ b₂ ≤ _ at h6
  rw [h1, h2]
  have hmul : twoPt G β J x a * twoPt G β J b₁ b₂ * (twoPt G β J b₁ b₂ * currentSum G β J ∅) *
      currentSum G β J ∅ ≤ expectationJ G β J (pairSrc x a ∆ pairSrc b₁ b₂) *
        (twoPt G β J b₁ b₂ * currentSum G β J ∅) * currentSum G β J ∅ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (mul_nonneg hGp hZ)) hZ
  rw [hZ1, hZ2] at h4
  nlinarith [h3, h4, h5, hmul]

open Classical in
/-- **The off-cluster lower bound (all vertices):**
`Z^{xa,ay}[F] ≥ Z(∅)² (G_{xa} G_{ay} G_{b₁b₂}² - G_{xa} T_y - G_{ay} T_x)`, with
`T_z = G_{ab₁} G_{b₁b₂} G_{b₂z} + G_{ab₂} G_{b₂b₁} G_{b₁z}`. -/
theorem k3b_off_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (b₁ b₂ a x y : V) :
    currentSum G β J ∅ ^ 2 * (twoPt G β J x a * twoPt G β J a y * twoPt G β J b₁ b₂ ^ 2 -
        twoPt G β J x a * (twoPt G β J a b₁ * twoPt G β J b₁ b₂ * twoPt G β J b₂ y +
          twoPt G β J a b₂ * twoPt G β J b₂ b₁ * twoPt G β J b₁ y) -
        twoPt G β J a y * (twoPt G β J a b₁ * twoPt G β J b₁ b₂ * twoPt G β J b₂ x +
          twoPt G β J a b₂ * twoPt G β J b₂ b₁ * twoPt G β J b₁ x)) ≤
      doubleCurrentEventSum G β J (pairSrc x a) (pairSrc a y) (k3bOff G b₁ b₂ a x y) := by
  rw [k3b_off_eq_sum]
  have hlow := mp_sum_pair_ge univ (k3bNu G β J b₁ b₂) (fun S => mpG G β J S x a)
    (fun S => mpG G β J S a y) (twoPt G β J x a) (twoPt G β J a y)
    (k3bNu_nonneg G hβ hJ b₁ b₂) (fun S => mpG_le G hβ hJ S x a) (fun S => mpG_le G hβ hJ S a y)
  have hx := k3b_sum_one_ge G hβ hJ b₁ b₂ a x
  have hy := k3b_sum_one_ge G hβ hJ b₁ b₂ a y
  have hyc : ∑ S : Finset V, mpG G β J S y a * k3bNu G β J b₁ b₂ S =
      ∑ S : Finset V, mpG G β J S a y * k3bNu G β J b₁ b₂ S :=
    Finset.sum_congr rfl fun S _ => by rw [mpG_comm]
  rw [hyc, mp_twoPt_comm G β J y a] at hy
  rw [k3b_sum_nu, currentSum_pairSrc_eq] at hlow
  have tx := twoPt_nonneg_fm G hβ hJ x a
  have ty := twoPt_nonneg_fm G hβ hJ a y
  have m1 := mul_le_mul_of_nonneg_left hy tx
  have m2 := mul_le_mul_of_nonneg_left hx ty
  nlinarith [hlow, m1, m2]

/-! ### D. Disjoint events and the main bound -/

/-- Two disjoint events inside `R`: `Z[P] + Z[Q] ≤ Z[R]`. -/
lemma k3b_dce_add_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) {P Q R : Current V → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (hP : ∀ m, P m → R m)
    (hQ : ∀ m, Q m → R m) (hd : ∀ m, P m → ¬ Q m) :
    doubleCurrentEventSum G β J A B P + doubleCurrentEventSum G β J A B Q ≤
      doubleCurrentEventSum G β J A B R := by
  rw [dce_split_ws G β J A B R P]
  have h1 : doubleCurrentEventSum G β J A B (fun m => R m ∧ P m) =
      doubleCurrentEventSum G β J A B P :=
    dce_congr_ws G β J _ _ fun m => ⟨fun h => h.2, fun h => ⟨hP m h, h⟩⟩
  have h2 : doubleCurrentEventSum G β J A B Q ≤
      doubleCurrentEventSum G β J A B (fun m => R m ∧ ¬ P m) :=
    dce_mono_ws G hβ hJ A B fun m h => ⟨hQ m h, fun hp => hd m hp h⟩
  linarith

/-- **The tree count:** the Lebowitz product minus the three off-cluster majorants is
`3 · mpPerm6` (the six cross terms once, the twelve trees of step 4 twice). -/
lemma k3b_perm6_identity (β : ℝ) (J : Sym2 V → ℝ) (x y u v w : V) :
    (twoPt G β J x u * twoPt G β J v w + twoPt G β J x v * twoPt G β J u w +
        twoPt G β J x w * twoPt G β J u v) *
      (twoPt G β J u y * twoPt G β J v w + twoPt G β J u v * twoPt G β J y w +
        twoPt G β J u w * twoPt G β J y v) -
      (twoPt G β J x u * twoPt G β J u y * twoPt G β J v w ^ 2 -
        twoPt G β J x u * (twoPt G β J u v * twoPt G β J v w * twoPt G β J w y +
          twoPt G β J u w * twoPt G β J w v * twoPt G β J v y) -
        twoPt G β J u y * (twoPt G β J u v * twoPt G β J v w * twoPt G β J w x +
          twoPt G β J u w * twoPt G β J w v * twoPt G β J v x)) -
      (twoPt G β J x v * twoPt G β J v y * twoPt G β J u w ^ 2 -
        twoPt G β J x v * (twoPt G β J v u * twoPt G β J u w * twoPt G β J w y +
          twoPt G β J v w * twoPt G β J w u * twoPt G β J u y) -
        twoPt G β J v y * (twoPt G β J v u * twoPt G β J u w * twoPt G β J w x +
          twoPt G β J v w * twoPt G β J w u * twoPt G β J u x)) -
      (twoPt G β J x w * twoPt G β J w y * twoPt G β J u v ^ 2 -
        twoPt G β J x w * (twoPt G β J w u * twoPt G β J u v * twoPt G β J v y +
          twoPt G β J w v * twoPt G β J v u * twoPt G β J u y) -
        twoPt G β J w y * (twoPt G β J w u * twoPt G β J u v * twoPt G β J v x +
          twoPt G β J w v * twoPt G β J v u * twoPt G β J u x)) =
      3 * mpPerm6 G β J x y u v w := by
  unfold mpPerm6
  rw [mp_twoPt_comm G β J w x, mp_twoPt_comm G β J v x, mp_twoPt_comm G β J u x,
    mp_twoPt_comm G β J y w, mp_twoPt_comm G β J y v, mp_twoPt_comm G β J v u,
    mp_twoPt_comm G β J w u, mp_twoPt_comm G β J w v]
  ring

open Classical in
/-- **Disjointness:** `Z^{S₁,S₂}[k3 ∧ v ↔ w] + Z[F_u] + Z[F_v] + Z[F_w] ≤ Z(S₁) Z(S₂)`. -/
lemma k3b_disjoint_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (x y u v w : V) :
    doubleCurrentEventSum G β J A B (fun m => (CurrentConnected G m u v ∧
        CurrentConnected G m u w) ∧ CurrentConnected G m v w) +
      doubleCurrentEventSum G β J A B (k3bOff G v w u x y) +
      doubleCurrentEventSum G β J A B (k3bOff G u w v x y) +
      doubleCurrentEventSum G β J A B (k3bOff G u v w x y) ≤
      currentSum G β J A * currentSum G β J B := by
  have d1 := k3b_dce_add_le G hβ hJ A B (P := k3bOff G u w v x y) (Q := k3bOff G u v w x y)
    (R := fun m => ¬ ((CurrentConnected G m u v ∧ CurrentConnected G m u w) ∧
      CurrentConnected G m v w) ∧ ¬ k3bOff G v w u x y m)
    (fun m h => ⟨fun h' => h.2.1 h'.1.1, fun h' => h'.2.1
      (CurrentConnected.trans G h'.1 (CurrentConnected.symm G h.1))⟩)
    (fun m h => ⟨fun h' => h.2.1 h'.1.2, fun h' => h'.2.1 (CurrentConnected.symm G h.1)⟩)
    (fun m h h' => h'.2.1 h.1)
  have d2 := k3b_dce_add_le G hβ hJ A B (P := k3bOff G v w u x y)
    (Q := fun m => ¬ ((CurrentConnected G m u v ∧ CurrentConnected G m u w) ∧
      CurrentConnected G m v w) ∧ ¬ k3bOff G v w u x y m)
    (R := fun m => ¬ ((CurrentConnected G m u v ∧ CurrentConnected G m u w) ∧
      CurrentConnected G m v w))
    (fun m h h' => h.2.1 (CurrentConnected.symm G h'.1.1)) (fun m h => h.1)
    (fun m h h' => h'.2 h)
  have d3 := k3b_dce_add_le G hβ hJ A B
    (P := fun m => (CurrentConnected G m u v ∧ CurrentConnected G m u w) ∧
      CurrentConnected G m v w)
    (Q := fun m => ¬ ((CurrentConnected G m u v ∧ CurrentConnected G m u w) ∧
      CurrentConnected G m v w))
    (R := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) (fun m h h' => h' h)
  have e5 := dce_true_ws G β J A B
  linarith

open Classical in
/-- **`K3Perm6Bound 3` on one finite graph (0 Props, all vertices):**
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ 3 Z(∅)² mpPerm6(x,y,u,v,w)`. -/
theorem k3b_k3_le_three_perm6 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) ≤
      3 * (currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w) := by
  -- 1. two-sided switching of `vw`
  have hT : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
      (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) =
      doubleCurrentEventSum G β J (pairSrc x u ∆ pairSrc v w) (pairSrc u y ∆ pairSrc v w)
        (fun m => (CurrentConnected G m u v ∧ CurrentConnected G m u w) ∧
          CurrentConnected G m v w) := by
    rw [k3b_dce_switch2]
    refine dce_congr_ws G β J _ _ fun m => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    exact CurrentConnected.trans G (CurrentConnected.symm G h.1) h.2
  -- 2. the three off-cluster events, each switched back to `(xa, ay)`
  have hset : ∀ a b₁ b₂ : V, pairSrc x a ∆ pairSrc b₁ b₂ = pairSrc x u ∆ pairSrc v w →
      pairSrc a y ∆ pairSrc b₁ b₂ = pairSrc u y ∆ pairSrc v w →
      doubleCurrentEventSum G β J (pairSrc x u ∆ pairSrc v w) (pairSrc u y ∆ pairSrc v w)
          (k3bOff G b₁ b₂ a x y) =
        doubleCurrentEventSum G β J (pairSrc x a) (pairSrc a y) (k3bOff G b₁ b₂ a x y) := by
    intro a b₁ b₂ h1 h2
    rw [← h1, ← h2]
    have hc : ∀ A B : Finset V, doubleCurrentEventSum G β J A B (k3bOff G b₁ b₂ a x y) =
        doubleCurrentEventSum G β J A B (fun m =>
          (¬ CurrentConnected G m b₁ a ∧ ¬ CurrentConnected G m b₁ x ∧
            ¬ CurrentConnected G m b₁ y) ∧ CurrentConnected G m b₁ b₂) := fun A B =>
      dce_congr_ws G β J _ _ fun m => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hc, hc, k3b_dce_switch2]
  have ev : ∀ p q r s : V, ∀ z : V,
      z ∈ pairSrc p q ∆ pairSrc r s ↔ (z = p ↔ ¬ (z = q ↔ ¬ (z = r ↔ ¬ z = s))) := by
    intro p q r s z
    simp only [pairSrc, Finset.mem_symmDiff, Finset.mem_singleton]
    tauto
  have hFu := hset u v w rfl rfl
  have hFv := hset v u w (by ext z; rw [ev, ev]; tauto) (by ext z; rw [ev, ev]; tauto)
  have hFw := hset w u v (by ext z; rw [ev, ev]; tauto) (by ext z; rw [ev, ev]; tauto)
  -- 3. disjointness
  have hdisj := k3b_disjoint_le G hβ hJ (pairSrc x u ∆ pairSrc v w)
    (pairSrc u y ∆ pairSrc v w) x y u v w
  rw [hFu, hFv, hFw] at hdisj
  -- 4. Lebowitz on `Z(S₁)`, `Z(S₂)`
  have hL1 := lebowitz_ursell4_nonpos G hβ hJ x u v w
  have hL2 := lebowitz_ursell4_nonpos G hβ hJ u y v w
  unfold ursell4 fourPt at hL1 hL2
  have hf1 := mp_expectationJ_nonneg G hβ hJ (quadSrc x u v w)
  have hf2 := mp_expectationJ_nonneg G hβ hJ (quadSrc u y v w)
  have hZ1 : currentSum G β J (pairSrc x u ∆ pairSrc v w) =
      expectationJ G β J (quadSrc x u v w) * currentSum G β J ∅ :=
    currentSum_eq_expectationJ_mul_ws G β J _
  have hZ2 : currentSum G β J (pairSrc u y ∆ pairSrc v w) =
      expectationJ G β J (quadSrc u y v w) * currentSum G β J ∅ :=
    currentSum_eq_expectationJ_mul_ws G β J _
  have hq1 : expectationJ G β J (quadSrc x u v w) ≤
      (twoPt G β J x u * twoPt G β J v w + twoPt G β J x v * twoPt G β J u w +
        twoPt G β J x w * twoPt G β J u v) := by linarith
  have hq2 : expectationJ G β J (quadSrc u y v w) ≤
      (twoPt G β J u y * twoPt G β J v w + twoPt G β J u v * twoPt G β J y w +
        twoPt G β J u w * twoPt G β J y v) := by linarith
  have hprod := mul_le_mul_of_nonneg_left (mul_le_mul hq1 hq2 hf2 (hf1.trans hq1))
    (sq_nonneg (currentSum G β J ∅))
  -- 5. the off-cluster lower bounds and the tree count
  have lu := k3b_off_ge G hβ hJ v w u x y
  have lv := k3b_off_ge G hβ hJ u w v x y
  have lw := k3b_off_ge G hβ hJ u v w x y
  have hid := congrArg (fun t => currentSum G β J ∅ ^ 2 * t) (k3b_perm6_identity G β J x y u v w)
  rw [hT]
  rw [hZ1, hZ2] at hdisj
  linarith

end K3Bound3

/-! ### E. The headlines -/

open Classical in
/-- **Core 2 with constant `3` (P35-C25, 0 Props):** #155's `K3Perm6Bound 3`. -/
theorem k3Perm6Bound_three : K3Perm6Bound 3 := by
  intro W _ _ H _ β J hβ hJ x y u v w
  exact k3b_k3_le_three_perm6 H hβ hJ x y u v w

/-- **4D critical Ising triviality with no hypotheses (P35-C25):** for the 4D critical block
spins, `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` (ADC 2021), from #177's master and
`k3Perm6Bound_three`. -/
theorem adc_4d_ising_triviality_uncond :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_master_of_k3Perm6 (by norm_num : (0 : ℝ) ≤ 3) k3Perm6Bound_three

end Triviality
end Ising
end StatMech
