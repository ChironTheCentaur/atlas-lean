/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAGFirstOrder
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.ClusterLowerBound
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingFinite
public import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# The Third Term of the Box Aizenman–Graham Inequality

This file bounds the third term `III_Λ` of the random-current proof of the reversed Lebowitz
inequality on the box (Aizenman–Fernández 1986, proof of Thm 5.6 at `h = 0`, the analogue of
the Aizenman–Graham 1983 argument). With the first-order identity of
`IsingBoxAGFirstOrder` (P33-C2a) it closes the box hypothesis `BoxAizenmanGrahamT`.

## Main results

* `agtQ_le_twoPt_mul_agtR`: on any finite graph with nonnegative couplings and `β ≥ 0`,
  `Q(o; u, k, l, x) ≤ ⟨σ_u σ_k⟩ · R(o; k, l, x)`. The proof is AF86 (5.29) used twice: the
  switching lemma, then conditioning on the set of vertices not connected to `l`, where a
  parity argument shows that `u` lies in it; the cluster factorization pulls out a
  restricted two-point function, which Griffiths II bounds by `⟨σ_u σ_k⟩`.
* `agt_boxIII_le`: `III_Λ ≤ tanh β · (2d · B) · R_Λ` below `β_c`, by AM–GM in the bond
  (AF86 (5.26)) and the box bubble bound.
* `agt_boxIII_le_two_beta`: the packet's form `III_Λ ≤ 2β · 2d · B · R_Λ`. The factor `2` is
  slack, since `tanh β ≤ β`.
* `boxAizenmanGrahamT_of_firstOrder`: `BoxAizenmanGrahamT d β₀ (2d β_c)`, given C2a's
  derivative identity `χ_Λ' = R_Λ` and first-order bound
  `Gauss_Λ - T_Λ - III_Λ ≤ R_Λ` as hypotheses.
* `boxAizenmanGrahamT_proved`: the same with those two discharged, so the box hypothesis
  holds unconditionally.

## Contents

* B. Parity of sources on a closed set
* C. Event sums
* D. Factorization along the set of vertices not connected to `g`
* E. The key bound
* F. The box

## References

* M. Aizenman, R. Fernández, *On the critical behavior of the magnetization in
  high-dimensional Ising models*, J. Stat. Phys. 44 (1986), §5.2, Lemma 5.5, Thm 5.6,
  (5.26)–(5.31).
* M. Aizenman, R. Graham, *On the renormalized coupling constant and the susceptibility in
  φ⁴₄ field theory and the Ising model in four dimensions*, Nucl. Phys. B 225 (1983).
-/

@[expose] public section

open Filter Topology Set
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Criticality
open StatMech.Sharpness StatMech.Sharpness.FluxEdgeCopy StatMech.Sharpness.RandomCurrent

section ThirdTermGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### B. Parity of sources on a closed set -/

/-- A current carries an even number of its sources in any vertex set closed under a dominating
current. -/
lemma agt_even_card_sources_inter (p m : Current V) (hpm : ∀ e, p e ≤ m e) (C : Finset V)
    (hC : ∀ a b, G.Adj a b → 1 ≤ m s(a, b) → (a ∈ C ↔ b ∈ C)) :
    Even (Sharpness.sources G p ∩ C).card := by
  classical
  have hsum_even : Even (∑ x ∈ C, Sharpness.incidentFlux G p x) := by
    unfold Sharpness.incidentFlux
    have hswap : (∑ x ∈ C, ∑ e ∈ G.edgeFinset.filter (fun e => x ∈ e), p e) =
        ∑ e ∈ G.edgeFinset, (C.filter fun x => x ∈ e).card * p e := by
      calc (∑ x ∈ C, ∑ e ∈ G.edgeFinset.filter (fun e => x ∈ e), p e)
          = ∑ x ∈ C, ∑ e ∈ G.edgeFinset, if x ∈ e then p e else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
        _ = ∑ e ∈ G.edgeFinset, ∑ x ∈ C, if x ∈ e then p e else 0 := Finset.sum_comm
        _ = ∑ e ∈ G.edgeFinset, (C.filter fun x => x ∈ e).card * p e :=
            Finset.sum_congr rfl fun e _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap]
    refine Finset.even_sum _ fun e he => ?_
    by_cases hp0 : p e = 0
    · rw [hp0, mul_zero]; exact Even.zero
    · have hm1 : 1 ≤ m e := le_trans (Nat.one_le_iff_ne_zero.mpr hp0) (hpm e)
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have hiff := hC a b hadj hm1
        have hpair : C.filter (fun x => x ∈ (s(a, b) : Sym2 V)) =
            if a ∈ C then {a, b} else ∅ := by
          ext x
          simp only [Finset.mem_filter, Sym2.mem_iff]
          by_cases ha : a ∈ C
          · rw [ite_eq_left ha]
            have hb : b ∈ C := hiff.mp ha
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨by rcases hx with rfl | rfl <;> assumption, hx⟩⟩
          · rw [ite_eq_right ha]
            have hb : b ∉ C := fun h => ha (hiff.mpr h)
            simp only [Finset.notMem_empty, iff_false, not_and]
            intro hxC hxe
            rcases hxe with rfl | rfl
            · exact ha hxC
            · exact hb hxC
        rw [hpair]
        by_cases ha : a ∈ C
        · rw [ite_eq_left ha, Finset.card_pair hadj.ne]; exact Even.mul_right ⟨1, rfl⟩ _
        · rw [ite_eq_right ha, Finset.card_empty, zero_mul]; exact Even.zero
  have h := (Finset.even_sum_iff_even_card_odd _).mp hsum_even
  have heq : C.filter (fun x => Odd (Sharpness.incidentFlux G p x)) =
      Sharpness.sources G p ∩ C := by
    ext x
    simp [Sharpness.mem_sources, and_comm]
  rwa [heq] at h

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The set of vertices not connected to `g` is closed under the edges of `m`. -/
lemma agt_notConnComp_closed (m : Current V) (g a b : V) (hadj : G.Adj a b)
    (hm : 1 ≤ m s(a, b)) : (a ∈ notConnComp G m g ↔ b ∈ notConnComp G m g) := by
  have hab : CurrentConnected G m a b := SimpleGraph.Adj.reachable ⟨hadj, hm⟩
  rw [mem_notConnComp, mem_notConnComp]
  exact not_congr ⟨fun h => CurrentConnected.trans G h hab,
    fun h => CurrentConnected.trans G h (CurrentConnected.symm G hab)⟩

/-- Current sums with an odd source set vanish. -/
lemma agt_currentSum_eq_zero_of_odd (β : ℝ) (J : Sym2 V → ℝ) {A : Finset V}
    (hA : Odd A.card) : currentSum G β J A = 0 := by
  unfold currentSum
  refine (tsum_congr fun m => ?_).trans tsum_zero
  have hne : Sharpness.sources G (ofEdgeFun G m) ≠ A := by
    intro h
    have := agt_even_card_sources_inter G (ofEdgeFun G m) (ofEdgeFun G m) (fun _ => le_rfl)
      Finset.univ (fun a b _ _ => by simp)
    rw [Finset.inter_univ, h] at this
    exact (Nat.not_even_iff_odd.mpr hA) this
  rw [ite_eq_right hne]

omit [Fintype V] in
/-- Parity of `|A ∩ C|` as a sum of indicators in `ZMod 2`. -/
lemma agt_card_inter_zmod (A C : Finset V) :
    (((A ∩ C).card : ℕ) : ZMod 2) = ∑ v ∈ C, if v ∈ A then (1 : ZMod 2) else 0 := by
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  push_cast
  rfl

omit [Fintype V] in
lemma agt_ind_symmDiff (A B : Finset V) (v : V) :
    (if v ∈ A ∆ B then (1 : ZMod 2) else 0) =
      (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0) := by
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B
  · simp only [Finset.mem_symmDiff, ha, hb, not_true_eq_false, and_false, or_self,
      ↓reduceIte]
    decide
  all_goals simp [Finset.mem_symmDiff, ha, hb]

omit [Fintype V] in
/-- Parity of `|(pairSrc l x ∆ pairSrc u k) ∩ C|`. -/
lemma agt_card_inter_quad_zmod (l x u k : V) (C : Finset V) :
    ((((pairSrc l x ∆ pairSrc u k) ∩ C).card : ℕ) : ZMod 2) =
      (if l ∈ C then 1 else 0) + (if x ∈ C then 1 else 0) + (if u ∈ C then 1 else 0) +
        (if k ∈ C then 1 else 0) := by
  rw [agt_card_inter_zmod]
  have h : ∀ v, (if v ∈ pairSrc l x ∆ pairSrc u k then (1 : ZMod 2) else 0) =
      (if v = l then 1 else 0) + (if v = x then 1 else 0) + (if v = u then 1 else 0) +
        (if v = k then 1 else 0) := by
    intro v
    rw [agt_ind_symmDiff, pairSrc, pairSrc, agt_ind_symmDiff, agt_ind_symmDiff]
    simp only [Finset.mem_singleton]
    ring
  rw [Finset.sum_congr rfl fun v _ => h v]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']

omit [Fintype V] in
/-- Parity of `|pairSrc a b ∩ C|`. -/
lemma agt_card_inter_pair_zmod (a b : V) (C : Finset V) :
    (((pairSrc a b ∩ C).card : ℕ) : ZMod 2) =
      (if a ∈ C then 1 else 0) + (if b ∈ C then 1 else 0) := by
  rw [agt_card_inter_zmod]
  have h : ∀ v, (if v ∈ pairSrc a b then (1 : ZMod 2) else 0) =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
    intro v
    rw [pairSrc, agt_ind_symmDiff]
    simp only [Finset.mem_singleton]
  rw [Finset.sum_congr rfl fun v _ => h v]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']

/-! ### C. Event sums -/

lemma agt_dces_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] : 0 ≤ doubleCurrentEventSum G β J A B P := by
  unfold doubleCurrentEventSum
  refine tsum_nonneg fun pq => ?_
  have h1 := weight_nonneg_of_ferro G hβ hJ (ofEdgeFun G pq.1)
  have h2 := weight_nonneg_of_ferro G hβ hJ (ofEdgeFun G pq.2)
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · split_ifs
    exacts [h1, le_rfl]
  · split_ifs
    exacts [h2, le_rfl]
  · split_ifs <;> norm_num

/-- Monotonicity of event sums in the event, on the support of the source constraints. -/
lemma agt_dces_mono {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (P Q : Current V → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ p q : ↥G.edgeFinset → ℕ, Sharpness.sources G (ofEdgeFun G p) = A →
      Sharpness.sources G (ofEdgeFun G q) = B →
      P (fun e => ofEdgeFun G p e + ofEdgeFun G q e) →
      Q (fun e => ofEdgeFun G p e + ofEdgeFun G q e)) :
    doubleCurrentEventSum G β J A B P ≤ doubleCurrentEventSum G β J A B Q := by
  unfold doubleCurrentEventSum
  refine Summable.tsum_le_tsum (fun pq => ?_) (summable_doubleCurrentEvent G β J A B P)
    (summable_doubleCurrentEvent G β J A B Q)
  have h1 := weight_nonneg_of_ferro G hβ hJ (ofEdgeFun G pq.1)
  have h2 := weight_nonneg_of_ferro G hβ hJ (ofEdgeFun G pq.2)
  by_cases hA : Sharpness.sources G (ofEdgeFun G pq.1) = A
  · by_cases hB : Sharpness.sources G (ofEdgeFun G pq.2) = B
    · rw [ite_eq_left hA, ite_eq_left hB]
      by_cases hP : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
      · rw [ite_eq_left hP, ite_eq_left (hPQ _ _ hA hB hP)]
      · rw [ite_eq_right hP, mul_zero]
        exact mul_nonneg (mul_nonneg h1 h2) (by split_ifs <;> norm_num)
    · simp [hB]
  · simp [hA]

/-- Event sums over a partition by the set of vertices not connected to `g`. -/
lemma agt_dces_sum_filter (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (g : V)
    (F : Finset (Finset V)) :
    ∑ S ∈ F, doubleCurrentEventSum G β J A B (fun m => notConnComp G m g = S) =
      doubleCurrentEventSum G β J A B (fun m => notConnComp G m g ∈ F) := by
  unfold doubleCurrentEventSum
  rw [← Summable.tsum_finsetSum (fun S _ => summable_doubleCurrentEvent G β J A B
    (fun m => notConnComp G m g = S))]
  refine tsum_congr fun pq => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_ite_eq]

/-- On the event that `g` lies in `S`, the event sum vanishes. -/
lemma agt_dces_eq_zero_of_mem (β : ℝ) (J : Sym2 V → ℝ) (A B S : Finset V) {g : V}
    (hg : g ∈ S) :
    doubleCurrentEventSum G β J A B (fun m => notConnComp G m g = S) = 0 := by
  unfold doubleCurrentEventSum
  refine (tsum_congr fun pq => ?_).trans tsum_zero
  have hne : ¬ notConnComp G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) g = S := by
    intro h
    have : g ∈ notConnComp G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) g := h ▸ hg
    exact (mem_notConnComp G).mp this (CurrentConnected.refl G _ g)
  rw [ite_eq_right hne, mul_zero]

lemma agt_dces_eq_gsps (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] :
    doubleCurrentEventSum G β J A B P = gatedSourcePairSum G β J A B P := by
  unfold doubleCurrentEventSum gatedSourcePairSum
  simp only [ofEdgeFun_add]

lemma agt_gsps_congr (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P Q : Current V → Prop)
    {_ : DecidablePred P} {_ : DecidablePred Q} (h : ∀ m, P m ↔ Q m) :
    gatedSourcePairSum G β J A B P = gatedSourcePairSum G β J A B Q := by
  unfold gatedSourcePairSum
  refine tsum_congr fun pq => ?_
  congr 1
  exact if_congr (h _) rfl rfl

/-! ### D. Factorization along the set of vertices not connected to `g` -/

section Factor

variable {G}

private lemma agt_H1 (g : V) (S : Finset V) (hg : g ∉ S) :
    ∀ m, notConnComp G m g = S → NoCrossing G m S :=
  fun m hm => noCrossing_of_event G m S g hg hm

omit [DecidableEq V] in
private lemma agt_H2 (g : V) (S : Finset V) (hg : g ∉ S) :
    ∀ m m' : Current V, (∀ i ∈ G.edgeFinset, ¬ edgeInside S i → m i = m' i) →
      (notConnComp G m g = S ↔ notConnComp G m' g = S) :=
  by
    classical
    exact fun m m' hagree => ⟨fun hm => notConnComp_congr G m m' S g hg hm hagree,
      fun hm' => notConnComp_congr G m' m S g hg hm' (fun i hi hni => (hagree i hi hni).symm)⟩

/-- Moving the inside source set of the first current out as a correlation of `J|S`. -/
lemma agt_gsps_factor_out (β : ℝ) (J : Sym2 V → ℝ) {g : V} {S : Finset V} (hg : g ∉ S)
    {Ain Aout D : Finset V} (hAin : Ain ⊆ S) (hAout : Aout ⊆ Sᶜ) (hD : D ⊆ Sᶜ) :
    gatedSourcePairSum G β J (Ain ∆ Aout) D (fun m => notConnComp G m g = S) =
      expectationJ G β (couplingIn J S) Ain *
        gatedSourcePairSum G β J Aout D (fun m => notConnComp G m g = S) := by
  have h1 := gatedSourcePairSum_factor G β J S _ (agt_H1 g S hg) (agt_H2 g S hg)
    Ain Aout ∅ D hAin hAout (Finset.empty_subset _) hD
  have h2 := gatedSourcePairSum_factor G β J S _ (agt_H1 g S hg) (agt_H2 g S hg)
    ∅ Aout ∅ D (Finset.empty_subset _) hAout (Finset.empty_subset _) hD
  have he : ∀ X : Finset V, (∅ : Finset V) ∆ X = X := fun X => by simp
  rw [he] at h1 h2
  rw [he] at h2
  rw [h1, h2, current_representation G β (couplingIn J S) Ain]
  have hZ := (currentSum_empty_pos G β (couplingIn J S)).ne'
  field_simp

/-- Exchanging an inside source set of the first current for a correlation of `J|S`, moving the
inside sources of the second current into the first. -/
lemma agt_gsps_factor_swap (β : ℝ) (J : Sym2 V → ℝ) {g : V} {S : Finset V} (hg : g ∉ S)
    {Ain Aout Cin : Finset V} (hAin : Ain ⊆ S) (hAout : Aout ⊆ Sᶜ) (hCin : Cin ⊆ S) :
    gatedSourcePairSum G β J (Ain ∆ Aout) Cin (fun m => notConnComp G m g = S) =
      expectationJ G β (couplingIn J S) Ain *
        gatedSourcePairSum G β J (Cin ∆ Aout) ∅ (fun m => notConnComp G m g = S) := by
  have h1 := gatedSourcePairSum_factor G β J S _ (agt_H1 g S hg) (agt_H2 g S hg)
    Ain Aout Cin ∅ hAin hAout hCin (Finset.empty_subset _)
  have h2 := gatedSourcePairSum_factor G β J S _ (agt_H1 g S hg) (agt_H2 g S hg)
    Cin Aout ∅ ∅ hCin hAout (Finset.empty_subset _) (Finset.empty_subset _)
  have he : ∀ X : Finset V, X ∆ (∅ : Finset V) = X := fun X => by simp
  rw [he] at h1
  rw [he] at h2
  rw [h1, h2, current_representation G β (couplingIn J S) Ain]
  have hZ := (currentSum_empty_pos G β (couplingIn J S)).ne'
  field_simp

/-- An odd number of sources of the first current inside `S` kills the event sum. -/
lemma agt_gsps_eq_zero_of_odd (β : ℝ) (J : Sym2 V → ℝ) {g : V} {S : Finset V} (hg : g ∉ S)
    (A B : Finset V) (hB : B ⊆ Sᶜ) (hodd : Odd (A ∩ S).card) :
    gatedSourcePairSum G β J A B (fun m => notConnComp G m g = S) = 0 := by
  have hsplit : A = (A ∩ S) ∆ (A \ S) := by
    ext v
    simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hB' : B = (∅ : Finset V) ∆ B := (by simp : (∅ : Finset V) ∆ B = B).symm
  have h := gatedSourcePairSum_factor G β J S _ (agt_H1 g S hg) (agt_H2 g S hg)
    (A ∩ S) (A \ S) ∅ B Finset.inter_subset_right
    (fun v hv => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2) (Finset.empty_subset _) hB
  rw [← hsplit, ← hB'] at h
  rw [h, agt_currentSum_eq_zero_of_odd G β (couplingIn J S) hodd, zero_mul, zero_mul]

end Factor

/-! ### E. The key bound: AF86 (5.29) twice and Griffiths II -/

section Key

variable {G}

lemma agt_couplingIn_univ (J : Sym2 V → ℝ) : couplingIn J (Finset.univ : Finset V) = J := by
  funext e
  simp [couplingIn, edgeInside]

omit [Fintype V] in
lemma agt_pairSrc_subset {a b : V} {C : Finset V} (ha : a ∈ C) (hb : b ∈ C) :
    pairSrc a b ⊆ C := by
  intro v hv
  simp only [pairSrc, Finset.mem_symmDiff, Finset.mem_singleton] at hv
  rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption

lemma agt_pairSrc_subset_compl {a b : V} {C : Finset V} (ha : a ∉ C) (hb : b ∉ C) :
    pairSrc a b ⊆ Cᶜ :=
  agt_pairSrc_subset (Finset.mem_compl.mpr ha) (Finset.mem_compl.mpr hb)

lemma agt_gsps_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] : 0 ≤ gatedSourcePairSum G β J A B P := by
  rw [← agt_dces_eq_gsps]
  exact agt_dces_nonneg G hβ hJ A B P

lemma agt_couplingIn_nonneg {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (S : Finset V) : ∀ e ∈ G.edgeFinset, 0 ≤ couplingIn J S e := by
  intro e he
  unfold couplingIn
  split_ifs
  exacts [hJ e he, le_rfl]

/-- Griffiths II: restricting the couplings to the edges inside `T` lowers `⟨σ_uσ_k⟩`. -/
lemma agt_twoPt_couplingIn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (T : Finset V) (u k : V) :
    expectationJ G β (couplingIn J T) (pairSrc u k) ≤ twoPt G β J u k := by
  have h := expectationJ_couplingIn_mono G hβ hJ (Finset.subset_univ T) (pairSrc u k)
  rwa [agt_couplingIn_univ] at h

/-- Parity transfer: on the event of `Q` (with the four sources of the first current), the vertices
`o, k, u` are not connected to `x`, and `l` is. -/
lemma agt_event_transfer (p m : Current V) (hpm : ∀ e, p e ≤ m e) {o u k l x : V}
    (hp : Sharpness.sources G p = pairSrc l x ∆ pairSrc u k)
    (hk : k ∉ notConnComp G m o) (hx : x ∈ notConnComp G m o) (hl : l ∈ notConnComp G m o) :
    o ∈ notConnComp G m x ∧ k ∈ notConnComp G m x ∧ u ∈ notConnComp G m x ∧
      x ∉ notConnComp G m x ∧ l ∉ notConnComp G m x := by
  have hko : CurrentConnected G m o k := by
    by_contra h
    exact hk ((mem_notConnComp G).mpr h)
  have hxo : ¬ CurrentConnected G m o x := (mem_notConnComp G).mp hx
  have hoT : o ∈ notConnComp G m x :=
    (mem_notConnComp G).mpr fun h => hxo (CurrentConnected.symm G h)
  have hkT : k ∈ notConnComp G m x :=
    (mem_notConnComp G).mpr fun h => hxo (CurrentConnected.trans G hko (CurrentConnected.symm G h))
  have hxT : x ∉ notConnComp G m x :=
    fun h => (mem_notConnComp G).mp h (CurrentConnected.refl G m x)
  have hU := agt_even_card_sources_inter G p m hpm (notConnComp G m o)
    (fun a b hadj hm => agt_notConnComp_closed G m o a b hadj hm)
  rw [hp, ← ZMod.natCast_eq_zero_iff_even, agt_card_inter_quad_zmod] at hU
  have huo : CurrentConnected G m o u := by
    by_contra h
    have huU : u ∈ notConnComp G m o := (mem_notConnComp G).mpr h
    rw [ite_eq_left hl, ite_eq_left hx, ite_eq_left huU, ite_eq_right hk] at hU
    revert hU
    decide
  have huT : u ∈ notConnComp G m x :=
    (mem_notConnComp G).mpr fun h => hxo (CurrentConnected.trans G huo (CurrentConnected.symm G h))
  have hT := agt_even_card_sources_inter G p m hpm (notConnComp G m x)
    (fun a b hadj hm => agt_notConnComp_closed G m x a b hadj hm)
  rw [hp, ← ZMod.natCast_eq_zero_iff_even, agt_card_inter_quad_zmod] at hT
  refine ⟨hoT, hkT, huT, hxT, fun hlT => ?_⟩
  rw [ite_eq_left hlT, ite_eq_right hxT, ite_eq_left huT, ite_eq_left hkT] at hT
  revert hT
  decide

lemma agt_odd_of_zmod {n : ℕ} (h : (n : ZMod 2) = 1) : Odd n :=
  (ZMod.natCast_eq_one_iff_odd).mp h

/-- One term of `Q` as a four-source event sum (switching on `(o, k)`, then (5.29)). -/
lemma agt_Q_term_eq (β : ℝ) (J : Sym2 V → ℝ) {o u k l x : V} {S : Finset V}
    (hkS : k ∉ S) (hxS : x ∈ S) (hlS : l ∈ S) :
    expectationJ G β (couplingIn J S) (pairSrc l x) *
        doubleCurrentEventSum G β J (pairSrc o u) ∅ (fun m => notConnComp G m o = S) =
      doubleCurrentEventSum G β J (pairSrc l x ∆ pairSrc u k) (pairSrc o k)
        (fun m => notConnComp G m o = S) := by
  by_cases ho : o ∈ S
  · rw [agt_dces_eq_zero_of_mem G β J _ _ S ho, agt_dces_eq_zero_of_mem G β J _ _ S ho, mul_zero]
  have hlx : pairSrc l x ⊆ S := agt_pairSrc_subset hlS hxS
  have hok : pairSrc o k ⊆ Sᶜ := agt_pairSrc_subset_compl ho hkS
  rw [agt_dces_eq_gsps, agt_dces_eq_gsps]
  by_cases hu : u ∈ S
  · rw [agt_gsps_eq_zero_of_odd β J ho (pairSrc o u) ∅ (Finset.empty_subset _) ?_, mul_zero,
      agt_gsps_eq_zero_of_odd β J ho _ (pairSrc o k) hok ?_]
    · refine agt_odd_of_zmod ?_
      rw [agt_card_inter_quad_zmod, ite_eq_left hlS, ite_eq_left hxS, ite_eq_left hu,
          ite_eq_right hkS]
      decide
    · refine agt_odd_of_zmod ?_
      rw [agt_card_inter_pair_zmod, ite_eq_right ho, ite_eq_left hu]
      decide
  · have huk : pairSrc u k ⊆ Sᶜ := agt_pairSrc_subset_compl hu hkS
    have hsw : gatedSourcePairSum G β J (pairSrc o u) ∅ (fun m => notConnComp G m o = S) =
        gatedSourcePairSum G β J (pairSrc u k) (pairSrc o k)
          (fun m => notConnComp G m o = S) := by
      by_cases hok' : o = k
      · subst hok'
        rw [pairSrc_self, pairSrc_comm]
      · have h := gatedSourcePairSum_switching G β J (pairSrc o u) hok'
          (fun m => notConnComp G m o = S)
        rw [← pairSrc_of_ne hok', pairSrc_symmDiff_pairSrc_left] at h
        rw [h]
        refine agt_gsps_congr G β J _ _ _ _ fun m => ⟨fun hm => ⟨hm, ?_⟩, And.left⟩
        by_contra hc
        exact hkS (hm ▸ (mem_notConnComp G).mpr hc)
    rw [hsw, ← agt_gsps_factor_out β J ho hlx huk hok]

/-- One term of `R` as a two-current event sum (5.29). -/
lemma agt_R_term_eq (β : ℝ) (J : Sym2 V → ℝ) {o k l x : V} {S : Finset V}
    (hxS : x ∈ S) (hlS : l ∈ S) :
    doubleCurrentEventSum G β J (pairSrc o k ∆ pairSrc l x) ∅
        (fun m => notConnComp G m o = S) =
      expectationJ G β (couplingIn J S) (pairSrc l x) *
        doubleCurrentEventSum G β J (pairSrc o k) ∅ (fun m => notConnComp G m o = S) := by
  by_cases ho : o ∈ S
  · rw [agt_dces_eq_zero_of_mem G β J _ _ S ho, agt_dces_eq_zero_of_mem G β J _ _ S ho, mul_zero]
  have hlx : pairSrc l x ⊆ S := agt_pairSrc_subset hlS hxS
  rw [agt_dces_eq_gsps, agt_dces_eq_gsps]
  by_cases hk : k ∈ S
  · rw [agt_gsps_eq_zero_of_odd β J ho _ ∅ (Finset.empty_subset _) ?_,
      agt_gsps_eq_zero_of_odd β J ho (pairSrc o k) ∅ (Finset.empty_subset _) ?_, mul_zero]
    · refine agt_odd_of_zmod ?_
      rw [agt_card_inter_pair_zmod, ite_eq_right ho, ite_eq_left hk]
      decide
    · refine agt_odd_of_zmod ?_
      rw [agt_card_inter_quad_zmod, ite_eq_right ho, ite_eq_left hk, ite_eq_left hlS,
          ite_eq_left hxS]
      decide
  · rw [symmDiff_comm, agt_gsps_factor_out β J ho hlx (agt_pairSrc_subset_compl ho hk)
      (Finset.empty_subset _)]

/-- **The key bound** (Aizenman–Fernández 1986, (5.29) applied twice, with Griffiths II):
`Q(o; u, k, l, x) ≤ ⟨σ_uσ_k⟩ R(o; k, l, x)`. -/
theorem agtQ_le_twoPt_mul_agtR {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (o u k l x : V) :
    agtQ G β J o u k l x ≤ twoPt G β J u k * agtR G β J o k l x := by
  classical
  set FQ := Finset.univ.filter (fun S : Finset V => k ∉ S ∧ x ∈ S ∧ l ∈ S) with hFQ
  set FR := Finset.univ.filter (fun S : Finset V => x ∈ S ∧ l ∈ S) with hFR
  set FT := Finset.univ.filter
    (fun T : Finset V => o ∈ T ∧ k ∈ T ∧ u ∈ T ∧ x ∉ T ∧ l ∉ T) with hFT
  have h12 : agtQ G β J o u k l x =
      doubleCurrentEventSum G β J (pairSrc l x ∆ pairSrc u k) (pairSrc o k)
        (fun m => notConnComp G m o ∈ FQ) := by
    unfold agtQ
    rw [← agt_dces_sum_filter]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hk, hx, hl⟩ := (Finset.mem_filter.mp hS).2
    exact agt_Q_term_eq β J hk hx hl
  have h3 : doubleCurrentEventSum G β J (pairSrc l x ∆ pairSrc u k) (pairSrc o k)
        (fun m => notConnComp G m o ∈ FQ) ≤
      doubleCurrentEventSum G β J (pairSrc l x ∆ pairSrc u k) (pairSrc o k)
        (fun m => notConnComp G m x ∈ FT) := by
    refine agt_dces_mono G hβ hJ _ _ _ _ fun p q hp _ hev => ?_
    obtain ⟨hk, hx, hl⟩ := (Finset.mem_filter.mp hev).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      agt_event_transfer (ofEdgeFun G p) _ (fun e => Nat.le_add_right _ _) hp hk hx hl⟩
  have h45 : doubleCurrentEventSum G β J (pairSrc l x ∆ pairSrc u k) (pairSrc o k)
        (fun m => notConnComp G m x ∈ FT) ≤
      twoPt G β J u k * doubleCurrentEventSum G β J (pairSrc o k ∆ pairSrc l x) ∅
        (fun m => notConnComp G m x ∈ FT) := by
    rw [← agt_dces_sum_filter, ← agt_dces_sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    obtain ⟨ho, hk, hu, hx, hl⟩ := (Finset.mem_filter.mp hT).2
    rw [agt_dces_eq_gsps, agt_dces_eq_gsps, symmDiff_comm (pairSrc l x),
      agt_gsps_factor_swap β J hx (agt_pairSrc_subset hu hk)
        (agt_pairSrc_subset_compl hl hx) (agt_pairSrc_subset ho hk)]
    exact mul_le_mul_of_nonneg_right (agt_twoPt_couplingIn_le hβ hJ T u k)
      (agt_gsps_nonneg hβ hJ _ _ _)
  have h6 : doubleCurrentEventSum G β J (pairSrc o k ∆ pairSrc l x) ∅
        (fun m => notConnComp G m x ∈ FT) ≤
      doubleCurrentEventSum G β J (pairSrc o k ∆ pairSrc l x) ∅
        (fun m => notConnComp G m o ∈ FR) := by
    refine agt_dces_mono G hβ hJ _ _ _ _ fun p q _ _ hev => ?_
    obtain ⟨ho, -, -, -, hl⟩ := (Finset.mem_filter.mp hev).2
    set m : Current V := fun e => ofEdgeFun G p e + ofEdgeFun G q e
    have hxo : ¬ CurrentConnected G m o x := fun h =>
      (mem_notConnComp G).mp ho (CurrentConnected.symm G h)
    have hxl : CurrentConnected G m x l := by
      by_contra h
      exact hl ((mem_notConnComp G).mpr h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_notConnComp G).mpr hxo,
      (mem_notConnComp G).mpr fun h =>
        hxo (CurrentConnected.trans G h (CurrentConnected.symm G hxl))⟩
  have h7 : doubleCurrentEventSum G β J (pairSrc o k ∆ pairSrc l x) ∅
        (fun m => notConnComp G m o ∈ FR) = agtR G β J o k l x := by
    unfold agtR
    rw [← agt_dces_sum_filter]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hx, hl⟩ := (Finset.mem_filter.mp hS).2
    exact agt_R_term_eq β J hx hl
  rw [h12]
  calc _ ≤ _ := h3
    _ ≤ _ := h45
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (twoPt_nonneg_of_ferro G hβ hJ u k)
    _ = _ := by rw [h7]

lemma agtR_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (o k l x : V) : 0 ≤ agtR G β J o k l x := by
  unfold agtR
  exact Finset.sum_nonneg fun S _ => mul_nonneg
    (twoPt_nonneg_of_ferro G hβ (agt_couplingIn_nonneg hJ S) l x) (agt_dces_nonneg G hβ hJ _ _ _)

lemma agtQ_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (o u k l x : V) : 0 ≤ agtQ G β J o u k l x := by
  unfold agtQ
  exact Finset.sum_nonneg fun S _ => mul_nonneg
    (twoPt_nonneg_of_ferro G hβ (agt_couplingIn_nonneg hJ S) l x) (agt_dces_nonneg G hβ hJ _ _ _)

end Key

end ThirdTermGraph

/-! ### F. The box: `III_Λ ≤ tanh β · 2d · B · R_Λ` -/

section ThirdTermBox

lemma agt_expectationJ_unit {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) (A : Finset V) :
    expectationJ G β (unitEdgeCoupling G) A = expectationJ G β (fun _ => 1) A := by
  have hboltz : ∀ s : ConfigSpace V,
      boltzmannJ G β (unitEdgeCoupling G) s = boltzmannJ G β (fun _ => 1) s := fun s => by
    unfold boltzmannJ
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [unitEdgeCoupling_edgeFinset G he]
  unfold expectationJ partitionJ
  simp_rw [hboltz]

/-- On the free box, `⟨σ_aσ_b⟩` with unit couplings is `freeCorr`. -/
lemma agt_twoPt_box_eq_freeCorr (d n : ℕ) (β : ℝ) (a b : {v // v ∈ Ising.boxFinset d n}) :
    twoPt (graphS d (Ising.boxFinset d n)) β
        (unitEdgeCoupling (graphS d (Ising.boxFinset d n))) a b =
      freeCorr d β (Ising.boxFinset d n) a b := by
  unfold twoPt
  by_cases hab : a = b
  · subst hab
    rw [pairSrc_self, current_representation,
      div_self (currentSum_empty_pos _ β _).ne', freeCorr_self]
  · rw [pairSrc_of_ne hab, agt_expectationJ_unit, expectationJ_one_eq_isingExpectation,
      freeCorr, ite_eq_right hab]

lemma agt_unit_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e :=
  fun e _ => unitEdgeCoupling_nonneg G e

/-- AM–GM over the bonds of the box: `∑_u ∑_{v ~ u} c_v c_u ≤ 2d ∑_w c_w²`. -/
lemma agt_bond_amgm_le {d n : ℕ} (c : {v // v ∈ Ising.boxFinset d n} → ℝ) :
    ∑ u : {v // v ∈ Ising.boxFinset d n},
        ∑ v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u, c v * c u ≤
      (2 * d : ℝ) * ∑ w : {v // v ∈ Ising.boxFinset d n}, c w ^ 2 := by
  classical
  have hamgm : ∀ u v : {v // v ∈ Ising.boxFinset d n}, c v * c u ≤ (c v ^ 2 + c u ^ 2) / 2 :=
    fun u v => by nlinarith [sq_nonneg (c v - c u)]
  have h1 := bag_sum_neighbor_le (d := d) (n := n) (fun w => c w ^ 2) (fun w => sq_nonneg _)
  have h2 : ∑ u : {v // v ∈ Ising.boxFinset d n},
      ∑ _v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u, c u ^ 2 ≤
      (2 * d : ℝ) * ∑ w : {v // v ∈ Ising.boxFinset d n}, c w ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h := bag_card_neighborFinset_le (d := d) (n := n) u
    have h' : (((graphS d (Ising.boxFinset d n)).neighborFinset u).card : ℝ) ≤ 2 * d := by
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
  calc _ ≤ ∑ u : {v // v ∈ Ising.boxFinset d n},
        ∑ v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u, (c v ^ 2 + c u ^ 2) / 2 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hamgm u v
    _ = (∑ u : {v // v ∈ Ising.boxFinset d n},
            ∑ v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u, c v ^ 2 +
          ∑ u : {v // v ∈ Ising.boxFinset d n},
            ∑ _v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u, c u ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ ((2 * d : ℝ) * ∑ w : {v // v ∈ Ising.boxFinset d n}, c w ^ 2 +
          (2 * d : ℝ) * ∑ w : {v // v ∈ Ising.boxFinset d n}, c w ^ 2) / 2 := by
        gcongr
    _ = (2 * d : ℝ) * ∑ w : {v // v ∈ Ising.boxFinset d n}, c w ^ 2 := by ring

/-- **Cauchy–Schwarz in the bond** (AF86 (5.26)):
`∑_u ∑_{v ~ u} ⟨σ_vσ_k⟩⟨σ_uσ_k⟩ ≤ 2d B` on the free box. -/
lemma agt_box_bond_bubble_le {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) (n : ℕ) (k : {v // v ∈ Ising.boxFinset d n}) :
    ∑ u : {v // v ∈ Ising.boxFinset d n},
        ∑ v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u,
          twoPt (graphS d (Ising.boxFinset d n)) β
              (unitEdgeCoupling (graphS d (Ising.boxFinset d n))) v k *
            twoPt (graphS d (Ising.boxFinset d n)) β
              (unitEdgeCoupling (graphS d (Ising.boxFinset d n))) u k ≤
      (2 * d : ℝ) * isingBubble d β := by
  simp_rw [agt_twoPt_box_eq_freeCorr]
  refine (agt_bond_amgm_le (fun w => freeCorr d β (Ising.boxFinset d n) w k)).trans ?_
  have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
  exact mul_le_mul_of_nonneg_left (bag_row_bubble_le hd hβ hlt k).2 hd0

/-- **The third term on the box** (AF86 (5.28)–(5.30) at `h = 0`):
`III_Λ ≤ tanh β · 2d · B · R_Λ`, with `R_Λ = agfBoxR` (`= χ_Λ'`, P33-C2a). -/
theorem agt_boxIII_le {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d)
    (n : ℕ) :
    agfBoxIII d n β ≤ Real.tanh β * ((2 * d : ℝ) * isingBubble d β) * agfBoxR d n β := by
  classical
  set S := Ising.boxFinset d n
  set G := graphS d S
  set J := unitEdgeCoupling G
  set o := isrOrigin d n
  set a : {v // v ∈ S} → {v // v ∈ S} → ℝ := fun v k => twoPt G β J v k with ha
  set R : {v // v ∈ S} → {v // v ∈ S} → {v // v ∈ S} → ℝ := fun k l x => agtR G β J o k l x
    with hR
  have hJ := agt_unit_nonneg G
  have ha0 : ∀ v k, 0 ≤ a v k := fun v k => twoPt_nonneg_of_ferro G hβ hJ v k
  have hR0 : ∀ k l x, 0 ≤ R k l x := fun k l x => agtR_nonneg hβ hJ o k l x
  have hB := fun k => agt_box_bond_bubble_le hd hβ hlt n k
  -- the inner sum for fixed `x`
  have hx : ∀ x : {v // v ∈ S},
      ∑ u : {v // v ∈ S}, ∑ v ∈ G.neighborFinset u, ∑ k : {v // v ∈ S},
          ∑ l ∈ G.neighborFinset k, a v k * agtQ G β J o u k l x ≤
        (2 * d : ℝ) * isingBubble d β * ∑ k : {v // v ∈ S}, ∑ l ∈ G.neighborFinset k, R k l x := by
    intro x
    calc ∑ u : {v // v ∈ S}, ∑ v ∈ G.neighborFinset u, ∑ k : {v // v ∈ S},
            ∑ l ∈ G.neighborFinset k, a v k * agtQ G β J o u k l x
        ≤ ∑ u : {v // v ∈ S}, ∑ v ∈ G.neighborFinset u, ∑ k : {v // v ∈ S},
            ∑ l ∈ G.neighborFinset k, (a v k * a u k) * R k l x := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (agtQ_le_twoPt_mul_agtR hβ hJ o u k l x) (ha0 v k)
      _ = ∑ k : {v // v ∈ S}, (∑ u : {v // v ∈ S}, ∑ v ∈ G.neighborFinset u, a v k * a u k) *
            ∑ l ∈ G.neighborFinset k, R k l x := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
      _ ≤ ∑ k : {v // v ∈ S}, (2 * d : ℝ) * isingBubble d β * ∑ l ∈ G.neighborFinset k, R k l x :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hB k)
            (Finset.sum_nonneg fun l _ => hR0 k l x)
      _ = (2 * d : ℝ) * isingBubble d β * ∑ k : {v // v ∈ S}, ∑ l ∈ G.neighborFinset k, R k l x :=
          (Finset.mul_sum _ _ _).symm
  have hsum : ∑ x : {v // v ∈ S}, ∑ u : {v // v ∈ S}, ∑ v ∈ G.neighborFinset u,
        ∑ k : {v // v ∈ S}, ∑ l ∈ G.neighborFinset k, a v k * agtQ G β J o u k l x ≤
      (2 * d : ℝ) * isingBubble d β *
        ∑ x : {v // v ∈ S}, ∑ k : {v // v ∈ S}, ∑ l ∈ G.neighborFinset k, R k l x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hx x
  have hZ : 0 < currentSum G β J ∅ ^ 2 := pow_pos (currentSum_empty_pos G β J) 2
  have htanh : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) (Real.cosh_pos β).le
  unfold agfBoxIII agfBoxR
  rw [mul_div_assoc, mul_assoc (Real.tanh β)]
  refine mul_le_mul_of_nonneg_left ?_ htanh
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum hZ.le

/-- The board form: `III_Λ ≤ 2β · 2d · B · R_Λ`. -/
theorem agt_boxIII_le_two_beta {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) (n : ℕ) :
    agfBoxIII d n β ≤ 2 * β * ((2 * d : ℝ) * isingBubble d β) * agfBoxR d n β := by
  refine (agt_boxIII_le hd hβ hlt n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity [isingBubble_nonneg d β])) ?_)
  · linarith [tanh_le_self_of_nonneg hβ]
  · have hJ := agt_unit_nonneg (graphS d (Ising.boxFinset d n))
    unfold agfBoxR
    exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => agtR_nonneg hβ hJ _ k l x) (sq_nonneg _)

/-- **`BoxAizenmanGrahamT` from the first-order term.** If `χ_Λ' = R_Λ` (`agf_hasDerivAt`) and
`agcBoxGauss - T_Λ - III_Λ ≤ R_Λ` (`agf_firstOrder`, P33-C2a) on `[β₀, β_c(d))`, then
`BoxAizenmanGrahamT d β₀ (2d β_c(d))`. -/
theorem boxAizenmanGrahamT_of_firstOrder {d : ℕ} (hd : 2 ≤ d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hD : ∀ n : ℕ, ∀ β ∈ Ico β₀ (Ising.betaC d),
      HasDerivAt (isrBoxSusc d n) (agfBoxR d n β) β)
    (hF : ∀ n : ℕ, ∀ β ∈ Ico β₀ (Ising.betaC d),
      agcBoxGauss d n β - bagBoxT d n β - agfBoxIII d n β ≤ agfBoxR d n β) :
    BoxAizenmanGrahamT d β₀ (2 * d * Ising.betaC d) := by
  intro n β hβ
  have hβ0 : 0 ≤ β := hβ₀.trans hβ.1
  refine ⟨agfBoxR d n β, hD n β hβ, ?_⟩
  have hIII := agt_boxIII_le hd hβ0 hβ.2 n
  have hR : 0 ≤ agfBoxR d n β := by
    have hJ := agt_unit_nonneg (graphS d (Ising.boxFinset d n))
    unfold agfBoxR
    exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => agtR_nonneg hβ0 hJ _ k l x) (sq_nonneg _)
  have hB := isingBubble_nonneg d β
  have htanh : Real.tanh β ≤ Ising.betaC d := (tanh_le_self_of_nonneg hβ0).trans hβ.2.le
  have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
  have hkey : Real.tanh β * ((2 * d : ℝ) * isingBubble d β) * agfBoxR d n β ≤
      2 * d * Ising.betaC d * isingBubble d β * agfBoxR d n β := by
    have := mul_le_mul_of_nonneg_right htanh (mul_nonneg (mul_nonneg hd0 hB) hR)
    nlinarith [this]
  have := hF n β hβ
  nlinarith [hIII, hkey, this]

end ThirdTermBox

/-- **The box Aizenman–Graham hypothesis, unconditionally**: `BoxAizenmanGrahamT d β₀ (2d β_c)`
for every `β₀ ≥ 0`, from C2a's `agf_hasDerivAt` and `agf_firstOrder`. -/
theorem boxAizenmanGrahamT_proved {d : ℕ} (hd : 2 ≤ d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) :
    BoxAizenmanGrahamT d β₀ (2 * d * Ising.betaC d) :=
  boxAizenmanGrahamT_of_firstOrder hd hβ₀ (fun n β _ => agf_hasDerivAt d n β)
    (fun n _ hb => agf_firstOrder d n (hβ₀.trans hb.1))

end Triviality
end Ising
end StatMech
