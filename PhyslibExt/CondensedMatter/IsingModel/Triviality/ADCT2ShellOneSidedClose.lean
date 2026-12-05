/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedProof

/-!
# Tower-2 one-sided shell bound at 0 Props (P35-C24c2)

Discharges #173's last named Prop `InfVol4PairOneSidedOn` on tower 2, so that the tower-2
one-sided shell bound holds at 0 Props (`exists_infVol4T2ShellOneSided5`), and the one-core 4D
master of #171 no longer takes the one-sided input (`adc_4d_master_of_derivZero_singleMix`).

The argument is the first-backbone-vertex decomposition of the R-C3 audit, with a first-hit walk
in place of the two-visit ordering.

## A. Finite-graph backbone bounds (any finite graph, ferromagnetic couplings)

* `t2oc_trail_factor_ev`: event-weighted trail factorization (planner (a)). Summing a
  `{u, x}`-current with a fixed trail `t` against an event `Ψ` of the unexplored rest gives
  `w(t) · Σ' singleW (J on E(t)ᶜ) (∂ ∆ ...) · 1[Ψ]`. `t2oc_pair_factor` is the two-trail form.
* `t2oc_single_conn_le`: `Z^{ay}[a ↔ b] ≤ Z(∅) G(a, b) G(b, y)`.
* `t2oc_return_le` (Lemma 1.3, planner (b)): the trail toward `Y` ends at `a`, and `a ↔ b` in the
  rest, has weight `≤ Z(∅) G(u, a) G(a, b) G(b, y)`. A Griffiths step compares the rest coupling
  with `J`.
* `t2oc_rest_conn_le`: `c ↔ q` in the doubly unexplored part of `n + n'` has weight
  `≤ Z^{uy} Z^{ux} G(c, q)²` (Lemmas 1.2 and 1.4 with Griffiths).

## B. Event inclusion

`t2oc_oneSided_cases`: for any 1-Lipschitz level function `f` with `f u = 0`, a one-sided shell
cluster of a window vertex forces one of four events. These are a rest crossing `wlo → ≤ D + 1`,
a return `D → < rlo` of either current, a rest crossing `whi → D'`, and a return `rhi → ≤ D'`.
`t2oc_pair_oneSided_le` sums them, which gives the per-pair bound on any finite graph.

## C. The 4D box

`t2oc_box_pair_le` takes `Box4IR C`, sphere and ball counts (`card_supDist_sphere_le`), and a
Harnack hypothesis on `B_{rhi}(u)`. It gives
`θ = 2K (D⁴/wlo + whi³/D' + rlo⁴/D + D'⁴/rhi)` with `K = t2ocK C`.

## D. Tower 2

The scales are `D_j = 4^{5 a_j}` and `D'_j = 4^{3 b_j + a_j}` (`t2oc_gaps`). The exponent facts
`t2_facts` give `θ_j ≤ 8K 4^{-j}` (`t2oc_theta_le`). `t2oc_pairOneSidedOn` assembles
`InfVol4PairOneSidedOn` from `goodHarnackPt_harnack`, `box4G_le_Gc` and `t2os_box4G_ge_half`,
with `θ'(R) = 8K (1/4)^{⌊J(R)/2⌋} → 0`.

Base: #173 (`ADCT2ShellOneSidedProof`), unchanged.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open Filter Topology
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Finite-graph backbone bounds -/

section Backbone

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The trail states as a product type. -/
def t2ocStateEquiv : T2osTrailState G ≃ V × Finset ↥G.edgeFinset × Finset ↥G.edgeFinset where
  toFun s := (s.cur, s.used, s.expl)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype (T2osTrailState G) :=
  Fintype.ofEquiv _ (t2ocStateEquiv G).symm

open Classical in
/-- The rest of `n` off the explored edges of the trail state `t`. -/
noncomputable def t2ocRest (t : T2osTrailState G) (n : ↥G.edgeFinset → ℕ) :
    ↥G.edgeFinset → ℕ :=
  t2osRes G (fun z => ¬ z ∈ t2osExplSym G t) n

open Classical in
/-- The coupling `J` off the explored edges of `t` (the coupling of `G \ E(t)`). -/
noncomputable def t2ocCoup (J : Sym2 V → ℝ) (t : T2osTrailState G) : Sym2 V → ℝ :=
  t2osCoupOn (fun z => ¬ z ∈ t2osExplSym G t) J

open Classical in
omit [DecidableEq V] in
private lemma t2oc_res_eq_of_split {H : Sym2 V → Prop} {a b : ↥G.edgeFinset → ℕ}
    (ha : t2osRes G H a = a) (hb : t2osRes G (fun e => ¬ H e) b = b) :
    t2osRes G H (fun e => a e + b e) = a ∧
      t2osRes G (fun e => ¬ H e) (fun e => a e + b e) = b := by
  constructor
  · funext e
    have ha' := congrFun ha e
    have hb' := congrFun hb e
    unfold t2osRes at ha' hb' ⊢
    by_cases h : H e.1 <;> simp [h] at ha' hb' ⊢ <;> omega
  · funext e
    have ha' := congrFun ha e
    have hb' := congrFun hb e
    unfold t2osRes at ha' hb' ⊢
    by_cases h : H e.1 <;> simp [h] at ha' hb' ⊢ <;> omega

open Classical in
private lemma t2oc_factor_pt (β : ℝ) (J : Sym2 V → ℝ) (Y : Finset V) (u : V) (A : Finset V)
    (n₀ p r : ↥G.edgeFinset → ℕ) :
    weight G β (t2osCoupOn (fun z => z ∈ t2osExplSym G (t2osTrail G Y u n₀)) J)
        (ofEdgeFun G p) *
      weight G β (t2osCoupOn (fun z => ¬ z ∈ t2osExplSym G (t2osTrail G Y u n₀)) J)
        (ofEdgeFun G r) *
      (if Sharpness.sources G (ofEdgeFun G fun e => p e + r e) = A then 1 else 0) *
      (if t2osTrail G Y u (fun e => p e + r e) = t2osTrail G Y u n₀ then 1 else 0) =
    (weight G β (t2osCoupOn (fun z => z ∈ t2osExplSym G (t2osTrail G Y u n₀)) J)
        (ofEdgeFun G p) *
      (if ∀ e ∈ (t2osTrail G Y u n₀).expl, (Odd (p e) ↔ e ∈ (t2osTrail G Y u n₀).used)
        then 1 else 0)) *
    (if Sharpness.sources G (ofEdgeFun G r) = pairSrc u (t2osTrail G Y u n₀).cur ∆ A then
      weight G β (t2osCoupOn (fun z => ¬ z ∈ t2osExplSym G (t2osTrail G Y u n₀)) J)
        (ofEdgeFun G r) else 0) := by
  set t := t2osTrail G Y u n₀
  by_cases hw : weight G β (t2osCoupOn (fun z => z ∈ t2osExplSym G t) J) (ofEdgeFun G p) *
      weight G β (t2osCoupOn (fun z => ¬ z ∈ t2osExplSym G t) J) (ofEdgeFun G r) = 0
  · rcases mul_eq_zero.1 hw with h | h
    · simp only [h, zero_mul]
    · simp only [h, zero_mul, mul_zero, ite_self]
  · have hp := congrFun (t2osRes_eq_of_weight_ne_zero G β J _ (left_ne_zero_of_mul hw))
    have hr := congrFun (t2osRes_eq_of_weight_ne_zero G β J _ (right_ne_zero_of_mul hw))
    simp only [t2osRes, t2os_mem_explSym] at hp hr
    have hr0 : ∀ e ∈ t.expl, r e = 0 := fun e he => by
      have := hr e; simp only [he, not_true_eq_false, ↓reduceIte] at this; exact this.symm
    have hp0 : ∀ e ∉ t.expl, p e = 0 := fun e he => by
      have := hp e; simp only [he, ↓reduceIte] at this; exact this.symm
    have htr : t2osTrail G Y u (fun e => p e + r e) = t ↔
        ∀ e ∈ t.expl, (Odd (p e) ↔ e ∈ t.used) := by
      rw [t2osTrail_eq_iff]
      refine forall₂_congr fun e he => ?_
      rw [hr0 e he, add_zero]
    by_cases hpat : ∀ e ∈ t.expl, (Odd (p e) ↔ e ∈ t.used)
    · have hsrc : Sharpness.sources G (ofEdgeFun G p) = pairSrc u t.cur := by
        have hpar : Sharpness.sources G (ofEdgeFun G p) =
            Sharpness.sources G (ofEdgeFun G (t2osUsedInd G t)) := by
          refine t2os_sources_congr_parity G fun e => ?_
          have hsub := (t2osRun_pattern G Y u n₀ (Fintype.card ↥G.edgeFinset)).1
          unfold t2osUsedInd
          by_cases he : e ∈ t.expl
          · rw [hpat e he]
            by_cases hu : e ∈ t.used <;> simp [hu]
          · have hu : e ∉ t.used := fun h => he (hsub h)
            simp [hp0 e he, hu]
        rw [hpar]
        exact t2osRun_src G Y u n₀ (Fintype.card ↥G.edgeFinset)
      rw [sources_ofEdgeFun_add_symmDiff, hsrc]
      have hiff : ∀ P R : Finset V, P ∆ R = A ↔ R = P ∆ A := fun P R => by
        rw [symmDiff_comm, t2os_symmDiff_eq_iff, symmDiff_comm]
      simp only [hiff, htr.2 hpat, ↓reduceIte]
      split_ifs <;> ring
    · have hne : ¬ t2osTrail G Y u (fun e => p e + r e) = t := fun h => hpat (htr.1 h)
      simp only [hne, hpat, ↓reduceIte, mul_zero, zero_mul]

open Classical in
/-- **Event-weighted trail factorization (Lemma 1.2 with a residual event).** For any trail
`t = T_Y(n₀)`, source set `A` and event `Ψ` of the rest `n|E(t)ᶜ`, the `A`-currents with trail
`t` and `Ψ` weigh `w(t) · Z^{A ∆ {u, cur t}}_{G \ E(t)}[Ψ]`. -/
theorem t2oc_trail_factor_ev (β : ℝ) (J : Sym2 V → ℝ) (Y : Finset V) (u : V) (A : Finset V)
    (n₀ : ↥G.edgeFinset → ℕ) (Ψ : (↥G.edgeFinset → ℕ) → Prop) :
    ∑' n : ↥G.edgeFinset → ℕ, singleW G β J A n *
        (if t2osTrail G Y u n = t2osTrail G Y u n₀ ∧
            Ψ (t2ocRest G (t2osTrail G Y u n₀) n) then 1 else 0) =
      t2osTrailWeight G β J (t2osTrail G Y u n₀) *
        ∑' r : ↥G.edgeFinset → ℕ, singleW G β (t2ocCoup G J (t2osTrail G Y u n₀))
          (pairSrc u (t2osTrail G Y u n₀).cur ∆ A) r * (if Ψ r then 1 else 0) := by
  set t := t2osTrail G Y u n₀
  set H : Sym2 V → Prop := fun z => z ∈ t2osExplSym G t
  set f : (↥G.edgeFinset → ℕ) → ℝ := fun p => weight G β (t2osCoupOn H J) (ofEdgeFun G p) *
    (if ∀ e ∈ t.expl, (Odd (p e) ↔ e ∈ t.used) then 1 else 0)
  set g : (↥G.edgeFinset → ℕ) → ℝ := fun r =>
    singleW G β (t2osCoupOn (fun z => ¬ H z) J) (pairSrc u t.cur ∆ A) r *
      (if Ψ r then 1 else 0)
  set F : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun q => f q.1 * g q.2
  set ι : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) :=
    fun m => (t2osRes G H m, t2osRes G (fun z => ¬ H z) m)
  have hinj : Function.Injective ι := by
    intro a b h
    simp only [ι, Prod.mk.injEq] at h
    have ea := t2osRes_add_compl G H a
    rw [h.1, h.2, t2osRes_add_compl] at ea
    exact ea.symm
  have hcomp : (fun n => singleW G β J A n *
      (if t2osTrail G Y u n = t ∧ Ψ (t2ocRest G t n) then (1 : ℝ) else 0)) = F ∘ ι := by
    funext n
    have hpt := t2oc_factor_pt G β J Y u A n₀ (t2osRes G H n) (t2osRes G (fun z => ¬ H z) n)
    rw [t2osRes_add_compl] at hpt
    have hand : (if t2osTrail G Y u n = t ∧ Ψ (t2ocRest G t n) then (1 : ℝ) else 0) =
        (if t2osTrail G Y u n = t then 1 else 0) * (if Ψ (t2ocRest G t n) then 1 else 0) := by
      split_ifs <;> simp_all
    rw [hand]
    simp only [Function.comp_apply, F, f, g, ι, singleW]
    have hR : t2ocRest G t n = t2osRes G (fun z => ¬ H z) n := rfl
    rw [hR]
    have key : (if Sharpness.sources G (ofEdgeFun G n) = A then
        weight G β J (ofEdgeFun G n) else 0) * (if t2osTrail G Y u n = t then (1 : ℝ) else 0) =
        weight G β (t2osCoupOn H J) (ofEdgeFun G (t2osRes G H n)) *
          weight G β (t2osCoupOn (fun z => ¬ H z) J)
            (ofEdgeFun G (t2osRes G (fun z => ¬ H z) n)) *
          (if Sharpness.sources G (ofEdgeFun G n) = A then 1 else 0) *
          (if t2osTrail G Y u n = t then 1 else 0) := by
      rw [← t2os_weight_split G β J H n]
      split_ifs <;> ring
    rw [← mul_assoc, key, hpt]
    exact mul_assoc _ _ _
  have hsupp : Function.support F ⊆ Set.range ι := by
    intro q hq
    rw [Function.mem_support] at hq
    simp only [F, f, g, singleW] at hq
    have h1 : weight G β (t2osCoupOn H J) (ofEdgeFun G q.1) ≠ 0 := by
      intro h0; apply hq; simp [h0]
    have h2 : weight G β (t2osCoupOn (fun z => ¬ H z) J) (ofEdgeFun G q.2) ≠ 0 := by
      intro h0; apply hq; simp [h0]
    obtain ⟨r1, r2⟩ := t2oc_res_eq_of_split G (t2osRes_eq_of_weight_ne_zero G β J H h1)
      (t2osRes_eq_of_weight_ne_zero G β J (fun z => ¬ H z) h2)
    exact ⟨fun e => q.1 e + q.2 e, by simp only [ι, r1, r2]⟩
  have hf : Summable fun p => ‖f p‖ := by
    refine (summable_norm_weight_ofEdgeFun G β (t2osCoupOn H J)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    simp only [f, norm_mul]
    have : ‖(if ∀ e ∈ t.expl, (Odd (p e) ↔ e ∈ t.used) then (1 : ℝ) else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  have hg : Summable fun r => ‖g r‖ := by
    refine (summable_norm_currentSum_summand G β (t2osCoupOn (fun z => ¬ H z) J)
      (pairSrc u t.cur ∆ A)).of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
    simp only [g, norm_mul]
    have : ‖(if Ψ r then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  rw [hcomp]
  change ∑' n, F (ι n) = _
  rw [hinj.tsum_eq hsupp, t2osTrailWeight]
  exact (tsum_mul_tsum_of_summable_norm hf hg).symm

/-- **Decomposition over a finite set of values.** A norm-summable sum splits over the values of
any map `T` into a finite type. -/
lemma t2oc_tsum_split {α ι : Type*} [Fintype ι] [DecidableEq ι] {f : α → ℝ}
    (hf : Summable fun n => ‖f n‖) (T : α → ι) :
    ∑' n, f n = ∑ s : ι, ∑' n, f n * (if T n = s then 1 else 0) := by
  have hpt : ∀ n, f n = ∑ s : ι, f n * (if T n = s then 1 else 0) := fun n => by
    rw [Finset.sum_eq_single (T n)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [tsum_congr hpt]
  refine Summable.tsum_finsetSum fun s _ => ?_
  refine Summable.of_norm_bounded hf fun n => ?_
  rw [norm_mul]
  have : ‖(if T n = s then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))

/-- The trail weight is nonnegative for ferromagnetic couplings. -/
lemma t2oc_trailWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (t : T2osTrailState G) : 0 ≤ t2osTrailWeight G β J t := by
  unfold t2osTrailWeight
  refine tsum_nonneg fun p => mul_nonneg (weight_nonneg G β _ hβ (fun e => ?_) _) ?_
  · unfold t2osCoupOn; split_ifs
    · exact hJ e
    · exact le_rfl
  · split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma t2oc_coupOn_nonneg {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) (H : Sym2 V → Prop) (e : Sym2 V) :
    0 ≤ t2osCoupOn H J e := by
  classical
  unfold t2osCoupOn; split_ifs
  · exact hJ e
  · exact le_rfl

open Classical in
/-- **Griffiths II for an edge restriction:** `⟨σ_A⟩_{J|H} ≤ ⟨σ_A⟩_J`. -/
lemma t2oc_expectationJ_coupOn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (H : Sym2 V → Prop) (A : Finset V) :
    expectationJ G β (t2osCoupOn H J) A ≤ expectationJ G β J A := by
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
  rw [hbridge H (t2osCoupOn H J) (fun f _ => rfl), hbridge (fun _ => True) J (fun f _ => by simp)]
  refine griffiths_mono (G.edgeFinset.filter H)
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

/-- `Z(A) = Z(∅) ⟨σ_A⟩`. -/
lemma t2oc_currentSum_eq (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) :
    currentSum G β J A = currentSum G β J ∅ * expectationJ G β J A := by
  rw [current_representation]
  field_simp [(currentSum_empty_pos G β J).ne']

open Classical in
/-- Dropping the event: a two-coupling event sum is at most the product of the partition
functions. -/
lemma t2oc_twoCoup_le {β : ℝ} (hβ : 0 ≤ β) {J₁ J₂ : Sym2 V → ℝ}
    (hJ₁ : ∀ e, 0 ≤ J₁ e) (hJ₂ : ∀ e, 0 ≤ J₂ e) (A B : Finset V)
    (Q : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    t2osTwoCoupSum G β J₁ J₂ A B Q ≤ currentSum G β J₁ A * currentSum G β J₂ B := by
  have h1 : Summable fun m => ‖singleW G β J₁ A m‖ := summable_norm_currentSum_summand G β J₁ A
  have h2 : Summable fun m => ‖singleW G β J₂ B m‖ := summable_norm_currentSum_summand G β J₂ B
  have hprod : Summable fun p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      singleW G β J₁ A p.1 * singleW G β J₂ B p.2 :=
    Summable.mul_of_nonneg h1.of_norm h2.of_norm (t2os_singleW_nonneg G hβ hJ₁ _)
      (t2os_singleW_nonneg G hβ hJ₂ _)
  change _ ≤ (∑' m, singleW G β J₁ A m) * ∑' m, singleW G β J₂ B m
  rw [Summable.tsum_mul_tsum h1.of_norm h2.of_norm hprod]
  unfold t2osTwoCoupSum
  refine Summable.tsum_le_tsum (fun p => ?_) ?_ hprod
  · have h0 := mul_nonneg (t2os_singleW_nonneg G hβ hJ₁ A p.1)
      (t2os_singleW_nonneg G hβ hJ₂ B p.2)
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact h0
  · refine hprod.of_nonneg_of_le (fun p => ?_) fun p => ?_
    · exact mul_nonneg (mul_nonneg (t2os_singleW_nonneg G hβ hJ₁ A p.1)
        (t2os_singleW_nonneg G hβ hJ₂ B p.2)) (by split_ifs <;> norm_num)
    · have h0 := mul_nonneg (t2os_singleW_nonneg G hβ hJ₁ A p.1)
        (t2os_singleW_nonneg G hβ hJ₂ B p.2)
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]; exact h0

open Classical in
/-- **One-current connection bound (the core of Lemma 1.3).** For a current with sources
`{a, y}`, `Z^{ay}[a ↔ b] ≤ Z(∅) ⟨σ_a σ_b⟩ ⟨σ_b σ_y⟩`: add a sourceless current, switch on
`a ↔ b` and drop the event. -/
theorem t2oc_single_conn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (a y b : V) :
    ∑' r, singleW G β J (pairSrc a y) r *
        (if CurrentConnected G (ofEdgeFun G r) a b then 1 else 0) ≤
      currentSum G β J ∅ * (twoPt G β J a b * twoPt G β J b y) := by
  set Z0 := currentSum G β J ∅
  have hZ0 : 0 < Z0 := currentSum_empty_pos G β J
  set L := ∑' r, singleW G β J (pairSrc a y) r *
    (if CurrentConnected G (ofEdgeFun G r) a b then (1 : ℝ) else 0)
  have hLs : Summable fun r => ‖singleW G β J (pairSrc a y) r *
      (if CurrentConnected G (ofEdgeFun G r) a b then (1 : ℝ) else 0)‖ := by
    refine (summable_norm_currentSum_summand G β J (pairSrc a y)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun r => ?_
    rw [norm_mul]
    have : ‖(if CurrentConnected G (ofEdgeFun G r) a b then (1 : ℝ) else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  have h0s : Summable fun r => ‖singleW G β J ∅ r‖ := summable_norm_currentSum_summand G β J ∅
  -- `L · Z0` is the double sum with the connection in the first current
  have hLZ : L * Z0 = ∑' p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
      singleW G β J (pairSrc a y) p.1 * singleW G β J ∅ p.2 *
        (if CurrentConnected G (ofEdgeFun G p.1) a b then 1 else 0) := by
    change L * ∑' r, singleW G β J ∅ r = _
    rw [tsum_mul_tsum_of_summable_norm hLs h0s]
    exact tsum_congr fun p => by ring
  have hT : (fun _ : Sym2 V => True) = fun _ => True := rfl
  have hres : ∀ m : ↥G.edgeFinset → ℕ, t2osRes G (fun _ => True) m = m := fun m => by
    funext e; simp [t2osRes]
  have hle : L * Z0 ≤ t2osTwoCoupSum G β J J (pairSrc a y) ∅
      (t2osHEvent G (fun _ => True) (fun _ _ _ => True) a b) := by
    rw [hLZ]
    unfold t2osTwoCoupSum
    refine Summable.tsum_le_tsum (fun p => ?_) ?_ ?_
    · have h0 := mul_nonneg (t2os_singleW_nonneg G hβ hJ (pairSrc a y) p.1)
        (t2os_singleW_nonneg G hβ hJ ∅ p.2)
      refine mul_le_mul_of_nonneg_left ?_ h0
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        refine ⟨trivial, ?_⟩
        simp only [hres]
        exact currentConnected_mono G (fun e => by unfold t2osSum; omega) h1
      · norm_num
      · exact le_rfl
    · exact (summable_mul_of_summable_norm hLs h0s).congr fun p => by ring
    · have hb := Summable.mul_of_nonneg (summable_norm_currentSum_summand G β J (pairSrc a y))
        h0s (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      refine Summable.of_norm_bounded hb fun p => ?_
      rw [norm_mul, norm_mul]
      have hi : ‖(if t2osHEvent G (fun _ => True) (fun _ _ _ => True) a b p.1 p.2 then (1 : ℝ)
          else 0)‖ ≤ 1 := by split_ifs <;> simp
      calc _ ≤ ‖singleW G β J (pairSrc a y) p.1‖ * ‖singleW G β J ∅ p.2‖ * 1 :=
            mul_le_mul_of_nonneg_left hi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by rw [mul_one]; rfl
  rw [t2os_twoCoup_switch G β J J (fun _ => True) (fun _ _ => rfl)] at hle
  have hsrc1 : pairSrc a y ∆ pairSrc a b = pairSrc y b := pairSrc_symmDiff_pairSrc a y b
  have hsrc2 : (∅ : Finset V) ∆ pairSrc a b = pairSrc a b := by simp
  rw [hsrc1, hsrc2] at hle
  have hdrop := t2oc_twoCoup_le G hβ hJ hJ (pairSrc y b) (pairSrc a b)
    (t2osHEvent G (fun _ => True) (fun _ _ _ => True) a b)
  rw [t2oc_currentSum_eq G β J (pairSrc y b), t2oc_currentSum_eq G β J (pairSrc a b)] at hdrop
  have hfin : L * Z0 ≤ Z0 * (twoPt G β J a b * twoPt G β J b y) * Z0 := by
    have hyb : expectationJ G β J (pairSrc y b) = twoPt G β J b y := by
      unfold twoPt; rw [pairSrc_comm]
    have hab : expectationJ G β J (pairSrc a b) = twoPt G β J a b := rfl
    rw [hyb, hab] at hdrop
    nlinarith [hle, hdrop]
  exact le_of_mul_le_mul_right hfin hZ0

lemma t2oc_summable_ind (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V)
    (P : (↥G.edgeFinset → ℕ) → Prop) [DecidablePred P] :
    Summable fun n => ‖singleW G β J A n * (if P n then (1 : ℝ) else 0)‖ := by
  refine (summable_norm_currentSum_summand G β J A).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun r => ?_
  rw [norm_mul]
  have : ‖(if P r then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))

lemma t2oc_summable_nn (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) :
    Summable fun m => ‖‖singleW G β J A m‖‖ :=
  (summable_norm_currentSum_summand G β J A).congr fun m => by rw [norm_norm]; rfl

lemma t2oc_currentSum_eq_tsum (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) :
    currentSum G β J A = ∑' n, singleW G β J A n := rfl

open Classical in
/-- **Lemma 1.3 (return bound, first-hit form).** Stop the exploration of a `{u, y}`-current
at a target set `Y`. The weight of "the stopped trail ends at `a` and `a ↔ b` in the rest" is at
most `Z(∅) G(u, a) G(a, b) G(b, y)`. -/
theorem t2oc_return_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (Y : Finset V) (u y a b : V) :
    ∑' n, singleW G β J (pairSrc u y) n *
        (if (t2osTrail G Y u n).cur = a ∧
          CurrentConnected G (ofEdgeFun G (t2ocRest G (t2osTrail G Y u n) n)) a b then 1 else 0) ≤
      currentSum G β J ∅ * (twoPt G β J u a * (twoPt G β J a b * twoPt G β J b y)) := by
  set T := t2osTrail G Y u
  have hJE : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  set GG := twoPt G β J a b * twoPt G β J b y
  have hGG : 0 ≤ GG := mul_nonneg (twoPt_nonneg_of_ferro G hβ hJE a b)
    (twoPt_nonneg_of_ferro G hβ hJE b y)
  set M : T2osTrailState G → ℝ := fun s =>
    ∑' n, singleW G β J (pairSrc u a) n * (if T n = s then 1 else 0)
  have key : ∀ s : T2osTrailState G,
      ∑' n, singleW G β J (pairSrc u y) n *
          (if (T n).cur = a ∧ CurrentConnected G (ofEdgeFun G (t2ocRest G (T n) n)) a b
            then (1 : ℝ) else 0) * (if T n = s then 1 else 0) ≤ GG * M s := by
    intro s
    by_cases hs : ∃ n₀, T n₀ = s ∧ s.cur = a
    · obtain ⟨n₀, rfl, hcur⟩ := hs
      have hcongr : ∀ n, singleW G β J (pairSrc u y) n *
          (if (T n).cur = a ∧ CurrentConnected G (ofEdgeFun G (t2ocRest G (T n) n)) a b
            then (1 : ℝ) else 0) * (if T n = T n₀ then 1 else 0) =
          singleW G β J (pairSrc u y) n * (if T n = T n₀ ∧
            CurrentConnected G (ofEdgeFun G (t2ocRest G (T n₀) n)) a b then 1 else 0) := by
        intro n
        by_cases h : T n = T n₀
        · rw [h]; simp [hcur]
        · simp [h]
      rw [tsum_congr hcongr, t2oc_trail_factor_ev G β J Y u (pairSrc u y) n₀
        (fun r => CurrentConnected G (ofEdgeFun G r) a b), hcur,
        pairSrc_symmDiff_pairSrc]
      have hM : M (T n₀) = t2osTrailWeight G β J (T n₀) *
          currentSum G β (t2ocCoup G J (T n₀)) ∅ := by
        simp only [M]
        rw [t2os_trail_factor_gen G β J Y u (pairSrc u a) n₀, hcur, symmDiff_self]
        rfl
      rw [hM]
      have hJ' : ∀ e, 0 ≤ t2ocCoup G J (T n₀) e := t2oc_coupOn_nonneg hJ _
      have hJ'E : ∀ e ∈ G.edgeFinset, 0 ≤ t2ocCoup G J (T n₀) e := fun e _ => hJ' e
      have hc := t2oc_single_conn_le G hβ hJ' a y b
      have hg1 : twoPt G β (t2ocCoup G J (T n₀)) a b ≤ twoPt G β J a b :=
        t2oc_expectationJ_coupOn_le G hβ hJE _ _
      have hg2 : twoPt G β (t2ocCoup G J (T n₀)) b y ≤ twoPt G β J b y :=
        t2oc_expectationJ_coupOn_le G hβ hJE _ _
      have hZ' := (currentSum_empty_pos G β (t2ocCoup G J (T n₀))).le
      have hw := t2oc_trailWeight_nonneg G hβ hJ (T n₀)
      have hprod : twoPt G β (t2ocCoup G J (T n₀)) a b * twoPt G β (t2ocCoup G J (T n₀)) b y ≤
          GG := mul_le_mul hg1 hg2 (twoPt_nonneg_of_ferro G hβ hJ'E b y)
            (twoPt_nonneg_of_ferro G hβ hJE a b)
      calc _ ≤ t2osTrailWeight G β J (T n₀) * (currentSum G β (t2ocCoup G J (T n₀)) ∅ *
            (twoPt G β (t2ocCoup G J (T n₀)) a b * twoPt G β (t2ocCoup G J (T n₀)) b y)) :=
            mul_le_mul_of_nonneg_left hc hw
        _ ≤ t2osTrailWeight G β J (T n₀) * (currentSum G β (t2ocCoup G J (T n₀)) ∅ * GG) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hZ') hw
        _ = _ := by ring
    · have hzero : ∀ n, singleW G β J (pairSrc u y) n *
          (if (T n).cur = a ∧ CurrentConnected G (ofEdgeFun G (t2ocRest G (T n) n)) a b
            then (1 : ℝ) else 0) * (if T n = s then 1 else 0) = 0 := by
        intro n
        by_cases h : T n = s
        · have : ¬ ((T n).cur = a ∧
              CurrentConnected G (ofEdgeFun G (t2ocRest G (T n) n)) a b) :=
            fun h' => hs ⟨n, h, h ▸ h'.1⟩
          simp [this]
        · simp [h]
      rw [tsum_congr hzero, tsum_zero]
      exact mul_nonneg hGG (tsum_nonneg fun n => mul_nonneg
        (t2os_singleW_nonneg G hβ hJ _ n) (by split_ifs <;> norm_num))
  rw [t2oc_tsum_split (t2oc_summable_ind G β J (pairSrc u y) _) T]
  have hsum : ∑ s : T2osTrailState G, M s = currentSum G β J (pairSrc u a) := by
    rw [t2oc_currentSum_eq_tsum,
      t2oc_tsum_split (f := singleW G β J (pairSrc u a))
        (summable_norm_currentSum_summand G β J _) T]
  calc _ ≤ ∑ s : T2osTrailState G, GG * M s := Finset.sum_le_sum fun s _ => key s
    _ = GG * currentSum G β J (pairSrc u a) := by rw [← Finset.mul_sum, hsum]
    _ = _ := by rw [t2oc_currentSum_eq]; unfold GG twoPt; ring

open Classical in
/-- **Pointwise trail split.** `w_A(n) 1[T(n) = t] = f_t(n|E(t)) · w^{G \ E(t)}_{A'}(n|E(t)ᶜ)`. -/
lemma t2oc_single_split (β : ℝ) (J : Sym2 V → ℝ) (Y : Finset V) (u : V) (A : Finset V)
    (n₀ n : ↥G.edgeFinset → ℕ) :
    singleW G β J A n * (if t2osTrail G Y u n = t2osTrail G Y u n₀ then 1 else 0) =
      (weight G β (t2osCoupOn (fun z => z ∈ t2osExplSym G (t2osTrail G Y u n₀)) J)
          (ofEdgeFun G (t2osRes G (fun z => z ∈ t2osExplSym G (t2osTrail G Y u n₀)) n)) *
        (if ∀ e ∈ (t2osTrail G Y u n₀).expl,
            (Odd (t2osRes G (fun z => z ∈ t2osExplSym G (t2osTrail G Y u n₀)) n e) ↔
              e ∈ (t2osTrail G Y u n₀).used) then 1 else 0)) *
      singleW G β (t2ocCoup G J (t2osTrail G Y u n₀))
        (pairSrc u (t2osTrail G Y u n₀).cur ∆ A) (t2ocRest G (t2osTrail G Y u n₀) n) := by
  set t := t2osTrail G Y u n₀
  set H : Sym2 V → Prop := fun z => z ∈ t2osExplSym G t
  have hpt := t2oc_factor_pt G β J Y u A n₀ (t2osRes G H n) (t2osRes G (fun z => ¬ H z) n)
  rw [t2osRes_add_compl] at hpt
  have key : (if Sharpness.sources G (ofEdgeFun G n) = A then
      weight G β J (ofEdgeFun G n) else 0) * (if t2osTrail G Y u n = t then (1 : ℝ) else 0) =
      weight G β (t2osCoupOn H J) (ofEdgeFun G (t2osRes G H n)) *
        weight G β (t2osCoupOn (fun z => ¬ H z) J)
          (ofEdgeFun G (t2osRes G (fun z => ¬ H z) n)) *
        (if Sharpness.sources G (ofEdgeFun G n) = A then 1 else 0) *
        (if t2osTrail G Y u n = t then 1 else 0) := by
    rw [← t2os_weight_split G β J H n]
    split_ifs <;> ring
  unfold singleW
  rw [key, hpt]
  rfl

omit [DecidableEq V] in
/-- `n|H` does not see the rest restriction when `H` avoids the explored edges. -/
lemma t2oc_res_rest {H : Sym2 V → Prop} {t : T2osTrailState G}
    (hH : ∀ z, H z → ¬ z ∈ t2osExplSym G t) (m : ↥G.edgeFinset → ℕ) :
    t2osRes G H (t2ocRest G t m) = t2osRes G H m := by
  classical
  funext e
  unfold t2ocRest t2osRes
  by_cases h : H e.1
  · simp [h, hH _ h]
  · simp [h]

/-- Reorder `((p₁, r₁), (p₂, r₂))` as `((p₁, p₂), (r₁, r₂))`. -/
def t2ocReorder (E : Type*) : ((E × E) × (E × E)) ≃ ((E × E) × (E × E)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- **Two-trail factorization.** For trails `t₁ = T_{Y₁}(n₁)` and `t₂ = T_{Y₂}(n₂)` and an event
`Ψ` of the two rests, `Z^{A,B}[T(n) = t₁, T(n') = t₂, Ψ] = w(t₁) w(t₂) Z^{A₁', B₂'}_{J₁, J₂}[Ψ]`
with `Jᵢ` the coupling off `E(tᵢ)`. -/
theorem t2oc_pair_factor (β : ℝ) (J : Sym2 V → ℝ) (Y₁ Y₂ : Finset V) (u : V) (A B : Finset V)
    (n₁ n₂ : ↥G.edgeFinset → ℕ)
    (Ψ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    ∑' p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        singleW G β J A p.1 * singleW G β J B p.2 *
        (if t2osTrail G Y₁ u p.1 = t2osTrail G Y₁ u n₁ ∧
            t2osTrail G Y₂ u p.2 = t2osTrail G Y₂ u n₂ ∧
            Ψ (t2ocRest G (t2osTrail G Y₁ u n₁) p.1) (t2ocRest G (t2osTrail G Y₂ u n₂) p.2)
          then 1 else 0) =
      t2osTrailWeight G β J (t2osTrail G Y₁ u n₁) * t2osTrailWeight G β J (t2osTrail G Y₂ u n₂) *
        t2osTwoCoupSum G β (t2ocCoup G J (t2osTrail G Y₁ u n₁))
          (t2ocCoup G J (t2osTrail G Y₂ u n₂))
          (pairSrc u (t2osTrail G Y₁ u n₁).cur ∆ A) (pairSrc u (t2osTrail G Y₂ u n₂).cur ∆ B)
          Ψ := by
  set t₁ := t2osTrail G Y₁ u n₁
  set t₂ := t2osTrail G Y₂ u n₂
  set H₁ : Sym2 V → Prop := fun z => z ∈ t2osExplSym G t₁
  set H₂ : Sym2 V → Prop := fun z => z ∈ t2osExplSym G t₂
  set f₁ : (↥G.edgeFinset → ℕ) → ℝ := fun p => weight G β (t2osCoupOn H₁ J) (ofEdgeFun G p) *
    (if ∀ e ∈ t₁.expl, (Odd (p e) ↔ e ∈ t₁.used) then 1 else 0)
  set f₂ : (↥G.edgeFinset → ℕ) → ℝ := fun p => weight G β (t2osCoupOn H₂ J) (ofEdgeFun G p) *
    (if ∀ e ∈ t₂.expl, (Odd (p e) ↔ e ∈ t₂.used) then 1 else 0)
  set g : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun r =>
    singleW G β (t2ocCoup G J t₁) (pairSrc u t₁.cur ∆ A) r.1 *
      singleW G β (t2ocCoup G J t₂) (pairSrc u t₂.cur ∆ B) r.2 * (if Ψ r.1 r.2 then 1 else 0)
  set F₁ : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun p => f₁ p.1 * f₂ p.2
  set F : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) → ℝ := fun x => F₁ x.1 * g x.2
  set ι : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) →
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :=
    fun p => ((t2osRes G H₁ p.1, t2osRes G H₂ p.2), (t2ocRest G t₁ p.1, t2ocRest G t₂ p.2))
  have hinj : Function.Injective ι := by
    intro a b h
    simp only [ι, Prod.mk.injEq] at h
    have e1 := t2osRes_add_compl G H₁ a.1
    have e2 := t2osRes_add_compl G H₂ a.2
    have h3 : t2osRes G (fun z => ¬ H₁ z) a.1 = t2osRes G (fun z => ¬ H₁ z) b.1 := h.2.1
    have h4 : t2osRes G (fun z => ¬ H₂ z) a.2 = t2osRes G (fun z => ¬ H₂ z) b.2 := h.2.2
    rw [h.1.1, h3, t2osRes_add_compl] at e1
    rw [h.1.2, h4, t2osRes_add_compl] at e2
    exact Prod.ext e1.symm e2.symm
  have hcomp : (fun p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      singleW G β J A p.1 * singleW G β J B p.2 *
        (if t2osTrail G Y₁ u p.1 = t₁ ∧ t2osTrail G Y₂ u p.2 = t₂ ∧
            Ψ (t2ocRest G t₁ p.1) (t2ocRest G t₂ p.2) then (1 : ℝ) else 0)) = F ∘ ι := by
    funext p
    have s1 := t2oc_single_split G β J Y₁ u A n₁ p.1
    have s2 := t2oc_single_split G β J Y₂ u B n₂ p.2
    have hand : (if t2osTrail G Y₁ u p.1 = t₁ ∧ t2osTrail G Y₂ u p.2 = t₂ ∧
        Ψ (t2ocRest G t₁ p.1) (t2ocRest G t₂ p.2) then (1 : ℝ) else 0) =
        (if t2osTrail G Y₁ u p.1 = t₁ then 1 else 0) *
          (if t2osTrail G Y₂ u p.2 = t₂ then 1 else 0) *
          (if Ψ (t2ocRest G t₁ p.1) (t2ocRest G t₂ p.2) then 1 else 0) := by
      split_ifs <;> simp_all
    rw [hand]
    calc _ = (singleW G β J A p.1 * (if t2osTrail G Y₁ u p.1 = t₁ then 1 else 0)) *
          (singleW G β J B p.2 * (if t2osTrail G Y₂ u p.2 = t₂ then 1 else 0)) *
          (if Ψ (t2ocRest G t₁ p.1) (t2ocRest G t₂ p.2) then 1 else 0) := by ring
      _ = _ := by
        rw [s1, s2]
        simp only [Function.comp_apply, F, F₁, f₁, f₂, g, ι]
        ring
  have hsupp : Function.support F ⊆ Set.range ι := by
    intro x hx
    rw [Function.mem_support] at hx
    have h1 : F₁ x.1 ≠ 0 := left_ne_zero_of_mul hx
    have h2 : g x.2 ≠ 0 := right_ne_zero_of_mul hx
    have a1 : weight G β (t2osCoupOn H₁ J) (ofEdgeFun G x.1.1) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul h1)
    have a2 : weight G β (t2osCoupOn H₂ J) (ofEdgeFun G x.1.2) ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul h1)
    have c1 := left_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have c2 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have b1 : weight G β (t2osCoupOn (fun z => ¬ H₁ z) J) (ofEdgeFun G x.2.1) ≠ 0 := by
      intro h0; apply c1; unfold singleW; split_ifs
      · exact h0
      · rfl
    have b2 : weight G β (t2osCoupOn (fun z => ¬ H₂ z) J) (ofEdgeFun G x.2.2) ≠ 0 := by
      intro h0; apply c2; unfold singleW; split_ifs
      · exact h0
      · rfl
    obtain ⟨r1, r2⟩ := t2oc_res_eq_of_split G (t2osRes_eq_of_weight_ne_zero G β J H₁ a1)
      (t2osRes_eq_of_weight_ne_zero G β J (fun z => ¬ H₁ z) b1)
    obtain ⟨r3, r4⟩ := t2oc_res_eq_of_split G (t2osRes_eq_of_weight_ne_zero G β J H₂ a2)
      (t2osRes_eq_of_weight_ne_zero G β J (fun z => ¬ H₂ z) b2)
    refine ⟨(fun e => x.1.1 e + x.2.1 e, fun e => x.1.2 e + x.2.2 e), ?_⟩
    simp only [ι, t2ocRest]
    rw [r1, r2, r3, r4]
  have hf₁ : Summable fun p => ‖f₁ p‖ := by
    refine (summable_norm_weight_ofEdgeFun G β (t2osCoupOn H₁ J)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    simp only [f₁, norm_mul]
    have : ‖(if ∀ e ∈ t₁.expl, (Odd (p e) ↔ e ∈ t₁.used) then (1 : ℝ) else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  have hf₂ : Summable fun p => ‖f₂ p‖ := by
    refine (summable_norm_weight_ofEdgeFun G β (t2osCoupOn H₂ J)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    simp only [f₂, norm_mul]
    have : ‖(if ∀ e ∈ t₂.expl, (Odd (p e) ↔ e ∈ t₂.used) then (1 : ℝ) else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  have hF₁ : Summable fun p => ‖F₁ p‖ := by
    have := summable_mul_of_summable_norm (f := fun p => ‖f₁ p‖) (g := fun p => ‖f₂ p‖)
      (by simpa using hf₁) (by simpa using hf₂)
    exact this.congr fun p => by simp [F₁, norm_mul]
  have hg : Summable fun r => ‖g r‖ := by
    have hb := summable_mul_of_summable_norm
      (f := fun m => ‖singleW G β (t2ocCoup G J t₁) (pairSrc u t₁.cur ∆ A) m‖)
      (g := fun m => ‖singleW G β (t2ocCoup G J t₂) (pairSrc u t₂.cur ∆ B) m‖)
      (t2oc_summable_nn G β (t2ocCoup G J t₁) _)
      (t2oc_summable_nn G β (t2ocCoup G J t₂) _)
    refine hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
    simp only [g, norm_mul]
    have : ‖(if Ψ r.1 r.2 then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (mul_one _))
  rw [hcomp]
  change ∑' p, F (ι p) = _
  rw [hinj.tsum_eq hsupp, ← tsum_mul_tsum_of_summable_norm hF₁ hg]
  have hw : ∑' p, F₁ p = t2osTrailWeight G β J t₁ * t2osTrailWeight G β J t₂ := by
    rw [t2osTrailWeight, t2osTrailWeight, tsum_mul_tsum_of_summable_norm hf₁ hf₂]
  rw [hw]
  rfl

open Classical in
/-- The common rest edges of two trails: explored by neither. -/
def t2ocH (t₁ t₂ : T2osTrailState G) (z : Sym2 V) : Prop :=
  ¬ z ∈ t2osExplSym G t₁ ∧ ¬ z ∈ t2osExplSym G t₂

open Classical in
/-- The trail-sum `M(s) = Σ_{T(n) = s} w_A(n)` equals `w(s) Z(∅)_{G \ E(s)}` when the trail ends at
the second source. -/
lemma t2oc_M_eq (β : ℝ) (J : Sym2 V → ℝ) (Y : Finset V) (u z : V) (n₀ : ↥G.edgeFinset → ℕ)
    (hcur : (t2osTrail G Y u n₀).cur = z) :
    ∑' n, singleW G β J (pairSrc u z) n *
        (if t2osTrail G Y u n = t2osTrail G Y u n₀ then 1 else 0) =
      t2osTrailWeight G β J (t2osTrail G Y u n₀) *
        currentSum G β (t2ocCoup G J (t2osTrail G Y u n₀)) ∅ := by
  rw [t2os_trail_factor_gen G β J Y u (pairSrc u z) n₀, hcur, symmDiff_self]
  rfl

open Classical in
/-- **The rest crossing bound (Lemmas 1.2 and 1.4 with Griffiths).** Let `t₁, t₂` be the trails of
`n` toward `y` and of `n'` toward `x`. The weight of `c ↔ q` in `(n + n')` restricted to the edges
explored by neither trail is at most `Z^{uy} Z^{ux} G(c, q)²`. -/
theorem t2oc_rest_conn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (u y x c q : V) :
    ∑' p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        singleW G β J (pairSrc u y) p.1 * singleW G β J (pairSrc u x) p.2 *
        (if CurrentConnected G (t2osSum G
            (t2osRes G (t2ocH G (t2osTrail G {y} u p.1) (t2osTrail G {x} u p.2)) p.1)
            (t2osRes G (t2ocH G (t2osTrail G {y} u p.1) (t2osTrail G {x} u p.2)) p.2)) c q
          then 1 else 0) ≤
      currentSum G β J (pairSrc u y) * currentSum G β J (pairSrc u x) * twoPt G β J c q ^ 2 := by
  set T₁ := t2osTrail G {y} u
  set T₂ := t2osTrail G {x} u
  have hJE : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  set G2 := twoPt G β J c q ^ 2
  have hG2 : 0 ≤ G2 := sq_nonneg _
  set M₁ : T2osTrailState G → ℝ := fun s =>
    ∑' n, singleW G β J (pairSrc u y) n * (if T₁ n = s then 1 else 0)
  set M₂ : T2osTrailState G → ℝ := fun s =>
    ∑' n, singleW G β J (pairSrc u x) n * (if T₂ n = s then 1 else 0)
  have hM₁ : ∀ s, 0 ≤ M₁ s := fun s => tsum_nonneg fun n => mul_nonneg
    (t2os_singleW_nonneg G hβ hJ _ n) (by split_ifs <;> norm_num)
  have hM₂ : ∀ s, 0 ≤ M₂ s := fun s => tsum_nonneg fun n => mul_nonneg
    (t2os_singleW_nonneg G hβ hJ _ n) (by split_ifs <;> norm_num)
  set f : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun p =>
    singleW G β J (pairSrc u y) p.1 * singleW G β J (pairSrc u x) p.2 *
      (if CurrentConnected G (t2osSum G (t2osRes G (t2ocH G (T₁ p.1) (T₂ p.2)) p.1)
          (t2osRes G (t2ocH G (T₁ p.1) (T₂ p.2)) p.2)) c q then 1 else 0)
  have hfs : Summable fun p => ‖f p‖ := by
    have hb := summable_mul_of_summable_norm
      (f := fun m => ‖singleW G β J (pairSrc u y) m‖)
      (g := fun m => ‖singleW G β J (pairSrc u x) m‖)
      (t2oc_summable_nn G β J _)
      (t2oc_summable_nn G β J _)
    refine hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
    simp only [f, norm_mul]
    have : ‖(if CurrentConnected G (t2osSum G (t2osRes G (t2ocH G (T₁ r.1) (T₂ r.2)) r.1)
          (t2osRes G (t2ocH G (T₁ r.1) (T₂ r.2)) r.2)) c q then (1 : ℝ) else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (mul_one _))
  have key : ∀ s : T2osTrailState G × T2osTrailState G,
      ∑' p, f p * (if (T₁ p.1, T₂ p.2) = s then 1 else 0) ≤ M₁ s.1 * M₂ s.2 * G2 := by
    rintro ⟨s₁, s₂⟩
    by_cases hs : (∃ n₁, T₁ n₁ = s₁ ∧ Sharpness.sources G (ofEdgeFun G n₁) = pairSrc u y) ∧
        ∃ n₂, T₂ n₂ = s₂ ∧ Sharpness.sources G (ofEdgeFun G n₂) = pairSrc u x
    · obtain ⟨⟨n₁, rfl, hn₁⟩, ⟨n₂, rfl, hn₂⟩⟩ := hs
      have hc₁ : (T₁ n₁).cur = y :=
        Finset.mem_singleton.1 (t2osTrail_cur G (Finset.mem_singleton_self y) hn₁)
      have hc₂ : (T₂ n₂).cur = x :=
        Finset.mem_singleton.1 (t2osTrail_cur G (Finset.mem_singleton_self x) hn₂)
      set H := t2ocH G (T₁ n₁) (T₂ n₂)
      have hH₁ : ∀ z, H z → ¬ z ∈ t2osExplSym G (T₁ n₁) := fun z h => h.1
      have hH₂ : ∀ z, H z → ¬ z ∈ t2osExplSym G (T₂ n₂) := fun z h => h.2
      have hcongr : ∀ p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
          f p * (if (T₁ p.1, T₂ p.2) = (T₁ n₁, T₂ n₂) then 1 else 0) =
          singleW G β J (pairSrc u y) p.1 * singleW G β J (pairSrc u x) p.2 *
            (if T₁ p.1 = T₁ n₁ ∧ T₂ p.2 = T₂ n₂ ∧
              t2osHEvent G H (fun _ _ _ => True) c q (t2ocRest G (T₁ n₁) p.1)
                (t2ocRest G (T₂ n₂) p.2) then 1 else 0) := by
        intro p
        simp only [f, Prod.mk.injEq]
        by_cases h : T₁ p.1 = T₁ n₁ ∧ T₂ p.2 = T₂ n₂
        · rw [h.1, h.2]
          have e1 := t2oc_res_rest G hH₁ p.1
          have e2 := t2oc_res_rest G hH₂ p.2
          simp only [t2osHEvent, e1, e2, true_and, and_self, ite_true, mul_one]
          rfl
        · have : ¬ (T₁ p.1 = T₁ n₁ ∧ T₂ p.2 = T₂ n₂ ∧
              t2osHEvent G H (fun _ _ _ => True) c q (t2ocRest G (T₁ n₁) p.1)
                (t2ocRest G (T₂ n₂) p.2)) := fun h' => h ⟨h'.1, h'.2.1⟩
          rw [ite_eq_right h, ite_eq_right this]; ring
      rw [tsum_congr hcongr, t2oc_pair_factor G β J {y} {x} u (pairSrc u y) (pairSrc u x) n₁ n₂,
        hc₁, hc₂, symmDiff_self, symmDiff_self]
      have hJ₁ : ∀ e, 0 ≤ t2ocCoup G J (T₁ n₁) e := t2oc_coupOn_nonneg hJ _
      have hJ₂ : ∀ e, 0 ≤ t2ocCoup G J (T₂ n₂) e := t2oc_coupOn_nonneg hJ _
      have hagree : ∀ e, H e → t2ocCoup G J (T₁ n₁) e = t2ocCoup G J (T₂ n₂) e := by
        intro e he
        unfold t2ocCoup t2osCoupOn
        rw [ite_eq_left he.1, ite_eq_left he.2]
      have hconn := t2os_twoCoup_conn_le G hβ hJ₁ hJ₂ H hagree c q
      have hZ₁ := t2oc_currentSum_eq G β (t2ocCoup G J (T₁ n₁)) (pairSrc c q)
      have hZ₂ := t2oc_currentSum_eq G β (t2ocCoup G J (T₂ n₂)) (pairSrc c q)
      rw [← t2oc_currentSum_eq_tsum, ← t2oc_currentSum_eq_tsum, hZ₁, hZ₂] at hconn
      have g1 : expectationJ G β (t2ocCoup G J (T₁ n₁)) (pairSrc c q) ≤ twoPt G β J c q :=
        t2oc_expectationJ_coupOn_le G hβ hJE _ _
      have g2 : expectationJ G β (t2ocCoup G J (T₂ n₂)) (pairSrc c q) ≤ twoPt G β J c q :=
        t2oc_expectationJ_coupOn_le G hβ hJE _ _
      have g1' : 0 ≤ expectationJ G β (t2ocCoup G J (T₁ n₁)) (pairSrc c q) :=
        twoPt_nonneg_of_ferro G hβ (fun e _ => hJ₁ e) c q
      have g2' : 0 ≤ expectationJ G β (t2ocCoup G J (T₂ n₂)) (pairSrc c q) :=
        twoPt_nonneg_of_ferro G hβ (fun e _ => hJ₂ e) c q
      have z1 := (currentSum_empty_pos G β (t2ocCoup G J (T₁ n₁))).le
      have z2 := (currentSum_empty_pos G β (t2ocCoup G J (T₂ n₂))).le
      have w1 := t2oc_trailWeight_nonneg G hβ hJ (T₁ n₁)
      have w2 := t2oc_trailWeight_nonneg G hβ hJ (T₂ n₂)
      have eM₁ : M₁ (T₁ n₁) = t2osTrailWeight G β J (T₁ n₁) *
          currentSum G β (t2ocCoup G J (T₁ n₁)) ∅ := t2oc_M_eq G β J {y} u y n₁ hc₁
      have eM₂ : M₂ (T₂ n₂) = t2osTrailWeight G β J (T₂ n₂) *
          currentSum G β (t2ocCoup G J (T₂ n₂)) ∅ := t2oc_M_eq G β J {x} u x n₂ hc₂
      have hgg : expectationJ G β (t2ocCoup G J (T₁ n₁)) (pairSrc c q) *
          expectationJ G β (t2ocCoup G J (T₂ n₂)) (pairSrc c q) ≤ G2 := by
        simp only [G2, sq]; exact mul_le_mul g1 g2 g2' (twoPt_nonneg_of_ferro G hβ hJE c q)
      have hconn' : t2osTwoCoupSum G β (t2ocCoup G J (T₁ n₁)) (t2ocCoup G J (T₂ n₂)) ∅ ∅
          (t2osHEvent G H (fun _ _ _ => True) c q) ≤
          currentSum G β (t2ocCoup G J (T₁ n₁)) ∅ * currentSum G β (t2ocCoup G J (T₂ n₂)) ∅ *
            G2 := by
        refine hconn.trans ?_
        have := mul_le_mul_of_nonneg_left hgg (mul_nonneg z1 z2)
        nlinarith [this]
      have := mul_le_mul_of_nonneg_left hconn' (mul_nonneg w1 w2)
      calc _ ≤ _ := this
        _ = M₁ (T₁ n₁) * M₂ (T₂ n₂) * G2 := by rw [eM₁, eM₂]; ring
    · have hzero : ∀ p, f p * (if (T₁ p.1, T₂ p.2) = (s₁, s₂) then 1 else 0) = 0 := by
        intro p
        by_cases h : (T₁ p.1, T₂ p.2) = (s₁, s₂)
        · simp only [Prod.mk.injEq] at h
          have hsrc : ¬ (Sharpness.sources G (ofEdgeFun G p.1) = pairSrc u y ∧
              Sharpness.sources G (ofEdgeFun G p.2) = pairSrc u x) :=
            fun h' => hs ⟨⟨p.1, h.1, h'.1⟩, ⟨p.2, h.2, h'.2⟩⟩
          rcases not_and_or.1 hsrc with h1 | h1
          · simp [f, singleW, h1]
          · simp [f, singleW, h1]
        · simp [h]
      rw [tsum_congr hzero, tsum_zero]
      exact mul_nonneg (mul_nonneg (hM₁ _) (hM₂ _)) hG2
  rw [t2oc_tsum_split hfs (fun p => (T₁ p.1, T₂ p.2))]
  have hs₁ : ∑ s, M₁ s = currentSum G β J (pairSrc u y) := by
    rw [t2oc_currentSum_eq_tsum,
      t2oc_tsum_split (f := singleW G β J (pairSrc u y))
        (summable_norm_currentSum_summand G β J _) T₁]
  have hs₂ : ∑ s, M₂ s = currentSum G β J (pairSrc u x) := by
    rw [t2oc_currentSum_eq_tsum,
      t2oc_tsum_split (f := singleW G β J (pairSrc u x))
        (summable_norm_currentSum_summand G β J _) T₂]
  calc _ ≤ ∑ s : T2osTrailState G × T2osTrailState G, M₁ s.1 * M₂ s.2 * G2 :=
        Finset.sum_le_sum fun s _ => key s
    _ = (∑ s, M₁ s) * (∑ s, M₂ s) * G2 := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
    _ = _ := by rw [hs₁, hs₂]

/-! ### The exploration as a walk -/

lemma t2ocRun_expl_mono_le (Y : Finset V) (u : V) (n : ↥G.edgeFinset → ℕ) {i k : ℕ}
    (h : i ≤ k) : (t2osRun G Y u n i).expl ⊆ (t2osRun G Y u n k).expl := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (t2osRun_expl_mono G Y u n _)

open Classical in
/-- **One step of the walk:** the exploration stays, or moves along an unexplored edge carrying
odd current. -/
lemma t2ocRun_step (Y : Finset V) (u : V) (n : ↥G.edgeFinset → ℕ) (k : ℕ) :
    (t2osRun G Y u n (k + 1)).cur = (t2osRun G Y u n k).cur ∨
      ∃ e : ↥G.edgeFinset, e ∉ (t2osRun G Y u n k).expl ∧ Odd (n e) ∧
        e.1 = s((t2osRun G Y u n k).cur, (t2osRun G Y u n (k + 1)).cur) := by
  rw [t2osRun_succ]
  rcases t2osStep_cases G Y n (t2osRun G Y u n k) with h | ⟨e, -, hc, he, ⟨ho, h⟩ | ⟨-, h⟩⟩
  · left; rw [h]
  · right; rw [h]; exact ⟨e, he, ho, t2osOther_spec hc⟩
  · left; rw [h]

open Classical in
/-- **Explored edges are seen from the walk (Lemma 1.1):** every explored edge contains an earlier
position of the walk. -/
lemma t2ocRun_expl_vis (Y : Finset V) (u : V) (n : ↥G.edgeFinset → ℕ) (k : ℕ) :
    ∀ e ∈ (t2osRun G Y u n k).expl, ∃ i < k, (t2osRun G Y u n i).cur ∈ e.1 := by
  induction k with
  | zero => intro e he; simp [t2osRun] at he
  | succ k ih =>
    intro f hf
    rw [t2osRun_succ] at hf
    rcases t2osStep_cases G Y n (t2osRun G Y u n k) with h | ⟨e, -, hc, -, ⟨-, h⟩ | ⟨-, h⟩⟩ <;>
      rw [h] at hf
    · obtain ⟨i, hi, hc⟩ := ih f hf; exact ⟨i, by omega, hc⟩
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact ⟨k, by omega, hc⟩
      · obtain ⟨i, hi, hc⟩ := ih f hf; exact ⟨i, by omega, hc⟩
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact ⟨k, by omega, hc⟩
      · obtain ⟨i, hi, hc⟩ := ih f hf; exact ⟨i, by omega, hc⟩

/-- Runs toward `Y ⊆ Y'` agree until the walk meets `Y'`. -/
lemma t2ocRun_agree {Y Y' : Finset V} (hYY : Y ⊆ Y') (u : V) (n : ↥G.edgeFinset → ℕ) (k : ℕ)
    (h : ∀ i < k, (t2osRun G Y u n i).cur ∉ Y') : t2osRun G Y' u n k = t2osRun G Y u n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [t2osRun_succ, t2osRun_succ, ih fun i hi => h i (by omega)]
    have h1 : (t2osRun G Y u n k).cur ∉ Y' := h k (by omega)
    have h2 : (t2osRun G Y u n k).cur ∉ Y := fun hy => h1 (hYY hy)
    unfold t2osStep
    simp only [h1, h2, ↓reduceIte]

/-- After meeting its target the exploration is frozen. -/
lemma t2ocRun_frozen {Y : Finset V} (u : V) (n : ↥G.edgeFinset → ℕ) {k : ℕ}
    (h : (t2osRun G Y u n k).cur ∈ Y) (j : ℕ) : t2osRun G Y u n (k + j) = t2osRun G Y u n k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, t2osRun_succ, ih, t2osStep_of_cur_eq G n h]

/-- **The first-hit trail.** For a `{u, y}`-current with `y ∈ Y ⊆ Y'`, if the walk toward `Y`
meets `Y'`, the trail toward `Y'` is the walk at its first meeting time. -/
lemma t2ocTrail_firstHit {Y Y' : Finset V} (hYY : Y ⊆ Y') {u y : V} (hy : y ∈ Y)
    {n : ↥G.edgeFinset → ℕ} (hn : Sharpness.sources G (ofEdgeFun G n) = pairSrc u y)
    (hhit : ∃ k, (t2osRun G Y u n k).cur ∈ Y') :
    ∃ k₁, t2osTrail G Y' u n = t2osRun G Y u n k₁ ∧
      (∀ i < k₁, (t2osRun G Y u n i).cur ∉ Y') ∧ (t2osRun G Y u n k₁).cur ∈ Y' := by
  classical
  set k₁ := Nat.find hhit
  have hk₁ : (t2osRun G Y u n k₁).cur ∈ Y' := Nat.find_spec hhit
  have hmin : ∀ i < k₁, (t2osRun G Y u n i).cur ∉ Y' := fun i hi => Nat.find_min hhit hi
  refine ⟨k₁, ?_, hmin, hk₁⟩
  have hag := t2ocRun_agree G hYY u n k₁ hmin
  by_cases hle : k₁ ≤ Fintype.card ↥G.edgeFinset
  · unfold t2osTrail
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    rw [hj, t2ocRun_frozen G u n (hag ▸ hk₁), hag]
  · exfalso
    have hN := t2ocRun_agree G hYY u n (Fintype.card ↥G.edgeFinset)
      fun i hi => hmin i (by omega)
    have hc := t2osTrail_cur G (hYY hy) hn
    unfold t2osTrail at hc
    rw [hN] at hc
    exact hmin _ (by omega) hc

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A positive edge connects its endpoints. -/
lemma t2oc_conn_of_edge {m : Current V} {a b : V} (hadj : G.Adj a b) (hm : 1 ≤ m s(a, b)) :
    CurrentConnected G m a b :=
  SimpleGraph.Adj.reachable (G := currentSubgraph G m) ⟨hadj, hm⟩

omit [DecidableEq V] in
lemma t2oc_adj_of_edge (e : ↥G.edgeFinset) {a b : V} (he : e.1 = s(a, b)) : G.Adj a b := by
  have := e.2
  rw [he, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
  exact this

lemma t2oc_ofEdgeFun_apply (m : ↥G.edgeFinset → ℕ) (e : ↥G.edgeFinset) :
    ofEdgeFun G m e.1 = m e := by
  unfold ofEdgeFun; rw [dite_eq_left e.2]

open Classical in
/-- **After the first hit, the walk stays in the rest cluster of the hitting point:** every later
position is joined to it by the current off the explored edges at the hitting time. -/
lemma t2ocRun_conn_rest (Y : Finset V) (u : V) (n : ↥G.edgeFinset → ℕ) (k₁ : ℕ) :
    ∀ k, k₁ ≤ k → CurrentConnected G (ofEdgeFun G (t2ocRest G (t2osRun G Y u n k₁) n))
      (t2osRun G Y u n k₁).cur (t2osRun G Y u n k).cur := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact CurrentConnected.refl G _ _
  | succ k hk ih =>
    rcases t2ocRun_step G Y u n k with h | ⟨e, he, ho, hes⟩
    · rw [h]; exact ih
    · refine SimpleGraph.Reachable.trans ih (t2oc_conn_of_edge G (t2oc_adj_of_edge G e hes) ?_)
      rw [← hes, t2oc_ofEdgeFun_apply]
      have hne : e ∉ (t2osRun G Y u n k₁).expl := fun h => he (t2ocRun_expl_mono_le G Y u n hk h)
      unfold t2ocRest t2osRes
      rw [ite_eq_left (show ¬ (e.1 ∈ t2osExplSym G (t2osRun G Y u n k₁)) by
        rw [t2os_mem_explSym]; exact hne)]
      exact ho.pos

/-! ### The shell cluster along the walk -/

/-- **Inner-only cluster, forward (R-C3 §4).** Let `f` change by at most one along edges and let
`m ≥ n` on edges. If the walk of `n` is, at time `k`, in the shell `[lo, hi)` and on the shell
cluster `K` of `v` (current `m` restricted to the shell), `K` does not touch the outer sphere
`hi - 1`, and the walk later reaches height `≥ hi`, then it first goes below `lo`. -/
lemma t2oc_walk_exits_inward (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    {lo hi : ℕ} (m : Current V) (Y : Finset V) (u : V) (n : ↥G.edgeFinset → ℕ)
    (hmn : ∀ e : ↥G.edgeFinset, n e ≤ m e.1) (v : V) (k : ℕ)
    (hK : CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v
      (t2osRun G Y u n k).cur)
    (hlo : lo ≤ f (t2osRun G Y u n k).cur) (hhi : f (t2osRun G Y u n k).cur < hi)
    (hnot : ¬ ∃ b, f b + 1 = hi ∧
      CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v b)
    (hfin : ∃ K, k ≤ K ∧ hi ≤ f (t2osRun G Y u n K).cur) :
    ∃ k', k < k' ∧ f (t2osRun G Y u n k').cur < lo := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ j, CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m)
      v (t2osRun G Y u n (k + j)).cur ∧ f (t2osRun G Y u n (k + j)).cur < hi := by
    intro j
    induction j with
    | zero => exact ⟨hK, hhi⟩
    | succ j ih =>
      obtain ⟨ihK, ihh⟩ := ih
      have hlo' : lo ≤ f (t2osRun G Y u n (k + j)).cur := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact hlo
        · exact hcon _ (by omega)
      have hlo'' := hcon (k + (j + 1)) (by omega)
      rw [← add_assoc] at hlo'' ⊢
      rcases t2ocRun_step G Y u n (k + j) with h | ⟨e, -, ho, hes⟩
      · rw [h]; exact ⟨ihK, ihh⟩
      · have hadj := t2oc_adj_of_edge G e hes
        have hb := hf _ _ hadj
        by_cases hw : f (t2osRun G Y u n (k + j + 1)).cur < hi
        · refine ⟨SimpleGraph.Reachable.trans ihK (t2oc_conn_of_edge G hadj ?_), hw⟩
          unfold restrictCurrent
          rw [ite_eq_left (by
            intro x hx
            rcases Sym2.mem_iff.1 hx with rfl | rfl
            · exact ⟨hlo', ihh⟩
            · exact ⟨hlo'', hw⟩), ← hes]
          exact (ho.pos).trans_le (hmn e)
        · exact absurd ⟨_, by omega, ihK⟩ hnot
  obtain ⟨K, hkK, hK'⟩ := hfin
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkK
  have := (hall j).2
  omega

/-- **Outer-only cluster, backward (R-C3 §4).** If the walk starts below `lo`, is at time `k` in
the shell and on the shell cluster `K` of `v`, and `K` does not touch the inner sphere `lo`, then
the walk was at height `≥ hi` before time `k`. -/
lemma t2oc_walk_entered_outward (f : V → ℕ)
    (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    {lo hi : ℕ} (m : Current V) (Y : Finset V) (u : V) (n : ↥G.edgeFinset → ℕ)
    (hmn : ∀ e : ↥G.edgeFinset, n e ≤ m e.1) (v : V) (k : ℕ)
    (hK : CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v
      (t2osRun G Y u n k).cur)
    (hlo : lo ≤ f (t2osRun G Y u n k).cur) (hhi : f (t2osRun G Y u n k).cur < hi)
    (hnot : ¬ ∃ a, f a = lo ∧
      CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v a)
    (h0 : f u < lo) :
    ∃ k₁, k₁ < k ∧ hi ≤ f (t2osRun G Y u n k₁).cur := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ i, i ≤ k → ¬ (CurrentConnected G
      (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v (t2osRun G Y u n i).cur ∧
      lo ≤ f (t2osRun G Y u n i).cur) := by
    intro i
    induction i with
    | zero => intro _ h; exact absurd h.2 (by change ¬ lo ≤ f u; omega)
    | succ i ih =>
      intro hi' ⟨hKi, hloi⟩
      have hhi_i : f (t2osRun G Y u n i).cur < hi := hcon i (by omega)
      have hhi_i1 : f (t2osRun G Y u n (i + 1)).cur < hi := by
        rcases Nat.lt_or_ge (i + 1) k with h | h
        · exact hcon _ h
        · have : i + 1 = k := by omega
          rw [this]; exact hhi
      rcases t2ocRun_step G Y u n i with h | ⟨e, -, ho, hes⟩
      · rw [h] at hKi hloi; exact ih (by omega) ⟨hKi, hloi⟩
      · have hadj := t2oc_adj_of_edge G e hes
        have hb := hf _ _ hadj
        by_cases hla : lo ≤ f (t2osRun G Y u n i).cur
        · have hpos : 1 ≤ restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m
              s((t2osRun G Y u n i).cur, (t2osRun G Y u n (i + 1)).cur) := by
            unfold restrictCurrent
            rw [ite_eq_left (by
              intro x hx
              rcases Sym2.mem_iff.1 hx with rfl | rfl
              · exact ⟨hla, hhi_i⟩
              · exact ⟨hloi, hhi_i1⟩), ← hes]
            exact (ho.pos).trans_le (hmn e)
          exact ih (by omega) ⟨SimpleGraph.Reachable.trans hKi
            (SimpleGraph.Reachable.symm (t2oc_conn_of_edge G hadj hpos)), hla⟩
        · exact hnot ⟨_, by omega, hKi⟩
  exact hall k le_rfl ⟨hK, hlo⟩

/-! ### Paths: the first trail vertex and level crossings -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **First hit along a path.** For a path from `v` to `w` in `Γ` and a vertex set `P`, either the
path avoids `P` (and lives in `Γ''`, which contains the `Γ`-edges off `P`), or there is a first
vertex `p ∈ P`: `p = v`, or `p` is entered from a vertex `q` that `v` reaches in `Γ''`. -/
lemma t2oc_path_firstHit {Γ Γ'' : SimpleGraph V} (P : V → Prop)
    (hΓ : ∀ a b, Γ.Adj a b → ¬ P a → ¬ P b → Γ''.Adj a b) {v w : V} (h : Γ.Reachable v w) :
    (Γ''.Reachable v w ∧ ¬ P v) ∨
      ∃ p, P p ∧ Γ.Reachable v p ∧ (p = v ∨ ∃ q, Γ''.Reachable v q ∧ Γ.Adj q p) := by
  obtain ⟨W⟩ := h
  induction W with
  | nil =>
    rename_i a
    by_cases ha : P a
    · exact Or.inr ⟨a, ha, SimpleGraph.Reachable.refl a, Or.inl rfl⟩
    · exact Or.inl ⟨SimpleGraph.Reachable.refl a, ha⟩
  | cons hadj W ih =>
    rename_i a b c
    by_cases ha : P a
    · exact Or.inr ⟨a, ha, SimpleGraph.Reachable.refl a, Or.inl rfl⟩
    by_cases hb : P b
    · exact Or.inr ⟨b, hb, hadj.reachable, Or.inr ⟨a, SimpleGraph.Reachable.refl a, hadj⟩⟩
    have e'' : Γ''.Adj a b := hΓ a b hadj ha hb
    rcases ih with ⟨hr, -⟩ | ⟨p, hp, hr, hq⟩
    · exact Or.inl ⟨e''.reachable.trans hr, ha⟩
    · refine Or.inr ⟨p, hp, hadj.reachable.trans hr, Or.inr ?_⟩
      rcases hq with rfl | ⟨q, hq1, hq2⟩
      · exact absurd hp hb
      · exact ⟨q, e''.reachable.trans hq1, hq2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Level crossing.** If `f` grows by at most one along the edges of `Γ`, `a ↔ b` in `Γ` and
`f b ≤ L ≤ f a`, then `a` reaches a vertex at level exactly `L`. -/
lemma t2oc_level {Γ : SimpleGraph V} (f : V → ℕ) (hf : ∀ a b, Γ.Adj a b → f b ≤ f a + 1)
    {a b : V} (h : Γ.Reachable a b) {L : ℕ} (hb : f b ≤ L) (ha : L ≤ f a) :
    ∃ c, f c = L ∧ Γ.Reachable a c := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => exact ⟨_, le_antisymm hb ha, SimpleGraph.Reachable.refl _⟩
  | cons hadj W ih =>
    rename_i x y z
    by_cases hy : L ≤ f y
    · obtain ⟨c, hc, hr⟩ := ih hb hy
      exact ⟨c, hc, hadj.reachable.trans hr⟩
    · have := hf _ _ hadj.symm
      exact ⟨x, by omega, SimpleGraph.Reachable.refl x⟩

/-! ### The event inclusion (R-C3 §4, first-backbone-vertex walk) -/

open Classical in
/-- The stopping set `{z : L ≤ f z}`. -/
noncomputable def t2ocLevelSet (f : V → ℕ) (L : ℕ) : Finset V := univ.filter fun z => L ≤ f z

open Classical in
/-- **Rest crossing event** of a pair `(n₁, n₂)` (trails toward `y` and `x` from `u`): `c ↔ q` in
`n₁ + n₂` restricted to the edges explored by neither trail. -/
def t2ocRestEv (u y x c q : V) (n₁ n₂ : ↥G.edgeFinset → ℕ) : Prop :=
  CurrentConnected G (t2osSum G
      (t2osRes G (t2ocH G (t2osTrail G {y} u n₁) (t2osTrail G {x} u n₂)) n₁)
      (t2osRes G (t2ocH G (t2osTrail G {y} u n₁) (t2osTrail G {x} u n₂)) n₂)) c q

open Classical in
/-- **Return event** of a current `n`: its trail stopped at `Y` ends at `a`, and `a ↔ b` in the
rest. -/
def t2ocRetEv (Y : Finset V) (u a b : V) (n : ↥G.edgeFinset → ℕ) : Prop :=
  (t2osTrail G Y u n).cur = a ∧
    CurrentConnected G (ofEdgeFun G (t2ocRest G (t2osTrail G Y u n) n)) a b

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Vertices of a shell cluster lie in the shell. -/
lemma t2oc_shell_of_conn (f : V → ℕ) {lo hi : ℕ} (m : Current V) {v z : V}
    (hv : lo ≤ f v ∧ f v < hi)
    (h : CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v z) :
    lo ≤ f z ∧ f z < hi := by
  classical
  obtain ⟨W⟩ := h
  induction W with
  | nil => exact hv
  | cons hadj W ih =>
    rename_i a b c
    refine ih ?_
    have h1 := hadj.2
    unfold restrictCurrent at h1
    split_ifs at h1 with hP
    · exact hP b (Sym2.mem_mk_right a b)
    · omega

/-- **The first-hit level.** If the walk starts below `L` and moves by at most one level per
step, the first-hit trail toward `{L ≤ f}` stops exactly at level `L`. -/
lemma t2oc_firstHit_level (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1)
    (Y : Finset V) (u : V) (n : ↥G.edgeFinset → ℕ) {L k₁ : ℕ} (hu : f u < L)
    (hmin : ∀ i < k₁, (t2osRun G Y u n i).cur ∉ t2ocLevelSet f L)
    (hk : (t2osRun G Y u n k₁).cur ∈ t2ocLevelSet f L) :
    f (t2osRun G Y u n k₁).cur = L := by
  classical
  simp only [t2ocLevelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmin hk
  rcases Nat.eq_zero_or_pos k₁ with rfl | hpos
  · exact absurd hk (by change ¬ L ≤ f u; omega)
  · obtain ⟨i, rfl⟩ : ∃ i, k₁ = i + 1 := ⟨k₁ - 1, by omega⟩
    have h1 := hmin i (by omega)
    rcases t2ocRun_step G Y u n i with h | ⟨e, -, -, hes⟩
    · rw [h] at hk ⊢; omega
    · have := hf _ _ (t2oc_adj_of_edge G e hes)
      omega

open Classical in
/-- **The return event from a deep visit.** Let `n` be a `{u, y}`-current with `f u < L ≤ f y`.
If the walk toward `y` is at level `≥ L` at time `k` and at `b` at a time `k' ≥ k`, then the trail
stopped at `{L ≤ f}` ends at a level-`L` vertex `a` with `a ↔ b` in the rest. -/
lemma t2oc_retEv_of_visit (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1)
    {u y : V} {n : ↥G.edgeFinset → ℕ}
    (hn : Sharpness.sources G (ofEdgeFun G n) = pairSrc u y) {L : ℕ} (hu : f u < L)
    (hy : L ≤ f y) {k k' : ℕ} (hk : L ≤ f (t2osRun G {y} u n k).cur) (hkk : k ≤ k') :
    ∃ a, f a = L ∧ t2ocRetEv G (t2ocLevelSet f L) u a (t2osRun G {y} u n k').cur n := by
  have hYY : ({y} : Finset V) ⊆ t2ocLevelSet f L := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    simp [t2ocLevelSet, hy]
  have hhit : ∃ k, (t2osRun G {y} u n k).cur ∈ t2ocLevelSet f L :=
    ⟨k, by simp [t2ocLevelSet, hk]⟩
  obtain ⟨k₁, hT, hmin, hk₁⟩ := t2ocTrail_firstHit G hYY (Finset.mem_singleton_self y) hn hhit
  have hk₁k : k₁ ≤ k := by
    by_contra h
    exact hmin k (by omega) (by simp [t2ocLevelSet, hk])
  refine ⟨(t2osRun G {y} u n k₁).cur, t2oc_firstHit_level G f hf {y} u n hu hmin hk₁, ?_⟩
  refine ⟨by rw [hT], ?_⟩
  rw [hT]
  exact t2ocRun_conn_rest G {y} u n k₁ k' (by omega)

/-- The walk toward `y` of a `{u, y}`-current ends at `y` and stays there. -/
lemma t2oc_run_end {u y : V} {n : ↥G.edgeFinset → ℕ}
    (hn : Sharpness.sources G (ofEdgeFun G n) = pairSrc u y) (k : ℕ) :
    (t2osRun G {y} u n (k + Fintype.card ↥G.edgeFinset)).cur = y := by
  have hc := Finset.mem_singleton.1 (t2osTrail_cur G (Finset.mem_singleton_self y) hn)
  unfold t2osTrail at hc
  have hfr := t2ocRun_frozen G u n (Y := {y}) (k := Fintype.card ↥G.edgeFinset)
    (by rw [hc]; exact Finset.mem_singleton_self y) k
  rw [add_comm, hfr, hc]

/-- The summed current `n₁ + n₂`. -/
noncomputable def t2ocPairCur (n₁ n₂ : ↥G.edgeFinset → ℕ) : Current V :=
  fun e => ofEdgeFun G n₁ e + ofEdgeFun G n₂ e

open Classical in
/-- **Event inclusion (R-C3 §4, finite graph).** Let `f` (the distance from `u`, `f u = 0`) move by
at most one along edges, let `n₁, n₂` be `{u, y}`- and `{u, x}`-currents with `y, x` at level
`≥ rhi`, and let `1 ≤ rlo ≤ D < wlo`, `whi ≤ D' < rhi`. If some `v` in the window `[wlo, whi)` is
joined to `u` in `n₁ + n₂` and its shell cluster touches exactly one sphere, then one of four
events holds: a rest crossing from level `wlo` to level `≤ D + 1`, a return of one of the two
walks from level `D` to below `rlo`, a rest crossing from level `whi` to level `D'`, or a
return of one of the walks from level `rhi` to level `≤ D'`. -/
theorem t2oc_oneSided_cases (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1)
    {u y x : V} {n₁ n₂ : ↥G.edgeFinset → ℕ}
    (h₁ : Sharpness.sources G (ofEdgeFun G n₁) = pairSrc u y)
    (h₂ : Sharpness.sources G (ofEdgeFun G n₂) = pairSrc u x)
    {rlo D wlo whi D' rhi : ℕ} (hfu : f u = 0) (hrlo : 1 ≤ rlo) (hD : rlo ≤ D) (hDw : D < wlo)
    (hwD : whi ≤ D') (hDr : D' < rhi) (hy : rhi ≤ f y) (hx : rhi ≤ f x)
    {v : V} (hv₁ : wlo ≤ f v) (hv₂ : f v < whi)
    (hOS : ((∃ a, f a = rlo ∧ CurrentConnected G
          (restrictCurrent (fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi) (t2ocPairCur G n₁ n₂)) v a) ∧
        ¬ ∃ b, f b + 1 = rhi ∧ CurrentConnected G
          (restrictCurrent (fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi) (t2ocPairCur G n₁ n₂)) v b) ∨
      ((∃ b, f b + 1 = rhi ∧ CurrentConnected G
          (restrictCurrent (fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi) (t2ocPairCur G n₁ n₂)) v b) ∧
        ¬ ∃ a, f a = rlo ∧ CurrentConnected G
          (restrictCurrent (fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi) (t2ocPairCur G n₁ n₂)) v a)) :
    (∃ c q, f c = wlo ∧ f q ≤ D + 1 ∧ t2ocRestEv G u y x c q n₁ n₂) ∨
      (∃ a b, f a = D ∧ f b < rlo ∧
        (t2ocRetEv G (t2ocLevelSet f D) u a b n₁ ∨ t2ocRetEv G (t2ocLevelSet f D) u a b n₂)) ∨
      (∃ c z, f c = whi ∧ f z = D' ∧ t2ocRestEv G u y x c z n₁ n₂) ∨
      (∃ a b, f a = rhi ∧ f b ≤ D' ∧
        (t2ocRetEv G (t2ocLevelSet f rhi) u a b n₁ ∨
          t2ocRetEv G (t2ocLevelSet f rhi) u a b n₂)) := by
  set m := t2ocPairCur G n₁ n₂
  set Sh : Sym2 V → Prop := fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi
  set Γ := currentSubgraph G (restrictCurrent Sh m)
  set T₁ := t2osTrail G {y} u n₁
  set T₂ := t2osTrail G {x} u n₂
  set H := t2ocH G T₁ T₂
  set Γ'' := currentSubgraph G (t2osSum G (t2osRes G H n₁) (t2osRes G H n₂))
  set P : V → Prop := fun z => (∃ k, (t2osRun G {y} u n₁ k).cur = z) ∨
    ∃ k, (t2osRun G {x} u n₂ k).cur = z
  have hm₁ : ∀ e : ↥G.edgeFinset, n₁ e ≤ m e.1 := fun e => by
    simp only [m, t2ocPairCur, t2oc_ofEdgeFun_apply]; omega
  have hm₂ : ∀ e : ↥G.edgeFinset, n₂ e ≤ m e.1 := fun e => by
    simp only [m, t2ocPairCur, t2oc_ofEdgeFun_apply]; omega
  have hfs : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1 := fun a b h =>
    ⟨hf a b h, hf b a h.symm⟩
  have hf'' : ∀ a b, Γ''.Adj a b → f b ≤ f a + 1 := fun a b h => hf a b h.1
  -- edges of the shell cluster off the walks are rest edges
  have hΓ : ∀ a b, Γ.Adj a b → ¬ P a → ¬ P b → Γ''.Adj a b := by
    intro a b hab ha hb
    refine ⟨hab.1, ?_⟩
    have hpos := hab.2
    have hE : s(a, b) ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hab.1
    have hnot : ∀ (Y : Finset V) (w : V) (n : ↥G.edgeFinset → ℕ),
        (¬ ∃ k, (t2osRun G Y w n k).cur = a) → (¬ ∃ k, (t2osRun G Y w n k).cur = b) →
          ¬ s(a, b) ∈ t2osExplSym G (t2osTrail G Y w n) := by
      intro Y w n hA hB hmem
      have hmem' : (⟨s(a, b), hE⟩ : ↥G.edgeFinset) ∈ (t2osTrail G Y w n).expl := by
        rwa [← t2os_mem_explSym]
      obtain ⟨i, -, hi⟩ := t2ocRun_expl_vis G Y w n _ _ hmem'
      rcases Sym2.mem_iff.1 hi with h | h
      · exact hA ⟨i, h⟩
      · exact hB ⟨i, h⟩
    have hH : H s(a, b) :=
      ⟨hnot {y} u n₁ (fun h => ha (Or.inl h)) (fun h => hb (Or.inl h)),
        hnot {x} u n₂ (fun h => ha (Or.inr h)) (fun h => hb (Or.inr h))⟩
    have hres : ∀ n : ↥G.edgeFinset → ℕ, ofEdgeFun G (t2osRes G H n) s(a, b) =
        ofEdgeFun G n s(a, b) := fun n => by
      unfold ofEdgeFun t2osRes
      rw [dite_eq_left hE, dite_eq_left hE]
      exact ite_eq_left hH
    unfold t2osSum
    rw [hres, hres]
    unfold restrictCurrent at hpos
    split_ifs at hpos
    · exact hpos
    · omega
  have hwin : rlo ≤ f v ∧ f v < rhi := ⟨by omega, by omega⟩
  have hu_lt : ∀ L, 1 ≤ L → f u < L := fun L hL => by omega
  -- a visit of a walk at a cluster point `p`
  rcases hOS with ⟨⟨a₀, ha₀, hva₀⟩, hnot⟩ | ⟨⟨b₀, hb₀, hvb₀⟩, hnot⟩
  · -- inner-only cluster
    rcases t2oc_path_firstHit P hΓ hva₀ with ⟨hr, -⟩ | ⟨p, hp, hvp, hpq⟩
    · obtain ⟨c, hc, hvc⟩ := t2oc_level f hf'' hr (L := wlo) (by omega) hv₁
      exact Or.inl ⟨c, a₀, hc, by omega, hvc.symm.trans hr⟩
    · have hpsh := t2oc_shell_of_conn G f m hwin hvp
      by_cases hpD : D ≤ f p
      · -- a deep backbone vertex on an inner-only cluster: the walk returns inward
        right; left
        rcases hp with ⟨k, hk⟩ | ⟨k, hk⟩
        · obtain ⟨k', hkk', hk'⟩ := t2oc_walk_exits_inward G f hfs m {y} u n₁ hm₁ v k
            (hk ▸ hvp) (hk ▸ hpsh.1) (hk ▸ hpsh.2) hnot
            ⟨k + Fintype.card ↥G.edgeFinset, by omega, by rw [t2oc_run_end G h₁]; exact hy⟩
          obtain ⟨a, ha, hret⟩ := t2oc_retEv_of_visit G f hf h₁ (hu_lt D (by omega))
            (by omega) (hk ▸ hpD) hkk'.le
          exact ⟨a, _, ha, hk', Or.inl hret⟩
        · obtain ⟨k', hkk', hk'⟩ := t2oc_walk_exits_inward G f hfs m {x} u n₂ hm₂ v k
            (hk ▸ hvp) (hk ▸ hpsh.1) (hk ▸ hpsh.2) hnot
            ⟨k + Fintype.card ↥G.edgeFinset, by omega, by rw [t2oc_run_end G h₂]; exact hx⟩
          obtain ⟨a, ha, hret⟩ := t2oc_retEv_of_visit G f hf h₂ (hu_lt D (by omega))
            (by omega) (hk ▸ hpD) hkk'.le
          exact ⟨a, _, ha, hk', Or.inr hret⟩
      · rcases hpq with rfl | ⟨q, hvq, hqp⟩
        · omega
        · have hq := hf _ _ hqp.1.symm
          obtain ⟨c, hc, hvc⟩ := t2oc_level f hf'' hvq (L := wlo) (by omega) hv₁
          exact Or.inl ⟨c, q, hc, by omega, hvc.symm.trans hvq⟩
  · -- outer-only cluster
    rcases t2oc_path_firstHit P hΓ hvb₀ with ⟨hr, -⟩ | ⟨p, hp, hvp, hpq⟩
    · have hr' := hr.symm
      obtain ⟨c, hc, hbc⟩ := t2oc_level f hf'' hr' (L := whi) hv₂.le (by omega)
      obtain ⟨z, hz, hbz⟩ := t2oc_level f hf'' hr' (L := D') (by omega) (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨c, z, hc, hz, hbc.symm.trans hbz⟩))
    · have hpsh := t2oc_shell_of_conn G f m hwin hvp
      by_cases hpD : f p ≤ D'
      · right; right; right
        rcases hp with ⟨k, hk⟩ | ⟨k, hk⟩
        · obtain ⟨k₁, hk₁k, hk₁⟩ := t2oc_walk_entered_outward G f hfs m {y} u n₁ hm₁ v k
            (hk ▸ hvp) (hk ▸ hpsh.1) (hk ▸ hpsh.2) hnot (by omega)
          obtain ⟨a, ha, hret⟩ := t2oc_retEv_of_visit G f hf h₁ (hu_lt rhi (by omega))
            hy hk₁ hk₁k.le
          exact ⟨a, _, ha, hk ▸ hpD, Or.inl hret⟩
        · obtain ⟨k₁, hk₁k, hk₁⟩ := t2oc_walk_entered_outward G f hfs m {x} u n₂ hm₂ v k
            (hk ▸ hvp) (hk ▸ hpsh.1) (hk ▸ hpsh.2) hnot (by omega)
          obtain ⟨a, ha, hret⟩ := t2oc_retEv_of_visit G f hf h₂ (hu_lt rhi (by omega))
            hx hk₁ hk₁k.le
          exact ⟨a, _, ha, hk ▸ hpD, Or.inr hret⟩
      · rcases hpq with rfl | ⟨q, hvq, hqp⟩
        · omega
        · have hq := hf _ _ hqp.1
          have hr' := hvq.symm
          obtain ⟨c, hc, hqc⟩ := t2oc_level f hf'' hr' (L := whi) hv₂.le (by omega)
          obtain ⟨z, hz, hqz⟩ := t2oc_level f hf'' hr' (L := D') (by omega) (by omega)
          exact Or.inr (Or.inr (Or.inl ⟨c, z, hc, hz, hqc.symm.trans hqz⟩))

/-! ### The per-pair bound on a finite graph -/

open Classical in
/-- The level set `{z : f z = r}`. -/
noncomputable def t2ocSph (f : V → ℕ) (r : ℕ) : Finset V := univ.filter fun z => f z = r

open Classical in
/-- The sublevel set `{z : f z ≤ r}`. -/
noncomputable def t2ocBall (f : V → ℕ) (r : ℕ) : Finset V := univ.filter fun z => f z ≤ r

open Classical in
/-- The rest-crossing sum `Σ_{f c = r₁, f q ≤ r₂} G(c, q)²` (with `≤`) or with `f q = r₂`. -/
noncomputable def t2ocRestSum (β : ℝ) (J : Sym2 V → ℝ) (C Q : Finset V) : ℝ :=
  ∑ c ∈ C, ∑ q ∈ Q, twoPt G β J c q ^ 2

open Classical in
/-- The return sum `Σ_{a ∈ A, b ∈ B} G(u, a) G(a, b) G(b, y)`. -/
noncomputable def t2ocRetSum (β : ℝ) (J : Sym2 V → ℝ) (u y : V) (A B : Finset V) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, twoPt G β J u a * (twoPt G β J a b * twoPt G β J b y)

open Classical in
lemma t2oc_ind_le_sum {α ι : Type*} (s : Finset ι) (E : ι → α → Prop) (p : α) (i : ι)
    (hi : i ∈ s) (h : E i p) :
    (1 : ℝ) ≤ ∑ j ∈ s, (if E j p then 1 else 0) := by
  calc (1 : ℝ) = if E i p then 1 else 0 := by rw [ite_eq_left h]
    _ ≤ _ := Finset.single_le_sum (f := fun j => if E j p then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) hi

open Classical in
/-- `Σ' p, w p · Σ_{i ∈ s} 1[E i p] = Σ_{i ∈ s} Σ' p, w p 1[E i p]`. -/
lemma t2oc_tsum_mul_sum {α ι : Type*} {w : α → ℝ} (hw : Summable fun p => ‖w p‖)
    (s : Finset ι) (E : ι → α → Prop) :
    ∑' p, w p * ∑ i ∈ s, (if E i p then (1 : ℝ) else 0) =
      ∑ i ∈ s, ∑' p, w p * (if E i p then 1 else 0) := by
  simp_rw [Finset.mul_sum]
  refine Summable.tsum_finsetSum fun i _ => ?_
  refine Summable.of_norm_bounded hw fun p => ?_
  rw [norm_mul]
  have : ‖(if E i p then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))

open Classical in
/-- **The per-pair one-sided bound on a finite graph (0 Props).** Under the pair weight
`Z^{uy, ux}`, an event `OS` that forces a one-sided window cluster (in the sense of
`t2oc_oneSided_cases`) has weight at most
`Z^{uy} Z^{ux} (S_in + S_out) + Z(∅) Z^{ux} (R^y_in + R^y_out) + Z(∅) Z^{uy} (R^x_in + R^x_out)`,
with the rest-crossing sums `S` and the return sums `R`. -/
theorem t2oc_pair_oneSided_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1) {u y x : V}
    {rlo D wlo whi D' rhi : ℕ} (hfu : f u = 0) (hrlo : 1 ≤ rlo) (hD : rlo ≤ D) (hDw : D < wlo)
    (hwD : whi ≤ D') (hDr : D' < rhi) (hy : rhi ≤ f y) (hx : rhi ≤ f x)
    (OS : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop)
    (hOS : ∀ p, Sharpness.sources G (ofEdgeFun G p.1) = pairSrc u y →
      Sharpness.sources G (ofEdgeFun G p.2) = pairSrc u x → OS p →
      ∃ v, wlo ≤ f v ∧ f v < whi ∧
        (((∃ a, f a = rlo ∧ CurrentConnected G
            (restrictCurrent (fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi) (t2ocPairCur G p.1 p.2))
              v a) ∧
          ¬ ∃ b, f b + 1 = rhi ∧ CurrentConnected G
            (restrictCurrent (fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi) (t2ocPairCur G p.1 p.2))
              v b) ∨
        ((∃ b, f b + 1 = rhi ∧ CurrentConnected G
            (restrictCurrent (fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi) (t2ocPairCur G p.1 p.2))
              v b) ∧
          ¬ ∃ a, f a = rlo ∧ CurrentConnected G
            (restrictCurrent (fun e => ∀ z ∈ e, rlo ≤ f z ∧ f z < rhi) (t2ocPairCur G p.1 p.2))
              v a))) :
    ∑' p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        singleW G β J (pairSrc u y) p.1 * singleW G β J (pairSrc u x) p.2 *
          (if OS p then 1 else 0) ≤
      currentSum G β J (pairSrc u y) * currentSum G β J (pairSrc u x) *
          (t2ocRestSum G β J (t2ocSph f wlo) (t2ocBall f (D + 1)) +
            t2ocRestSum G β J (t2ocSph f whi) (t2ocSph f D')) +
        currentSum G β J ∅ * currentSum G β J (pairSrc u x) *
          (t2ocRetSum G β J u y (t2ocSph f D) (t2ocBall f rlo) +
            t2ocRetSum G β J u y (t2ocSph f rhi) (t2ocBall f D')) +
        currentSum G β J ∅ * currentSum G β J (pairSrc u y) *
          (t2ocRetSum G β J u x (t2ocSph f D) (t2ocBall f rlo) +
            t2ocRetSum G β J u x (t2ocSph f rhi) (t2ocBall f D')) := by
  set W : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun p =>
    singleW G β J (pairSrc u y) p.1 * singleW G β J (pairSrc u x) p.2
  have hW0 : ∀ p, 0 ≤ W p := fun p => mul_nonneg (t2os_singleW_nonneg G hβ hJ _ _)
    (t2os_singleW_nonneg G hβ hJ _ _)
  have hWs : Summable fun p => ‖W p‖ := by
    have := summable_mul_of_summable_norm (t2oc_summable_nn G β J (pairSrc u y))
      (t2oc_summable_nn G β J (pairSrc u x))
    exact this.congr fun p => by simp [W, norm_mul]
  -- the six index sets and events
  set I₁ := t2ocSph f wlo ×ˢ t2ocBall f (D + 1)
  set I₂ := t2ocSph f D ×ˢ t2ocBall f rlo
  set I₃ := t2ocSph f whi ×ˢ t2ocSph f D'
  set I₄ := t2ocSph f rhi ×ˢ t2ocBall f D'
  set E₁ : V × V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop :=
    fun i p => t2ocRestEv G u y x i.1 i.2 p.1 p.2
  set E₂ : V × V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop :=
    fun i p => t2ocRetEv G (t2ocLevelSet f D) u i.1 i.2 p.1
  set E₂' : V × V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop :=
    fun i p => t2ocRetEv G (t2ocLevelSet f D) u i.1 i.2 p.2
  set E₄ : V × V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop :=
    fun i p => t2ocRetEv G (t2ocLevelSet f rhi) u i.1 i.2 p.1
  set E₄' : V × V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop :=
    fun i p => t2ocRetEv G (t2ocLevelSet f rhi) u i.1 i.2 p.2
  set Ssum : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun p =>
    ∑ i ∈ I₁, (if E₁ i p then 1 else 0) + ∑ i ∈ I₃, (if E₁ i p then 1 else 0) +
      (∑ i ∈ I₂, (if E₂ i p then 1 else 0) + ∑ i ∈ I₄, (if E₄ i p then 1 else 0)) +
      (∑ i ∈ I₂, (if E₂' i p then 1 else 0) + ∑ i ∈ I₄, (if E₄' i p then 1 else 0))
  have hS0 : ∀ p, 0 ≤ Ssum p := fun p => by
    simp only [Ssum]
    have : ∀ (I : Finset (V × V)) (E : V × V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop),
        0 ≤ ∑ i ∈ I, (if E i p then (1 : ℝ) else 0) := fun I E =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith [this I₁ E₁, this I₃ E₁, this I₂ E₂, this I₄ E₄, this I₂ E₂', this I₄ E₄']
  -- pointwise
  have hpt : ∀ p, W p * (if OS p then 1 else 0) ≤ W p * Ssum p := by
    intro p
    by_cases hw : W p = 0
    · rw [hw, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hW0 p)
    split_ifs with hos
    · have h1 : Sharpness.sources G (ofEdgeFun G p.1) = pairSrc u y := by
        by_contra h; apply hw; simp [W, singleW, h]
      have h2 : Sharpness.sources G (ofEdgeFun G p.2) = pairSrc u x := by
        by_contra h; apply hw; simp [W, singleW, h]
      obtain ⟨v, hv₁, hv₂, hv⟩ := hOS p h1 h2 hos
      have hle : ∀ (I : Finset (V × V)) (E : V × V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) →
          Prop), 0 ≤ ∑ i ∈ I, (if E i p then (1 : ℝ) else 0) := fun I E =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hl := hle I₁ E₁; have hl3 := hle I₃ E₁; have hl2 := hle I₂ E₂
      have hl4 := hle I₄ E₄; have hl2' := hle I₂ E₂'; have hl4' := hle I₄ E₄'
      simp only [Ssum]
      have mem : ∀ {A B : Finset V} {a b : V}, a ∈ A → b ∈ B → (a, b) ∈ A ×ˢ B :=
        fun ha hb => Finset.mem_product.2 ⟨ha, hb⟩
      have sph : ∀ {r : ℕ} {a : V}, f a = r → a ∈ t2ocSph f r := fun h => by
        simp [t2ocSph, h]
      have bl : ∀ {r : ℕ} {a : V}, f a ≤ r → a ∈ t2ocBall f r := fun h => by
        simp [t2ocBall, h]
      rcases t2oc_oneSided_cases G f hf h1 h2 hfu hrlo hD hDw hwD hDr hy hx hv₁ hv₂ hv with
        ⟨c, q, hc, hq, hE⟩ | ⟨a, b, ha, hb, hE | hE⟩ | ⟨c, z, hc, hz, hE⟩ |
          ⟨a, b, ha, hb, hE | hE⟩
      · have := t2oc_ind_le_sum I₁ E₁ p (c, q) (mem (sph hc) (bl hq)) hE; linarith
      · have := t2oc_ind_le_sum I₂ E₂ p (a, b) (mem (sph ha) (bl hb.le)) hE; linarith
      · have := t2oc_ind_le_sum I₂ E₂' p (a, b) (mem (sph ha) (bl hb.le)) hE; linarith
      · have := t2oc_ind_le_sum I₃ E₁ p (c, z) (mem (sph hc) (sph hz)) hE; linarith
      · have := t2oc_ind_le_sum I₄ E₄ p (a, b) (mem (sph ha) (bl hb)) hE; linarith
      · have := t2oc_ind_le_sum I₄ E₄' p (a, b) (mem (sph ha) (bl hb)) hE; linarith
    · exact hS0 p
  -- summation
  have hpiece : ∀ (I : Finset (V × V))
      (E : V × V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop),
      Summable fun p => W p * ∑ i ∈ I, (if E i p then (1 : ℝ) else 0) := fun I E => by
    simp_rw [Finset.mul_sum]
    refine summable_sum fun i _ => Summable.of_norm_bounded hWs fun p => ?_
    rw [norm_mul]
    have : ‖(if E i p then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  have hSs : Summable fun p => W p * Ssum p := by
    have := ((((hpiece I₁ E₁).add (hpiece I₃ E₁)).add ((hpiece I₂ E₂).add (hpiece I₄ E₄))).add
      ((hpiece I₂ E₂').add (hpiece I₄ E₄')))
    exact this.congr fun p => by simp only [Ssum]; ring
  have hOSs : Summable fun p => W p * (if OS p then (1 : ℝ) else 0) :=
    Summable.of_norm_bounded hWs fun p => by
      rw [norm_mul]
      have : ‖(if OS p then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_of_eq (mul_one _))
  have hstep : ∑' p, W p * (if OS p then 1 else 0) ≤ ∑' p, W p * Ssum p :=
    Summable.tsum_le_tsum hpt hOSs hSs
  have hsplit : ∑' p, W p * Ssum p =
      ∑ i ∈ I₁, ∑' p, W p * (if E₁ i p then 1 else 0) +
        ∑ i ∈ I₃, ∑' p, W p * (if E₁ i p then 1 else 0) +
        (∑ i ∈ I₂, ∑' p, W p * (if E₂ i p then 1 else 0) +
          ∑ i ∈ I₄, ∑' p, W p * (if E₄ i p then 1 else 0)) +
        (∑ i ∈ I₂, ∑' p, W p * (if E₂' i p then 1 else 0) +
          ∑ i ∈ I₄, ∑' p, W p * (if E₄' i p then 1 else 0)) := by
    rw [← t2oc_tsum_mul_sum hWs, ← t2oc_tsum_mul_sum hWs, ← t2oc_tsum_mul_sum hWs,
      ← t2oc_tsum_mul_sum hWs, ← t2oc_tsum_mul_sum hWs, ← t2oc_tsum_mul_sum hWs,
      ← (hpiece I₁ E₁).tsum_add (hpiece I₃ E₁), ← (hpiece I₂ E₂).tsum_add (hpiece I₄ E₄),
      ← (hpiece I₂ E₂').tsum_add (hpiece I₄ E₄'),
      ← ((hpiece I₁ E₁).add (hpiece I₃ E₁)).tsum_add ((hpiece I₂ E₂).add (hpiece I₄ E₄)),
      ← (((hpiece I₁ E₁).add (hpiece I₃ E₁)).add ((hpiece I₂ E₂).add (hpiece I₄ E₄))).tsum_add
        ((hpiece I₂ E₂').add (hpiece I₄ E₄'))]
    exact tsum_congr fun p => by simp only [Ssum]; ring
  set Zy := currentSum G β J (pairSrc u y)
  set Zx := currentSum G β J (pairSrc u x)
  set Z0 := currentSum G β J ∅
  -- rest pieces
  have hrest : ∀ C Q : Finset V,
      ∑ i ∈ C ×ˢ Q, ∑' p, W p * (if E₁ i p then 1 else 0) ≤
        Zy * Zx * t2ocRestSum G β J C Q := by
    intro C Q
    rw [t2ocRestSum, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => t2oc_rest_conn_le G hβ hJ u y x c q
  -- return pieces, first and second coordinate
  have hfst : ∀ (Y : Finset V) (w : V) (A B : Finset V),
      ∑ i ∈ A ×ˢ B, ∑' p, W p * (if t2ocRetEv G Y u i.1 i.2 p.1 then 1 else 0) ≤
        Z0 * Zx * t2ocRetSum G β J u y A B := by
    intro Y _ A B
    rw [t2ocRetSum, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hfac : ∑' p, W p * (if t2ocRetEv G Y u a b p.1 then (1 : ℝ) else 0) =
        (∑' n, singleW G β J (pairSrc u y) n * (if t2ocRetEv G Y u a b n then 1 else 0)) * Zx := by
      rw [show Zx = ∑' m, singleW G β J (pairSrc u x) m from rfl,
        tsum_mul_tsum_of_summable_norm (t2oc_summable_ind G β J _ _)
          (t2oc_summable_nn G β J (pairSrc u x)).of_norm]
      exact tsum_congr fun p => by simp only [W]; ring
    rw [hfac]
    have hZx : 0 ≤ Zx := currentSum_nonneg_of_ferro G hβ (fun e _ => hJ e) _
    have := t2oc_return_le G hβ hJ Y u y a b
    calc _ ≤ Z0 * (twoPt G β J u a * (twoPt G β J a b * twoPt G β J b y)) * Zx :=
          by convert mul_le_mul_of_nonneg_right this hZx using 7; exact Iff.rfl
      _ = _ := by ring
  have hsnd : ∀ (Y : Finset V) (A B : Finset V),
      ∑ i ∈ A ×ˢ B, ∑' p, W p * (if t2ocRetEv G Y u i.1 i.2 p.2 then 1 else 0) ≤
        Z0 * Zy * t2ocRetSum G β J u x A B := by
    intro Y A B
    rw [t2ocRetSum, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hfac : ∑' p, W p * (if t2ocRetEv G Y u a b p.2 then (1 : ℝ) else 0) =
        Zy * (∑' n, singleW G β J (pairSrc u x) n * (if t2ocRetEv G Y u a b n then 1 else 0)) := by
      rw [show Zy = ∑' m, singleW G β J (pairSrc u y) m from rfl,
        tsum_mul_tsum_of_summable_norm (t2oc_summable_nn G β J (pairSrc u y)).of_norm
          (t2oc_summable_ind G β J _ _)]
      exact tsum_congr fun p => by simp only [W]; ring
    rw [hfac]
    have hZy : 0 ≤ Zy := currentSum_nonneg_of_ferro G hβ (fun e _ => hJ e) _
    have := t2oc_return_le G hβ hJ Y u x a b
    calc _ ≤ Zy * (Z0 * (twoPt G β J u a * (twoPt G β J a b * twoPt G β J b x))) :=
          by convert mul_le_mul_of_nonneg_left this hZy using 7; exact Iff.rfl
      _ = _ := by ring
  have h1 := hrest (t2ocSph f wlo) (t2ocBall f (D + 1))
  have h3 := hrest (t2ocSph f whi) (t2ocSph f D')
  have h2 := hfst (t2ocLevelSet f D) u (t2ocSph f D) (t2ocBall f rlo)
  have h4 := hfst (t2ocLevelSet f rhi) u (t2ocSph f rhi) (t2ocBall f D')
  have h2' := hsnd (t2ocLevelSet f D) (t2ocSph f D) (t2ocBall f rlo)
  have h4' := hsnd (t2ocLevelSet f rhi) (t2ocSph f rhi) (t2ocBall f D')
  change ∑' p, W p * (if OS p then 1 else 0) ≤ _
  rw [hsplit] at hstep
  nlinarith [hstep, h1, h2, h3, h4, h2', h4']

open Classical in
/-- Entrywise bound of a rest-crossing sum: `S(C, Q) ≤ |C| |Q| g²`. -/
lemma t2oc_restSum_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (C Q : Finset V) {g : ℝ} (hg : ∀ c ∈ C, ∀ q ∈ Q, twoPt G β J c q ≤ g) :
    t2ocRestSum G β J C Q ≤ C.card * Q.card * g ^ 2 := by
  have h0 : ∀ a b, 0 ≤ twoPt G β J a b := twoPt_nonneg_of_ferro G hβ fun e _ => hJ e
  unfold t2ocRestSum
  calc _ ≤ ∑ c ∈ C, ∑ q ∈ Q, g ^ 2 := Finset.sum_le_sum fun c hc => Finset.sum_le_sum
        fun q hq => pow_le_pow_left₀ (h0 c q) (hg c hc q hq) 2
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

open Classical in
/-- Entrywise bound of a return sum: `R(A, B) ≤ |A| |B| g₁ g₂ g₃`. -/
lemma t2oc_retSum_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (u y : V) (A B : Finset V) {g₁ g₂ g₃ : ℝ} (h₁ : ∀ a ∈ A, twoPt G β J u a ≤ g₁)
    (h₂ : ∀ a ∈ A, ∀ b ∈ B, twoPt G β J a b ≤ g₂) (h₃ : ∀ b ∈ B, twoPt G β J b y ≤ g₃) :
    t2ocRetSum G β J u y A B ≤ A.card * B.card * (g₁ * (g₂ * g₃)) := by
  have h0 : ∀ a b, 0 ≤ twoPt G β J a b := twoPt_nonneg_of_ferro G hβ fun e _ => hJ e
  unfold t2ocRetSum
  calc _ ≤ ∑ a ∈ A, ∑ b ∈ B, g₁ * (g₂ * g₃) := Finset.sum_le_sum fun a ha =>
        Finset.sum_le_sum fun b hb => mul_le_mul (h₁ a ha)
          (mul_le_mul (h₂ a ha b hb) (h₃ b hb) (h0 _ _) ((h0 _ _).trans (h₂ a ha b hb)))
          (mul_nonneg (h0 _ _) (h0 _ _)) ((h0 _ _).trans (h₁ a ha))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Backbone

/-! ## D. The 4D box -/

section Box

/-- The sup-distance from `u` on the box, `f_u(z) = ‖z - u‖_∞`. -/
noncomputable abbrev t2ocDist (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) :
    {v // v ∈ boxFinset 4 n} → ℕ := fun z => supDist u.1 z.1

lemma t2oc_sep {u c q : Site 4} {r s : ℕ} (hc : r ≤ supDist u c) (hq : supDist u q ≤ s) :
    r ≤ s + supDist c q := by
  have := supDist_le_add u q c
  rw [supDist_comm_k2 q c] at this
  omega

lemma t2oc_box4G_le_of {C : ℝ} (hC : Box4IR C) (hC0 : 0 ≤ C) {n : ℕ}
    (x u : {v // v ∈ boxFinset 4 n}) {d : ℝ} (hd : 0 < d) (hdu : d ≤ supDist x.1 u.1) :
    box4G n x u ≤ C / d ^ 2 := by
  have hne : u ≠ x := by
    rintro rfl
    have : supDist u.1 u.1 = 0 := supDist_eq_zero_iff.2 rfl
    rw [this] at hdu; push_cast at hdu; linarith
  exact (hC n x u hne).trans
    (div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hd.le hdu 2))

open Classical in
lemma t2oc_card_sph (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ) :
    (t2ocSph (t2ocDist n u) r).card ≤ 8 * (2 * r + 1) ^ 3 := by
  have h := card_supDist_sphere_le n u.1 r
  convert h using 2
  unfold t2ocSph
  exact Finset.filter_congr_decidable _ _ _

open Classical in
lemma t2oc_card_ball (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ) :
    (t2ocBall (t2ocDist n u) r).card ≤ (r + 1) * (8 * (2 * r + 1) ^ 3) := by
  have hsub : t2ocBall (t2ocDist n u) r ⊆
      (Finset.range (r + 1)).biUnion fun s => t2ocSph (t2ocDist n u) s := by
    intro z hz
    simp only [t2ocBall, t2ocSph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range] at hz ⊢
    exact ⟨_, Nat.lt_succ_of_le hz, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ s ∈ Finset.range (r + 1), (t2ocSph (t2ocDist n u) s).card ≤
        ∑ s ∈ Finset.range (r + 1), 8 * (2 * r + 1) ^ 3 :=
        Finset.sum_le_sum fun s hs => (t2oc_card_sph n u s).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp at hs; omega) 3))
    _ = _ := by simp

open Classical in
lemma t2oc_card_sph_real (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) {r : ℕ} (hr : 1 ≤ r) :
    ((t2ocSph (t2ocDist n u) r).card : ℝ) ≤ 216 * (r : ℝ) ^ 3 := by
  have h2 : 8 * (2 * r + 1) ^ 3 ≤ 216 * r ^ 3 := by
    calc 8 * (2 * r + 1) ^ 3 ≤ 8 * (3 * r) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = 216 * r ^ 3 := by ring
  exact_mod_cast (t2oc_card_sph n u r).trans h2

open Classical in
lemma t2oc_card_ball_real (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) {r : ℕ} (hr : 1 ≤ r) :
    ((t2ocBall (t2ocDist n u) r).card : ℝ) ≤ 432 * (r : ℝ) ^ 4 := by
  have h2 : (r + 1) * (8 * (2 * r + 1) ^ 3) ≤ 432 * r ^ 4 := by
    calc (r + 1) * (8 * (2 * r + 1) ^ 3) ≤ (2 * r) * (8 * (3 * r) ^ 3) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      _ = 432 * r ^ 4 := by ring
  exact_mod_cast (t2oc_card_ball n u r).trans h2

/-- The constant `K = 71663616 C²` (`= 3 · 216 · 432 · 256 · C²`). -/
noncomputable def t2ocK (C : ℝ) : ℝ := 71663616 * C ^ 2

/-- The per-pair one-sided bound
`θ = 2K (D⁴/wlo + whi³/D' + rlo⁴/D + D'⁴/rhi)`. -/
noncomputable def t2ocTheta (C : ℝ) (rlo D wlo whi D' rhi : ℕ) : ℝ :=
  2 * t2ocK C * ((D : ℝ) ^ 4 / wlo + (whi : ℝ) ^ 3 / D' + (rlo : ℝ) ^ 4 / D +
    (D' : ℝ) ^ 4 / rhi)

lemma t2oc_mul3_le {A B a b g : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ a) (hB : B ≤ b)
    (hg : 0 ≤ g) : A * B * g ≤ a * b * g :=
  mul_le_mul_of_nonneg_right (mul_le_mul hA hB hB0 (hA0.trans hA)) hg

open Classical in
/-- **The 4D box pair bound (0 Props).** With `Box4IR C`, sources `y, x` at distance `≥ rhi`
from `u` whose two-point functions are Harnack-comparable on `B_{rhi}(u)`, and the scale
gaps `2 rlo ≤ D`, `2(D+1) ≤ wlo ≤ whi`, `2 whi ≤ D'`, `2 D' ≤ rhi`, the one-sided pair event has
weight `≤ t2ocTheta · Z^{yu} Z^{xu}`. -/
theorem t2oc_box_pair_le {C : ℝ} (hC : Box4IR C) (hC0 : 0 ≤ C) (n : ℕ)
    (y x u : {v // v ∈ boxFinset 4 n}) {rlo D wlo whi D' rhi : ℕ} (hrlo : 1 ≤ rlo)
    (h2D : 2 * rlo ≤ D) (hDw : 2 * (D + 1) ≤ wlo) (hww : wlo ≤ whi) (hwD : 2 * whi ≤ D')
    (hDr : 2 * D' ≤ rhi) (hy : rhi ≤ supDist u.1 y.1) (hx : rhi ≤ supDist u.1 x.1)
    (hhy : ∀ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 < rhi →
      box4G n b y ≤ 3 * box4G n u y)
    (hhx : ∀ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 < rhi →
      box4G n b x ≤ 3 * box4G n u x) :
    wInt (ivPairW2 n y x u) (fun p =>
        if ivOneSidedIn n u (ivWindowSet n u wlo whi) rlo rhi
            (pairSum (graphS 4 (boxFinset 4 n)) p) ∧
          CurrentConnected (graphS 4 (boxFinset 4 n))
            (pairSum (graphS 4 (boxFinset 4 n)) p) x u then 1 else 0) ≤
      t2ocTheta C rlo D wlo whi D' rhi * (wInt (ivSingleW n y u) (fun _ => 1) *
        wInt (ivSingleW n x u) (fun _ => 1)) := by
  set Gb := graphS 4 (boxFinset 4 n)
  set β := Ising.betaC 4
  set J := unitEdgeCoupling Gb
  have hβ : 0 ≤ β := betaC_four_pos.le
  have hJ : ∀ e, 0 ≤ J e := fun e => unitEdgeCoupling_nonneg Gb e
  have h0 : ∀ a b, 0 ≤ twoPt Gb β J a b := twoPt_nonneg_of_ferro Gb hβ fun e _ => hJ e
  set f := t2ocDist n u
  have hf : ∀ a b, Gb.Adj a b → f b ≤ f a + 1 := fun a b h => supDist_le_of_adj h u.1
  have hfu : f u = 0 := supDist_eq_zero_iff.2 rfl
  set OS : (↥Gb.edgeFinset → ℕ) × (↥Gb.edgeFinset → ℕ) → Prop := fun p =>
    ivOneSidedIn n u (ivWindowSet n u wlo whi) rlo rhi (pairSum Gb p) ∧
      CurrentConnected Gb (pairSum Gb p) x u
  have key := t2oc_pair_oneSided_le Gb hβ hJ f hf (u := u) (y := y) (x := x) hfu hrlo
    (by omega : rlo ≤ D) (by omega : D < wlo) (by omega : whi ≤ D') (by omega : D' < rhi)
    hy hx OS (fun p _ _ hp => by
      obtain ⟨⟨v, hvW, -, hsh⟩, -⟩ := hp
      simp only [ivWindowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvW
      exact ⟨v, hvW.1, hvW.2, hsh⟩)
  have eL : wInt (ivPairW2 n y x u) (fun p => if OS p then 1 else 0) =
      ∑' p : (↥Gb.edgeFinset → ℕ) × (↥Gb.edgeFinset → ℕ),
        singleW Gb β J (pairSrc u y) p.1 * singleW Gb β J (pairSrc u x) p.2 *
          (if OS p then 1 else 0) := by
    unfold wInt ivPairW2; rw [pairSrc_comm y u, pairSrc_comm x u]; rfl
  have eY : wInt (ivSingleW n y u) (fun _ => 1) = currentSum Gb β J (pairSrc u y) := by
    unfold wInt ivSingleW; rw [pairSrc_comm y u]; simp only [mul_one]; rfl
  have eX : wInt (ivSingleW n x u) (fun _ => 1) = currentSum Gb β J (pairSrc u x) := by
    unfold wInt ivSingleW; rw [pairSrc_comm x u]; simp only [mul_one]; rfl
  change wInt (ivPairW2 n y x u) (fun p => if OS p then 1 else 0) ≤ _
  rw [eL, eY, eX]
  set Z0 := currentSum Gb β J ∅
  set Zy := currentSum Gb β J (pairSrc u y)
  set Zx := currentSum Gb β J (pairSrc u x)
  have hZ0 : 0 ≤ Z0 := currentSum_nonneg_of_ferro Gb hβ (fun e _ => hJ e) _
  have hZy : 0 ≤ Zy := currentSum_nonneg_of_ferro Gb hβ (fun e _ => hJ e) _
  have hZx : 0 ≤ Zx := currentSum_nonneg_of_ferro Gb hβ (fun e _ => hJ e) _
  have eZy : Zy = Z0 * twoPt Gb β J u y := t2oc_currentSum_eq Gb β J (pairSrc u y)
  have eZx : Zx = Z0 * twoPt Gb β J u x := t2oc_currentSum_eq Gb β J (pairSrc u x)
  have mS : ∀ {r : ℕ} {a : {v // v ∈ boxFinset 4 n}}, a ∈ t2ocSph f r → supDist u.1 a.1 = r :=
    fun h => (Finset.mem_filter.1 h).2
  have mB : ∀ {r : ℕ} {a : {v // v ∈ boxFinset 4 n}}, a ∈ t2ocBall f r → supDist u.1 a.1 ≤ r :=
    fun h => (Finset.mem_filter.1 h).2
  have hK0 : 0 ≤ C ^ 2 := sq_nonneg C
  -- inner rest crossing `wlo → D + 1`
  have hS1 : t2ocRestSum Gb β J (t2ocSph f wlo) (t2ocBall f (D + 1)) ≤
      t2ocK C * ((D : ℝ) ^ 4 / wlo) := by
    have hw : (0 : ℝ) < wlo := by exact_mod_cast (by omega : 0 < wlo)
    have hg : ∀ c ∈ t2ocSph f wlo, ∀ q ∈ t2ocBall f (D + 1),
        twoPt Gb β J c q ≤ C / ((wlo : ℝ) / 2) ^ 2 := by
      intro c hc q hq
      have := t2oc_sep (mS hc).ge (mB hq)
      refine t2oc_box4G_le_of hC hC0 c q (by positivity) ?_
      have : (wlo : ℝ) ≤ 2 * supDist c.1 q.1 := by
        exact_mod_cast (by omega : wlo ≤ 2 * supDist c.1 q.1)
      linarith
    refine (t2oc_restSum_le Gb hβ hJ _ _ hg).trans ?_
    refine (t2oc_mul3_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (t2oc_card_sph_real n u (r := wlo) (by omega))
      (t2oc_card_ball_real n u (r := D + 1) (by omega)) (sq_nonneg _)).trans ?_
    have hD1 : ((D + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * (D : ℝ) ^ 4 := by
      have : ((D + 1 : ℕ) : ℝ) ≤ 2 * D := by exact_mod_cast (by omega : D + 1 ≤ 2 * D)
      calc _ ≤ (2 * (D : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = _ := by ring
    have e : 216 * (wlo : ℝ) ^ 3 * (432 * ((D + 1 : ℕ) : ℝ) ^ 4) * (C / ((wlo : ℝ) / 2) ^ 2) ^ 2
        = 1492992 * (C ^ 2 * ((D + 1 : ℕ) : ℝ) ^ 4 / wlo) := by
      field_simp; ring
    rw [e, t2ocK]
    have : C ^ 2 * ((D + 1 : ℕ) : ℝ) ^ 4 / wlo ≤ 16 * (C ^ 2 * (D : ℝ) ^ 4 / wlo) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hD1 hK0])
        hw.le
    have hX : 0 ≤ C ^ 2 * (D : ℝ) ^ 4 / wlo := by positivity
    calc _ ≤ 1492992 * (16 * (C ^ 2 * (D : ℝ) ^ 4 / wlo)) := by linarith
      _ ≤ 71663616 * (C ^ 2 * (D : ℝ) ^ 4 / wlo) := by linarith
      _ = _ := by ring
  -- outer rest crossing `whi → D'`
  have hS3 : t2ocRestSum Gb β J (t2ocSph f whi) (t2ocSph f D') ≤
      t2ocK C * ((whi : ℝ) ^ 3 / D') := by
    have hw : (0 : ℝ) < D' := by exact_mod_cast (by omega : 0 < D')
    have hg : ∀ c ∈ t2ocSph f whi, ∀ q ∈ t2ocSph f D',
        twoPt Gb β J c q ≤ C / ((D' : ℝ) / 2) ^ 2 := by
      intro c hc q hq
      have := t2oc_sep (mS hq).ge (mS hc).le
      rw [supDist_comm_k2] at this
      refine t2oc_box4G_le_of hC hC0 c q (by positivity) ?_
      have : (D' : ℝ) ≤ 2 * supDist c.1 q.1 := by
        exact_mod_cast (by omega : D' ≤ 2 * supDist c.1 q.1)
      linarith
    refine (t2oc_restSum_le Gb hβ hJ _ _ hg).trans ?_
    refine (t2oc_mul3_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (t2oc_card_sph_real n u (r := whi) (by omega))
      (t2oc_card_sph_real n u (r := D') (by omega)) (sq_nonneg _)).trans ?_
    have e : 216 * (whi : ℝ) ^ 3 * (216 * (D' : ℝ) ^ 3) * (C / ((D' : ℝ) / 2) ^ 2) ^ 2
        = 746496 * (C ^ 2 * (whi : ℝ) ^ 3 / D') := by
      field_simp; ring
    rw [e, t2ocK]
    have hX : 0 ≤ C ^ 2 * (whi : ℝ) ^ 3 / D' := by positivity
    calc _ ≤ 71663616 * (C ^ 2 * (whi : ℝ) ^ 3 / D') := by linarith
      _ = _ := by ring
  -- inner return `D → rlo`
  have hR1 : ∀ z : {v // v ∈ boxFinset 4 n}, (∀ b : {v // v ∈ boxFinset 4 n},
      supDist u.1 b.1 < rhi → twoPt Gb β J b z ≤ 3 * twoPt Gb β J u z) →
      t2ocRetSum Gb β J u z (t2ocSph f D) (t2ocBall f rlo) ≤
        t2ocK C * ((rlo : ℝ) ^ 4 / D) * twoPt Gb β J u z := by
    intro z hz
    have hDp : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    refine (t2oc_retSum_le Gb hβ hJ u z _ _ (g₁ := C / (D : ℝ) ^ 2)
      (g₂ := C / ((D : ℝ) / 2) ^ 2) (g₃ := 3 * twoPt Gb β J u z) ?_ ?_ ?_).trans ?_
    · intro a ha
      exact t2oc_box4G_le_of hC hC0 u a hDp (by rw [mS ha])
    · intro a ha b hb
      have := t2oc_sep (mS ha).ge (mB hb)
      refine t2oc_box4G_le_of hC hC0 a b (by positivity) ?_
      have : (D : ℝ) ≤ 2 * supDist a.1 b.1 := by
        exact_mod_cast (by omega : D ≤ 2 * supDist a.1 b.1)
      linarith
    · intro b hb
      exact hz b (by have := mB hb; omega)
    have hG := h0 u z
    refine (t2oc_mul3_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (t2oc_card_sph_real n u (r := D) (by omega))
      (t2oc_card_ball_real n u (r := rlo) (by omega)) (by positivity)).trans ?_
    have e : 216 * (D : ℝ) ^ 3 * (432 * (rlo : ℝ) ^ 4) *
        (C / (D : ℝ) ^ 2 * (C / ((D : ℝ) / 2) ^ 2 * (3 * twoPt Gb β J u z)))
        = 1119744 * (C ^ 2 * (rlo : ℝ) ^ 4 / D * twoPt Gb β J u z) := by
      field_simp; ring
    rw [e, t2ocK]
    have hX : 0 ≤ C ^ 2 * (rlo : ℝ) ^ 4 / D * twoPt Gb β J u z := by positivity
    calc _ ≤ 71663616 * (C ^ 2 * (rlo : ℝ) ^ 4 / D * twoPt Gb β J u z) := by linarith
      _ = _ := by ring
  -- outer return `rhi → D'`
  have hR2 : ∀ z : {v // v ∈ boxFinset 4 n}, (∀ b : {v // v ∈ boxFinset 4 n},
      supDist u.1 b.1 < rhi → twoPt Gb β J b z ≤ 3 * twoPt Gb β J u z) →
      t2ocRetSum Gb β J u z (t2ocSph f rhi) (t2ocBall f D') ≤
        t2ocK C * ((D' : ℝ) ^ 4 / rhi) * twoPt Gb β J u z := by
    intro z hz
    have hDp : (0 : ℝ) < rhi := by exact_mod_cast (by omega : 0 < rhi)
    refine (t2oc_retSum_le Gb hβ hJ u z _ _ (g₁ := C / (rhi : ℝ) ^ 2)
      (g₂ := C / ((rhi : ℝ) / 2) ^ 2) (g₃ := 3 * twoPt Gb β J u z) ?_ ?_ ?_).trans ?_
    · intro a ha
      exact t2oc_box4G_le_of hC hC0 u a hDp (by rw [mS ha])
    · intro a ha b hb
      have := t2oc_sep (mS ha).ge (mB hb)
      refine t2oc_box4G_le_of hC hC0 a b (by positivity) ?_
      have : (rhi : ℝ) ≤ 2 * supDist a.1 b.1 := by
        exact_mod_cast (by omega : rhi ≤ 2 * supDist a.1 b.1)
      linarith
    · intro b hb
      exact hz b (by have := mB hb; omega)
    have hG := h0 u z
    refine (t2oc_mul3_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (t2oc_card_sph_real n u (r := rhi) (by omega))
      (t2oc_card_ball_real n u (r := D') (by omega)) (by positivity)).trans ?_
    have e : 216 * (rhi : ℝ) ^ 3 * (432 * (D' : ℝ) ^ 4) *
        (C / (rhi : ℝ) ^ 2 * (C / ((rhi : ℝ) / 2) ^ 2 * (3 * twoPt Gb β J u z)))
        = 1119744 * (C ^ 2 * (D' : ℝ) ^ 4 / rhi * twoPt Gb β J u z) := by
      field_simp; ring
    rw [e, t2ocK]
    have hX : 0 ≤ C ^ 2 * (D' : ℝ) ^ 4 / rhi * twoPt Gb β J u z := by positivity
    calc _ ≤ 71663616 * (C ^ 2 * (D' : ℝ) ^ 4 / rhi * twoPt Gb β J u z) := by linarith
      _ = _ := by ring
  have hy' := hR1 y hhy
  have hy'' := hR2 y hhy
  have hx' := hR1 x hhx
  have hx'' := hR2 x hhx
  refine (Eq.trans_le (tsum_congr fun p => by congr) key).trans ?_
  set t1 := (D : ℝ) ^ 4 / wlo
  set t2 := (whi : ℝ) ^ 3 / D'
  set t3 := (rlo : ℝ) ^ 4 / D
  set t4 := (D' : ℝ) ^ 4 / rhi
  have hK : 0 ≤ t2ocK C := by unfold t2ocK; positivity
  have ht : 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 := ⟨by positivity, by positivity, by positivity,
    by positivity⟩
  have hGy := h0 u y
  have hGx := h0 u x
  have hZZ : 0 ≤ Zy * Zx := mul_nonneg hZy hZx
  calc _ ≤ Zy * Zx * (t2ocK C * t1 + t2ocK C * t2) +
        Z0 * Zx * (t2ocK C * t3 * twoPt Gb β J u y + t2ocK C * t4 * twoPt Gb β J u y) +
        Z0 * Zy * (t2ocK C * t3 * twoPt Gb β J u x + t2ocK C * t4 * twoPt Gb β J u x) := by
        gcongr
    _ = t2ocK C * (t1 + t2 + 2 * t3 + 2 * t4) * (Zy * Zx) := by rw [eZy, eZx]; ring
    _ ≤ t2ocTheta C rlo D wlo whi D' rhi * (Zy * Zx) := by
        refine mul_le_mul_of_nonneg_right ?_ hZZ
        unfold t2ocTheta
        nlinarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, hK]

end Box

/-! ## E. Tower 2 -/

section Tower

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

lemma t2oc_four_div_le {x y a : ℕ} (h : x + a ≤ y) : (4 : ℝ) ^ x / 4 ^ y ≤ (1 / 4) ^ a := by
  rw [div_le_iff₀ (by positivity)]
  have : (4 : ℝ) ^ x * 4 ^ a ≤ 4 ^ y := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) h
  calc (4 : ℝ) ^ x = (1 / 4) ^ a * ((4 : ℝ) ^ x * 4 ^ a) := by
        rw [← mul_assoc, mul_comm ((1 / 4 : ℝ) ^ a), mul_assoc, ← mul_pow]; norm_num
    _ ≤ (1 / 4) ^ a * 4 ^ y := mul_le_mul_of_nonneg_left this (by positivity)

/-- The inner separation scale `D_j = 4^{5 a_j}`. -/
noncomputable def t2ocD (j : ℕ) : ℕ := 4 ^ (5 * t2A j)

/-- The outer separation scale `D'_j = 4^{3 b_j + a_j}`, `b_j = adBNext (t2Win j)`. -/
noncomputable def t2ocD' (j : ℕ) : ℕ := 4 ^ (3 * adBNext (t2Win j) + t2A j)

lemma t2oc_gaps (j : ℕ) :
    1 ≤ t2Rlo j ∧ 2 * t2Rlo j ≤ t2ocD j ∧ 2 * (t2ocD j + 1) ≤ mwWlo (t2Win j) ∧
      mwWlo (t2Win j) ≤ mwWhi (t2Win j) ∧ 2 * mwWhi (t2Win j) ≤ t2ocD' j ∧
      2 * t2ocD' j ≤ t2Rhi j := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := t2_facts j
  have p4 : ∀ {x y : ℕ}, x + 1 ≤ y → 2 * 4 ^ x ≤ 4 ^ y := fun {x y} h =>
    calc 2 * 4 ^ x ≤ 4 * 4 ^ x := by omega
      _ = 4 ^ (x + 1) := by ring
      _ ≤ 4 ^ y := Nat.pow_le_pow_right (by norm_num) h
  unfold t2Rlo t2ocD mwWlo mwWhi t2ocD' t2Rhi
  refine ⟨Nat.one_le_pow _ _ (by norm_num), p4 (by omega), ?_,
    Nat.pow_le_pow_right (by norm_num) (by omega), p4 (by omega), p4 (by omega)⟩
  have h5 : 1 ≤ 4 ^ (5 * t2A j) := Nat.one_le_pow _ _ (by norm_num)
  calc 2 * (4 ^ (5 * t2A j) + 1) ≤ 4 * 4 ^ (5 * t2A j) := by omega
    _ = 4 ^ (5 * t2A j + 1) := by ring
    _ ≤ 4 ^ (2 * t2Win j) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma t2oc_theta_le (C : ℝ) (j : ℕ) :
    t2ocTheta C (t2Rlo j) (t2ocD j) (mwWlo (t2Win j)) (mwWhi (t2Win j)) (t2ocD' j) (t2Rhi j) ≤
      8 * t2ocK C * (1 / 4) ^ j := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := t2_facts j
  have hj := le_t2A j
  have e1 : ((t2ocD j : ℕ) : ℝ) ^ 4 / (mwWlo (t2Win j) : ℕ) =
      (4 : ℝ) ^ (20 * t2A j) / 4 ^ (2 * t2Win j) := by
    unfold t2ocD mwWlo; push_cast; rw [← pow_mul]; ring_nf
  have e2 : ((mwWhi (t2Win j) : ℕ) : ℝ) ^ 3 / (t2ocD' j : ℕ) =
      (4 : ℝ) ^ (3 * adBNext (t2Win j)) / 4 ^ (3 * adBNext (t2Win j) + t2A j) := by
    unfold mwWhi t2ocD'; push_cast; rw [← pow_mul]; ring_nf
  have e3 : ((t2Rlo j : ℕ) : ℝ) ^ 4 / (t2ocD j : ℕ) = (4 : ℝ) ^ (4 * t2A j) / 4 ^ (5 * t2A j) := by
    unfold t2Rlo t2ocD; push_cast; rw [← pow_mul]; ring_nf
  have e4 : ((t2ocD' j : ℕ) : ℝ) ^ 4 / (t2Rhi j : ℕ) =
      (4 : ℝ) ^ (12 * adBNext (t2Win j) + 4 * t2A j) / 4 ^ t2H (t2A j) j := by
    unfold t2ocD' t2Rhi; push_cast; rw [← pow_mul]; ring_nf
  set a := t2A j
  set w := t2Win j
  set b := adBNext (t2Win j)
  set h := t2H a j
  have hK : 0 ≤ t2ocK C := by unfold t2ocK; positivity
  have hq : ∀ {x y : ℕ}, x + a ≤ y → (4 : ℝ) ^ x / 4 ^ y ≤ (1 / 4) ^ j := fun hxy =>
    (t2oc_four_div_le hxy).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  unfold t2ocTheta
  rw [e1, e2, e3, e4]
  have k1 := hq (x := 20 * a) (y := 2 * w) (by omega)
  have k2 := hq (x := 3 * b) (y := 3 * b + a) (by omega)
  have k3 := hq (x := 4 * a) (y := 5 * a) (by omega)
  have k4 := hq (x := 12 * b + 4 * a) (y := h) (by omega)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add k1 k2) k3) k4) hK]

open Classical in
/-- **`InfVol4PairOneSidedOn` holds on tower 2 (0 Props)**, with
`θ'(R) = 8 K (1/4)^{⌊J(R)/2⌋}` for the box infrared constant `C` (`K = t2ocK C`). -/
theorem t2oc_pairOneSidedOn {C : ℝ} (hC0 : 0 < C) (hC : Box4IR C) :
    InfVol4PairOneSidedOn adL t2T t2Rlo (fun j => mwWlo (t2Win j)) (fun j => mwWhi (t2Win j))
      t2Rhi (fun R => 8 * t2ocK C * (1 / 4) ^ (t2J R / 2)) := by
  refine Filter.Eventually.of_forall fun R y x => ?_
  filter_upwards [t2os_box4G_ge_half R] with n hn hy hx j hj u hGy hGx hu
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := t2oc_gaps j
  have hL : 2 ≤ adL R := by have := (t2_window_le_adL hj).2; omega
  have hrhi : t2Rhi j ≤ adL R := (t2Rhi_le_t2Out j).trans (t2Out_le_adL hj)
  have hfar : ∀ z : {v // v ∈ boxFinset 4 (2 * R)}, GoodHarnackPt (adL R) z.1 u.1 →
      t2Rhi j ≤ supDist u.1 z.1 := fun z hz => by
    have := hz.1; rw [supDist_comm_k2] at this; omega
  have hhar : ∀ (z : {v // v ∈ boxFinset 4 (2 * R)}) (hz : z.1 ∈ boxFinset 4 n),
      GoodHarnackPt (adL R) z.1 u.1 → ∀ b : {v // v ∈ boxFinset 4 n},
        supDist u.1 b.1 < t2Rhi j → box4G n b ⟨z.1, hz⟩ ≤ 3 * box4G n u ⟨z.1, hz⟩ := by
    intro z hz hG b hb
    have h1 := box4G_le_Gc n b ⟨z.1, hz⟩
    have h2 := (goodHarnackPt_harnack hL hG b.1 (by omega)).2
    have h3 := hn ⟨z.1, hz⟩ u z.2 hu
    have e1 : Gc (z.1 - b.1) = Gc (b.1 - z.1) := Gc_sub_comm _ _
    have e2 : box4G n ⟨z.1, hz⟩ u = box4G n u ⟨z.1, hz⟩ := twoPt_comm _ _ _ _ _
    simp only at h1 h3
    rw [e1] at h1; rw [e2] at h3
    linarith
  refine (t2oc_box_pair_le hC hC0.le n ⟨y.1, hy⟩ ⟨x.1, hx⟩ u g1 g2 g3 g4 g5 g6
    (hfar y hGy) (hfar x hGx) (hhar y hy hGy) (hhar x hx hGx)).trans ?_
  have hW : ∀ z : {v // v ∈ boxFinset 4 n}, 0 ≤ wInt (ivSingleW n z u) (fun _ => 1) := fun z =>
    tsum_nonneg fun m => mul_nonneg (t2os_singleW_nonneg _ betaC_four_pos.le
      (fun e => unitEdgeCoupling_nonneg _ e) _ _) zero_le_one
  refine mul_le_mul_of_nonneg_right ((t2oc_theta_le C j).trans ?_) (mul_nonneg (hW _) (hW _))
  have hK : 0 ≤ t2ocK C := by unfold t2ocK; positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (t2T_ge hj)) (by positivity)

/-- **Tower-2 one-sided shell bound at 0 Props.** There is `θ ≥ 0`, `θ → 0`, with
`InfVol4T2ShellOneSided5 θ`. -/
theorem exists_infVol4T2ShellOneSided5 :
    ∃ θ : ℕ → ℝ, (∀ R, 0 ≤ θ R) ∧ Tendsto θ atTop (𝓝 0) ∧ InfVol4T2ShellOneSided5 θ := by
  obtain ⟨C, hC0, hC⟩ := box4IR_exists
  have hK : 0 ≤ t2ocK C := by unfold t2ocK; positivity
  have h0 : ∀ R, 0 ≤ 8 * t2ocK C * (1 / 4 : ℝ) ^ (t2J R / 2) := fun R => by positivity
  refine ⟨fun R => 2 * (8 * t2ocK C * (1 / 4) ^ (t2J R / 2)), fun R => by
    have := h0 R; positivity, ?_, infVol4T2ShellOneSided5_of_pair h0 (t2oc_pairOneSidedOn hC0 hC)⟩
  have hp : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := ((hp.comp tendsto_t2J_half).const_mul (8 * t2ocK C)).const_mul 2
  simpa [Function.comp_def, mul_zero] using this

/-- **The master without the one-sided input.** The one-core 4D master of #171 with `hOS`
discharged by `exists_infVol4T2ShellOneSided5`: it rests only on `K2SlackDerivZeroNonneg` and the
single-current box mixing `InfVol4SingleCurrentBoxMixingGood`. -/
theorem adc_4d_master_of_derivZero_singleMix (hD : K2SlackDerivZeroNonneg)
    {ε : ℕ → ℝ} (hε : ∀ R, 0 ≤ ε R) (hεt : Tendsto ε atTop (𝓝 0))
    (hSM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j) t2Good1
        ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨θ, hθ, hθt, hOS⟩ := exists_infVol4T2ShellOneSided5
  exact adc_4d_master_of_derivZero_oneSided_singleMix_viaK3 hD hθ hθt hε hεt (fun _ => hOS) hSM

end Tower

end Triviality
end Ising
end StatMech
