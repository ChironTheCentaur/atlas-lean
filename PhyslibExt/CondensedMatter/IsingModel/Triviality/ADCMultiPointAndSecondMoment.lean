/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBubbleFiniteBranchAndSecondMoment

/-!
# Three-point connectivity and the wide second moment (P35-C16c)

Wave 28 packet. Reference: Aizenman-Duminil-Copin, *Marginal triviality of the scaling limits of
critical 4D Ising and φ⁴₄ models* (Ann. Math. 2021), §6 (second moment of the intersection count).

## What is proved (no named hypothesis unless stated)

* **Part A (cluster sums).** For a finite graph, `mpG S a b` is the two-point function of the
  coupling restricted to `S` (zero off `S`) and `mpMu v S` is the sourceless double-current weight
  of `{notConnComp m v = S}`. Then `Σ_S mpMu v S = Z(∅)²` and
  `Σ_S mpG S x u · mpG S u y · mpMu v S = Z^{xu,uy}[¬ u ↔ v]` (cluster factorization).
* **Part B.** Elementary sum inequalities (`ABC - abc` bracket, four-factor monotonicity).
* **Part C (k = 2, k = 3).** The exact two-pair identity `mp_dce_conn_two_eq`, hence the
  log-free `k = 2` bound `Z^{xu,uy}[u ↔ v] ≤ Z(∅)² (G_{xv}G_{vu}G_{uy} + G_{xu}G_{uv}G_{vy})`
  (`mp_k2_le`, reproved locally; the sibling packet P35-C16b has its own form). For `k = 3`,
  `mpK3Majorant_le_perm6` proves `D ≤ Z(∅)² · Σ_{π ∈ S₃} G(x,π₁)G(π₁,π₂)G(π₂,π₃)G(π₃,y)`, where
  `D = Z(∅)² k2b_V(w) - Σ_S k2b_S(w) μ_v(S)` is the cluster majorant. The one missing step,
  `Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ D`, is the **named Prop `K3ClusterSlack`**. It is proved on both
  diagonals (`v = u`, `w = u`), and was checked numerically by exact enumeration on random small
  graphs (no violation; see the packet's HANDOFF). The six-permutation bound with `C = 1` follows
  from it (`mp_k3_le_perm6_of_clusterSlack`).
* **Part D (re-rooted second moment).** Under #146's re-rooted weight, given the six-permutation
  bounds and Harnack ratios `M₁..M₄ ≥ 1` on `W`,
  `Z_u[N_W²] ≤ 12 M₁M₂M₃M₄ Z_u[1] (2 Σ G(u,v)²G(v,v')² + (Σ G(u,v)²)²)`.
* **Part E (4D box at `β_c(4)`).** For `W` in the `r₂`-ball around `u`,
  `Z_u[N_W²] ≤ 36 M₁M₂M₃M₄ · B_n(u,W) · ivBubble4(2 r₂) · Z_u[1]`, uniformly in `n`
  (`box4_reRooted_secondMoment_le`), and the same from `K3ClusterSlack`
  (`box4_reRooted_secondMoment_le_of_clusterSlack`).
-/

@[expose] public section

open Finset
open scoped BigOperators symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## Part A. Cluster sums on a finite graph -/

section ClusterSums

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma mp_expectationJ_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) : 0 ≤ expectationJ G β J A := by
  rw [current_representation]
  exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ A) (currentSum_empty_pos G β J).le

lemma mp_couplingIn_univ (J : Sym2 V → ℝ) : couplingIn J (univ : Finset V) = J := by
  funext e
  unfold couplingIn
  simp [edgeInside]

lemma mp_couplingIn_nonneg {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (S : Finset V) : ∀ e ∈ G.edgeFinset, 0 ≤ couplingIn J S e := fun e he => by
  unfold couplingIn
  split_ifs
  · exact hJ e he
  · exact le_rfl

lemma mp_twoPt_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a b : V) : 0 ≤ twoPt G β J a b :=
  mp_expectationJ_nonneg G hβ hJ _

lemma mp_twoPt_comm (β : ℝ) (J : Sym2 V → ℝ) (a b : V) : twoPt G β J a b = twoPt G β J b a := by
  unfold twoPt
  rw [pairSrc_comm]

/-- The two-point function of the graph restricted to `S` (couplings inside `S` only), set to `0`
unless both points lie in `S`. -/
noncomputable def mpG (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (a b : V) : ℝ :=
  if a ∈ S ∧ b ∈ S then twoPt G β (couplingIn J S) a b else 0

lemma mpG_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (S : Finset V) (a b : V) : 0 ≤ mpG G β J S a b := by
  unfold mpG
  split_ifs
  · exact mp_twoPt_nonneg G hβ (mp_couplingIn_nonneg G hJ S) a b
  · exact le_rfl

/-- Griffiths II: `G_S(a,b) ≤ G(a,b)`. -/
lemma mpG_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (S : Finset V) (a b : V) : mpG G β J S a b ≤ twoPt G β J a b := by
  unfold mpG
  split_ifs
  · have h := expectationJ_couplingIn_mono G hβ hJ (Finset.subset_univ S) (pairSrc a b)
    rw [mp_couplingIn_univ] at h
    exact h
  · exact mp_twoPt_nonneg G hβ hJ a b

lemma mpG_comm (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (a b : V) :
    mpG G β J S a b = mpG G β J S b a := by
  unfold mpG
  by_cases h : a ∈ S ∧ b ∈ S
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, mp_twoPt_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩]

lemma mpG_self (β : ℝ) (J : Sym2 V → ℝ) {S : Finset V} {a : V} (ha : a ∈ S) :
    mpG G β J S a a = 1 := by
  unfold mpG
  rw [ite_eq_left ⟨ha, ha⟩, twoPt_self]

lemma mpG_of_not_mem_right (β : ℝ) (J : Sym2 V → ℝ) {S : Finset V} {a b : V} (hb : b ∉ S) :
    mpG G β J S a b = 0 := by
  unfold mpG
  rw [ite_eq_right fun h => hb h.2]

lemma mpG_of_not_mem_left (β : ℝ) (J : Sym2 V → ℝ) {S : Finset V} {a b : V} (ha : a ∉ S) :
    mpG G β J S a b = 0 := by
  unfold mpG
  rw [ite_eq_right fun h => ha h.1]

/-- The cluster weight `μ_v(S) = Z^{∅,∅}[V ∖ C(v) = S]` of a sourceless double current. -/
noncomputable def mpMu (β : ℝ) (J : Sym2 V → ℝ) (v : V) (S : Finset V) : ℝ :=
  doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m v = S)

lemma mpMu_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (v : V) (S : Finset V) : 0 ≤ mpMu G β J v S :=
  doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _

/-- An impossible event has weight `0`. -/
lemma mp_dce_eq_zero (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] (hP : ∀ m, ¬ P m) : doubleCurrentEventSum G β J A B P = 0 := by
  unfold doubleCurrentEventSum
  refine (tsum_congr fun pq => ?_).trans tsum_zero
  rw [ite_eq_right (hP _), mul_zero]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma mp_not_mem_notConnComp_self (m : Current V) (v : V) : v ∉ notConnComp G m v := by
  rw [mem_notConnComp]
  exact fun h => h (CurrentConnected.refl G m v)

lemma mpMu_of_mem (β : ℝ) (J : Sym2 V → ℝ) {v : V} {S : Finset V} (hv : v ∈ S) :
    mpMu G β J v S = 0 :=
  mp_dce_eq_zero G β J ∅ ∅ _ fun m h => mp_not_mem_notConnComp_self G m v (h ▸ hv)

/-- **Partition by the cluster of `v`:** `Z^{A,B}[P] = Σ_S Z^{A,B}[P ∧ V ∖ C(v) = S]`. -/
lemma mp_dce_partition (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] (v : V) :
    ∑ S : Finset V, doubleCurrentEventSum G β J A B (fun m => P m ∧ notConnComp G m v = S) =
      doubleCurrentEventSum G β J A B P := by
  have h := Summable.tsum_finsetSum (s := (univ : Finset (Finset V))) fun S _ =>
    summable_doubleCurrentEvent G β J A B (fun m => P m ∧ notConnComp G m v = S)
  unfold doubleCurrentEventSum
  rw [← h]
  refine tsum_congr fun pq => ?_
  rw [← Finset.mul_sum]
  congr 1
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  by_cases hP : P m
  · rw [Finset.sum_eq_single (notConnComp G m v), ite_eq_left ⟨hP, rfl⟩, ite_eq_left hP]
    · intro S _ hne
      exact ite_eq_right fun h => hne h.2.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hP]
    exact Finset.sum_eq_zero fun S _ => ite_eq_right fun h => hP h.1

open Classical in
/-- `Σ_S μ_v(S) = Z(∅)²`. -/
lemma mp_sum_mpMu (β : ℝ) (J : Sym2 V → ℝ) (v : V) :
    ∑ S : Finset V, mpMu G β J v S = currentSum G β J ∅ ^ 2 := by
  have h := mp_dce_partition G β J ∅ ∅ (fun _ => True) v
  have h0 : doubleCurrentEventSum G β J ∅ ∅ (fun _ => True) = currentSum G β J ∅ ^ 2 := by
    rw [sq]; convert dce_true_ws G β J ∅ ∅
  rw [← h0, ← h]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold mpMu
  exact dce_congr_ws G β J ∅ ∅ fun m => by simp

open Classical in
/-- **One source pair, cluster sum:**
`Σ_S G_S(a,b) μ_v(S) = Z^{ab,∅}[b ↮ v]`. -/
lemma mp_cluster_sum_one (β : ℝ) (J : Sym2 V → ℝ) (a b v : V) :
    ∑ S : Finset V, mpG G β J S a b * mpMu G β J v S =
      doubleCurrentEventSum G β J (pairSrc a b) ∅ (fun m => ¬ CurrentConnected G m b v) := by
  rw [← mp_dce_partition G β J (pairSrc a b) ∅ (fun m => ¬ CurrentConnected G m b v) v]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hv : v ∈ S
  · rw [mpMu_of_mem G β J hv, mul_zero]
    exact (mp_dce_eq_zero G β J _ _
      (fun m => ¬ CurrentConnected G m b v ∧ notConnComp G m v = S) fun m h =>
      mp_not_mem_notConnComp_self G m v (h.2 ▸ hv)).symm
  by_cases hab : a ∈ S ∧ b ∈ S
  · have hA : pairSrc a b ⊆ S := pairSrc_subset_ws hab.1 hab.2
    have hcongr := dce_congr_ws G β J (pairSrc a b) ∅
      (P := fun m => ¬ CurrentConnected G m b v ∧ notConnComp G m v = S)
      (Q := fun m => notConnComp G m v = S) fun m => by
        refine ⟨fun h => h.2, fun h => ⟨fun hc => ?_, h⟩⟩
        have hb : b ∈ notConnComp G m v := h ▸ hab.2
        rw [mem_notConnComp] at hb
        exact hb (CurrentConnected.symm G hc)
    rw [hcongr, dce_cluster_factor_ws G β J S (pairSrc a b) ∅ v hv hA (Finset.empty_subset S),
      expectationJ_empty, mul_one]
    unfold mpG mpMu twoPt
    rw [ite_eq_left hab]
  · unfold mpG
    rw [ite_eq_right hab, zero_mul]
    rw [dce_add_sourceConn_ws G β J ∅ a b]
    refine (mp_dce_eq_zero G β J _ _ _ fun m h => ?_).symm
    obtain ⟨⟨hbv, hS⟩, hab'⟩ := h
    by_cases hb : b ∈ S
    · have ha : a ∉ S := fun ha => hab ⟨ha, hb⟩
      have ha' : a ∉ notConnComp G m v := hS ▸ ha
      rw [mem_notConnComp, not_not] at ha'
      exact hbv (CurrentConnected.symm G (CurrentConnected.trans G ha' hab'))
    · have hb' : b ∉ notConnComp G m v := hS ▸ hb
      rw [mem_notConnComp, not_not] at hb'
      exact hbv (CurrentConnected.symm G hb')

open Classical in
/-- **Two source pairs through `u`, cluster sum:**
`Σ_S G_S(x,u) G_S(u,y) μ_v(S) = Z^{xu,uy}[u ↮ v]`. -/
lemma mp_cluster_sum_two (β : ℝ) (J : Sym2 V → ℝ) (x u y v : V) :
    ∑ S : Finset V, mpG G β J S x u * mpG G β J S u y * mpMu G β J v S =
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => ¬ CurrentConnected G m u v) := by
  rw [← mp_dce_partition G β J (pairSrc x u) (pairSrc u y)
    (fun m => ¬ CurrentConnected G m u v) v]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hv : v ∈ S
  · rw [mpMu_of_mem G β J hv, mul_zero]
    exact (mp_dce_eq_zero G β J _ _
      (fun m => ¬ CurrentConnected G m u v ∧ notConnComp G m v = S) fun m h =>
      mp_not_mem_notConnComp_self G m v (h.2 ▸ hv)).symm
  by_cases hall : x ∈ S ∧ u ∈ S ∧ y ∈ S
  · have hA : pairSrc x u ⊆ S := pairSrc_subset_ws hall.1 hall.2.1
    have hB : pairSrc u y ⊆ S := pairSrc_subset_ws hall.2.1 hall.2.2
    have hcongr := dce_congr_ws G β J (pairSrc x u) (pairSrc u y)
      (P := fun m => ¬ CurrentConnected G m u v ∧ notConnComp G m v = S)
      (Q := fun m => notConnComp G m v = S) fun m => by
        refine ⟨fun h => h.2, fun h => ⟨fun hc => ?_, h⟩⟩
        have hu : u ∈ notConnComp G m v := h ▸ hall.2.1
        rw [mem_notConnComp] at hu
        exact hu (CurrentConnected.symm G hc)
    rw [hcongr, dce_cluster_factor_ws G β J S (pairSrc x u) (pairSrc u y) v hv hA hB]
    unfold mpG mpMu twoPt
    rw [ite_eq_left ⟨hall.1, hall.2.1⟩, ite_eq_left ⟨hall.2.1, hall.2.2⟩]
  · have hzero : mpG G β J S x u * mpG G β J S u y = 0 := by
      by_cases h1 : x ∈ S ∧ u ∈ S
      · rw [mpG_of_not_mem_right G β J (fun hy => hall ⟨h1.1, h1.2, hy⟩), mul_zero]
      · by_cases hx : x ∈ S
        · rw [mpG_of_not_mem_right G β J (fun hu => h1 ⟨hx, hu⟩), zero_mul]
        · rw [mpG_of_not_mem_left G β J hx, zero_mul]
    rw [hzero, zero_mul]
    rw [dce_add_sourceConn_ws G β J (pairSrc u y) x u, doubleCurrentEventSum_swap,
      dce_add_sourceConn_ws G β J _ u y]
    refine (mp_dce_eq_zero G β J _ _ _ fun m h => ?_).symm
    obtain ⟨⟨⟨huv, hS⟩, hxu⟩, huy⟩ := h
    have key : ∀ z, CurrentConnected G m z u → z ∈ S := fun z hz => by
      by_contra hz'
      have hz'' : z ∉ notConnComp G m v := hS ▸ hz'
      rw [mem_notConnComp, not_not] at hz''
      exact huv (CurrentConnected.symm G (CurrentConnected.trans G hz'' hz))
    exact hall ⟨key x hxu, key u (CurrentConnected.refl G m u),
      key y (CurrentConnected.symm G huy)⟩

open Classical in
/-- `Z^{ab,∅}[b ↮ v] = Z(∅)² (G(a,b) - G(a,v) G(v,b))` (one connection by switching). -/
lemma mp_dce_notConn_one (β : ℝ) (J : Sym2 V → ℝ) (a b v : V) :
    doubleCurrentEventSum G β J (pairSrc a b) ∅ (fun m => ¬ CurrentConnected G m b v) =
      currentSum G β J ∅ ^ 2 *
        (twoPt G β J a b - twoPt G β J a v * twoPt G β J v b) := by
  classical
  have hsplit := dce_split_ws G β J (pairSrc a b) ∅ (fun _ => True)
    (fun m => CurrentConnected G m b v)
  have h0 : doubleCurrentEventSum G β J (pairSrc a b) ∅ (fun _ => True) =
      currentSum G β J (pairSrc a b) * currentSum G β J ∅ := by
    convert dce_true_ws G β J (pairSrc a b) ∅
  rw [h0] at hsplit
  have h1 : doubleCurrentEventSum G β J (pairSrc a b) ∅
      (fun m => True ∧ CurrentConnected G m b v) =
      currentSum G β J (pairSrc a v) * currentSum G β J (pairSrc b v) := by
    rw [dce_congr_ws G β J _ _ (Q := fun m => CurrentConnected G m b v) fun m => by simp]
    convert dce_conn_eq_ws G β J (pairSrc a b) b v using 2
    rw [pairSrc_comm a b, pairSrc_symmDiff_pairSrc]
  have h2 : doubleCurrentEventSum G β J (pairSrc a b) ∅
      (fun m => True ∧ ¬ CurrentConnected G m b v) =
      doubleCurrentEventSum G β J (pairSrc a b) ∅ (fun m => ¬ CurrentConnected G m b v) :=
    dce_congr_ws G β J _ _ fun m => by simp
  rw [h1, h2] at hsplit
  rw [currentSum_pairSrc_eq, currentSum_pairSrc_eq, currentSum_pairSrc_eq] at hsplit
  rw [mp_twoPt_comm G β J v b]
  linarith

/-- **First-moment identity:** `Σ_S G_S(a,b) μ_v(S) = Z(∅)² (G(a,b) - G(a,v) G(v,b))`. -/
lemma mp_sum_mpG (β : ℝ) (J : Sym2 V → ℝ) (a b v : V) :
    ∑ S : Finset V, mpG G β J S a b * mpMu G β J v S =
      currentSum G β J ∅ ^ 2 * (twoPt G β J a b - twoPt G β J a v * twoPt G β J v b) := by
  rw [mp_cluster_sum_one, mp_dce_notConn_one]

end ClusterSums

/-! ## Part B. Real-algebra helpers for sums against a nonnegative weight -/

section SumAlgebra

variable {ι : Type*}

/-- `Σ ab μ ≥ A Σ bμ + B Σ aμ - AB Σ μ` for `0 ≤ a ≤ A`, `0 ≤ b ≤ B`, `μ ≥ 0`
(pointwise `(A - a)(B - b) ≥ 0`). -/
lemma mp_sum_pair_ge (s : Finset ι) (μ a b : ι → ℝ) (A B : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (haA : ∀ i, a i ≤ A) (hbB : ∀ i, b i ≤ B) :
    A * ∑ i ∈ s, b i * μ i + B * ∑ i ∈ s, a i * μ i - A * B * ∑ i ∈ s, μ i ≤
      ∑ i ∈ s, a i * b i * μ i := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : 0 ≤ (A - a i) * (B - b i) := mul_nonneg (sub_nonneg.mpr (haA i)) (sub_nonneg.mpr (hbB i))
  nlinarith [mul_nonneg h (hμ i)]

/-- `ABC Σ μ - Σ abc μ ≤ BC (A Σμ - Σ aμ) + AC (B Σμ - Σ bμ) + AB (C Σμ - Σ cμ)` for
`0 ≤ a ≤ A`, `0 ≤ b ≤ B`, `0 ≤ c ≤ C`, `μ ≥ 0`. -/
lemma mp_sum_triple_le (s : Finset ι) (μ a b c : ι → ℝ) (A B C : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (haA : ∀ i, a i ≤ A) (hbB : ∀ i, b i ≤ B) (hcC : ∀ i, c i ≤ C) :
    A * B * C * ∑ i ∈ s, μ i - ∑ i ∈ s, a i * b i * c i * μ i ≤
      B * C * (A * ∑ i ∈ s, μ i - ∑ i ∈ s, a i * μ i) +
        A * C * (B * ∑ i ∈ s, μ i - ∑ i ∈ s, b i * μ i) +
          A * B * (C * ∑ i ∈ s, μ i - ∑ i ∈ s, c i * μ i) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hA : 0 ≤ A := (ha i).trans (haA i)
  have hB : 0 ≤ B := (hb i).trans (hbB i)
  have hC : 0 ≤ C := (hc i).trans (hcC i)
  have e : A * B * C - a i * b i * c i =
      B * C * (A - a i) + a i * C * (B - b i) + a i * b i * (C - c i) := by ring
  have h1 : a i * C * (B - b i) ≤ A * C * (B - b i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (haA i) hC)
      (sub_nonneg.mpr (hbB i))
  have h2 : a i * b i * (C - c i) ≤ A * B * (C - c i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (haA i) (hbB i) (hb i) hA) (sub_nonneg.mpr (hcC i))
  have key : A * B * C - a i * b i * c i ≤
      B * C * (A - a i) + A * C * (B - b i) + A * B * (C - c i) := by
    rw [e]; linarith
  have := mul_le_mul_of_nonneg_right key (hμ i)
  nlinarith [this]

/-- `a b c d ≤ a' b c d'` for `a ≤ a'`, `d ≤ d'` and nonnegative entries. -/
lemma mp_mul4_le {a a' b c d d' : ℝ} (ha : a ≤ a') (hd : d ≤ d') (ha0 : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd0 : 0 ≤ d) : a * b * c * d ≤ a' * b * c * d' :=
  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hb) hc) hd hd0
    (mul_nonneg (mul_nonneg (ha0.trans ha) hb) hc)

end SumAlgebra

/-! ## Part C. Two- and three-point connectivity -/

section ThreePoint

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Exact two-pair identity:**
`Z^{xu,uy}[u ↔ v] = Z(∅)² G(x,u) G(u,y) - Σ_S G_S(x,u) G_S(u,y) μ_v(S)`. -/
lemma mp_dce_conn_two_eq (β : ℝ) (J : Sym2 V → ℝ) (x u y v : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y) (fun m => CurrentConnected G m u v) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J x u * twoPt G β J u y) -
        ∑ S : Finset V, mpG G β J S x u * mpG G β J S u y * mpMu G β J v S := by
  have hsplit := dce_split_ws G β J (pairSrc x u) (pairSrc u y) (fun _ => True)
    (fun m => CurrentConnected G m u v)
  have h0 : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y) (fun _ => True) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J x u * twoPt G β J u y) := by
    have := dce_true_ws G β J (pairSrc x u) (pairSrc u y)
    rw [currentSum_pairSrc_eq, currentSum_pairSrc_eq] at this
    rw [show currentSum G β J ∅ ^ 2 * (twoPt G β J x u * twoPt G β J u y) =
      twoPt G β J x u * currentSum G β J ∅ * (twoPt G β J u y * currentSum G β J ∅) by ring]
    convert this
  have h1 : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
      (fun m => True ∧ CurrentConnected G m u v) =
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v) := dce_congr_ws G β J _ _ fun m => by simp
  have h2 : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
      (fun m => True ∧ ¬ CurrentConnected G m u v) =
      ∑ S : Finset V, mpG G β J S x u * mpG G β J S u y * mpMu G β J v S := by
    rw [mp_cluster_sum_two]
    exact dce_congr_ws G β J _ _ fun m => by simp
  rw [h0, h1, h2] at hsplit
  linarith

open Classical in
/-- **The `k = 2` bound (any finite ferromagnetic graph, all points):**
`Z^{xu,uy}[u ↔ v] ≤ Z(∅)² (G(x,u) G(u,v) G(v,y) + G(x,v) G(v,u) G(u,y))`.
Condition on the cluster of `v` and use `(G(x,u) - G_S(x,u))(G(u,y) - G_S(u,y)) ≥ 0`.
(Also proved, in a different form, as `dce_k2_le` in P35-C16b.) -/
theorem mp_k2_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x u y v : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y) (fun m => CurrentConnected G m u v) ≤
      currentSum G β J ∅ ^ 2 * (twoPt G β J x u * twoPt G β J u v * twoPt G β J v y +
        twoPt G β J x v * twoPt G β J v u * twoPt G β J u y) := by
  rw [mp_dce_conn_two_eq]
  have hlow := mp_sum_pair_ge univ (mpMu G β J v) (fun S => mpG G β J S x u)
    (fun S => mpG G β J S u y) (twoPt G β J x u) (twoPt G β J u y)
    (mpMu_nonneg G hβ hJ v) (fun S => mpG_le G hβ hJ S x u) (fun S => mpG_le G hβ hJ S u y)
  rw [mp_sum_mpG, mp_sum_mpG, mp_sum_mpMu] at hlow
  rw [mp_twoPt_comm G β J u v] at hlow ⊢
  nlinarith [hlow]

/-- The `k = 2` majorant of `G_S`: `G_S(x,u) G_S(u,w) G_S(w,y) + G_S(x,w) G_S(w,u) G_S(u,y)`. -/
noncomputable def mpK2B (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (x u y w : V) : ℝ :=
  mpG G β J S x u * mpG G β J S u w * mpG G β J S w y +
    mpG G β J S x w * mpG G β J S w u * mpG G β J S u y

/-- **The cluster majorant** `D = Z(∅)² · k2b_V(w) - Σ_S k2b_S(w) μ_v(S)`: the drop of the `k = 2`
majorant at `w` when the cluster of `v` is removed. -/
noncomputable def mpK3Majorant (β : ℝ) (J : Sym2 V → ℝ) (x y u v w : V) : ℝ :=
  currentSum G β J ∅ ^ 2 * (twoPt G β J x u * twoPt G β J u w * twoPt G β J w y +
      twoPt G β J x w * twoPt G β J w u * twoPt G β J u y) -
    ∑ S : Finset V, mpK2B G β J S x u y w * mpMu G β J v S

/-- The six-permutation tree sum `Σ_{π ∈ S₃(u,v,w)} G(x,π₁) G(π₁,π₂) G(π₂,π₃) G(π₃,y)`. -/
noncomputable def mpPerm6 (β : ℝ) (J : Sym2 V → ℝ) (x y u v w : V) : ℝ :=
  twoPt G β J x u * twoPt G β J u v * twoPt G β J v w * twoPt G β J w y +
    twoPt G β J x u * twoPt G β J u w * twoPt G β J w v * twoPt G β J v y +
    twoPt G β J x v * twoPt G β J v u * twoPt G β J u w * twoPt G β J w y +
    twoPt G β J x v * twoPt G β J v w * twoPt G β J w u * twoPt G β J u y +
    twoPt G β J x w * twoPt G β J w u * twoPt G β J u v * twoPt G β J v y +
    twoPt G β J x w * twoPt G β J w v * twoPt G β J v u * twoPt G β J u y

/-- **Bracket bound (0 Props):** removing the cluster of `v` lowers `G(p,q) G(q,r) G(r,s)` by at
most the three trees through `v`:
`Z² G_{pq} G_{qr} G_{rs} - Σ_S G_S(p,q) G_S(q,r) G_S(r,s) μ_v(S)
  ≤ Z² (G_{pv} G_{vq} G_{qr} G_{rs} + G_{pq} G_{qv} G_{vr} G_{rs}
    + G_{pq} G_{qr} G_{rv} G_{vs})`. -/
theorem mp_triple_bracket {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (p q r s v : V) :
    currentSum G β J ∅ ^ 2 * (twoPt G β J p q * twoPt G β J q r * twoPt G β J r s) -
        ∑ S : Finset V, mpG G β J S p q * mpG G β J S q r * mpG G β J S r s * mpMu G β J v S ≤
      currentSum G β J ∅ ^ 2 *
        (twoPt G β J p v * twoPt G β J v q * twoPt G β J q r * twoPt G β J r s +
          twoPt G β J p q * twoPt G β J q v * twoPt G β J v r * twoPt G β J r s +
          twoPt G β J p q * twoPt G β J q r * twoPt G β J r v * twoPt G β J v s) := by
  have h := mp_sum_triple_le univ (mpMu G β J v) (fun S => mpG G β J S p q)
    (fun S => mpG G β J S q r) (fun S => mpG G β J S r s) (twoPt G β J p q) (twoPt G β J q r)
    (twoPt G β J r s) (mpMu_nonneg G hβ hJ v) (fun S => mpG_nonneg G hβ hJ S p q)
    (fun S => mpG_nonneg G hβ hJ S q r) (fun S => mpG_nonneg G hβ hJ S r s)
    (fun S => mpG_le G hβ hJ S p q) (fun S => mpG_le G hβ hJ S q r)
    (fun S => mpG_le G hβ hJ S r s)
  rw [mp_sum_mpG, mp_sum_mpG, mp_sum_mpG, mp_sum_mpMu] at h
  have e : currentSum G β J ∅ ^ 2 * (twoPt G β J p q * twoPt G β J q r * twoPt G β J r s) =
      twoPt G β J p q * twoPt G β J q r * twoPt G β J r s * currentSum G β J ∅ ^ 2 := by ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  ring

/-- **The cluster majorant is at most the six-permutation tree sum (0 Props).** -/
theorem mpK3Majorant_le_perm6 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v w : V) :
    mpK3Majorant G β J x y u v w ≤ currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w := by
  have h1 := mp_triple_bracket G hβ hJ x u w y v
  have h2 := mp_triple_bracket G hβ hJ x w u y v
  have hs : ∑ S : Finset V, mpK2B G β J S x u y w * mpMu G β J v S =
      ∑ S : Finset V, mpG G β J S x u * mpG G β J S u w * mpG G β J S w y * mpMu G β J v S +
        ∑ S : Finset V, mpG G β J S x w * mpG G β J S w u * mpG G β J S u y * mpMu G β J v S := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold mpK2B
    ring
  unfold mpK3Majorant mpPerm6
  rw [hs]
  nlinarith [h1, h2]

open Classical in
/-- **Named Prop (P35-C16c): the cluster-averaged `k = 2` slack inequality.**
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ D(x,y,u,v,w)` with `D = mpK3Majorant`. Writing
`slack_S(w) = k2b_S(w) - Z_S^{xu,uy}[u ↔ w]/Z_S(∅)²` for the slack of the `k = 2` bound in the
graph restricted to `S`, this is `Σ_{S ∋ u} μ_v(S) slack_S(w) ≤ Z(∅)² slack_V(w)` (cluster
factorization), which follows from monotonicity of the slack under deleting vertices. It holds
on both diagonals `v = u` and `w = u` (`k3ClusterSlack_left_self`, `k3ClusterSlack_right_self`);
the general case is checked by exact enumeration, not proved. -/
def K3ClusterSlack (β : ℝ) (J : Sym2 V → ℝ) (x y u v w : V) : Prop :=
  doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
      (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) ≤
    mpK3Majorant G β J x y u v w

open Classical in
/-- **The `k = 3` six-permutation bound with constant `1`, from the named Prop:**
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ Z(∅)² Σ_{π ∈ S₃(u,v,w)} G(x,π₁) G(π₁,π₂) G(π₂,π₃) G(π₃,y)`. -/
theorem mp_k3_le_perm6_of_clusterSlack {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v w : V) (h : K3ClusterSlack G β J x y u v w) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) ≤
      currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w :=
  h.trans (mpK3Majorant_le_perm6 G hβ hJ x y u v w)

/-- **Sanity, left diagonal (0 Props):** the named Prop holds at `v = u`; there it is the `k = 2`
bound. -/
theorem k3ClusterSlack_left_self {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u w : V) : K3ClusterSlack G β J x y u u w := by
  classical
  have hzero : ∑ S : Finset V, mpK2B G β J S x u y w * mpMu G β J u S = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hu : u ∈ S
    · rw [mpMu_of_mem G β J hu, mul_zero]
    · unfold mpK2B
      rw [mpG_of_not_mem_right G β J hu, mpG_of_not_mem_right G β J hu]
      ring
  unfold K3ClusterSlack mpK3Majorant
  rw [hzero, sub_zero]
  have hk2 := mp_k2_le G hβ hJ x u y w
  refine le_of_eq_of_le ?_ hk2
  exact dce_congr_ws G β J _ _
    (P := fun m => CurrentConnected G m u u ∧ CurrentConnected G m u w)
    (Q := fun m => CurrentConnected G m u w)
    fun m => ⟨fun h => h.2, fun h => ⟨CurrentConnected.refl G m u, h⟩⟩

/-- **Sanity, right diagonal (0 Props):** the named Prop holds at `w = u`; there `D` is twice the
two-pair connection weight. -/
theorem k3ClusterSlack_right_self {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v : V) : K3ClusterSlack G β J x y u v u := by
  classical
  have hK : ∀ S : Finset V, mpK2B G β J S x u y u = 2 * (mpG G β J S x u * mpG G β J S u y) := by
    intro S
    unfold mpK2B
    by_cases hu : u ∈ S
    · rw [mpG_self G β J hu]; ring
    · rw [mpG_of_not_mem_right G β J hu]; ring
  have hsum : ∑ S : Finset V, mpK2B G β J S x u y u * mpMu G β J v S =
      2 * ∑ S : Finset V, mpG G β J S x u * mpG G β J S u y * mpMu G β J v S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [hK]; ring
  have hconn := mp_dce_conn_two_eq G β J x u y v
  have hnn := doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc x u) (pairSrc u y)
    (fun m => CurrentConnected G m u v)
  have hev : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
      (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u u) =
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v) :=
    dce_congr_ws G β J _ _ (P := fun m => CurrentConnected G m u v ∧ CurrentConnected G m u u)
      (Q := fun m => CurrentConnected G m u v)
      fun m => ⟨fun h => h.1, fun h => ⟨h, CurrentConnected.refl G m u⟩⟩
  unfold K3ClusterSlack mpK3Majorant
  rw [hsum, hev, twoPt_self]
  linarith

end ThreePoint

/-! ## Part D. The re-rooted wide second moment under Harnack -/

section SecondMomentUpper

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Harnack division of the six trees:** if `G(x₁,z) ≤ M₁ G(x₁,u)` and `G(z,x₂) ≤ M₂ G(u,x₂)` at
`z = v, w` with `M₁, M₂ ≥ 1`, then `Σ_{π} G(x₁,π₁)…G(π₃,x₂) ≤ 2 M₁ M₂ G(x₁,u) G(u,x₂) X`, with
`X = G(u,v) G(v,w) + G(u,w) G(w,v) + G(u,v) G(u,w)`. -/
theorem mpPerm6_le_harnack {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ u v w : V) {M₁ M₂ : ℝ} (hM₁ : 1 ≤ M₁)
    (hM₂ : 1 ≤ M₂) (h₁v : twoPt G β J x₁ v ≤ M₁ * twoPt G β J x₁ u)
    (h₁w : twoPt G β J x₁ w ≤ M₁ * twoPt G β J x₁ u)
    (h₂v : twoPt G β J v x₂ ≤ M₂ * twoPt G β J u x₂)
    (h₂w : twoPt G β J w x₂ ≤ M₂ * twoPt G β J u x₂) :
    mpPerm6 G β J x₁ x₂ u v w ≤
      2 * M₁ * M₂ * (twoPt G β J x₁ u * twoPt G β J u x₂) *
        (twoPt G β J u v * twoPt G β J v w + twoPt G β J u w * twoPt G β J w v +
          twoPt G β J u v * twoPt G β J u w) := by
  have t0 := mp_twoPt_nonneg G hβ hJ
  have cvu := mp_twoPt_comm G β J v u
  have cwu := mp_twoPt_comm G β J w u
  have cwv := mp_twoPt_comm G β J w v
  set P := twoPt G β J x₁ u * twoPt G β J u x₂
  set a := twoPt G β J u v
  set b := twoPt G β J v w
  set c := twoPt G β J u w
  have hP : 0 ≤ P := mul_nonneg (t0 _ _) (t0 _ _)
  have ha : 0 ≤ a := t0 _ _
  have hb : 0 ≤ b := t0 _ _
  have hc : 0 ≤ c := t0 _ _
  -- the six trees, one by one
  have T1 : twoPt G β J x₁ u * a * b * twoPt G β J w x₂ ≤
      twoPt G β J x₁ u * a * b * (M₂ * twoPt G β J u x₂) :=
    mp_mul4_le le_rfl h₂w (t0 _ _) ha hb (t0 _ _)
  have T2 : twoPt G β J x₁ u * c * twoPt G β J w v * twoPt G β J v x₂ ≤
      twoPt G β J x₁ u * c * twoPt G β J w v * (M₂ * twoPt G β J u x₂) :=
    mp_mul4_le le_rfl h₂v (t0 _ _) hc (t0 _ _) (t0 _ _)
  have T3 : twoPt G β J x₁ v * twoPt G β J v u * c * twoPt G β J w x₂ ≤
      (M₁ * twoPt G β J x₁ u) * twoPt G β J v u * c * (M₂ * twoPt G β J u x₂) :=
    mp_mul4_le h₁v h₂w (t0 _ _) (t0 _ _) hc (t0 _ _)
  have T4 : twoPt G β J x₁ v * b * twoPt G β J w u * twoPt G β J u x₂ ≤
      (M₁ * twoPt G β J x₁ u) * b * twoPt G β J w u * twoPt G β J u x₂ :=
    mp_mul4_le h₁v le_rfl (t0 _ _) hb (t0 _ _) (t0 _ _)
  have T5 : twoPt G β J x₁ w * twoPt G β J w u * a * twoPt G β J v x₂ ≤
      (M₁ * twoPt G β J x₁ u) * twoPt G β J w u * a * (M₂ * twoPt G β J u x₂) :=
    mp_mul4_le h₁w h₂v (t0 _ _) (t0 _ _) ha (t0 _ _)
  have T6 : twoPt G β J x₁ w * twoPt G β J w v * twoPt G β J v u * twoPt G β J u x₂ ≤
      (M₁ * twoPt G β J x₁ u) * twoPt G β J w v * twoPt G β J v u * twoPt G β J u x₂ :=
    mp_mul4_le h₁w le_rfl (t0 _ _) (t0 _ _) (t0 _ _) (t0 _ _)
  unfold mpPerm6
  rw [cvu, cwu, cwv] at *
  have hsum : M₁ + M₂ ≤ 2 * M₁ * M₂ := by nlinarith
  have hX : 0 ≤ P * (a * b + c * b) := mul_nonneg hP (by positivity)
  have hX2 : 0 ≤ P * (a * c) := mul_nonneg hP (mul_nonneg ha hc)
  calc _ ≤ twoPt G β J x₁ u * a * b * (M₂ * twoPt G β J u x₂) +
        twoPt G β J x₁ u * c * b * (M₂ * twoPt G β J u x₂) +
        (M₁ * twoPt G β J x₁ u) * a * c * (M₂ * twoPt G β J u x₂) +
        (M₁ * twoPt G β J x₁ u) * b * c * twoPt G β J u x₂ +
        (M₁ * twoPt G β J x₁ u) * c * a * (M₂ * twoPt G β J u x₂) +
        (M₁ * twoPt G β J x₁ u) * b * a * twoPt G β J u x₂ := by linarith
    _ = (M₁ + M₂) * (P * (a * b + c * b)) + 2 * M₁ * M₂ * (P * (a * c)) := by ring
    _ ≤ 2 * M₁ * M₂ * (P * (a * b + c * b)) + 2 * M₁ * M₂ * (P * (a * c)) := by
        gcongr
    _ = _ := by ring

/-- `Z^{ab,∅}[a ↔ u] = Z(∅)² G(a,u) G(u,b)`. -/
lemma mp_dce_conn_source (β : ℝ) (J : Sym2 V → ℝ) (a b u : V)
    [DecidablePred fun m => CurrentConnected G m a u] :
    doubleCurrentEventSum G β J (pairSrc a b) ∅ (fun m => CurrentConnected G m a u) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J a u * twoPt G β J u b) := by
  have h := dce_conn_eq_ws G β J (pairSrc a b) a u
  rw [pairSrc_symmDiff_pairSrc, currentSum_pairSrc_eq, currentSum_pairSrc_eq,
    mp_twoPt_comm G β J b u] at h
  rw [show currentSum G β J ∅ ^ 2 * (twoPt G β J a u * twoPt G β J u b) =
    twoPt G β J u b * currentSum G β J ∅ * (twoPt G β J a u * currentSum G β J ∅) by ring]
  convert h

open Classical in
/-- **Re-rooted wide second moment under Harnack (finite graphs), from the `k = 3` bound.**
Under #111's re-rooted weight (sources `x₁x₂, ∅, x₃x₄, ∅`, weighted by `u ∈ C₁ ∩ C₂`), if the
six-permutation bound holds for `(x₁,x₂)` and `(x₃,x₄)` at all `v, v' ∈ W` and Harnack holds on `W`,
`Z_u[N_W²] ≤ 12 M₁M₂M₃M₄ · Z_u[1] · (2 Σ_{v,v'∈W} G(u,v)² G(v,v')² + (Σ_{v∈W} G(u,v)²)²)`. -/
theorem mp_reRooted_secondMoment_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V)
    {M₁ M₂ M₃ M₄ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃) (hM₄ : 1 ≤ M₄)
    (hH₁ : ∀ z ∈ W, twoPt G β J x₁ z ≤ M₁ * twoPt G β J x₁ u)
    (hH₂ : ∀ z ∈ W, twoPt G β J z x₂ ≤ M₂ * twoPt G β J u x₂)
    (hH₃ : ∀ z ∈ W, twoPt G β J x₃ z ≤ M₃ * twoPt G β J x₃ u)
    (hH₄ : ∀ z ∈ W, twoPt G β J z x₄ ≤ M₄ * twoPt G β J u x₄)
    (hk₁ : ∀ v ∈ W, ∀ v' ∈ W, doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') ≤
      currentSum G β J ∅ ^ 2 * mpPerm6 G β J x₁ x₂ u v v')
    (hk₂ : ∀ v ∈ W, ∀ v' ∈ W, doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') ≤
      currentSum G β J ∅ ^ 2 * mpPerm6 G β J x₃ x₄ u v v') :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2) ^ 2) ≤
      12 * (M₁ * M₂ * M₃ * M₄) *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) *
        (2 * ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2 +
          (∑ v ∈ W, twoPt G β J u v ^ 2) ^ 2) := by
  have t0 := mp_twoPt_nonneg G hβ hJ
  rw [wInt_reRooted_pairConnCount_sq_eq G hβ hJ, wInt_reRootedWeight_one G hβ hJ,
    mp_dce_conn_source, mp_dce_conn_source]
  set Z := currentSum G β J ∅
  set P₁ := twoPt G β J x₁ u * twoPt G β J u x₂
  set P₂ := twoPt G β J x₃ u * twoPt G β J u x₄
  set X : V → V → ℝ := fun v v' => twoPt G β J u v * twoPt G β J v v' +
    twoPt G β J u v' * twoPt G β J v' v + twoPt G β J u v * twoPt G β J u v'
  have hP₁ : 0 ≤ P₁ := mul_nonneg (t0 _ _) (t0 _ _)
  have hP₂ : 0 ≤ P₂ := mul_nonneg (t0 _ _) (t0 _ _)
  have hX : ∀ v v', 0 ≤ X v v' := fun v v' => by
    simp only [X]
    exact add_nonneg (add_nonneg (mul_nonneg (t0 _ _) (t0 _ _)) (mul_nonneg (t0 _ _) (t0 _ _)))
      (mul_nonneg (t0 _ _) (t0 _ _))
  -- each pair factor
  have hQ : ∀ v ∈ W, ∀ v' ∈ W,
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') *
        doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') ≤
      (Z ^ 2 * (2 * M₁ * M₂ * P₁ * X v v')) * (Z ^ 2 * (2 * M₃ * M₄ * P₂ * X v v')) := by
    intro v hv v' hv'
    have e₁ := (hk₁ v hv v' hv').trans (mul_le_mul_of_nonneg_left
      (mpPerm6_le_harnack G hβ hJ x₁ x₂ u v v' hM₁ hM₂ (hH₁ v hv) (hH₁ v' hv') (hH₂ v hv)
        (hH₂ v' hv')) (sq_nonneg Z))
    have e₂ := (hk₂ v hv v' hv').trans (mul_le_mul_of_nonneg_left
      (mpPerm6_le_harnack G hβ hJ x₃ x₄ u v v' hM₃ hM₄ (hH₃ v hv) (hH₃ v' hv') (hH₄ v hv)
        (hH₄ v' hv')) (sq_nonneg Z))
    exact mul_le_mul e₁ e₂ (doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _)
      (mul_nonneg (sq_nonneg Z) (by have := hX v v'; positivity))
  -- `X² ≤ 3 (t₁² + t₂² + t₃²)`
  have hXsq : ∀ v v', X v v' ^ 2 ≤ 3 * ((twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2) +
      (twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2) +
      (twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2)) := by
    intro v v'
    simp only [X]
    nlinarith [sq_nonneg (twoPt G β J u v * twoPt G β J v v' -
        twoPt G β J u v' * twoPt G β J v' v),
      sq_nonneg (twoPt G β J u v * twoPt G β J v v' - twoPt G β J u v * twoPt G β J u v'),
      sq_nonneg (twoPt G β J u v' * twoPt G β J v' v - twoPt G β J u v * twoPt G β J u v')]
  have hswap : ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2 =
      ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2 := Finset.sum_comm
  have hprod : ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2 =
      (∑ v ∈ W, twoPt G β J u v ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hM : 0 ≤ M₁ * M₂ * M₃ * M₄ := by positivity
  calc ∑ v ∈ W, ∑ v' ∈ W, _ ≤ ∑ v ∈ W, ∑ v' ∈ W,
        (Z ^ 2 * (2 * M₁ * M₂ * P₁ * X v v')) * (Z ^ 2 * (2 * M₃ * M₄ * P₂ * X v v')) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun v' hv' => hQ v hv v' hv'
    _ = 4 * (M₁ * M₂ * M₃ * M₄) * (Z ^ 2 * P₁ * (Z ^ 2 * P₂)) *
          ∑ v ∈ W, ∑ v' ∈ W, X v v' ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v' _ => ?_
        ring
    _ ≤ 4 * (M₁ * M₂ * M₃ * M₄) * (Z ^ 2 * P₁ * (Z ^ 2 * P₂)) *
          ∑ v ∈ W, ∑ v' ∈ W, 3 * ((twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2) +
            (twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2) +
            (twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => hXsq v v') ?_
        have : 0 ≤ Z ^ 2 * P₁ * (Z ^ 2 * P₂) := by positivity
        positivity
    _ = 12 * (M₁ * M₂ * M₃ * M₄) * (Z ^ 2 * P₁ * (Z ^ 2 * P₂)) *
          (2 * ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2 +
            (∑ v ∈ W, twoPt G β J u v ^ 2) ^ 2) := by
        have e : ∑ v ∈ W, ∑ v' ∈ W, 3 * ((twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2) +
            (twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2) +
            (twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2)) =
            3 * (∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2) +
              3 * (∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2) +
              3 * (∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e, hswap, hprod]
        ring
    _ = _ := rfl

end SecondMomentUpper

/-! ## Part E. The 4D box at `β_c(4)`: `Z_u[N_W²] ≤ 36 M₁M₂M₃M₄ B(u,W) B(2r₂) Z_u[1]` -/

section Box4

/-- `Σ_{v ∈ W} G_n(u,v)² ≤ B(2 r₂)` for `W` inside the ball of radius `r₂` around `u`. -/
lemma box4_ballBubble_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n})
    (r₂ : ℕ) (hW : ∀ v ∈ W, supDist u.1 v.1 ≤ r₂) (v : {v // v ∈ boxFinset 4 n})
    (hv : supDist u.1 v.1 ≤ r₂) :
    ∑ v' ∈ W, box4G n v v' ^ 2 ≤ ivBubble4 (2 * r₂) := by
  refine le_trans ?_ (box4Bubble_le_ivBubble4 n v (2 * r₂))
  unfold box4Bubble
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v' hv' => ?_) (fun _ _ _ => sq_nonneg _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    bf_supDist_le_of_sub_mem (bf_sub_mem_box_of_supDist hv (hW v' hv'))⟩

open Classical in
/-- **0-Prop Harnack 4D wide second-moment upper bound, from the `k = 3` bound (P35-C16c (b)).**
In `B_n` at `β_c(4)`, for `W` inside `B(u, r₂)`, Harnack `G_n(x_i, z) ≤ M_i G_n(x_i, u)` on `W`
(`M_i ≥ 1`) and the six-permutation bound for both source pairs on `W`,
`Z_u[N_W²] ≤ 36 M₁M₂M₃M₄ · B_n(u,W) · B(2 r₂) · Z_u[1]`, with `B_n(u,W) = Σ_{v ∈ W} G_n(u,v)²`
and `B(L) = ivBubble4 L`; uniform in `n`. -/
theorem box4_reRooted_secondMoment_le (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₂ : ℕ) (hW : ∀ v ∈ W, supDist u.1 v.1 ≤ r₂)
    {M₁ M₂ M₃ M₄ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃) (hM₄ : 1 ≤ M₄)
    (hH₁ : ∀ z ∈ W, box4G n x₁ z ≤ M₁ * box4G n x₁ u)
    (hH₂ : ∀ z ∈ W, box4G n z x₂ ≤ M₂ * box4G n u x₂)
    (hH₃ : ∀ z ∈ W, box4G n x₃ z ≤ M₃ * box4G n x₃ u)
    (hH₄ : ∀ z ∈ W, box4G n z x₄ ≤ M₄ * box4G n u x₄)
    (hk₁ : ∀ v ∈ W, ∀ v' ∈ W,
      doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧
            CurrentConnected (graphS 4 (boxFinset 4 n)) m u v') ≤
        currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ^ 2 *
          mpPerm6 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₁ x₂ u v v')
    (hk₂ : ∀ v ∈ W, ∀ v' ∈ W,
      doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₃ u) (pairSrc u x₄)
          (fun m => CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧
            CurrentConnected (graphS 4 (boxFinset 4 n)) m u v') ≤
        currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ^ 2 *
          mpPerm6 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₃ x₄ u v v') :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
          (pairSum _ q.1) (pairSum _ q.2) ^ 2) ≤
      36 * (M₁ * M₂ * M₃ * M₄) * (∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * r₂) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ : (0 : ℝ) ≤ Ising.betaC 4 := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have h := mp_reRooted_secondMoment_le G hβ hJ x₁ x₂ x₃ x₄ u W hM₁ hM₂ hM₃ hM₄ hH₁ hH₂ hH₃
    hH₄ hk₁ hk₂
  set B := ∑ v ∈ W, box4G n u v ^ 2
  set I := ivBubble4 (2 * r₂)
  have hZ1 : 0 ≤ wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) :=
    wInt_nonneg (reRootedWeight_nonneg G hβ hJ _ _ _ _ _ _ u) fun _ => zero_le_one
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDB : ∑ v ∈ W, ∑ v' ∈ W, box4G n u v ^ 2 * box4G n v v' ^ 2 ≤ B * I := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (box4_ballBubble_le n u W r₂ hW v (hW v hv)) (sq_nonneg _)
  have hBI : B ≤ I := by
    refine le_trans ?_ (box4Bubble_le_ivBubble4 n u (2 * r₂))
    unfold box4Bubble
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun _ _ _ => sq_nonneg _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hW v hv).trans (by omega)⟩
  have hsum : 2 * ∑ v ∈ W, ∑ v' ∈ W, box4G n u v ^ 2 * box4G n v v' ^ 2 + B ^ 2 ≤ 3 * (B * I) := by
    nlinarith [mul_le_mul_of_nonneg_left hBI hB]
  have hM : 0 ≤ M₁ * M₂ * M₃ * M₄ := by positivity
  refine h.trans ?_
  calc 12 * (M₁ * M₂ * M₃ * M₄) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) *
        (2 * ∑ v ∈ W, ∑ v' ∈ W, box4G n u v ^ 2 * box4G n v v' ^ 2 + B ^ 2)
      ≤ 12 * (M₁ * M₂ * M₃ * M₄) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) * (3 * (B * I)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

open Classical in
/-- **The 4D wide second moment from the named Prop:** `box4_reRooted_secondMoment_le` with the
six-permutation bound supplied by `K3ClusterSlack` on the box graph. -/
theorem box4_reRooted_secondMoment_le_of_clusterSlack (n : ℕ)
    (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n}) (W : Finset {v // v ∈ boxFinset 4 n}) (r₂ : ℕ)
    (hW : ∀ v ∈ W, supDist u.1 v.1 ≤ r₂)
    {M₁ M₂ M₃ M₄ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃) (hM₄ : 1 ≤ M₄)
    (hH₁ : ∀ z ∈ W, box4G n x₁ z ≤ M₁ * box4G n x₁ u)
    (hH₂ : ∀ z ∈ W, box4G n z x₂ ≤ M₂ * box4G n u x₂)
    (hH₃ : ∀ z ∈ W, box4G n x₃ z ≤ M₃ * box4G n x₃ u)
    (hH₄ : ∀ z ∈ W, box4G n z x₄ ≤ M₄ * box4G n u x₄)
    (hs₁ : ∀ v ∈ W, ∀ v' ∈ W, K3ClusterSlack (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₁ x₂ u v v')
    (hs₂ : ∀ v ∈ W, ∀ v' ∈ W, K3ClusterSlack (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₃ x₄ u v v') :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
          (pairSum _ q.1) (pairSum _ q.2) ^ 2) ≤
      36 * (M₁ * M₂ * M₃ * M₄) * (∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * r₂) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  have hβ : (0 : ℝ) ≤ Ising.betaC 4 := betaC_four_pos.le
  have hJ : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
      0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e := fun e _ =>
    unitEdgeCoupling_nonneg _ e
  exact box4_reRooted_secondMoment_le n x₁ x₂ x₃ x₄ u W r₂ hW hM₁ hM₂ hM₃ hM₄ hH₁ hH₂ hH₃ hH₄
    (fun v hv v' hv' => mp_k3_le_perm6_of_clusterSlack _ hβ hJ _ _ _ _ _ (hs₁ v hv v' hv'))
    (fun v hv v' hv' => mp_k3_le_perm6_of_clusterSlack _ hβ hJ _ _ _ _ _ (hs₂ v hv v' hv'))

end Box4

end Triviality
end Ising
end StatMech
