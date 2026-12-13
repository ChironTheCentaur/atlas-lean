/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCoreRandomCurrentBounds

/-!
# The `k = 3` connectivity core: exact two-cluster decomposition (P35-C19b)

Wave 31 packet, Core 2 only: `K3Perm6Bound C₃` (#155), i.e.
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ C₃ Z(∅)² Σ_{π ∈ S₃(u,v,w)} G(x,π₁) G(π₁,π₂) G(π₂,π₃) G(π₃,y)`.

## What is proved (no named hypothesis unless stated)

* **Joint cluster of `v` and `w`.** `k3Out m v w` is the set of vertices connected to neither `v`
  nor `w`, and `k3Nu v w R` the sourceless double-current weight of `{k3Out = R}`. The two clusters
  together factor like one cluster (`k3_factor`): `Z^{A,B}[k3Out = R] = ⟨σ_A⟩_R ⟨σ_B⟩_R ν(R)` for
  `A, B ⊆ R`. Hence `Σ_R G_R(x,u) G_R(u,y) ν(R) = Z^{xu,uy}[u ↮ v ∧ u ↮ w]`.
* **Exact decomposition** (`dce_k3_eq_decomp`). With `f = G(x,u)`, `g = G(u,y)`, drops
  `f - f_S` of the two-point function when a cluster is removed, and
  `slack(v) = Σ_S μ_v(S) (f - f_S)(g - g_S)`, `cov = Σ_R ν(R) (f - f_R)(g - g_R)`:
  `Z^{xu,uy}[u ↔ v ∧ u ↔ w] = g Z^{xu,∅}[u ↔ v ∧ u ↔ w] + f Z^{yu,∅}[u ↔ v ∧ u ↔ w]
    + cov - slack(v) - slack(w)`.
* **Single-pair `k = 3` tree bound** (`dce_k3_single_le`, `{u,v}` switching then the `k = 2`
  bound): `Z^{xu,∅}[u ↔ v ∧ u ↔ w] ≤ Z(∅)² (G_{xv} G_{vw} G_{wu} + G_{xw} G_{wv} G_{vu})`. So the
  first two terms of the decomposition are at most four of the six trees (`dce_k3_four_le`).
* **The `k = 2` slack is a covariance** (`k3SlackSum_eq`):
  `Z(∅)² (f G_{uv} G_{vy} + g G_{xv} G_{vu}) - Z^{xu,uy}[u ↔ v] = slack(v) ≥ 0`.
* **Core 2 is equivalent, up to `+1` in the constant, to the named Prop `K3CovExcess C`:**
  `cov ≤ slack(v) + slack(w) + C Z(∅)² perm6`. `K3CovExcess C → K3Perm6Bound (1 + C)`
  (`k3Perm6Bound_of_covExcess`) and `K3Perm6Bound C → K3CovExcess C`
  (`k3CovExcess_of_perm6Bound`). Both diagonals `v = u`, `w = u` hold with `C = 1`.
* **Switching form** (`dce_k3_eq_xy`): `Z^{xu,uy}[u ↔ v ∧ u ↔ w] = Z^{xy,∅}[x ↔ u ∧ u ↔ v ∧ u ↔ w]`.

## Not proved (why)

`K3CovExcess`. Numerically (exact enumeration, 4-6 vertices, couplings up to `6`) it holds even
with only the two middle trees `G_{xv}G_{vu}G_{uw}G_{wy} + G_{xw}G_{wu}G_{uv}G_{vy}` in place of
`C · perm6`, and it is false at `C = 0` (`cov > slack(v) + slack(w)` occurs). Pointwise, the drop of
`G(x,u)` is not subadditive in the removed clusters (two parallel paths through `v` and `w`), so
`cov ≤ slack(v) + slack(w) + cross terms` holds only on average; the cross terms
`Σ_R ν (f - f_{S_v})(g - g_{S_w})` are also below the middle trees numerically.
-/

@[expose] public section

open Finset
open scoped BigOperators symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. The joint cluster of `v` and `w` -/

/-- The vertices connected to neither `v` nor `w` by edges with positive current. -/
noncomputable def k3Out (m : Current V) (v w : V) : Finset V :=
  notConnComp G m v ∩ notConnComp G m w

/-- The sourceless double-current weight `ν_{v,w}(R) = Z^{∅,∅}[V ∖ (C(v) ∪ C(w)) = R]`. -/
noncomputable def k3Nu (β : ℝ) (J : Sym2 V → ℝ) (v w : V) (R : Finset V) : ℝ :=
  doubleCurrentEventSum G β J ∅ ∅ (fun m => k3Out G m v w = R)

omit [DecidableRel G.Adj] in
lemma mem_k3Out {m : Current V} {v w z : V} :
    z ∈ k3Out G m v w ↔ ¬ CurrentConnected G m v z ∧ ¬ CurrentConnected G m w z := by
  unfold k3Out
  rw [Finset.mem_inter, mem_notConnComp, mem_notConnComp]

lemma k3Nu_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (v w : V) (R : Finset V) : 0 ≤ k3Nu G β J v w R :=
  doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _

/-- No edge with current joins `k3Out` to its complement. -/
lemma k3Out_noCrossing (m : Current V) (R : Finset V) (v w : V) (hev : k3Out G m v w = R) :
    NoCrossing G m R := by
  have hv := noCrossing_of_event G m (notConnComp G m v) v
    (mp_not_mem_notConnComp_self G m v) rfl
  have hw := noCrossing_of_event G m (notConnComp G m w) w
    (mp_not_mem_notConnComp_self G m w) rfl
  intro e he hpos
  rcases hv e he hpos with h1 | h1
  · rcases hw e he hpos with h2 | h2
    · left
      intro z hz
      rw [← hev]
      exact Finset.mem_inter.mpr ⟨h1 z hz, h2 z hz⟩
    · right
      intro z hz
      refine Finset.mem_compl.mpr fun hzR => ?_
      rw [← hev] at hzR
      exact (Finset.mem_compl.mp (h2 z hz)) (Finset.mem_inter.mp hzR).2
  · right
    intro z hz
    refine Finset.mem_compl.mpr fun hzR => ?_
    rw [← hev] at hzR
    exact (Finset.mem_compl.mp (h1 z hz)) (Finset.mem_inter.mp hzR).1

/-- `k3Out` depends only on the edges not inside it. -/
lemma k3Out_congr (m m' : Current V) (R : Finset V) (v w : V) (hev : k3Out G m v w = R)
    (hagree : ∀ i ∈ G.edgeFinset, ¬ edgeInside R i → m i = m' i) :
    k3Out G m' v w = R := by
  have hRv : R ⊆ notConnComp G m v := hev ▸ Finset.inter_subset_left
  have hRw : R ⊆ notConnComp G m w := hev ▸ Finset.inter_subset_right
  have h1 := notConnComp_congr G m m' (notConnComp G m v) v
    (mp_not_mem_notConnComp_self G m v) rfl
    (fun i hi hni => hagree i hi fun hin => hni fun z hz => hRv (hin z hz))
  have h2 := notConnComp_congr G m m' (notConnComp G m w) w
    (mp_not_mem_notConnComp_self G m w) rfl
    (fun i hi hni => hagree i hi fun hin => hni fun z hz => hRw (hin z hz))
  unfold k3Out
  rw [h1, h2]
  exact hev

/-- **Two-cluster factorization:** for sources `A, B ⊆ R`,
`Z^{A,B}[k3Out = R] = ⟨σ_A⟩_{J|R} ⟨σ_B⟩_{J|R} ν_{v,w}(R)`. -/
lemma k3_factor (β : ℝ) (J : Sym2 V → ℝ) (R A B : Finset V) (v w : V) (hA : A ⊆ R)
    (hB : B ⊆ R) :
    doubleCurrentEventSum G β J A B (fun m => k3Out G m v w = R) =
      expectationJ G β (couplingIn J R) A * expectationJ G β (couplingIn J R) B *
        k3Nu G β J v w R := by
  have H1 : ∀ m, k3Out G m v w = R → NoCrossing G m R := fun m hm =>
    k3Out_noCrossing G m R v w hm
  have H2 : ∀ m m' : Current V, (∀ i ∈ G.edgeFinset, ¬ edgeInside R i → m i = m' i) →
      (k3Out G m v w = R ↔ k3Out G m' v w = R) := fun m m' hagree =>
    ⟨fun hm => k3Out_congr G m m' R v w hm hagree,
      fun hm' => k3Out_congr G m' m R v w hm' fun i hi hni => (hagree i hi hni).symm⟩
  unfold k3Nu
  rw [doubleCurrentEventSum_factor_rightB G β J R A B _ H1 H2 hA,
    doubleCurrentEventSum_swap G β J ∅ B,
    doubleCurrentEventSum_factor_rightB G β J R B ∅ _ H1 H2 hB, mul_assoc]

/-- **Partition by the joint cluster:** `Z^{A,B}[P] = Σ_R Z^{A,B}[P ∧ k3Out = R]`. -/
lemma k3_dce_partition (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] (v w : V) :
    ∑ R : Finset V, doubleCurrentEventSum G β J A B (fun m => P m ∧ k3Out G m v w = R) =
      doubleCurrentEventSum G β J A B P := by
  have h := Summable.tsum_finsetSum (s := (univ : Finset (Finset V))) fun R _ =>
    summable_doubleCurrentEvent G β J A B (fun m => P m ∧ k3Out G m v w = R)
  unfold doubleCurrentEventSum
  rw [← h]
  refine tsum_congr fun pq => ?_
  rw [← Finset.mul_sum]
  congr 1
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  by_cases hP : P m
  · rw [Finset.sum_eq_single (k3Out G m v w), ite_eq_left ⟨hP, rfl⟩, ite_eq_left hP]
    · intro R _ hne
      exact ite_eq_right fun h => hne h.2.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hP]
    exact Finset.sum_eq_zero fun R _ => ite_eq_right fun h => hP h.1

open Classical in
/-- `Σ_R ν_{v,w}(R) = Z(∅)²`. -/
lemma k3_sum_nu (β : ℝ) (J : Sym2 V → ℝ) (v w : V) :
    ∑ R : Finset V, k3Nu G β J v w R = currentSum G β J ∅ ^ 2 := by
  have h := k3_dce_partition G β J ∅ ∅ (fun _ => True) v w
  have h0 : doubleCurrentEventSum G β J ∅ ∅ (fun _ => True) = currentSum G β J ∅ ^ 2 := by
    rw [sq]; convert dce_true_ws G β J ∅ ∅
  rw [← h0, ← h]
  refine Finset.sum_congr rfl fun R _ => ?_
  unfold k3Nu
  exact dce_congr_ws G β J ∅ ∅ fun m => by simp

open Classical in
/-- **Two source pairs, joint cluster sum:**
`Σ_R G_R(x,u) G_R(u,y) ν_{v,w}(R) = Z^{xu,uy}[u ↮ v ∧ u ↮ w]`. -/
lemma k3_cluster_sum_two (β : ℝ) (J : Sym2 V → ℝ) (x u y v w : V) :
    ∑ R : Finset V, mpG G β J R x u * mpG G β J R u y * k3Nu G β J v w R =
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => ¬ CurrentConnected G m u v ∧ ¬ CurrentConnected G m u w) := by
  rw [← k3_dce_partition G β J (pairSrc x u) (pairSrc u y)
    (fun m => ¬ CurrentConnected G m u v ∧ ¬ CurrentConnected G m u w) v w]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hall : x ∈ R ∧ u ∈ R ∧ y ∈ R
  · have hA : pairSrc x u ⊆ R := pairSrc_subset_ws hall.1 hall.2.1
    have hB : pairSrc u y ⊆ R := pairSrc_subset_ws hall.2.1 hall.2.2
    have hcongr := dce_congr_ws G β J (pairSrc x u) (pairSrc u y)
      (P := fun m => (¬ CurrentConnected G m u v ∧ ¬ CurrentConnected G m u w) ∧
        k3Out G m v w = R)
      (Q := fun m => k3Out G m v w = R) fun m => by
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        have hu : u ∈ k3Out G m v w := h ▸ hall.2.1
        rw [mem_k3Out] at hu
        exact ⟨fun hc => hu.1 (CurrentConnected.symm G hc),
          fun hc => hu.2 (CurrentConnected.symm G hc)⟩
    rw [hcongr, k3_factor G β J R _ _ v w hA hB]
    unfold mpG twoPt
    rw [ite_eq_left ⟨hall.1, hall.2.1⟩, ite_eq_left ⟨hall.2.1, hall.2.2⟩]
  · have hzero : mpG G β J R x u * mpG G β J R u y = 0 := by
      by_cases h1 : x ∈ R ∧ u ∈ R
      · rw [mpG_of_not_mem_right G β J (fun hy => hall ⟨h1.1, h1.2, hy⟩), mul_zero]
      · by_cases hx : x ∈ R
        · rw [mpG_of_not_mem_right G β J (fun hu => h1 ⟨hx, hu⟩), zero_mul]
        · rw [mpG_of_not_mem_left G β J hx, zero_mul]
    rw [hzero, zero_mul]
    rw [dce_add_sourceConn_ws G β J (pairSrc u y) x u, doubleCurrentEventSum_swap,
      dce_add_sourceConn_ws G β J _ u y]
    refine (mp_dce_eq_zero G β J _ _ _ fun m h => ?_).symm
    obtain ⟨⟨⟨⟨huv, huw⟩, hR⟩, hxu⟩, huy⟩ := h
    have key : ∀ z, CurrentConnected G m z u → z ∈ R := fun z hz => by
      rw [← hR, mem_k3Out]
      exact ⟨fun hvz => huv (CurrentConnected.symm G (CurrentConnected.trans G hvz hz)),
        fun hwz => huw (CurrentConnected.symm G (CurrentConnected.trans G hwz hz))⟩
    exact hall ⟨key x hxu, key u (CurrentConnected.refl G m u),
      key y (CurrentConnected.symm G huy)⟩

open Classical in
/-- **One source pair, joint cluster sum:**
`Σ_R G_R(x,u) ν_{v,w}(R) = Z^{xu,∅}[u ↮ v ∧ u ↮ w]`. -/
lemma k3_cluster_sum_one (β : ℝ) (J : Sym2 V → ℝ) (x u v w : V) :
    ∑ R : Finset V, mpG G β J R x u * k3Nu G β J v w R =
      doubleCurrentEventSum G β J (pairSrc x u) ∅
        (fun m => ¬ CurrentConnected G m u v ∧ ¬ CurrentConnected G m u w) := by
  have h := k3_cluster_sum_two G β J x u u v w
  rw [pairSrc_self] at h
  rw [← h]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hu : u ∈ R
  · rw [mpG_self G β J hu, mul_one]
  · rw [mpG_of_not_mem_right G β J (a := x) hu, mpG_of_not_mem_right G β J (a := u) hu]
    ring

/-! ## B. Inclusion-exclusion and the exact decomposition -/

/-- `Z[P ∧ Q] = Z[1] - Z[¬P] - Z[¬Q] + Z[¬P ∧ ¬Q]`. -/
lemma dce_inclExcl (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P Q : Current V → Prop)
    [DecidablePred P] [DecidablePred Q] :
    doubleCurrentEventSum G β J A B (fun m => P m ∧ Q m) =
      doubleCurrentEventSum G β J A B (fun _ => True) -
        doubleCurrentEventSum G β J A B (fun m => ¬ P m) -
        doubleCurrentEventSum G β J A B (fun m => ¬ Q m) +
        doubleCurrentEventSum G β J A B (fun m => ¬ P m ∧ ¬ Q m) := by
  have h1 := dce_split_ws G β J A B (fun _ => True) P
  have h2 := dce_split_ws G β J A B P Q
  have h3 := dce_split_ws G β J A B (fun m => ¬ Q m) P
  have e1 : doubleCurrentEventSum G β J A B (fun m => True ∧ P m) =
      doubleCurrentEventSum G β J A B P := dce_congr_ws G β J A B fun m => by simp
  have e2 : doubleCurrentEventSum G β J A B (fun m => True ∧ ¬ P m) =
      doubleCurrentEventSum G β J A B (fun m => ¬ P m) := dce_congr_ws G β J A B fun m => by simp
  have e3 : doubleCurrentEventSum G β J A B (fun m => ¬ Q m ∧ P m) =
      doubleCurrentEventSum G β J A B (fun m => P m ∧ ¬ Q m) :=
    dce_congr_ws G β J A B fun m => and_comm
  have e4 : doubleCurrentEventSum G β J A B (fun m => ¬ Q m ∧ ¬ P m) =
      doubleCurrentEventSum G β J A B (fun m => ¬ P m ∧ ¬ Q m) :=
    dce_congr_ws G β J A B fun m => and_comm
  rw [e1, e2] at h1
  rw [e3, e4] at h3
  linarith

/-- The `k = 2` slack as a cluster sum: `Σ_S μ_v(S) (G(x,u) - G_S(x,u)) (G(u,y) - G_S(u,y))`. -/
noncomputable def k3SlackSum (β : ℝ) (J : Sym2 V → ℝ) (x u y v : V) : ℝ :=
  ∑ S : Finset V, mpMu G β J v S *
    ((twoPt G β J x u - mpG G β J S x u) * (twoPt G β J u y - mpG G β J S u y))

/-- The joint-cluster covariance `Σ_R ν_{v,w}(R) (G(x,u) - G_R(x,u)) (G(u,y) - G_R(u,y))`. -/
noncomputable def k3CovSum (β : ℝ) (J : Sym2 V → ℝ) (x u y v w : V) : ℝ :=
  ∑ R : Finset V, k3Nu G β J v w R *
    ((twoPt G β J x u - mpG G β J R x u) * (twoPt G β J u y - mpG G β J R u y))

lemma k3SlackSum_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x u y v : V) : 0 ≤ k3SlackSum G β J x u y v :=
  Finset.sum_nonneg fun S _ => mul_nonneg (mpMu_nonneg G hβ hJ v S)
    (mul_nonneg (sub_nonneg.mpr (mpG_le G hβ hJ S x u)) (sub_nonneg.mpr (mpG_le G hβ hJ S u y)))

lemma k3CovSum_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x u y v w : V) : 0 ≤ k3CovSum G β J x u y v w :=
  Finset.sum_nonneg fun R _ => mul_nonneg (k3Nu_nonneg G hβ hJ v w R)
    (mul_nonneg (sub_nonneg.mpr (mpG_le G hβ hJ R x u)) (sub_nonneg.mpr (mpG_le G hβ hJ R u y)))

/-- Expansion of a weighted product of drops. -/
lemma k3_drop_expand {ι : Type*} (s : Finset ι) (μ a b : ι → ℝ) (f g : ℝ) :
    ∑ i ∈ s, μ i * ((f - a i) * (g - b i)) =
      f * g * ∑ i ∈ s, μ i - f * ∑ i ∈ s, b i * μ i - g * ∑ i ∈ s, a i * μ i +
        ∑ i ∈ s, a i * b i * μ i := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Z^{ab,∅}[1] = Z(∅)² G(a,b)`. -/
lemma k3_dce_true_one (β : ℝ) (J : Sym2 V → ℝ) (a b : V) :
    doubleCurrentEventSum G β J (pairSrc a b) ∅ (fun _ => True) =
      currentSum G β J ∅ ^ 2 * twoPt G β J a b := by
  rw [dce_true_ws, currentSum_pairSrc_eq]; ring

/-- `Z^{xu,uy}[1] = Z(∅)² G(x,u) G(u,y)`. -/
lemma k3_dce_true_two (β : ℝ) (J : Sym2 V → ℝ) (x u y : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y) (fun _ => True) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J x u * twoPt G β J u y) := by
  rw [dce_true_ws, currentSum_pairSrc_eq, currentSum_pairSrc_eq]; ring

open Classical in
/-- **The `k = 2` slack is a covariance (0 Props):**
`Z(∅)² (G_{xu} G_{uv} G_{vy} + G_{xv} G_{vu} G_{uy}) - Z^{xu,uy}[u ↔ v] = slack(v)`. -/
theorem k3SlackSum_eq (β : ℝ) (J : Sym2 V → ℝ) (x u y v : V) :
    k3SlackSum G β J x u y v =
      currentSum G β J ∅ ^ 2 * (twoPt G β J x u * twoPt G β J u v * twoPt G β J v y +
          twoPt G β J x v * twoPt G β J v u * twoPt G β J u y) -
        doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
          (fun m => CurrentConnected G m u v) := by
  unfold k3SlackSum
  rw [k3_drop_expand, mp_sum_mpMu, mp_sum_mpG, mp_sum_mpG, mp_dce_conn_two_eq]
  ring

open Classical in
/-- **Exact two-cluster decomposition of the `k = 3` connection (0 Props):**
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] = G(u,y) Z^{xu,∅}[u ↔ v ∧ u ↔ w] + G(x,u) Z^{yu,∅}[u ↔ v ∧ u ↔ w]
  + cov - slack(v) - slack(w)`. -/
theorem dce_k3_eq_decomp (β : ℝ) (J : Sym2 V → ℝ) (x u y v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) =
      twoPt G β J u y * doubleCurrentEventSum G β J (pairSrc x u) ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) +
        twoPt G β J x u * doubleCurrentEventSum G β J (pairSrc y u) ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) +
        k3CovSum G β J x u y v w - k3SlackSum G β J x u y v - k3SlackSum G β J x u y w := by
  -- inclusion-exclusion for the three double currents
  have IE2 := dce_inclExcl G β J (pairSrc x u) (pairSrc u y) (fun m => CurrentConnected G m u v)
    (fun m => CurrentConnected G m u w)
  have IE1 := dce_inclExcl G β J (pairSrc x u) ∅ (fun m => CurrentConnected G m u v)
    (fun m => CurrentConnected G m u w)
  have IE1' := dce_inclExcl G β J (pairSrc y u) ∅ (fun m => CurrentConnected G m u v)
    (fun m => CurrentConnected G m u w)
  rw [k3_dce_true_two] at IE2
  rw [k3_dce_true_one] at IE1 IE1'
  -- cluster sums, with `G_S(y,u)` written `G_S(u,y)`
  have hg : ∀ S : Finset V, mpG G β J S y u = mpG G β J S u y := fun S => mpG_comm G β J S y u
  have cR2 := k3_cluster_sum_two G β J x u y v w
  have cR1 := k3_cluster_sum_one G β J x u v w
  have cR1' := k3_cluster_sum_one G β J y u v w
  have cv2 := mp_cluster_sum_two G β J x u y v
  have cw2 := mp_cluster_sum_two G β J x u y w
  have cv1 := mp_cluster_sum_one G β J x u v
  have cw1 := mp_cluster_sum_one G β J x u w
  have cv1' := mp_cluster_sum_one G β J y u v
  have cw1' := mp_cluster_sum_one G β J y u w
  simp only [hg] at cR1' cv1' cw1'
  have hcov := k3_drop_expand univ (k3Nu G β J v w) (fun R => mpG G β J R x u)
    (fun R => mpG G β J R u y) (twoPt G β J x u) (twoPt G β J u y)
  have hsv := k3_drop_expand univ (mpMu G β J v) (fun S => mpG G β J S x u)
    (fun S => mpG G β J S u y) (twoPt G β J x u) (twoPt G β J u y)
  have hsw := k3_drop_expand univ (mpMu G β J w) (fun S => mpG G β J S x u)
    (fun S => mpG G β J S u y) (twoPt G β J x u) (twoPt G β J u y)
  rw [k3_sum_nu] at hcov
  rw [mp_sum_mpMu] at hsv hsw
  unfold k3CovSum k3SlackSum
  rw [hcov, hsv, hsw, cR2, cR1, cR1', cv2, cw2, cv1, cw1, cv1', cw1', IE2, IE1, IE1',
    mp_twoPt_comm G β J y u]
  ring

/-! ## C. The single-pair `k = 3` tree bound -/

open Classical in
/-- **Single source pair, `k = 3` (0 Props):**
`Z^{xu,∅}[u ↔ v ∧ u ↔ w] ≤ Z(∅)² (G_{xv} G_{vw} G_{wu} + G_{xw} G_{wv} G_{vu})`.
Switch `{u,v}` (`Z^{xv,uv}[u ↔ w]`), note `u ↔ v` holds, and apply the `k = 2` bound at `v`. -/
theorem dce_k3_single_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x u v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) ∅
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) ≤
      currentSum G β J ∅ ^ 2 * (twoPt G β J x v * twoPt G β J v w * twoPt G β J w u +
        twoPt G β J x w * twoPt G β J w v * twoPt G β J v u) := by
  have hsw := doubleCurrentEventSum_switch_pairSrc G β J (pairSrc x u) u v
    (fun m => CurrentConnected G m u w)
  have e : pairSrc x u ∆ pairSrc u v = pairSrc x v := by
    rw [pairSrc_comm x u, pairSrc_symmDiff_pairSrc]
  rw [e] at hsw
  -- the switched sum is the `k = 2` connection at `v`
  have hk : doubleCurrentEventSum G β J (pairSrc x v) (pairSrc u v)
        (fun m => CurrentConnected G m u w) =
      doubleCurrentEventSum G β J (pairSrc x v) (pairSrc v u)
        (fun m => CurrentConnected G m v w) := by
    rw [doubleCurrentEventSum_swap G β J (pairSrc x v) (pairSrc u v),
      dce_add_sourceConn_ws G β J (pairSrc x v) u v,
      doubleCurrentEventSum_swap G β J (pairSrc x v) (pairSrc v u),
      pairSrc_comm v u,
      dce_add_sourceConn_ws G β J (pairSrc x v) u v (fun m => CurrentConnected G m v w)]
    exact dce_congr_ws G β J _ _ fun m =>
      ⟨fun h => ⟨CurrentConnected.trans G (CurrentConnected.symm G h.2) h.1, h.2⟩,
        fun h => ⟨CurrentConnected.trans G h.2 h.1, h.2⟩⟩
  have hev : doubleCurrentEventSum G β J (pairSrc x u) ∅
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) =
      doubleCurrentEventSum G β J (pairSrc x u) ∅
        (fun m => CurrentConnected G m u w ∧ CurrentConnected G m u v) :=
    dce_congr_ws G β J _ _ fun m => and_comm
  rw [hev, ← hsw, hk]
  exact mp_k2_le G hβ hJ x v u w

open Classical in
/-- **The two single-pair terms are four of the six trees (0 Props):**
`G(u,y) Z^{xu,∅}[k3] + G(x,u) Z^{yu,∅}[k3] ≤ Z(∅)² · perm6`. -/
theorem dce_k3_four_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v w : V) :
    twoPt G β J u y * doubleCurrentEventSum G β J (pairSrc x u) ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) +
        twoPt G β J x u * doubleCurrentEventSum G β J (pairSrc y u) ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) ≤
      currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w := by
  have t := twoPt_nonneg_fm G hβ hJ
  have c := mp_twoPt_comm G β J
  have h1 := mul_le_mul_of_nonneg_left (dce_k3_single_le G hβ hJ x u v w) (t u y)
  have h2 := mul_le_mul_of_nonneg_left (dce_k3_single_le G hβ hJ y u v w) (t x u)
  have hmid : 0 ≤ currentSum G β J ∅ ^ 2 *
      (twoPt G β J x v * twoPt G β J v u * twoPt G β J u w * twoPt G β J w y +
        twoPt G β J x w * twoPt G β J w u * twoPt G β J u v * twoPt G β J v y) := by
    have := t x v; have := t v u; have := t u w; have := t w y; have := t x w; have := t w u
    have := t u v; have := t v y
    positivity
  have key : currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w =
      twoPt G β J u y * (currentSum G β J ∅ ^ 2 *
          (twoPt G β J x v * twoPt G β J v w * twoPt G β J w u +
            twoPt G β J x w * twoPt G β J w v * twoPt G β J v u)) +
        twoPt G β J x u * (currentSum G β J ∅ ^ 2 *
          (twoPt G β J y v * twoPt G β J v w * twoPt G β J w u +
            twoPt G β J y w * twoPt G β J w v * twoPt G β J v u)) +
        currentSum G β J ∅ ^ 2 *
          (twoPt G β J x v * twoPt G β J v u * twoPt G β J u w * twoPt G β J w y +
            twoPt G β J x w * twoPt G β J w u * twoPt G β J u v * twoPt G β J v y) := by
    unfold mpPerm6
    rw [c y v, c y w, c w v, c w u, c v u]
    ring
  linarith [h1, h2, hmid, key]

/-! ## D. Core 2 and the covariance excess -/

end FiniteGraph

open Classical in
/-- **Named Prop (P35-C19b): the joint-cluster covariance excess.** On every finite ferromagnetic
graph, `cov(v,w) ≤ slack(v) + slack(w) + C · Z(∅)² · perm6`. By `dce_k3_eq_decomp` this is Core 2
with the four single-pair trees taken out; it is false at `C = 0` (exact enumeration). -/
def K3CovExcess (C : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ x y u v w : W,
      k3CovSum H β J x u y v w ≤
        k3SlackSum H β J x u y v + k3SlackSum H β J x u y w +
          C * (currentSum H β J ∅ ^ 2 * mpPerm6 H β J x y u v w)

open Classical in
/-- **Core 2 from the covariance excess:** `K3CovExcess C → K3Perm6Bound (1 + C)`. -/
theorem k3Perm6Bound_of_covExcess {C : ℝ} (h : K3CovExcess C) : K3Perm6Bound (1 + C) := by
  intro W _ _ H _ β J hβ hJ x y u v w
  rw [dce_k3_eq_decomp H β J x u y v w]
  have h4 := dce_k3_four_le H hβ hJ x y u v w
  have hc := h W H β J hβ hJ x y u v w
  nlinarith [h4, hc]

open Classical in
/-- **The covariance excess from Core 2:** `K3Perm6Bound C → K3CovExcess C` (the four single-pair
trees are nonnegative). So the two are equivalent up to `+1` in the constant. -/
theorem k3CovExcess_of_perm6Bound {C : ℝ} (h : K3Perm6Bound C) : K3CovExcess C := by
  intro W _ _ H _ β J hβ hJ x y u v w
  have hd := dce_k3_eq_decomp H β J x u y v w
  have hk := h W H β J hβ hJ x y u v w
  have t := twoPt_nonneg_fm H hβ hJ
  have n1 := mul_nonneg (t u y) (doubleCurrentEventSum_nonneg_pz H hβ hJ (pairSrc x u) ∅
    (fun m => CurrentConnected H m u v ∧ CurrentConnected H m u w))
  have n2 := mul_nonneg (t x u) (doubleCurrentEventSum_nonneg_pz H hβ hJ (pairSrc y u) ∅
    (fun m => CurrentConnected H m u v ∧ CurrentConnected H m u w))
  linarith

section FiniteGraph2

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Switching form of the `k = 3` connection (0 Props):**
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] = Z^{xy,∅}[(u ↔ v ∧ u ↔ w) ∧ x ↔ u]`, i.e. three points in the
cluster of `x` for one source pair `xy`. -/
theorem dce_k3_eq_xy (β : ℝ) (J : Sym2 V → ℝ) (x y u v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) =
      doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => (CurrentConnected G m u v ∧ CurrentConnected G m u w) ∧
          CurrentConnected G m x u) := by
  rw [← doubleCurrentEventSum_switch_pairSrc, pairSrc_symmDiff_pairSrc,
    doubleCurrentEventSum_swap, pairSrc_comm y u]

open Classical in
/-- **Diagonal `w = u` of `K3CovExcess 1` (0 Props).** -/
theorem k3CovExcess_right_self {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v : V) :
    k3CovSum G β J x u y v u ≤ k3SlackSum G β J x u y v + k3SlackSum G β J x u y u +
      1 * (currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v u) := by
  have hd := dce_k3_eq_decomp G β J x u y v u
  have hk := dce_k3_le_perm6_right_self G hβ hJ x y u v
  have t := twoPt_nonneg_fm G hβ hJ
  have n1 := mul_nonneg (t u y) (doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc x u) ∅
    (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u u))
  have n2 := mul_nonneg (t x u) (doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc y u) ∅
    (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u u))
  linarith

open Classical in
/-- **Diagonal `v = u` of `K3CovExcess 1` (0 Props).** -/
theorem k3CovExcess_left_self {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u w : V) :
    k3CovSum G β J x u y u w ≤ k3SlackSum G β J x u y u + k3SlackSum G β J x u y w +
      1 * (currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u u w) := by
  have hd := dce_k3_eq_decomp G β J x u y u w
  have hk := dce_k3_le_perm6_left_self G hβ hJ x y u w
  have t := twoPt_nonneg_fm G hβ hJ
  have n1 := mul_nonneg (t u y) (doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc x u) ∅
    (fun m => CurrentConnected G m u u ∧ CurrentConnected G m u w))
  have n2 := mul_nonneg (t x u) (doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc y u) ∅
    (fun m => CurrentConnected G m u u ∧ CurrentConnected G m u w))
  linarith

end FiniteGraph2

end Triviality
end Ising
end StatMech
