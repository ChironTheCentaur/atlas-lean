/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSingleTwoCrossingsAndCover
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCMultiPointAndSecondMoment

/-!
# Annulus-swap switching and the finite-graph mixing core (P35-C24a)

The finite-graph core of the R-C3b proof of `InfVol4SingleCurrentBoxMixingGood`. Everything is
an identity or inequality on one finite ferromagnetic graph; no limit is taken and no box
geometry is fixed (the callers choose the edge predicates and vertex sets).

## Main results

* `pairEventSum_annulusSwap` (Lemma A): for edge predicates `Pin`, `Pout` and a summed-current
  event `Q` on which `n₁ + n₂` carries a sub-current `k` with `∂k = C`, `k = 0` on `Pin` and
  `k = n₁ + n₂` on `Pout` (`SwapWitness`),
  `Z^{A₁,A₂}[F(n₁|_in) ∧ H(n₂|_out) ∧ Q] = Z^{A₁∆C,A₂∆C}[F(n₁|_in) ∧ H(n₁|_out) ∧ Q]`.
  It is one copy switch `S ↦ S ∆ K` (`K` = the copies of `k`), an instance of P35-C8a's general
  `(A, B, C)` shift `sum_copySplitInd_shift`. `Pin` and `Pout` need not be disjoint (the witness
  forces `n₁ + n₂ = 0` on common edges). `pairEventSum_annulusSwap_pair` is the
  `(A₁, A₂, C) = (∅, x₀y, wy)` instance, moving the pair to `(wy, x₀w)`;
  `pairEventSum_innerSwap` is `Pout = ⊥` (this includes `E_out = ∅`).
* `swapWitness_of_not_crossing` (Lemma B inclusion), planner's cluster-component form: for
  `m₁` with sources `wy`, `m₂` with sources `x₀w`, `x₀ ∈ D`, `y ∈ Far`, every `Pin` edge touching
  `D` and every `Pout` edge touching `Far`: if the `m₁`-cluster of `Far` misses `D` and the
  `m₂`-cluster of `D` misses `Far`, then `k := m₁|_{cl₁(Far)} + m₂|_{¬cl₂(D)}` is a witness.
  `connected_of_swapWitness`: a witness for `C` with `∂M ∆ C = {a, b}` gives `a ↔ b` in `M`.
* Crossing bounds: `wInt_singleW_offCluster_le` (a connection off the source cluster costs
  `Σ_{p ∈ S} ⟨σ_p⟩²`, via the #158 cluster lemmas) and `wInt_singleW_conn_mul_le`
  (`Z^{uv}[u ↔ z] Z^∅ ≤ Z^{zv} Z^{uz}`). The pair sets `S` (spheres centred at `x₀`) are the
  caller's.
* `pairEventSum_switch_k2_eq` / `pairEventSum_conn_two_le` (exact `k = 2` switching):
  `Z^{∅,x₀z}[x₀ ↔ u ↔ v] = Z^{x₀u,uz}[u ↔ v] ≤ Z(∅)² (G G G + G G G)` by `mp_k2_le`. The switch
  point `u` is the caller's: spec fix 3 says to take the smaller of `w`, `w'`.
* `wInt_mul_sq_le`, `abs_wInt_mul_sub_le_sqrt`, `two_step_mixing`: the abstract two-step L²
  Cauchy-Schwarz.

## Spec notes

* Lemma B uses the planner's cluster-component sets, not the R-C3b review's
  `H1 = {m₁|_{E_out} ≠ 0}`, `F1 = {m₂|_{E_in} ≠ 0}`, `k := m₂`. That form is a valid
  inclusion, but sourceless loops make `m₁|_{E_out} ≠ 0` nearly certain, so its crossing bound
  is useless; the cluster form is what the crossing bounds above control.
* In the review's labels `m1` has sources `x0w` and `m2` sources `wy`; here `m₁` is the `wy`
  current and `m₂` the `x₀w` one.

## What is not here

* The box/sphere instance (spheres centred at `x₀`, sub-annuli `i ∈ [1, j]`, every other one):
  Lemma C/D packing is P35-C24b; the assembly into `InfVol4SingleCurrentBoxMixingGood` is
  P35-C24d.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section AnnulusSwap

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. Pair event sums -/

open Classical in
/-- `Z^{A₁,A₂}[F(n₁, n₂)] = Σ_{∂n₁ = A₁, ∂n₂ = A₂} w(n₁) w(n₂) 1[F(n₁, n₂)]`. -/
noncomputable def pairEventSum (β : ℝ) (J : Sym2 V → ℝ) (A₁ A₂ : Finset V)
    (F : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) : ℝ :=
  wInt (pairW G β J A₁ A₂) (fun p => if F p.1 p.2 then 1 else 0)

open Classical in
/-- Copy form of a pair event sum. -/
theorem pairEventSum_eq_copy {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V)
    (F : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    pairEventSum G β J A₁ A₂ F =
      ∑' m : ↥G.edgeFinset → ℕ, (∑ S : Finset (Copy G m), copySplitInd G m A₁ A₂ S *
        (if F (profileFlux G m S) (profileFlux G m (univ \ S)) then 1 else 0)) *
          weight G β J (ofEdgeFun G m) :=
  wInt_pairW_eq_copy G hβ hJ A₁ A₂ (fun a b => if F a b then 1 else 0) (c := 1)
    (fun a b => by split_ifs <;> simp)

/-- Pair event sums only see pairs with the right sources. -/
lemma pairEventSum_congr_on (β : ℝ) (J : Sym2 V → ℝ) (A₁ A₂ : Finset V)
    (F F' : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop)
    (h : ∀ p q, Sharpness.sources G (ofEdgeFun G p) = A₁ →
      Sharpness.sources G (ofEdgeFun G q) = A₂ → (F p q ↔ F' p q)) :
    pairEventSum G β J A₁ A₂ F = pairEventSum G β J A₁ A₂ F' := by
  classical
  unfold pairEventSum wInt pairW
  refine tsum_congr fun pq => ?_
  beta_reduce
  by_cases h1 : Sharpness.sources G (ofEdgeFun G pq.1) = A₁
  · by_cases h2 : Sharpness.sources G (ofEdgeFun G pq.2) = A₂
    · rw [if_congr (h pq.1 pq.2 h1 h2) rfl rfl]
    · simp [h2]
  · simp [h1]

/-! ## B. Profiles of a shifted copy set -/

/-- On an edge with no copy in `K`, shifting by `K` keeps the profile. -/
lemma profileFlux_symmDiff_lt_of_zero (m k : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m))
    (e : ↥G.edgeFinset) (h : k e = 0) :
    profileFlux G m (S ∆ univ.filter (fun i : Copy G m => i.2.val < k i.1)) e =
      profileFlux G m S e := by
  refine profileFlux_symmDiff_of_not_mem G m S _ e fun i hi hie => ?_
  simp only [mem_filter, mem_univ, true_and] at hi
  have h' : k i.1 = 0 := hie ▸ h
  omega

/-- On an edge whose copies all lie in `K`, shifting the complement by `K` gives the profile
of `S` itself. -/
lemma profileFlux_compl_symmDiff_lt_of_full (m k : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m))
    (e : ↥G.edgeFinset) (h : k e = m e) :
    profileFlux G m (univ \ (S ∆ univ.filter (fun i : Copy G m => i.2.val < k i.1))) e =
      profileFlux G m S e := by
  rw [univ_sdiff_symmDiff]
  rw [profileFlux_symmDiff_of_fiber G m (univ \ S) _ e fun i hie => ?_,
    Finset.sdiff_sdiff_eq_self (subset_univ S)]
  simp only [mem_filter, mem_univ, true_and]
  have h1 := i.2.isLt
  have h' : k i.1 = m i.1 := hie ▸ h
  omega

/-! ## C. Lemma A: the annulus-swap identity -/

/-- The summed current `m` carries a sub-current `k ≤ m` with sources `C`, vanishing on `Pin`
and equal to `m` on `Pout`. -/
def SwapWitness (Pin Pout : Sym2 V → Prop) (C : Finset V) (M : ↥G.edgeFinset → ℕ) : Prop :=
  ∃ k : ↥G.edgeFinset → ℕ, k ≤ M ∧ (∀ e, Pin e.1 → k e = 0) ∧ (∀ e, Pout e.1 → k e = M e) ∧
    Sharpness.sources G (ofEdgeFun G k) = C

open Classical in
/-- **Annulus-swap identity (Lemma A).** On the summed-current event `Q`, which forces a swap
witness with sources `C`, switching the copies of the witness keeps `n₁` on `Pin`, hands the
`Pout` part of `n₂` to the first current, keeps `n₁ + n₂`, and moves both sources by `C`:
`Z^{A₁,A₂}[F(n₁|_in) ∧ H(n₂|_out) ∧ Q] = Z^{A₁∆C,A₂∆C}[F(n₁|_in) ∧ H(n₁|_out) ∧ Q]`. -/
theorem pairEventSum_annulusSwap {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin Pout : Sym2 V → Prop) (A₁ A₂ C : Finset V)
    (F H Q : (↥G.edgeFinset → ℕ) → Prop)
    (hQ : ∀ M, Q M → SwapWitness G Pin Pout C M) :
    pairEventSum G β J A₁ A₂
        (fun p q => F (restrictCur G Pin p) ∧ H (restrictCur G Pout q) ∧
          Q (fun e => p e + q e)) =
      pairEventSum G β J (A₁ ∆ C) (A₂ ∆ C)
        (fun p q => F (restrictCur G Pin p) ∧ H (restrictCur G Pout p) ∧
          Q (fun e => p e + q e)) := by
  rw [pairEventSum_eq_copy G hβ hJ, pairEventSum_eq_copy G hβ hJ]
  refine tsum_congr fun m => ?_
  congr 1
  simp only [profileFlux_add_compl]
  by_cases hq : Q m
  · obtain ⟨k, hkm, hkin, hkout, hksrc⟩ := hQ m hq
    set K := univ.filter (fun i : Copy G m => i.2.val < k i.1) with hK
    have hprofK : profileFlux G m K = k := profileFlux_surj G m k hkm
    have hsrcK : RandomCurrent.sources (endsM G m) K = C := by
      rw [sources_eq, hprofK, hksrc]
    rw [← hsrcK, sum_copySplitInd_shift G m _ _ K]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hin : restrictCur G Pin (profileFlux G m (S ∆ K)) =
        restrictCur G Pin (profileFlux G m S) := by
      funext e
      unfold restrictCur
      split_ifs with hP
      · exact profileFlux_symmDiff_lt_of_zero G m k S e (hkin e hP)
      · rfl
    have hout : restrictCur G Pout (profileFlux G m (univ \ (S ∆ K))) =
        restrictCur G Pout (profileFlux G m S) := by
      funext e
      unfold restrictCur
      split_ifs with hP
      · exact profileFlux_compl_symmDiff_lt_of_full G m k S e (hkout e hP)
      · rfl
    rw [hin, hout]
  · simp [hq]

open Classical in
/-- Lemma A in the R-C3b instance `(A₁, A₂, C) = (∅, x₀y, wy)`: the pair moves to `(wy, x₀w)`. -/
theorem pairEventSum_annulusSwap_pair {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin Pout : Sym2 V → Prop) (x₀ w y : V)
    (F H Q : (↥G.edgeFinset → ℕ) → Prop)
    (hQ : ∀ M, Q M → SwapWitness G Pin Pout (pairSrc w y) M) :
    pairEventSum G β J ∅ (pairSrc x₀ y)
        (fun p q => F (restrictCur G Pin p) ∧ H (restrictCur G Pout q) ∧
          Q (fun e => p e + q e)) =
      pairEventSum G β J (pairSrc w y) (pairSrc x₀ w)
        (fun p q => F (restrictCur G Pin p) ∧ H (restrictCur G Pout p) ∧
          Q (fun e => p e + q e)) := by
  rw [pairEventSum_annulusSwap G hβ hJ Pin Pout ∅ (pairSrc x₀ y) (pairSrc w y) F H Q hQ]
  have h1 : (∅ : Finset V) ∆ pairSrc w y = pairSrc w y := bot_symmDiff _
  have h2 : pairSrc x₀ y ∆ pairSrc w y = pairSrc x₀ w := by
    rw [pairSrc_comm x₀ y, pairSrc_comm w y, pairSrc_symmDiff_pairSrc, pairSrc_comm]
  rw [h1, h2]

open Classical in
/-- The inner switch (`Pout = ⊥`): on `Q`, which forces a sub-current with sources `C`
vanishing on `Pin`, `Z^{A₁,A₂}[F(n₁|_in) ∧ Q] = Z^{A₁∆C,A₂∆C}[F(n₁|_in) ∧ Q]`. -/
theorem pairEventSum_innerSwap {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin : Sym2 V → Prop) (A₁ A₂ C : Finset V)
    (F Q : (↥G.edgeFinset → ℕ) → Prop)
    (hQ : ∀ M, Q M → SwapWitness G Pin (fun _ => False) C M) :
    pairEventSum G β J A₁ A₂ (fun p q => F (restrictCur G Pin p) ∧ Q (fun e => p e + q e)) =
      pairEventSum G β J (A₁ ∆ C) (A₂ ∆ C)
        (fun p q => F (restrictCur G Pin p) ∧ Q (fun e => p e + q e)) := by
  have h := pairEventSum_annulusSwap G hβ hJ Pin (fun _ => False) A₁ A₂ C F (fun _ => True) Q hQ
  simp only [true_and] at h
  exact h

/-! ## D. Lemma B: cluster components and the swap witness -/

lemma aswap_ofEdgeFun_of_mem (m : ↥G.edgeFinset → ℕ) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ofEdgeFun G m e = m ⟨e, he⟩ := by
  simp [ofEdgeFun, he]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma aswap_conn_symm {n : Current V} {a b : V} (h : CurrentConnected G n a b) :
    CurrentConnected G n b a := SimpleGraph.Reachable.symm h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma aswap_conn_trans {n : Current V} {a b c : V} (h₁ : CurrentConnected G n a b)
    (h₂ : CurrentConnected G n b c) : CurrentConnected G n a c :=
  SimpleGraph.Reachable.trans h₁ h₂

/-- The two ends of an edge carrying current are joined. -/
lemma aswap_conn_of_mem_edge (m : ↥G.edgeFinset → ℕ) (e : ↥G.edgeFinset) (hm : m e ≠ 0) {a b : V}
    (ha : a ∈ e.1) (hb : b ∈ e.1) : CurrentConnected G (ofEdgeFun G m) a b := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y =>
    have hadj : G.Adj x y := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact he
    have hxy : CurrentConnected G (ofEdgeFun G m) x y :=
      SimpleGraph.Adj.reachable (G := currentSubgraph G _) ⟨hadj, by
        rw [aswap_ofEdgeFun_of_mem G m he]
        omega⟩
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hxy
    · exact aswap_conn_symm G hxy
    · exact SimpleGraph.Reachable.refl _

open Classical in
/-- The part of `m` on the edges touching the `m`-cluster of `X`. -/
noncomputable def curCompOn (X : Finset V) (m : ↥G.edgeFinset → ℕ) : ↥G.edgeFinset → ℕ :=
  fun e => if ∃ v ∈ e.1, ∃ b ∈ X, CurrentConnected G (ofEdgeFun G m) b v then m e else 0

/-- The rest of `m`. -/
noncomputable def curCompOff (X : Finset V) (m : ↥G.edgeFinset → ℕ) : ↥G.edgeFinset → ℕ :=
  fun e => m e - curCompOn G X m e

lemma curCompOn_le (X : Finset V) (m : ↥G.edgeFinset → ℕ) : curCompOn G X m ≤ m := by
  intro e
  simp only [curCompOn]
  split_ifs <;> simp

open Classical in
/-- The incident flux of the cluster part: all of it at a vertex of the cluster, none
elsewhere. -/
lemma incidentFlux_curCompOn (X : Finset V) (m : ↥G.edgeFinset → ℕ) (x : V) :
    Sharpness.incidentFlux G (ofEdgeFun G (curCompOn G X m)) x =
      if ∃ b ∈ X, CurrentConnected G (ofEdgeFun G m) b x then
        Sharpness.incidentFlux G (ofEdgeFun G m) x else 0 := by
  unfold Sharpness.incidentFlux
  split_ifs with hx
  · refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
    rw [aswap_ofEdgeFun_of_mem G _ he, aswap_ofEdgeFun_of_mem G _ he]
    unfold curCompOn
    rw [ite_eq_left_iff]
    exact fun hn => absurd ⟨x, hxe, hx⟩ hn
  · refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
    rw [aswap_ofEdgeFun_of_mem G _ he]
    unfold curCompOn
    split_ifs with h
    · by_contra hne
      obtain ⟨v, hv, b, hb, hbv⟩ := h
      exact hx ⟨b, hb, aswap_conn_trans G hbv (aswap_conn_of_mem_edge G m ⟨e, he⟩ hne hv hxe)⟩
    · rfl

open Classical in
/-- `∂(m|_{cl(X)}) = ∂m ∩ cl(X)`. -/
lemma sources_curCompOn (X : Finset V) (m : ↥G.edgeFinset → ℕ) :
    Sharpness.sources G (ofEdgeFun G (curCompOn G X m)) =
      (Sharpness.sources G (ofEdgeFun G m)).filter
        (fun x => ∃ b ∈ X, CurrentConnected G (ofEdgeFun G m) b x) := by
  ext x
  rw [Finset.mem_filter, Sharpness.mem_sources, Sharpness.mem_sources, incidentFlux_curCompOn]
  split_ifs with h <;> simp [h]

/-- `∂(m - m|_{cl(X)}) = ∂(m|_{cl(X)}) ∆ ∂m`. -/
lemma sources_curCompOff (X : Finset V) (m : ↥G.edgeFinset → ℕ) :
    Sharpness.sources G (ofEdgeFun G (curCompOff G X m)) =
      Sharpness.sources G (ofEdgeFun G (curCompOn G X m)) ∆
        Sharpness.sources G (ofEdgeFun G m) := by
  have h := sources_ofEdgeFun_add G m (curCompOn G X m) (curCompOn_le G X m)
  unfold curCompOff
  rw [h, symmDiff_symmDiff_cancel_left]

open Classical in
/-- **Lemma B inclusion (planner's cluster-component form).** Let `m₁` (sources `wy`) and `m₂`
(sources `x₀w`) be the two currents, `D ∋ x₀` the inner and `Far ∋ y` the outer vertex set,
every `Pin` edge touching `D` and every `Pout` edge touching `Far`. If the `m₁`-cluster of `Far`
misses `D` and the `m₂`-cluster of `D` misses `Far`, then
`k := m₁|_{cl₁(Far)} + m₂|_{¬cl₂(D)}` is a swap witness with sources `wy` for `m₁ + m₂`. -/
theorem swapWitness_of_not_crossing (Pin Pout : Sym2 V → Prop) (D Far : Finset V)
    (hPin : ∀ e, Pin e → ∃ v ∈ e, v ∈ D) (hPout : ∀ e, Pout e → ∃ v ∈ e, v ∈ Far)
    {x₀ w y : V} (hx₀ : x₀ ∈ D) (hy : y ∈ Far) {m₁ m₂ : ↥G.edgeFinset → ℕ}
    (h₁ : Sharpness.sources G (ofEdgeFun G m₁) = pairSrc w y)
    (h₂ : Sharpness.sources G (ofEdgeFun G m₂) = pairSrc x₀ w)
    (hH : ∀ a ∈ D, ∀ b ∈ Far, ¬ CurrentConnected G (ofEdgeFun G m₁) b a)
    (hF : ∀ a ∈ Far, ∀ b ∈ D, ¬ CurrentConnected G (ofEdgeFun G m₂) b a) :
    SwapWitness G Pin Pout (pairSrc w y) (fun e => m₁ e + m₂ e) := by
  refine ⟨fun e => curCompOn G Far m₁ e + curCompOff G D m₂ e, ?_, ?_, ?_, ?_⟩
  · intro e
    have h1e : curCompOn G Far m₁ e ≤ m₁ e := curCompOn_le G Far m₁ e
    change curCompOn G Far m₁ e + (m₂ e - curCompOn G D m₂ e) ≤ m₁ e + m₂ e
    omega
  · intro e he
    obtain ⟨v, hve, hvD⟩ := hPin e.1 he
    have h1 : curCompOn G Far m₁ e = 0 := by
      unfold curCompOn
      split_ifs with h
      · by_contra hne
        obtain ⟨u, hu, b, hb, hbu⟩ := h
        exact hH v hvD b hb (aswap_conn_trans G hbu (aswap_conn_of_mem_edge G m₁ e hne hu hve))
      · rfl
    have h2 : curCompOn G D m₂ e = m₂ e := by
      unfold curCompOn
      rw [ite_eq_left_iff]
      exact fun hn => absurd ⟨v, hve, v, hvD, SimpleGraph.Reachable.refl _⟩ hn
    change curCompOn G Far m₁ e + (m₂ e - curCompOn G D m₂ e) = 0
    omega
  · intro e he
    obtain ⟨v, hve, hvF⟩ := hPout e.1 he
    have h1 : curCompOn G Far m₁ e = m₁ e := by
      unfold curCompOn
      rw [ite_eq_left_iff]
      exact fun hn => absurd ⟨v, hve, v, hvF, SimpleGraph.Reachable.refl _⟩ hn
    have h2 : curCompOn G D m₂ e = 0 := by
      unfold curCompOn
      split_ifs with h
      · by_contra hne
        obtain ⟨u, hu, b, hb, hbu⟩ := h
        exact hF v hvF b hb (aswap_conn_trans G hbu (aswap_conn_of_mem_edge G m₂ e hne hu hve))
      · rfl
    change curCompOn G Far m₁ e + (m₂ e - curCompOn G D m₂ e) = m₁ e + m₂ e
    omega
  · have hle : curCompOn G Far m₁ ≤ fun e => curCompOn G Far m₁ e + curCompOff G D m₂ e :=
      fun e => Nat.le_add_right _ _
    have hfun : (fun e => curCompOn G Far m₁ e + curCompOff G D m₂ e - curCompOn G Far m₁ e) =
        curCompOff G D m₂ := by
      funext e
      omega
    have hsplit := sources_ofEdgeFun_add G _ (curCompOn G Far m₁) hle
    rw [hfun] at hsplit
    have hA : Sharpness.sources G (ofEdgeFun G (curCompOn G Far m₁)) = pairSrc w y := by
      rw [sources_curCompOn, h₁]
      refine Finset.filter_true_of_mem fun x hx => ⟨y, hy, ?_⟩
      exact (mem_curCluster G).1 (pairSrc_subset_curCluster G h₁ hx)
    have hB : Sharpness.sources G (ofEdgeFun G (curCompOn G D m₂)) = pairSrc x₀ w := by
      rw [sources_curCompOn, h₂]
      refine Finset.filter_true_of_mem fun x hx => ⟨x₀, hx₀, ?_⟩
      rw [pairSrc_comm] at h₂ hx
      exact (mem_curCluster G).1 (pairSrc_subset_curCluster G h₂ hx)
    rw [hsplit, hA, sources_curCompOff, hB, h₂]
    simp

/-- **Witness gives the connection.** If `M` carries a swap witness with sources `C` and
`∂M ∆ C = {a, b}`, then `a ↔ b` in `M` (the rest `M - k` has sources `{a, b}`). -/
theorem connected_of_swapWitness {Pin Pout : Sym2 V → Prop} {C : Finset V}
    {M : ↥G.edgeFinset → ℕ} (hW : SwapWitness G Pin Pout C M) {a b : V}
    (hsrc : Sharpness.sources G (ofEdgeFun G M) ∆ C = pairSrc a b) :
    CurrentConnected G (ofEdgeFun G M) a b := by
  obtain ⟨k, hkM, -, -, hk⟩ := hW
  have hs := sources_ofEdgeFun_add G M k hkM
  have h' : Sharpness.sources G (ofEdgeFun G (fun e => M e - k e)) = pairSrc a b := by
    rw [← hsrc, hs, hk, symmDiff_comm C, symmDiff_symmDiff_cancel_right]
  have hc := currentConnected_of_sources_pairSrc G (fun e => M e - k e) k h'
  have heq : (fun e => ofEdgeFun G (fun e => M e - k e) e + ofEdgeFun G k e) =
      ofEdgeFun G M := by
    rw [ofEdgeFun_add]
    congr 1
    funext i
    have hi : k i ≤ M i := hkM i
    omega
  rw [heq] at hc
  exact hc

/-! ## E. Crossing bounds -/

open Classical in
/-- **Off-cluster crossing bound.** If every configuration of `E` joins a pair of `S` whose first
point is off the cluster of `u` (which contains the sources), then
`Z^A[E] ≤ (Σ_{p ∈ S} ⟨σ_{p.1} σ_{p.2}⟩²) Z^A`. -/
theorem wInt_singleW_offCluster_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (u : V)
    (hA : ∀ m, Sharpness.sources G (ofEdgeFun G m) = A → A ⊆ curCluster G m u)
    (S : Finset (V × V)) (E : (↥G.edgeFinset → ℕ) → Prop)
    (hE : ∀ m, E m → ∃ p ∈ S, ¬ CurrentConnected G (ofEdgeFun G m) u p.1 ∧
      CurrentConnected G (ofEdgeFun G m) p.1 p.2) :
    wInt (singleW G β J A) (fun m => if E m then 1 else 0) ≤
      (∑ p ∈ S, twoPt G β J p.1 p.2 ^ 2) * wInt (singleW G β J A) (fun _ => 1) := by
  refine wInt_singleW_cluster_le G hβ hJ A u hA E
    (fun _ k => ∃ p ∈ S, CurrentConnected G (ofEdgeFun G k) p.1 p.2) ?_ ?_
  · intro m hm
    obtain ⟨p, hp, hu, hc⟩ := hE m hm
    exact ⟨p, hp, conn_out_of_not_conn G (fun e => le_rfl) hu hc⟩
  · intro Cl
    convert wInt_curOn_conn_le G hβ hJ (OutEdge Cl) S using 4

open Classical in
/-- **In-cluster crossing bound.** `Z^{uv}[u ↔ z] Z^∅ ≤ Z^{zv} Z^{uz}`, i.e.
`P^{uv}[u ↔ z] ≤ ⟨σ_u σ_z⟩ ⟨σ_z σ_v⟩ / ⟨σ_u σ_v⟩`. -/
theorem wInt_singleW_conn_mul_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (u v z : V) :
    wInt (singleW G β J (pairSrc u v))
        (fun m => if CurrentConnected G (ofEdgeFun G m) u z then 1 else 0) *
        currentSum G β J ∅ ≤
      currentSum G β J (pairSrc z v) * currentSum G β J (pairSrc u z) := by
  have hprod := wInt_prodW_mul (summable_singleW G β J (pairSrc u v))
    (summable_singleW G β J ∅) (singleW_nonneg G hβ hJ _) (singleW_nonneg G hβ hJ _)
    (f := fun m => if CurrentConnected G (ofEdgeFun G m) u z then 1 else 0)
    (g := fun _ => 1) (C := 1) (D := 1) (fun _ => abs_ite_one_zero_le _) (fun _ => by simp)
  rw [wInt_singleW_one] at hprod
  rw [← hprod, ← pairW_eq_prodW]
  calc wInt (pairW G β J (pairSrc u v) ∅)
        (fun p => (if CurrentConnected G (ofEdgeFun G p.1) u z then 1 else 0) * 1)
      ≤ wInt (pairW G β J (pairSrc u v) ∅) (fun p =>
          if CurrentConnected G (ofEdgeFun G (fun e => p.1 e + p.2 e)) u z then 1 else 0) := by
        refine wInt_mono (pairW_nonneg G hβ hJ _ _)
          (summable_mul_of_abs_le (summable_pairW G β J _ _) (pairW_nonneg G hβ hJ _ _)
            (C := 1) fun p => by rw [mul_one]; exact abs_ite_one_zero_le _)
          (summable_mul_of_abs_le (summable_pairW G β J _ _) (pairW_nonneg G hβ hJ _ _)
            fun _ => abs_ite_one_zero_le _) fun p => ?_
        rw [mul_one]
        by_cases hc : CurrentConnected G (ofEdgeFun G p.1) u z
        · have hc' : CurrentConnected G (ofEdgeFun G (fun e => p.1 e + p.2 e)) u z := by
            refine currentConnected_mono G (fun e => ?_) hc
            rw [← ofEdgeFun_add]
            exact Nat.le_add_right _ _
          simp [hc, hc']
        · simp only [hc, ↓reduceIte]
          split_ifs <;> norm_num
    _ = sourcePairConnSum G β J (pairSrc u v) ∅ u z := by
        unfold wInt sourcePairConnSum pairW
        rfl
    _ = currentSum G β J (pairSrc z v) * currentSum G β J (pairSrc u z) := by
        rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, pairSrc_symmDiff_pairSrc,
          pairSrc_comm v z]

/-! ## F. Exact `k = 2` switching into `mp_k2_le` -/

omit [Fintype V] in
lemma aswap_even_card_pairSrc (a b : V) : Even (pairSrc a b).card := by
  by_cases h : a = b
  · subst h
    simp
  · rw [pairSrc_of_ne h, Finset.card_pair h]
    exact even_two

open Classical in
/-- A summed current joining `a` to `b` carries a sub-current with sources `{a, b}`. -/
lemma swapWitness_of_connected (M : ↥G.edgeFinset → ℕ) {a b : V}
    (h : CurrentConnected G (ofEdgeFun G M) a b) :
    SwapWitness G (fun _ => False) (fun _ => False) (pairSrc a b) M := by
  have hres : restrictCur G (fun _ => True) M = M := by
    funext e
    simp [restrictCur]
  have hsub := subSrcOn_of_connected G (fun _ => True) (pairSrc a b) M (aswap_even_card_pairSrc a b)
    (fun x hx y hy => by
      rw [hres]
      have hx' : x = a ∨ x = b := by
        unfold pairSrc at hx
        rcases Finset.mem_symmDiff.1 hx with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl (Finset.mem_singleton.1 h1)
        · exact Or.inr (Finset.mem_singleton.1 h1)
      have hy' : y = a ∨ y = b := by
        unfold pairSrc at hy
        rcases Finset.mem_symmDiff.1 hy with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl (Finset.mem_singleton.1 h1)
        · exact Or.inr (Finset.mem_singleton.1 h1)
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact h
      · exact aswap_conn_symm G h
      · exact SimpleGraph.Reachable.refl _)
  obtain ⟨k, hk, hks⟩ := hsub
  rw [hres] at hk
  exact ⟨k, hk, fun _ h => h.elim, fun _ h => h.elim, hks⟩

open Classical in
/-- **Exact `k = 2` switching.** Switching at `u` (the caller's choice of the smaller point):
`Z^{∅, x₀z}[x₀ ↔ u ↔ v in n₁ + n₂] = Z^{x₀u, uz}[u ↔ v in n₁ + n₂]`. -/
theorem pairEventSum_switch_k2_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₀ u z v : V) :
    pairEventSum G β J ∅ (pairSrc x₀ z) (fun p q =>
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ u ∧
          CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) u v) =
      doubleCurrentEventSum G β J (pairSrc x₀ u) (pairSrc u z)
        (fun M => CurrentConnected G M u v) := by
  set Q : (↥G.edgeFinset → ℕ) → Prop := fun M =>
    CurrentConnected G (ofEdgeFun G M) x₀ u ∧ CurrentConnected G (ofEdgeFun G M) u v
  have hsw := pairEventSum_innerSwap G hβ hJ (fun _ => False) ∅ (pairSrc x₀ z) (pairSrc x₀ u)
    (fun _ => True) Q (fun M hM => swapWitness_of_connected G M hM.1)
  have h1 : (∅ : Finset V) ∆ pairSrc x₀ u = pairSrc x₀ u := bot_symmDiff _
  have h2 : pairSrc x₀ z ∆ pairSrc x₀ u = pairSrc u z := by
    rw [pairSrc_symmDiff_pairSrc, pairSrc_comm]
  rw [h1, h2] at hsw
  have hL : pairEventSum G β J ∅ (pairSrc x₀ z) (fun p q =>
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ u ∧
          CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) u v) =
      pairEventSum G β J ∅ (pairSrc x₀ z)
        (fun p q => True ∧ Q (fun e => p e + q e)) :=
    pairEventSum_congr_on G β J _ _ _ _ fun p q _ _ => by simp [Q]
  rw [hL, hsw]
  unfold pairEventSum wInt pairW doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  beta_reduce
  have hsum : (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) =
      ofEdgeFun G (fun e => pq.1 e + pq.2 e) := ofEdgeFun_add G pq.1 pq.2
  rw [hsum]
  by_cases hs : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x₀ u
  · have hxu := currentConnected_of_sources_pairSrc G pq.1 pq.2 hs
    rw [hsum] at hxu
    simp only [Q, true_and, hxu]
  · simp [hs]

/-- **Switched two-pair bound.** `Z^{∅, x₀z}[x₀ ↔ u ↔ v] ≤ Z(∅)² (G(x₀,u) G(u,v) G(v,z) +
G(x₀,v) G(v,u) G(u,z))` via `mp_k2_le` (constant `1` on both terms). -/
theorem pairEventSum_conn_two_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₀ u z v : V) :
    pairEventSum G β J ∅ (pairSrc x₀ z) (fun p q =>
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ u ∧
          CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) u v) ≤
      currentSum G β J ∅ ^ 2 * (twoPt G β J x₀ u * twoPt G β J u v * twoPt G β J v z +
        twoPt G β J x₀ v * twoPt G β J v u * twoPt G β J u z) := by
  rw [pairEventSum_switch_k2_eq G hβ hJ]
  exact mp_k2_le G hβ hJ x₀ u z v

end AnnulusSwap

/-! ## G. The abstract two-step L² Cauchy-Schwarz -/

section L2

variable {Ω : Type*}

/-- **Cauchy-Schwarz for weighted sums.** `Z_w[fg]² ≤ Z_w[f²] Z_w[g²]` for `w ≥ 0`. -/
theorem wInt_mul_sq_le {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {f g : Ω → ℝ}
    (hf : Summable fun ω => w ω * f ω ^ 2) (hg : Summable fun ω => w ω * g ω ^ 2)
    (hfg : Summable fun ω => w ω * (f ω * g ω)) :
    wInt w (fun ω => f ω * g ω) ^ 2 ≤ wInt w (fun ω => f ω ^ 2) * wInt w (fun ω => g ω ^ 2) := by
  have hq : ∀ t : ℝ, 0 ≤ wInt w (fun ω => g ω ^ 2) * (t * t) +
      2 * wInt w (fun ω => f ω * g ω) * t + wInt w (fun ω => f ω ^ 2) := by
    intro t
    have h := ((hg.hasSum.mul_right (t * t)).add (hfg.hasSum.mul_right (2 * t))).add hf.hasSum
    have hsum : wInt w (fun ω => g ω ^ 2) * (t * t) + 2 * wInt w (fun ω => f ω * g ω) * t +
        wInt w (fun ω => f ω ^ 2) = ∑' ω, w ω * (f ω + t * g ω) ^ 2 := by
      have h' : HasSum (fun ω => w ω * (f ω + t * g ω) ^ 2) ((∑' b, w b * g b ^ 2) * (t * t) +
          (∑' b, w b * (f b * g b)) * (2 * t) + ∑' b, w b * f b ^ 2) :=
        h.congr_fun fun ω => by ring
      rw [h'.tsum_eq]
      unfold wInt
      ring
    rw [hsum]
    exact tsum_nonneg fun ω => mul_nonneg (hw ω) (sq_nonneg _)
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

/-- **One step.** `|Z_w[Z Y] - Z_w[Y]| ≤ √(Z_w[(Z - 1)²] Z_w[Y²])`. -/
theorem abs_wInt_mul_sub_le_sqrt {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {Z Y : Ω → ℝ}
    (hZ : Summable fun ω => w ω * (Z ω - 1) ^ 2) (hY : Summable fun ω => w ω * Y ω ^ 2)
    (hZY : Summable fun ω => w ω * (Z ω * Y ω)) (hY1 : Summable fun ω => w ω * Y ω) :
    |wInt w (fun ω => Z ω * Y ω) - wInt w Y| ≤
      Real.sqrt (wInt w (fun ω => (Z ω - 1) ^ 2) * wInt w (fun ω => Y ω ^ 2)) := by
  have hdiff : wInt w (fun ω => Z ω * Y ω) - wInt w Y = wInt w (fun ω => (Z ω - 1) * Y ω) := by
    unfold wInt
    rw [← hZY.tsum_sub hY1]
    exact tsum_congr fun ω => by ring
  have hm : Summable fun ω => w ω * ((Z ω - 1) * Y ω) :=
    (hZY.sub hY1).congr fun ω => by ring
  have hcs := wInt_mul_sq_le hw hZ hY hm
  rw [hdiff, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- **Two-step mixing.** If step 2 gives `|X - p' q| ≤ ε₂` and step 1 gives `|p' - p| ≤ ε₁`,
with `0 ≤ q ≤ 1`, then `|X - p q| ≤ ε₁ + ε₂`. -/
theorem two_step_mixing {X p p' q ε₁ ε₂ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε₁ : 0 ≤ ε₁)
    (h₂ : |X - p' * q| ≤ ε₂) (h₁ : |p' - p| ≤ ε₁) : |X - p * q| ≤ ε₁ + ε₂ := by
  have hmid : |(p' - p) * q| ≤ ε₁ := by
    rw [abs_mul, abs_of_nonneg hq0]
    nlinarith [abs_nonneg (p' - p)]
  have hsplit : X - p * q = (X - p' * q) + (p' - p) * q := by ring
  rw [hsplit]
  calc |(X - p' * q) + (p' - p) * q| ≤ |X - p' * q| + |(p' - p) * q| := abs_add_le _ _
    _ ≤ ε₁ + ε₂ := by linarith

end L2

end Triviality
end Ising
end StatMech
