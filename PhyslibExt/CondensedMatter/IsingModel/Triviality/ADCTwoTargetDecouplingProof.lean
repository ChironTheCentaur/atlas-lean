/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoTargetSwitching

/-!
# Two-target decoupling: reduction to a one-current avoidance inequality (P35-C5b)

PR #117 (`ADCTwoTargetSwitching`) isolated the finite-graph Prop `AdcTwoTargetDecoupling G β J`:
for `A = {x, a}`, any `B` and targets `v, v'`,
`Z^{A,B}[x ↔ v ∧ x ↔ v'] · Z(∅)² ≤ Z^{A,∅,B,∅}[C₁(x) meets C₂(v) and C₂(v')]`.

This file proves that it follows from a statement about **one** sourced double current and
subgraph correlations, with no second source set `B` and no targets.

## The reduction

For `K : Finset V` let `N(m, K)` be the set of vertices not connected to `K` in `m`
(`notConnCompSet`). Both sides of the decoupling are inclusion–exclusion combinations of the three
"miss" events for `K = {v}`, `{v'}`, `{v, v'}`, and each miss term decomposes over `S = N(m, K)` of
the **same** double current with sources `(∅, B)`:

* `twoTarget_lhs_miss_eq_sum` :
  `Z^{A,B}[x ∈ N(m,K)] = Σ_S ⟨σ_A⟩_{J|S} · Z^{∅,B}[N(m,K) = S]`
  (cluster-complement factorisation, `S` over `x ∈ S, A ⊆ S, K ∩ S = ∅`);
* `twoTarget_rhs_miss_eq_sum` : `Z^{A,∅,B,∅}[C₁(x) misses C₂(k) for all k ∈ K] =`
  `Σ_S Av(S) · Z^{B,∅}[N(m,K) = S]`,
  with the avoidance sum `Av(S) = Z^{A,∅}[C(x) ⊆ S]` (`avoidSum`).

So `Z^{A,B}[miss K] Z(∅)² − Z^{A,∅,B,∅}[miss K] = Σ_m w(m) · g(N(m,K))` with the **gap**
`g(S) = ⟨σ_A⟩_{J|S} Z(∅)² − Av(S)` (`avoidGap`, nonnegative by ADC's Lemma 2,
`adc_set_disconn_le_couplingIn`). For each `m` the three sets are `S₁ = N(m,{v})`, `S₂ = N(m,{v'})`
and `S₁ ∩ S₂`; either `v ↔ v'` in `m` and `S₁ = S₂`, or `S₁ ∪ S₂ = V`. The decoupling therefore
follows pointwise from

* **`AdcAvoidSubadditive G β J`** (named Prop): for `S₁ ∪ S₂ = V` containing `x` and `a`,
  `Av(S₁) + Av(S₂) − Av(S₁ ∩ S₂) ≤ (⟨σ_A⟩_{J|S₁} + ⟨σ_A⟩_{J|S₂} − ⟨σ_A⟩_{J|S₁∩S₂}) · Z(∅)²`,
  i.e. `g(S₁ ∩ S₂) ≤ g(S₁) + g(S₂)`.

Its one-set case `Av(S) ≤ ⟨σ_A⟩_{J|S} Z(∅)²` is ADC's Lemma 2. The two-set case is the same
comparison on a union of two principal down-sets instead of one.

## Proved here (any finite graph, `β ≥ 0`, `J ≥ 0`)

* `avoidGap_nonneg`, `twoTarget_lhs_miss_eq_sum`, `twoTarget_rhs_miss_eq_sum`, the
  inclusion–exclusion identities, `avoidGap_pointwise` and
* **`adcTwoTargetDecoupling_of_avoidSubadditive : AdcAvoidSubadditive G β J →`
  `AdcTwoTargetDecoupling G β J`**, and the three-vertex hitting bound from it.

## Not done

* `AdcAvoidSubadditive` itself. Termwise in the cluster `R = C(x)` it is false (the per-`R`
  weights are `ψ_K(R)² = (Z₀(K∖R)/Z₀(K))²` and `K ↦ ψ_K(R)²` is not submodular), so a proof has to
  move mass between clusters. Exact enumeration (floats, evidence only): no violation in about
  `200` random graphs with `4`–`7` vertices over all pairs `S₁ ∪ S₂ = V`, while the termwise form
  fails on about a third of the checks.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, Appendix A.1.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Sharpness.FluxEdgeCopy

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. Avoidance sums and the gap -/

open Classical in
/-- Avoidance sum `Av(S) = Z^{xa,∅}[C_{n₁+n₃}(x) ⊆ S]`. -/
noncomputable def avoidSum (β : ℝ) (J : Sym2 V → ℝ) (x a : V) (S : Finset V) : ℝ :=
  doubleCurrentEventSum G β J (pairSrc x a) ∅ (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x)

open Classical in
/-- The gap `g(S) = ⟨σ_x σ_a⟩_{J|S} Z(∅)² − Av(S)` when `x, a ∈ S`, and `0` otherwise. -/
noncomputable def avoidGap (β : ℝ) (J : Sym2 V → ℝ) (x a : V) (S : Finset V) : ℝ :=
  if x ∈ S ∧ pairSrc x a ⊆ S then
    expectationJ G β (couplingIn J S) (pairSrc x a) * (currentSum G β J ∅) ^ 2 -
      avoidSum G β J x a S
  else 0

/-- **ADC's Lemma 2 in gap form:** `g(S) ≥ 0`. -/
lemma avoidGap_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x a : V) (S : Finset V) :
    0 ≤ avoidGap G β J x a S := by
  unfold avoidGap
  split_ifs with h
  · exact sub_nonneg.mpr (adc_set_disconn_le_couplingIn G hβ hJ S x a h.1 h.2)
  · exact le_rfl

open Classical in
/-- **Named Prop (P35-C5b): subadditivity of the avoidance gap over two covering sets.** For
`S₁ ∪ S₂ = V` with `x, a ∈ S₁ ∩ S₂`:
`Av(S₁) + Av(S₂) − Av(S₁ ∩ S₂) ≤ (⟨σ_A⟩_{J|S₁} + ⟨σ_A⟩_{J|S₂} − ⟨σ_A⟩_{J|S₁∩S₂}) · Z(∅)²`.
The one-set case is `adc_set_disconn_le_couplingIn`. -/
def AdcAvoidSubadditive (β : ℝ) (J : Sym2 V → ℝ) : Prop :=
  ∀ (x a : V) (S₁ S₂ : Finset V), S₁ ∪ S₂ = univ → x ∈ S₁ ∩ S₂ → pairSrc x a ⊆ S₁ ∩ S₂ →
    avoidSum G β J x a S₁ + avoidSum G β J x a S₂ - avoidSum G β J x a (S₁ ∩ S₂) ≤
      (expectationJ G β (couplingIn J S₁) (pairSrc x a) +
          expectationJ G β (couplingIn J S₂) (pairSrc x a) -
          expectationJ G β (couplingIn J (S₁ ∩ S₂)) (pairSrc x a)) *
        (currentSum G β J ∅) ^ 2

/-- The named Prop in gap form: `g(S₁ ∩ S₂) ≤ g(S₁) + g(S₂)`. -/
lemma avoidGap_subadd_of_prop {β : ℝ} {J : Sym2 V → ℝ} (hP : AdcAvoidSubadditive G β J)
    (x a : V) (S₁ S₂ : Finset V) (hU : S₁ ∪ S₂ = univ) (hx : x ∈ S₁ ∩ S₂)
    (hA : pairSrc x a ⊆ S₁ ∩ S₂) :
    avoidGap G β J x a (S₁ ∩ S₂) ≤ avoidGap G β J x a S₁ + avoidGap G β J x a S₂ := by
  have h := hP x a S₁ S₂ hU hx hA
  have h1 : x ∈ S₁ ∧ pairSrc x a ⊆ S₁ :=
    ⟨(Finset.mem_inter.mp hx).1, hA.trans Finset.inter_subset_left⟩
  have h2 : x ∈ S₂ ∧ pairSrc x a ⊆ S₂ :=
    ⟨(Finset.mem_inter.mp hx).2, hA.trans Finset.inter_subset_right⟩
  unfold avoidGap
  rw [ite_eq_left ⟨hx, hA⟩, ite_eq_left h1, ite_eq_left h2]
  nlinarith [h]

/-! ## B. Miss events -/

omit [DecidableRel G.Adj] in
/-- `N(m, {v, v'}) = N(m, {v}) ∩ N(m, {v'})`. -/
lemma notConnCompSet_pair (m : Current V) (v v' : V) :
    notConnCompSet G m {v, v'} = notConnCompSet G m {v} ∩ notConnCompSet G m {v'} := by
  ext w
  simp only [Finset.mem_inter, mem_notConnCompSet, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]

omit [DecidableRel G.Adj] in
/-- If `v ↮ v'` in `m`, then `N(m, {v}) ∪ N(m, {v'}) = V`. -/
lemma notConnCompSet_union_of_not_conn (m : Current V) (v v' : V)
    (h : ¬ CurrentConnected G m v v') :
    notConnCompSet G m {v} ∪ notConnCompSet G m {v'} = univ := by
  ext w
  simp only [Finset.mem_union, mem_notConnCompSet, Finset.mem_singleton, forall_eq,
    Finset.mem_univ, iff_true]
  by_contra hc
  push Not at hc
  exact h (SimpleGraph.Reachable.trans hc.1 (SimpleGraph.Reachable.symm hc.2))

omit [DecidableRel G.Adj] in
/-- If `v ↔ v'` in `m`, then `N(m, {v}) = N(m, {v'})`. -/
lemma notConnCompSet_eq_of_conn (m : Current V) (v v' : V) (h : CurrentConnected G m v v') :
    notConnCompSet G m {v} = notConnCompSet G m {v'} := by
  ext w
  simp only [mem_notConnCompSet, Finset.mem_singleton, forall_eq]
  exact ⟨fun hv hv' => hv (SimpleGraph.Reachable.trans h hv'),
    fun hv' hv => hv' (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm h) hv)⟩

/-- **Pointwise gap inequality:** under the named Prop, for every current `m`,
`g(N(m, {v, v'})) ≤ g(N(m, {v})) + g(N(m, {v'}))`. -/
lemma avoidGap_pointwise {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (hP : AdcAvoidSubadditive G β J) (x a v v' : V)
    (m : Current V) :
    avoidGap G β J x a (notConnCompSet G m {v, v'}) ≤
      avoidGap G β J x a (notConnCompSet G m {v}) +
        avoidGap G β J x a (notConnCompSet G m {v'}) := by
  rw [notConnCompSet_pair]
  set S₁ := notConnCompSet G m {v}
  set S₂ := notConnCompSet G m {v'}
  have hg₁ := avoidGap_nonneg G hβ hJ x a S₁
  have hg₂ := avoidGap_nonneg G hβ hJ x a S₂
  by_cases hc : CurrentConnected G m v v'
  · have hS : S₁ = S₂ := notConnCompSet_eq_of_conn G m v v' hc
    rw [← hS, Finset.inter_self]
    linarith
  · have hU := notConnCompSet_union_of_not_conn G m v v' hc
    by_cases hin : x ∈ S₁ ∩ S₂ ∧ pairSrc x a ⊆ S₁ ∩ S₂
    · exact avoidGap_subadd_of_prop G hP x a S₁ S₂ hU hin.1 hin.2
    · have h0 : avoidGap G β J x a (S₁ ∩ S₂) = 0 := by
        unfold avoidGap; rw [ite_eq_right hin]
      linarith

/-! ## C. The two miss decompositions -/

open Classical in
/-- **LHS miss decomposition:** for any `B` and any target set `K`,
`Z^{xa,B}[x ∈ N(m,K)] = Σ_{S : x ∈ S, xa ⊆ S, K ∩ S = ∅} ⟨σ_xσ_a⟩_{J|S} · Z^{∅,B}[N(m,K) = S]`. -/
theorem twoTarget_lhs_miss_eq_sum (β : ℝ) (J : Sym2 V → ℝ) (B K : Finset V) (x a : V) :
    doubleCurrentEventSum G β J (pairSrc x a) B (fun m => x ∈ notConnCompSet G m K) =
      ∑ S ∈ univ.filter (fun S : Finset V => x ∈ S ∧ pairSrc x a ⊆ S ∧ Disjoint K S),
        expectationJ G β (couplingIn J S) (pairSrc x a) *
          doubleCurrentEventSum G β J ∅ B (fun m => notConnCompSet G m K = S) := by
  set F := univ.filter (fun S : Finset V => x ∈ S ∧ pairSrc x a ⊆ S ∧ Disjoint K S)
  have hstep1 : doubleCurrentEventSum G β J (pairSrc x a) B
        (fun m => x ∈ notConnCompSet G m K) =
      ∑ S ∈ F, doubleCurrentEventSum G β J (pairSrc x a) B
        (fun m => notConnCompSet G m K = S) := by
    unfold doubleCurrentEventSum
    rw [← Summable.tsum_finsetSum (fun S _ =>
      summable_doubleCurrentEvent G β J (pairSrc x a) B (fun m => notConnCompSet G m K = S))]
    refine tsum_congr fun pq => ?_
    rw [← Finset.mul_sum]
    set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
    by_cases hsrc1 : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x a
    · by_cases hx : x ∈ notConnCompSet G m K
      · set S₀ := notConnCompSet G m K
        have hA : pairSrc x a ⊆ S₀ := by
          intro w hw
          have hxa : CurrentConnected G m x a :=
            currentConnected_of_sources_pairSrc G pq.1 pq.2 hsrc1
          by_cases hxa' : x = a
          · subst hxa'; simp [pairSrc_self] at hw
          · rw [pairSrc_of_ne hxa', Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact hx
            · rw [mem_notConnCompSet] at hx ⊢
              intro k hk hka
              exact hx k hk (SimpleGraph.Reachable.trans hka (SimpleGraph.Reachable.symm hxa))
        have hdis : Disjoint K S₀ := Finset.disjoint_right.mpr fun w hw =>
          Finset.mem_compl.mp (notConnCompSet_subset_compl G m K hw)
        have hmem : S₀ ∈ F := by simp [F, hx, hA, hdis]
        have hsum1 : (∑ S ∈ F, if notConnCompSet G m K = S then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single S₀]
          · simp [S₀]
          · intro S _ hne; simp [S₀, Ne.symm hne]
          · intro h; exact absurd hmem h
        rw [ite_eq_left hx, hsum1]
      · have hsum0 : (∑ S ∈ F, if notConnCompSet G m K = S then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          rw [Finset.mem_filter] at hS
          have hne : notConnCompSet G m K ≠ S := fun hEq => hx (hEq ▸ hS.2.1)
          simp [hne]
        rw [ite_eq_right hx, hsum0]
    · simp [hsrc1]
  rw [hstep1]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_filter] at hS
  exact doubleCurrentEventSum_factor_rightB G β J S (pairSrc x a) B
    (fun m => notConnCompSet G m K = S)
    (fun m hm => noCrossing_of_notConnCompSet G m K S hm)
    (fun m m' hagree => ⟨fun hm => notConnCompSet_congr G m m' K S hS.2.2.2 hm hagree,
      fun hm' => notConnCompSet_congr G m' m K S hS.2.2.2 hm'
        (fun i hi hni => (hagree i hi hni).symm)⟩)
    hS.2.2.1

omit [DecidableRel G.Adj] in
/-- `C₁(x)` avoids `C₂(K)` iff `C₁(x) ⊆ N(m₂, K)`. -/
lemma avoid_compl_notConnCompSet_iff (m₁ m₂ : Current V) (K : Finset V) (x : V) :
    (∀ w ∈ (notConnCompSet G m₂ K)ᶜ, ¬ CurrentConnected G m₁ w x) ↔
      ∀ k ∈ K, ¬ clustersIntersect G m₁ m₂ x k := by
  constructor
  · rintro h k hk ⟨u, hxu, hku⟩
    refine h u ?_ hxu.symm
    rw [Finset.mem_compl, mem_notConnCompSet]
    intro hn
    exact hn k hk hku
  · intro h w hw hwx
    rw [Finset.mem_compl, mem_notConnCompSet] at hw
    push Not at hw
    obtain ⟨k, hk, hkw⟩ := hw
    exact h k hk ⟨w, hwx.symm, hkw⟩

open Classical in
/-- **RHS miss decomposition:** for any `B` and any target set `K`,
`Z^{xa,∅,B,∅}[C₁(x) misses C₂(k) for all k ∈ K] = Σ_S Av(S) · Z^{B,∅}[N(m,K) = S]`. -/
theorem twoTarget_rhs_miss_eq_sum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (B K : Finset V) (x a : V) :
    ∑' q : FourCurrentConfig G, fourCurrentWeight G β J (pairSrc x a) ∅ B ∅ q *
        (if ∀ k ∈ K, ¬ clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
            (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x k then 1 else 0) =
      ∑ S : Finset V, avoidSum G β J x a S *
        doubleCurrentEventSum G β J B ∅ (fun m => notConnCompSet G m K = S) := by
  have hprod : ∀ S : Finset V,
      avoidSum G β J x a S *
          doubleCurrentEventSum G β J B ∅ (fun m => notConnCompSet G m K = S) =
        ∑' q : FourCurrentConfig G, fourCurrentWeight G β J (pairSrc x a) ∅ B ∅ q *
          (if (∀ w ∈ Sᶜ, ¬ CurrentConnected G
                (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) w x) ∧
              notConnCompSet G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) K = S
            then 1 else 0) := fun S =>
    (fourCurrent_tsum_and_eq_mul G hβ hJ (pairSrc x a) ∅ B ∅
      (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x)
      (fun m => notConnCompSet G m K = S)).symm
  simp_rw [hprod]
  rw [← Summable.tsum_finsetSum (fun S _ =>
    summable_fourCurrent_mul_ind G β J (pairSrc x a) ∅ B ∅ _)]
  refine tsum_congr fun q => ?_
  rw [← Finset.mul_sum]
  congr 1
  set m₁ : Current V := fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e
  set m₂ : Current V := fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e
  rw [Finset.sum_eq_single (notConnCompSet G m₂ K)]
  · simp only [and_true]
    by_cases h : ∀ k ∈ K, ¬ clustersIntersect G m₁ m₂ x k
    · rw [ite_eq_left h, ite_eq_left ((avoid_compl_notConnCompSet_iff G m₁ m₂ K x).mpr h)]
    · rw [ite_eq_right h,
        ite_eq_right (fun h' => h ((avoid_compl_notConnCompSet_iff G m₁ m₂ K x).mp h'))]
  · intro S _ hne
    rw [ite_eq_right (fun h => hne h.2.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## D. The gap expansion -/

open Classical in
/-- `Av(S) = 0` unless `x, a ∈ S` (the cluster of `x` contains `a`). -/
lemma avoidSum_eq_zero (β : ℝ) (J : Sym2 V → ℝ) (x a : V) (S : Finset V)
    (h : ¬ (x ∈ S ∧ pairSrc x a ⊆ S)) : avoidSum G β J x a S = 0 := by
  unfold avoidSum doubleCurrentEventSum
  refine (tsum_congr fun pq => ?_).trans tsum_zero
  by_cases hsrc : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x a
  · have hxa := currentConnected_of_sources_pairSrc G pq.1 pq.2 hsrc
    have hev : ¬ ∀ w ∈ Sᶜ, ¬ CurrentConnected G
        (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) w x := by
      intro hall
      by_cases hxS : x ∈ S
      · have haS : a ∉ S := by
          intro haS
          refine h ⟨hxS, fun w hw => ?_⟩
          by_cases hxa' : x = a
          · subst hxa'; simp [pairSrc_self] at hw
          · rw [pairSrc_of_ne hxa', Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
        exact hall a (Finset.mem_compl.mpr haS) hxa.symm
      · exact hall x (Finset.mem_compl.mpr hxS) (SimpleGraph.Reachable.refl x)
    rw [ite_eq_right hev, mul_zero]
  · simp [hsrc]

open Classical in
lemma doubleCurrentEventSum_eq_zero_of_false_td (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] (h : ∀ m, ¬ P m) :
    doubleCurrentEventSum G β J A B P = 0 := by
  unfold doubleCurrentEventSum
  refine (tsum_congr fun pq => ?_).trans tsum_zero
  rw [ite_eq_right (h _), mul_zero]

open Classical in
/-- **Gap expansion of one miss term:**
`Z^{xa,B}[x ∈ N(m,K)] Z(∅)² − Z^{xa,∅,B,∅}[miss K] = Σ_S g(S) · Z^{∅,B}[N(m,K) = S]`. -/
theorem twoTarget_miss_gap_eq_sum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (B K : Finset V) (x a : V) :
    doubleCurrentEventSum G β J (pairSrc x a) B (fun m => x ∈ notConnCompSet G m K) *
          (currentSum G β J ∅) ^ 2 -
        ∑' q : FourCurrentConfig G, fourCurrentWeight G β J (pairSrc x a) ∅ B ∅ q *
          (if ∀ k ∈ K, ¬ clustersIntersect G
              (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
              (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x k then 1 else 0) =
      ∑ S : Finset V, avoidGap G β J x a S *
        doubleCurrentEventSum G β J ∅ B (fun m => notConnCompSet G m K = S) := by
  rw [twoTarget_lhs_miss_eq_sum, twoTarget_rhs_miss_eq_sum G hβ hJ, Finset.sum_filter,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [doubleCurrentEventSum_swap G β J B ∅]
  by_cases hc : x ∈ S ∧ pairSrc x a ⊆ S
  · by_cases hd : Disjoint K S
    · rw [ite_eq_left ⟨hc.1, hc.2, hd⟩]
      unfold avoidGap
      rw [ite_eq_left hc]
      ring
    · have hE : doubleCurrentEventSum G β J ∅ B (fun m => notConnCompSet G m K = S) = 0 :=
        doubleCurrentEventSum_eq_zero_of_false_td G β J ∅ B _ fun m hm => hd (hm ▸
          Finset.disjoint_right.mpr fun w hw =>
            Finset.mem_compl.mp (notConnCompSet_subset_compl G m K hw))
      rw [hE]
      simp
  · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), avoidSum_eq_zero G β J x a S hc]
    unfold avoidGap
    rw [ite_eq_right hc]
    ring

open Classical in
/-- The gap sum as one sum over the double current with sources `(∅, B)`. -/
lemma twoTarget_gap_sum_eq_tsum (β : ℝ) (J : Sym2 V → ℝ) (B K : Finset V) (x a : V) :
    ∑ S : Finset V, avoidGap G β J x a S *
        doubleCurrentEventSum G β J ∅ B (fun m => notConnCompSet G m K = S) =
      ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
            then weight G β J (ofEdgeFun G pq.1) else 0) *
          (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0) *
          avoidGap G β J x a
            (notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) K) := by
  unfold doubleCurrentEventSum
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun S _ =>
    (summable_doubleCurrentEvent G β J ∅ B (fun m => notConnCompSet G m K = S)).mul_left _)]
  refine tsum_congr fun pq => ?_
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  rw [Finset.sum_eq_single (notConnCompSet G m K)]
  · simp only [ite_true]; ring
  · intro S _ hne; rw [ite_eq_right (Ne.symm hne)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma summable_twoTarget_gap_tsum (β : ℝ) (J : Sym2 V → ℝ) (B K : Finset V) (x a : V) :
    Summable fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
          then weight G β J (ofEdgeFun G pq.1) else 0) *
        (if Sharpness.sources G (ofEdgeFun G pq.2) = B
          then weight G β J (ofEdgeFun G pq.2) else 0) *
        avoidGap G β J x a
          (notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) K) := by
  have hsum := summable_sum (s := (univ : Finset (Finset V))) fun S _ =>
    (summable_doubleCurrentEvent G β J ∅ B (fun m => notConnCompSet G m K = S)).mul_left
      (avoidGap G β J x a S)
  refine hsum.congr fun pq => ?_
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  rw [Finset.sum_eq_single (notConnCompSet G m K)]
  · simp only [ite_true]; ring
  · intro S _ hne; rw [ite_eq_right (Ne.symm hne)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## E. Inclusion–exclusion and the reduction -/

open Classical in
private lemma dces_ie (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P Q R T U : Current V → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    [DecidablePred T] [DecidablePred U]
    (h : ∀ m, ((if P m then (1 : ℝ) else 0) + (if Q m then 1 else 0) + (if R m then 1 else 0)) =
      (if T m then 1 else 0) + (if U m then 1 else 0)) :
    doubleCurrentEventSum G β J A B P + doubleCurrentEventSum G β J A B Q +
        doubleCurrentEventSum G β J A B R =
      doubleCurrentEventSum G β J A B T + doubleCurrentEventSum G β J A B U := by
  unfold doubleCurrentEventSum
  rw [← (summable_doubleCurrentEvent G β J A B P).tsum_add
      (summable_doubleCurrentEvent G β J A B Q),
    ← ((summable_doubleCurrentEvent G β J A B P).add
      (summable_doubleCurrentEvent G β J A B Q)).tsum_add
      (summable_doubleCurrentEvent G β J A B R),
    ← (summable_doubleCurrentEvent G β J A B T).tsum_add
      (summable_doubleCurrentEvent G β J A B U)]
  refine tsum_congr fun pq => ?_
  have := h (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
  linear_combination
    ((if Sharpness.sources G (ofEdgeFun G pq.1) = A
        then weight G β J (ofEdgeFun G pq.1) else 0) *
      (if Sharpness.sources G (ofEdgeFun G pq.2) = B
        then weight G β J (ofEdgeFun G pq.2) else 0)) * this

open Classical in
private lemma fc_ie (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    (P Q R T U : FourCurrentConfig G → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] [DecidablePred T] [DecidablePred U]
    (h : ∀ q, ((if P q then (1 : ℝ) else 0) + (if Q q then 1 else 0) + (if R q then 1 else 0)) =
      (if T q then 1 else 0) + (if U q then 1 else 0)) :
    ∑' q : FourCurrentConfig G, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q * (if P q then 1 else 0) +
        ∑' q : FourCurrentConfig G, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if Q q then 1 else 0) +
        ∑' q : FourCurrentConfig G, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if R q then 1 else 0) =
      ∑' q : FourCurrentConfig G, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if T q then 1 else 0) +
        ∑' q : FourCurrentConfig G, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if U q then 1 else 0) := by
  rw [← (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ P).tsum_add
      (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ Q),
    ← ((summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ P).add
      (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ Q)).tsum_add
      (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ R),
    ← (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ T).tsum_add
      (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ U)]
  refine tsum_congr fun q => ?_
  linear_combination fourCurrentWeight G β J A₁ B₁ A₂ B₂ q * h q

open Classical in
/-- **Reduction (P35-C5b):** the avoidance-gap subadditivity gives ADC's two-target decoupling on
the same finite ferromagnetic graph. -/
theorem adcTwoTargetDecoupling_of_avoidSubadditive {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (hP : AdcAvoidSubadditive G β J) :
    AdcTwoTargetDecoupling G β J := by
  intro B x a v v'
  have hconn : ∀ (m : Current V) (u w : V),
      CurrentConnected G m u w ↔ CurrentConnected G m w u :=
    fun m u w => ⟨fun h => h.symm, fun h => h.symm⟩
  -- LHS inclusion–exclusion
  have hL := dces_ie G β J (pairSrc x a) B
    (fun m => CurrentConnected G m x v ∧ CurrentConnected G m x v')
    (fun m => x ∈ notConnCompSet G m {v}) (fun m => x ∈ notConnCompSet G m {v'})
    (fun _ => True) (fun m => x ∈ notConnCompSet G m {v, v'}) (fun m => by
      simp only [mem_notConnCompSet, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hconn m v x, hconn m v' x]
      by_cases h1 : CurrentConnected G m x v <;> by_cases h2 : CurrentConnected G m x v' <;>
        simp [h1, h2])
  have hLtot : doubleCurrentEventSum G β J (pairSrc x a) B (fun _ => True) =
      currentSum G β J (pairSrc x a) * currentSum G β J B := by
    rw [← sourcePairSum_eq_mul]
    unfold doubleCurrentEventSum sourcePairSum
    refine tsum_congr fun pq => ?_
    simp
  -- RHS inclusion–exclusion
  have hR := fc_ie G β J (pairSrc x a) ∅ B ∅
    (fun q => clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
        (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x v ∧
      clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
        (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x v')
    (fun q => ∀ k ∈ ({v} : Finset V), ¬ clustersIntersect G
      (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
      (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x k)
    (fun q => ∀ k ∈ ({v'} : Finset V), ¬ clustersIntersect G
      (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
      (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x k)
    (fun _ => True ∧ True)
    (fun q => ∀ k ∈ ({v, v'} : Finset V), ¬ clustersIntersect G
      (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
      (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x k) (fun q => by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        and_self]
      by_cases h1 : clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
          (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x v <;>
        by_cases h2 : clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
          (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x v' <;>
        simp [h1, h2])
  have hRtot : ∑' q : FourCurrentConfig G, fourCurrentWeight G β J (pairSrc x a) ∅ B ∅ q *
        (if (fun _ => True ∧ True : FourCurrentConfig G → Prop) q then 1 else 0) =
      (currentSum G β J (pairSrc x a) * currentSum G β J B) * (currentSum G β J ∅) ^ 2 := by
    have h := fourCurrent_tsum_and_eq_mul G hβ hJ (pairSrc x a) ∅ B ∅ (fun _ => True)
      (fun _ => True)
    have htA : doubleCurrentEventSum G β J (pairSrc x a) ∅ (fun _ => True) =
        currentSum G β J (pairSrc x a) * (currentSum G β J ∅) := by
      rw [← sourcePairSum_eq_mul]
      unfold doubleCurrentEventSum sourcePairSum
      refine tsum_congr fun pq => ?_
      simp
    have htB : doubleCurrentEventSum G β J B ∅ (fun _ => True) =
        currentSum G β J B * (currentSum G β J ∅) := by
      rw [← sourcePairSum_eq_mul]
      unfold doubleCurrentEventSum sourcePairSum
      refine tsum_congr fun pq => ?_
      simp
    rw [htA, htB] at h
    rw [show (currentSum G β J (pairSrc x a) * currentSum G β J B) * (currentSum G β J ∅) ^ 2 =
      currentSum G β J (pairSrc x a) * (currentSum G β J ∅) *
        (currentSum G β J B * (currentSum G β J ∅)) by ring, ← h]
  -- gap expansions
  have gv := twoTarget_miss_gap_eq_sum G hβ hJ B {v} x a
  have gv' := twoTarget_miss_gap_eq_sum G hβ hJ B {v'} x a
  have gvv := twoTarget_miss_gap_eq_sum G hβ hJ B {v, v'} x a
  rw [twoTarget_gap_sum_eq_tsum] at gv gv' gvv
  have hpos : 0 ≤ ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
            then weight G β J (ofEdgeFun G pq.1) else 0) *
          (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0) *
          avoidGap G β J x a
            (notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) {v}) +
      ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
            then weight G β J (ofEdgeFun G pq.1) else 0) *
          (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0) *
          avoidGap G β J x a
            (notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) {v'}) -
      ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
            then weight G β J (ofEdgeFun G pq.1) else 0) *
          (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0) *
          avoidGap G β J x a
            (notConnCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) {v, v'}) := by
    rw [← (summable_twoTarget_gap_tsum G β J B {v} x a).tsum_add
        (summable_twoTarget_gap_tsum G β J B {v'} x a),
      ← ((summable_twoTarget_gap_tsum G β J B {v} x a).add
        (summable_twoTarget_gap_tsum G β J B {v'} x a)).tsum_sub
        (summable_twoTarget_gap_tsum G β J B {v, v'} x a)]
    refine tsum_nonneg fun pq => ?_
    have hw : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
          then weight G β J (ofEdgeFun G pq.1) else 0) *
        (if Sharpness.sources G (ofEdgeFun G pq.2) = B
          then weight G β J (ofEdgeFun G pq.2) else 0) := by
      refine mul_nonneg ?_ ?_ <;>
        (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)
    have hg := avoidGap_pointwise G hβ hJ hP x a v v'
      (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
    have := mul_le_mul_of_nonneg_left hg hw
    linarith
  -- assemble
  unfold fourCurrentTwoTargetSum
  have hZ2 : 0 ≤ (currentSum G β J ∅) ^ 2 := sq_nonneg _
  have eL := congrArg (· * (currentSum G β J ∅) ^ 2) hL
  have eT := congrArg (· * (currentSum G β J ∅) ^ 2) hLtot
  linarith [eL, eT, hR, hRtot, gv, gv', gvv, hpos]

open Classical in
/-- **Three-vertex hitting bound from the avoidance Prop:**
`Z^{x₁x₂,∅}[x₁ ↔ u, v, v'] ≤ Z(∅)² · D₃(x₁, x₂; u, v, v')`. -/
theorem threeVertex_hit_le_diagram_of_avoidSubadditive {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (hP : AdcAvoidSubadditive G β J) (x₁ x₂ u v v' : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v ∧
          CurrentConnected G m x₁ v') ≤
      (currentSum G β J ∅) ^ 2 * threeVertexDiagram G β J x₁ x₂ u v v' :=
  threeVertex_hit_le_diagram G hβ hJ (adcTwoTargetDecoupling_of_avoidSubadditive G hβ hJ hP)
    x₁ x₂ u v v'

end FiniteGraph

/-! ## F. Infinite volume -/

section InfiniteVolume

/-- **Reduction to the avoidance Prop on boxes:** the avoidance-gap subadditivity on every box at
`β_c(4)` and the lattice diagram bound give the scale-dependent upper half with `η ≡ 0`. -/
theorem reRootedSecondMomentUpperK_of_avoidSubadditive_of_diagram {L : ℕ → ℕ}
    {S : ℕ → Finset ℕ} {K : ℕ → ℝ}
    (hP : ∀ n : ℕ, AdcAvoidSubadditive (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))))
    (hdiag : InfVol4ThreeVertexDiagramBound L S K) :
    InfVol4ReRootedSecondMomentUpperK L S K fun _ => 0 :=
  reRootedSecondMomentUpperK_of_twoTarget_of_diagram (fun n =>
    adcTwoTargetDecoupling_of_avoidSubadditive (graphS 4 (boxFinset 4 n)) betaC_four_pos.le
      (fun e _ => unitEdgeCoupling_nonneg (graphS 4 (boxFinset 4 n)) e) (hP n)) hdiag

end InfiniteVolume

end Triviality
end Ising
end StatMech
