/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCPaleyZygmundAnnulus

/-!
# Re-rooted clustering of the cluster intersection (P35-B2b, re-spec)

Let `C₁ = C_{n₁+n₃}(x₁)` and `C₂ = C_{n₂+n₄}(x₃)` be the clusters of the two independent double
currents with sources `({x₁, x₂}, ∅)` and `({x₃, x₄}, ∅)`. Aizenman and Duminil-Copin (2021, §6)
amplify the tree-graph bound by showing that, **around a point `u` of `C₁ ∩ C₂`**, the clusters
meet again in many of the regular annuli centred at `u`. This file re-specifies the P35-B2 input
in that re-rooted form (annuli centred at the intersection point, not at `x₁`) and reduces the
improved tree bound and the 4D Wick limit to it.

## Proved without hypotheses (every finite graph)

For a finite index set `I` and sets `A u j` (`j ∈ I`) that are pairwise disjoint for each `u`, let
`N_u = #{j ∈ I : A u j meets C₁ ∩ C₂}` (`reRootedHitCount`).

* `reRootedHitCount_le_card`: `N_u ≤ #(C₁ ∩ C₂)`.
* `clustersIntersect_ind_le_reRooted` (pointwise): for `M > 0`,
  `1[C₁ ∩ C₂ ≠ ∅] ≤ Σ_u 1[u ∈ C₁ ∩ C₂, N_u < M] + #(C₁ ∩ C₂) / M`.
* `fourCurrentClusterIntersectSum_le_reRooted` (summed against the four-current weight):
  `Z[C₁ ∩ C₂ ≠ ∅] ≤ Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] + Z[#(C₁ ∩ C₂)] / M`.
* `sum_fourCurrentReRootedFewSum_le` : `Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] ≤ Z[#(C₁ ∩ C₂)]`.

## Named Prop

`InfVol4ReRootedClustering L M ε`: eventually in `R`, for every `L R`-separated quadruple in
`B_{2R}`, eventually in the box size `n`, at `β_c(4)`,
`Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M R] ≤ ε R · Z[#(C₁ ∩ C₂)]`, where `N_u` counts the regular scales
`k < log₄ L_R - 1` whose annulus `A_k(u) = {4ᵏ ≤ |v - u|_∞ < 4^{k+1}}` meets `C₁ ∩ C₂`.
This is the shape of ADC's clustering estimate: a point of the intersection with few intersecting
regular annuli around it is rare, relative to the tree diagram `Z[#(C₁ ∩ C₂)] / Z∅⁴`.
It is **not** proved here; it needs ADC's mixing and intersection-clustering arguments.
`ε ≡ 1` holds for every `L, M` (`infVol4ReRootedClustering_one`), so only `ε → 0` is content.

## Headlines

* `infVol4ImprovedTreeDiagram_of_reRooted`: from `InfVol4ReRootedClustering L M ε` with
  `M > 0, ε ≥ 0`, the infinite-volume improved tree bound holds with multiplicity
  `1 / (ε R + 1 / M R)`.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted`: at `L R = ⌊R^{1/4}⌋`, with
  `M → ∞` and `ε → 0`, the normalised Wick deviation of the block spin tends to `0` and
  `m₂ → ∞`.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted_scales`: the same with ADC's
  multiplicity `M = ivAmpMult δ L` (`δ` times the number of regular scales), for any `δ > 0`.

## Why the re-spec

The P35-B1 Prop `InfVol4SingleAnnulusIntersection c` centres the annulus at the source `x₁`. In
4D at criticality, `Z[#(C₁ ∩ C₂ ∩ A_k(x₁))] / Z[C₁ ∩ C₂ ≠ ∅]` is heuristically of order
`L^{-2}` times powers of `log L` for `4^k ≪ L`, so a uniform `c > 0` is not expected there.
ADC centre the annuli at the intersection point, as here.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §6.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Finite graphs: the re-rooting inequality -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- `N_u = #{j ∈ I : A u j ∩ C_{m₁}(x₁) ∩ C_{m₂}(x₃) ≠ ∅}`: the number of sets around `u` that
the cluster intersection meets. -/
noncomputable def reRootedHitCount {ι : Type*} (I : Finset ι) (A : V → ι → Finset V)
    (m₁ m₂ : Current V) (x₁ x₃ u : V) : ℕ :=
  #(I.filter fun j => ∃ w ∈ A u j, CurrentConnected G m₁ x₁ w ∧ CurrentConnected G m₂ x₃ w)

omit [DecidableEq V] [DecidableRel G.Adj] in
open Classical in
/-- With pairwise disjoint sets around `u`, `N_u ≤ #(C₁ ∩ C₂)`. -/
lemma reRootedHitCount_le_card {ι : Type*} (I : Finset ι) (A : V → ι → Finset V)
    (hA : ∀ u j j', j ≠ j' → Disjoint (A u j) (A u j')) (m₁ m₂ : Current V) (x₁ x₃ u : V) :
    reRootedHitCount G I A m₁ m₂ x₁ x₃ u ≤ fourCurrentClusterIntersectionCard G m₁ m₂ x₁ x₃ := by
  unfold reRootedHitCount fourCurrentClusterIntersectionCard
  set P : V → Prop := fun w => CurrentConnected G m₁ x₁ w ∧ CurrentConnected G m₂ x₃ w
  set T := I.filter fun j => ∃ w ∈ A u j, P w
  calc #T ≤ ∑ j ∈ T, #((A u j).filter P) := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨w, hw, hPw⟩ := (Finset.mem_filter.1 hj).2
        exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, hPw⟩⟩
    _ = #(T.biUnion fun j => (A u j).filter P) := by
        rw [Finset.card_biUnion]
        intro i _ j _ hij
        exact Finset.disjoint_filter_filter (hA u i j hij)
    _ ≤ #(Finset.univ.filter P) := by
        refine Finset.card_le_card fun w hw => ?_
        obtain ⟨j, _, hw⟩ := Finset.mem_biUnion.1 hw
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
open Classical in
/-- **Pointwise re-rooting inequality.** For `M > 0`,
`1[C₁ ∩ C₂ ≠ ∅] ≤ Σ_u 1[u ∈ C₁ ∩ C₂, N_u < M] + #(C₁ ∩ C₂) / M`: either some point of the
intersection has fewer than `M` hit sets around it, or one point has at least `M`, and then the
disjoint hit sets carry at least `M` points of the intersection. -/
lemma clustersIntersect_ind_le_reRooted {ι : Type*} (I : Finset ι) (A : V → ι → Finset V)
    (hA : ∀ u j j', j ≠ j' → Disjoint (A u j) (A u j')) {M : ℝ} (hM : 0 < M)
    (m₁ m₂ : Current V) (x₁ x₃ : V) :
    (if clustersIntersect G m₁ m₂ x₁ x₃ then (1 : ℝ) else 0) ≤
      ∑ u : V, (if (CurrentConnected G m₁ x₁ u ∧ CurrentConnected G m₂ x₃ u) ∧
          (reRootedHitCount G I A m₁ m₂ x₁ x₃ u : ℝ) < M then (1 : ℝ) else 0) +
        (1 / M) * (fourCurrentClusterIntersectionCard G m₁ m₂ x₁ x₃ : ℝ) := by
  have hS : 0 ≤ ∑ u : V, (if (CurrentConnected G m₁ x₁ u ∧ CurrentConnected G m₂ x₃ u) ∧
      (reRootedHitCount G I A m₁ m₂ x₁ x₃ u : ℝ) < M then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hC : 0 ≤ (1 / M) * (fourCurrentClusterIntersectionCard G m₁ m₂ x₁ x₃ : ℝ) := by
    positivity
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    by_cases hfew : ∃ v, (CurrentConnected G m₁ x₁ v ∧ CurrentConnected G m₂ x₃ v) ∧
        (reRootedHitCount G I A m₁ m₂ x₁ x₃ v : ℝ) < M
    · obtain ⟨v, hv⟩ := hfew
      have h1 : (1 : ℝ) ≤ ∑ u : V, (if (CurrentConnected G m₁ x₁ u ∧
          CurrentConnected G m₂ x₃ u) ∧ (reRootedHitCount G I A m₁ m₂ x₁ x₃ u : ℝ) < M
            then (1 : ℝ) else 0) := by
        have := Finset.single_le_sum (f := fun u : V => if (CurrentConnected G m₁ x₁ u ∧
          CurrentConnected G m₂ x₃ u) ∧ (reRootedHitCount G I A m₁ m₂ x₁ x₃ u : ℝ) < M
            then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ v)
        simpa [hv] using this
      linarith
    · push Not at hfew
      have hMc : M ≤ (fourCurrentClusterIntersectionCard G m₁ m₂ x₁ x₃ : ℝ) :=
        (hfew u hu).trans (by exact_mod_cast reRootedHitCount_le_card G I A hA m₁ m₂ x₁ x₃ u)
      have h1 : (1 : ℝ) ≤ (1 / M) * (fourCurrentClusterIntersectionCard G m₁ m₂ x₁ x₃ : ℝ) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hM]
        linarith
      linarith
  · linarith

open Classical in
/-- `Z[u ∈ C₁ ∩ C₂, N_u < M]`: the four-current sum of the event that `u` lies in the cluster
intersection and fewer than `M` of the sets `A u j` (`j ∈ I`) meet the intersection. -/
noncomputable def fourCurrentReRootedFewSum (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    {ι : Type*} (I : Finset ι) (A : V → ι → Finset V) (M : ℝ) (x₁ x₃ u : V) : ℝ :=
  ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      (if (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u) ∧
          (reRootedHitCount G I A (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
            (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ u : ℝ) < M
        then 1 else 0)

open Classical in
lemma summable_fourCurrent_mul_card (β : ℝ) (J : Sym2 V → ℝ) {hβ : 0 ≤ β}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) :
    Summable (fun q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        (fourCurrentClusterIntersectionCard G
          (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
          (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ : ℝ)) := by
  have hw : Summable (fun q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
        fourCurrentWeight G β J A₁ B₁ A₂ B₂ q * (Fintype.card V : ℝ)) :=
    (summable_norm_fourCurrentWeight G β J A₁ B₁ A₂ B₂).of_norm.mul_right _
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hw
  · exact mul_nonneg (fourCurrentWeight_nonneg_pz G hβ hJ A₁ B₁ A₂ B₂ q) (by positivity)
  · refine mul_le_mul_of_nonneg_left ?_ (fourCurrentWeight_nonneg_pz G hβ hJ A₁ B₁ A₂ B₂ q)
    unfold fourCurrentClusterIntersectionCard
    exact_mod_cast Finset.card_le_univ _

open Classical in
/-- **Re-rooting inequality for four-current sums.** For pairwise disjoint sets around each `u`
and `M > 0`, `Z[C₁ ∩ C₂ ≠ ∅] ≤ Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] + Z[#(C₁ ∩ C₂)] / M`. -/
theorem fourCurrentClusterIntersectSum_le_reRooted {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) {ι : Type*} (I : Finset ι)
    (A : V → ι → Finset V) (hA : ∀ u j j', j ≠ j' → Disjoint (A u j) (A u j'))
    {M : ℝ} (hM : 0 < M) (x₁ x₃ : V) :
    fourCurrentClusterIntersectSum G β J A₁ B₁ A₂ B₂ x₁ x₃ ≤
      ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u +
        (1 / M) * fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ := by
  unfold fourCurrentClusterIntersectSum fourCurrentReRootedFewSum fourCurrentIntersectionCardSum
  have hfew := fun u : V => summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂
    (fun q => (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
      CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u) ∧
      (reRootedHitCount G I A (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
        (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ u : ℝ) < M)
  have hcard := summable_fourCurrent_mul_card G β J (hβ := hβ) hJ A₁ B₁ A₂ B₂ x₁ x₃
  rw [← Summable.tsum_finsetSum (fun u _ => hfew u), ← tsum_mul_left,
    ← Summable.tsum_add (summable_sum fun u _ => hfew u) (hcard.mul_left _)]
  refine Summable.tsum_le_tsum (fun q => ?_) (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)
    ((summable_sum fun u _ => hfew u).add (hcard.mul_left _))
  have hw := fourCurrentWeight_nonneg_pz G hβ hJ A₁ B₁ A₂ B₂ q
  have hpt := clustersIntersect_ind_le_reRooted G I A hA hM
    (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
    (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃
  calc _ ≤ fourCurrentWeight G β J A₁ B₁ A₂ B₂ q * _ := mul_le_mul_of_nonneg_left hpt hw
    _ = _ := by rw [mul_add, Finset.mul_sum]; ring

open Classical in
/-- `Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] ≤ Z[#(C₁ ∩ C₂)]` (drop the multiplicity condition). -/
theorem sum_fourCurrentReRootedFewSum_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) {ι : Type*} (I : Finset ι)
    (A : V → ι → Finset V) (M : ℝ) (x₁ x₃ : V) :
    ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u ≤
      fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ := by
  unfold fourCurrentReRootedFewSum fourCurrentIntersectionCardSum
  have hfew := fun u : V => summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂
    (fun q => (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
      CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u) ∧
      (reRootedHitCount G I A (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
        (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ u : ℝ) < M)
  rw [← Summable.tsum_finsetSum (fun u _ => hfew u)]
  refine Summable.tsum_le_tsum (fun q => ?_) (summable_sum fun u _ => hfew u)
    (summable_fourCurrent_mul_card G β J (hβ := hβ) hJ A₁ B₁ A₂ B₂ x₁ x₃)
  have hw := fourCurrentWeight_nonneg_pz G hβ hJ A₁ B₁ A₂ B₂ q
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hw
  unfold fourCurrentClusterIntersectionCard
  rw [Finset.natCast_card_filter]
  exact Finset.sum_le_sum fun u _ => by split_ifs <;> simp_all

end FiniteGraph

/-! ## B. Infinite volume: the named Prop and the reduction -/

section InfiniteVolume

open Classical in
/-- The regular scales `k < log₄ L - 1`. -/
noncomputable def ivScaleSet (L : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 4 L - 1)).filter IvRegularScale

open Classical in
/-- **Named Prop (P35-B2b, re-rooted): ADC clustering around the intersection point.**
Eventually in `R`, for every quadruple in `B_{2R}` with six pairwise sup-distances `≥ L R`,
eventually in the box size `n`, in the free box `B_n` at `β_c(4)`:
`Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M R] ≤ ε R · Z[#(C₁ ∩ C₂)]`, where `N_u` is the number of regular
scales `k < log₄ (L R) - 1` whose annulus `A_k(u)` centred at `u` meets `C₁ ∩ C₂`. -/
def InfVol4ReRootedClustering (L : ℕ → ℕ) (M ε : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n),
      ∑ u : {v // v ∈ boxFinset 4 n},
          fourCurrentReRootedFewSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
            (ivScaleSet (L R)) (fun u k => ivAnnulus n u.1 k) (M R)
            ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u ≤
        ε R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- Sanity: `ε ≡ 1` always holds, so the Prop has content only through `ε → 0`. -/
theorem infVol4ReRootedClustering_one (L : ℕ → ℕ) (M : ℕ → ℝ) :
    InfVol4ReRootedClustering L M fun _ => 1 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ => Eventually.of_forall fun n h₁ h₂ h₃ h₄ => ?_
  rw [one_mul]
  exact sum_fourCurrentReRootedFewSum_le _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ _ _ _

/-- **Reduction:** the re-rooted clustering Prop gives the infinite-volume improved tree bound
with multiplicity `1 / (ε R + 1 / M R)`. -/
theorem infVol4ImprovedTreeDiagram_of_reRooted {L : ℕ → ℕ} {M ε : ℕ → ℝ}
    (hM : ∀ R, 0 < M R) (hε : ∀ R, 0 ≤ ε R) (h : InfVol4ReRootedClustering L M ε) :
    InfVol4ImprovedTreeDiagram L (fun R => 1 / (ε R + 1 / M R)) := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  have hsep' := ivSeparated4_of_separated4 hsep
  have hMR := hM R
  have hεR := hε R
  have hpos : 0 < ε R + 1 / M R := by positivity
  have hM' : 0 < 1 / (ε R + 1 / M R) := by positivity
  refine neg_ivUrsell4_le_of_box hM' ?_
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep'] with n hn h₁ h₂ h₃ h₄
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hle := fourCurrentClusterIntersectSum_le_reRooted G betaC_four_pos.le hJ
    (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ (ivScaleSet (L R))
    (fun u k => ivAnnulus n u.1 k) (fun u _ _ hjj => ivAnnulus_disjoint n u.1 hjj) hMR
    ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩
  have hcl := hn h₁ h₂ h₃ h₄
  have hmult : (1 / (ε R + 1 / M R)) * fourCurrentClusterIntersectSum G (Ising.betaC 4)
      (unitEdgeCoupling G) (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
      ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ ≤
      fourCurrentIntersectionCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
        (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
        ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ := by
    rw [one_div, inv_mul_le_iff₀ hpos, add_mul]
    linarith
  exact (adc_intersection_multiplicity_bound G betaC_four_pos.le hJ
    ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ hM' hmult).2

/-- `M → ∞` and `ε → 0` (with `M > 0`, `ε ≥ 0`) give `1 / (ε + 1 / M) → ∞`. -/
lemma tendsto_reRootedMult {M ε : ℕ → ℝ} (hM : ∀ R, 0 < M R) (hε : ∀ R, 0 ≤ ε R)
    (hMt : Tendsto M atTop atTop) (hεt : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun R => 1 / (ε R + 1 / M R)) atTop atTop := by
  have h0 : Tendsto (fun R => ε R + 1 / M R) atTop (nhds 0) := by
    simpa [one_div] using hεt.add hMt.inv_tendsto_atTop
  have h0' : Tendsto (fun R => ε R + 1 / M R) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun R => by
      have := hM R; have := hε R
      change 0 < ε R + 1 / M R
      positivity⟩
  refine h0'.inv_tendsto_nhdsGT_zero.congr fun R => ?_
  simp [one_div]

/-- **Headline (P35-B2b re-rooted input only):** at `L R = ⌊R^{1/4}⌋`, under
`InfVol4ReRootedClustering L M ε` with `M > 0`, `ε ≥ 0`, `M → ∞` and `ε → 0`, the normalised
Wick deviation of the block spin `T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free
state tends to `0`, and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted {M ε : ℕ → ℝ}
    (hM : ∀ R, 0 < M R) (hε : ∀ R, 0 ≤ ε R) (hMt : Tendsto M atTop atTop)
    (hεt : Tendsto ε atTop (nhds 0))
    (h : InfVol4ReRootedClustering (fun R => Nat.sqrt (Nat.sqrt R)) M ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_noChi (fun R => Nat.sqrt (Nat.sqrt R))
    (fun R => 1 / (ε R + 1 / M R)) (infVol4ImprovedTreeDiagram_of_reRooted hM hε h)
    quarter_scale_rate (tendsto_reRootedMult hM hε hMt hεt)

lemma ivAmpMult_pos (c : ℝ) (L : ℕ → ℕ) (R : ℕ) : 0 < ivAmpMult c L R :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- **Headline (ADC multiplicity):** for `δ > 0`, with `M = ivAmpMult δ L`
(`max 1 (δ · #regular scales below log₄ L)`), `L R = ⌊R^{1/4}⌋`, and any `ε ≥ 0` with `ε → 0`,
`InfVol4ReRootedClustering L M ε` gives the 4D block-spin Wick limit. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted_scales {δ : ℝ} (hδ : 0 < δ)
    {ε : ℕ → ℝ} (hε : ∀ R, 0 ≤ ε R) (hεt : Tendsto ε atTop (nhds 0))
    (h : InfVol4ReRootedClustering (fun R => Nat.sqrt (Nat.sqrt R))
      (ivAmpMult δ fun R => Nat.sqrt (Nat.sqrt R)) ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted (ivAmpMult_pos δ _) hε
    (tendsto_ivAmpMult hδ (tendsto_nat_sqrt_atTop.comp tendsto_nat_sqrt_atTop)) hεt h

end InfiniteVolume

end Triviality
end Ising
end StatMech
