/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCGrowingExponentAnnuli
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRegularScales4D

/-!
# Clean blocks: the source buffer weight is not needed (P35-C12b)

#125 (`ADCBoxMixingProductReduction`) reduced box mixing for the re-rooted four-current weight
to single-current mixing for a source far from the centre `u` (`|x - u|_∞ ≥ ρout`), plus the named
Prop `InfVol4SourceBufferWeight`: the share of `Σ_u Z_u[1]` carried by the points `u` within
`ρout` of a source. #135 found that Prop not dischargeable as quantified (adversarial
separations need Harnack at every scale). This file removes it from #134's headline.

## 1. Clean blocks (proved)

Block `j` is *clean* for `u` (`IvClean`) when no source lies in the buffer annulus
`rlo j ≤ |u - xᵢ|_∞ < ρout j`. On the geometric blocks the annuli `[4^{m^{2j}}, 4^{m^{2j+2}})`
are ordered (`ivGeo_annuli_ordered`: `ρout j ≤ rlo j'` for `j < j'`), so each source makes at
most one block unclean: `#(T \ T_clean(u)) ≤ 4` for every `u` (`card_sdiff_filter_ivClean_le`).

## 2. Chernoff on the clean blocks of each point (proved)

`wInt_count_lt_le_clean`: for `I ⊆ S` with `#(S \ I) ≤ D`, `0 ≤ c₀ ≤ 1`, `t ≥ 0`,
`ρ = 1 - c₀(1 - e^{-t})`: `ρ^D Z[#hits on S < M] ≤ e^{tM}(ρ^{#S} Z[1] + a Σ_{k ∈ I}
ρ^{rank_S k} D_k(I))`. Fewer than `M` hits on `S` means fewer than `M` on `I`; the sequential
Chernoff bound of #104 runs on `I`; dropping `D` elements shifts every rank by at most `D`
(`card_filter_lt_le_add_of_sdiff`). So the points `u` in the buffer of block `k` are simply left
out of the deficit at `k`, at the constant cost `ρ^{-4}`, and no weight estimate is needed.
`infVol4ReRootedClustering_of_blockEv_clean` and `exists_reRootedClustering_of_blockEv_clean`
are #122's block chain with outer mixing required only on clean blocks
(`InfVol4EvOuterMixingClean`, hit patterns on `T_clean(u)`).

## 3. Near sources (reduction; the Prop is named)

On a clean block every source is either far (`≥ ρout`, #125's Prop) or near (`< rlo`, so both
sources of its current lie inside `B(u, ρin)`). The near case is the new single-current Prop
`InfVol4NearSingleCurrentBoxMixing`, which follows from near-source two disjoint buffer crossings
(`InfVol4NearBufferTwoDisjointCrossings`, `nearSingleCurrentBoxMixing_of_twoCrossings`, through
#127's coupling and #130's geometric form, which never use the source positions). Both near Props
only quantify over `x ∈ B_{2R}`, so `x` and `u` lie deep inside `B_n` as `n → ∞`.
`sumBoxMixingClean_of_singleCurrent`: far (`ε`) and near (`ε'`) single-current mixing give sum box
mixing on clean blocks with `δ = 4(ε + ε')` (`evOuterMixingClean_of_sumBoxMixingClean` turns it
into outer mixing with `2δ`).

## 4. Headlines (proved, on #134's growing-exponent blocks)

* `adc_4d_infinite_volume_block_wick_of_growingExponent_clean`: wide moment ratio on good points,
  bad-source weight, far and near single-current mixing give the 4D block-spin Wick limit and
  `m₂ → ∞`. **No `InfVol4SourceBufferWeight`.** Glue discharged (#128 via #134).
* `adc_4d_infinite_volume_block_wick_of_growingExponent_clean_twoCrossings`: the same with #130's
  far two disjoint crossings and the near two disjoint crossings.

## What stays open

`ε' → 0` for `InfVol4NearBufferTwoDisjointCrossings` is not proved here. Expected route
(not machine-checked): if `u` connects to the outer sphere, switching gives
`Z^{xu,xu}[u ↔ b] ≤ ⟨σ_x σ_b⟩² Z_∅²`, and the interior lower bound
`⟨σ_x σ_u⟩ ≥ c / rlo³` (#126 axis bound with #135's `freePhysTwoPoint4_axis_four_le`, off the
axis too) gives a share `≲ rlo⁶ / ρout`; otherwise a crossing cluster misses `C(u)`, and #128's
conditioning bound gives `≲ ρin³ / ρout`. With `ρout = ρin^m`, `rlo^m = ρin`, `m ≥ 4`, both tend to
`0`. The far Props of #125/#130 and the two moment Props stay as in #134.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Abstract: Chernoff on a clean subset, rank shifted by at most `D` -/

section Abstract

variable {Ω : Type*}

/-- Hits on a subset are hits on the whole set. -/
lemma hitPattern_subset_of_subset (E : ℕ → Ω → Prop) {I S : Finset ℕ} (h : I ⊆ S) (ω : Ω) :
    hitPattern E I ω ⊆ hitPattern E S ω := by
  classical
  unfold hitPattern
  exact Finset.filter_subset_filter _ h

/-- Dropping at most `D` elements shifts every rank by at most `D`. -/
lemma card_filter_lt_le_add_of_sdiff {I S : Finset ℕ} {D : ℕ}
    (hD : (S \ I).card ≤ D) (k : ℕ) :
    (S.filter (· < k)).card ≤ (I.filter (· < k)).card + D := by
  have hsub : S.filter (· < k) ⊆ I.filter (· < k) ∪ (S \ I) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_cases hjI : j ∈ I
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hjI, hj.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hj.1, hjI⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Dropping at most `D` elements loses at most `D` from the cardinality. -/
lemma card_le_add_of_sdiff {I S : Finset ℕ} {D : ℕ} (hD : (S \ I).card ≤ D) :
    S.card ≤ I.card + D :=
  (Finset.card_le_card_sdiff_add_card (t := I)).trans (by omega)

/-- `ρ^D ρ^b ≤ ρ^a` for `0 ≤ ρ ≤ 1` and `a ≤ b + D`. -/
lemma pow_mul_pow_le_of_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {a b D : ℕ} (h : a ≤ b + D) :
    ρ ^ D * ρ ^ b ≤ ρ ^ a := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one h0 h1 (by omega)

open Classical in
/-- **Chernoff on a clean subset (P35-C12b, step 2).** For `I ⊆ S` with `#(S \ I) ≤ D`,
`0 ≤ c₀ ≤ 1`, `t ≥ 0`, `a = 1 - e^{-t}`, `ρ = 1 - c₀ a`:
`ρ^D Z[#hits on S < M] ≤ e^{t M} (ρ^{#S} Z[1] + a Σ_{k ∈ S, k ∈ I} ρ^{rank_S k} D_k(I))`.
Only the deficits on the clean scales `k ∈ I` appear, at their rank in `S`; the cost is the
constant factor `ρ^{-D}`. -/
theorem wInt_count_lt_le_clean {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {c₀ t : ℝ} (hc0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t)
    {S I : Finset ℕ} (hIS : I ⊆ S) {D : ℕ} (hD : (S \ I).card ≤ D) (M : ℝ) :
    (1 - c₀ * (1 - Real.exp (-t))) ^ D *
        wInt w (fun ω => if ((hitPattern E S ω).card : ℝ) < M then 1 else 0) ≤
      Real.exp (t * M) * ((1 - c₀ * (1 - Real.exp (-t))) ^ S.card * wInt w (fun _ => 1) +
        (1 - Real.exp (-t)) * ∑ k ∈ S, (if k ∈ I then
          (1 - c₀ * (1 - Real.exp (-t))) ^ (S.filter (· < k)).card *
            condHitDeficit w E I c₀ k else 0)) := by
  set a := 1 - Real.exp (-t) with ha_def
  set ρ := 1 - c₀ * a with hρ_def
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a ≤ 1 := by have := Real.exp_pos (-t); linarith
  have hρ0 : 0 ≤ ρ := by nlinarith
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hZ0 : 0 ≤ wInt w (fun _ => 1) := wInt_nonneg hw0 fun _ => zero_le_one
  -- fewer hits on `I` than on `S`
  have h1 : wInt w (fun ω => if ((hitPattern E S ω).card : ℝ) < M then 1 else 0) ≤
      wInt w (fun ω => if ((hitPattern E I ω).card : ℝ) < M then 1 else 0) := by
    refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _)
      (summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _) fun ω => ?_
    have hc : ((hitPattern E I ω).card : ℝ) ≤ (hitPattern E S ω).card := by
      exact_mod_cast Finset.card_le_card (hitPattern_subset_of_subset E hIS ω)
    by_cases hM : ((hitPattern E S ω).card : ℝ) < M
    · rw [ite_eq_left hM, ite_eq_left (lt_of_le_of_lt hc hM)]
    · rw [ite_eq_right hM]
      split_ifs <;> norm_num
  have h2 := wInt_hitCount_lt_le_of_mgf hw hw0 E ht I
    (wInt_exp_hitCount_le_deficit hw hw0 E hc₀ ht I) M
  have hsum : ∑ k ∈ I, ρ ^ (I.filter (· < k)).card * condHitDeficit w E I c₀ k =
      ∑ k ∈ S, (if k ∈ I then ρ ^ (I.filter (· < k)).card * condHitDeficit w E I c₀ k
        else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hIS]
  have hD' : ρ ^ D * ∑ k ∈ S, (if k ∈ I then ρ ^ (I.filter (· < k)).card *
        condHitDeficit w E I c₀ k else 0) ≤
      ∑ k ∈ S, (if k ∈ I then ρ ^ (S.filter (· < k)).card * condHitDeficit w E I c₀ k
        else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_mul_pow_le_of_le hρ0 hρ1
        (card_filter_lt_le_add_of_sdiff hD k)) (condHitDeficit_nonneg _ _ _ _ _)
    · simp
  have hcard : ρ ^ D * ρ ^ I.card ≤ ρ ^ S.card :=
    pow_mul_pow_le_of_le hρ0 hρ1 (card_le_add_of_sdiff hD)
  have hpD : 0 ≤ ρ ^ D := pow_nonneg hρ0 _
  have hE : 0 ≤ Real.exp (t * M) := (Real.exp_pos _).le
  calc ρ ^ D * wInt w (fun ω => if ((hitPattern E S ω).card : ℝ) < M then 1 else 0)
      ≤ ρ ^ D * (Real.exp (t * M) * (ρ ^ I.card * wInt w (fun _ => 1) +
          a * ∑ k ∈ I, ρ ^ (I.filter (· < k)).card * condHitDeficit w E I c₀ k)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hpD
    _ = Real.exp (t * M) * ((ρ ^ D * ρ ^ I.card) * wInt w (fun _ => 1) +
          a * (ρ ^ D * ∑ k ∈ S, (if k ∈ I then ρ ^ (I.filter (· < k)).card *
            condHitDeficit w E I c₀ k else 0))) := by
        rw [hsum]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hE
        · exact mul_le_mul_of_nonneg_right hcard hZ0
        · exact mul_le_mul_of_nonneg_left hD' ha0

end Abstract

/-! ## B. Geometry: a point sits in the buffer annulus of at most one block per source -/

section Geometry

/-- **Clean block (P35-C12b, step 1).** Block `j` is clean for `u` when no source `xᵢ` lies in
the buffer annulus `rlo j ≤ |u - xᵢ|_∞ < ρout j`: each source is either near
(`|u - xᵢ|_∞ < rlo j`) or far (`|u - xᵢ|_∞ ≥ ρout j`). -/
def IvClean (rlo ρout : ℕ → ℕ) (xs : Fin 4 → Site 4) (u : Site 4) (j : ℕ) : Prop :=
  ∀ i, ¬ (rlo j ≤ supDist u (xs i) ∧ supDist u (xs i) < ρout j)

/-- One distance lies in the annulus of at most one block, when the annuli are ordered. -/
lemma card_filter_annulus_le_one {rlo ρout : ℕ → ℕ}
    (hord : ∀ j j', j < j' → ρout j ≤ rlo j') (T : Finset ℕ) (d : ℕ) :
    (T.filter fun j => rlo j ≤ d ∧ d < ρout j).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j hj j' hj' => ?_
  rw [Finset.mem_filter] at hj hj'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hord j j' h; omega
  · have := hord j' j h; omega

open Classical in
/-- **At most four blocks are dropped per point (P35-C12b, step 1):**
`#(T \ T_clean(u)) ≤ 4` for every `u`, when `ρout j ≤ rlo j'` for `j < j'`. -/
theorem card_filter_not_ivClean_le {rlo ρout : ℕ → ℕ}
    (hord : ∀ j j', j < j' → ρout j ≤ rlo j') (T : Finset ℕ) (xs : Fin 4 → Site 4)
    (u : Site 4) : (T.filter fun j => ¬ IvClean rlo ρout xs u j).card ≤ 4 := by
  have hsub : T.filter (fun j => ¬ IvClean rlo ρout xs u j) ⊆ Finset.univ.biUnion fun i =>
      T.filter fun j => rlo j ≤ supDist u (xs i) ∧ supDist u (xs i) < ρout j := by
    intro j hj
    rw [Finset.mem_filter] at hj
    unfold IvClean at hj
    push Not at hj
    obtain ⟨i, hi⟩ := hj.2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hj.1, hi⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin 4, (T.filter fun j => rlo j ≤ supDist u (xs i) ∧
          supDist u (xs i) < ρout j).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum fun i _ => card_filter_annulus_le_one hord T _
    _ = 4 := by simp

open Classical in
/-- The same, as a bound on `#(T \ T_clean(u))`. -/
theorem card_sdiff_filter_ivClean_le {rlo ρout : ℕ → ℕ}
    (hord : ∀ j j', j < j' → ρout j ≤ rlo j') (T : Finset ℕ) (xs : Fin 4 → Site 4)
    (u : Site 4) : (T \ T.filter fun j => IvClean rlo ρout xs u j).card ≤ 4 := by
  rw [← Finset.filter_not]
  exact card_filter_not_ivClean_le hord T xs u

/-- On the geometric blocks the buffer annuli `[4^{m^{2j}}, 4^{m^{2j+2}})` are ordered. -/
theorem ivGeo_annuli_ordered {m : ℕ} (hm : 1 ≤ m) (j j' : ℕ) (h : j < j') :
    ivGeoOut m j ≤ ivGeoLo m j' := by
  unfold ivGeoOut ivGeoLo
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hm (by omega))

end Geometry

/-! ## C. Infinite volume: the chain on clean blocks -/

section InfiniteVolume

open Classical in
/-- **Named Prop shape: outer mixing on clean blocks.** As #108's `InfVol4EvOuterMixing`, but
summed only over the points `u` for which block `k` is clean, with the hit patterns taken on the
clean blocks `T_clean(u) = (T R).filter (IvClean ·)` of `u`. -/
def InfVol4EvOuterMixingClean (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (Ev : IvEventFamily)
    (rlo ρout : ℕ → ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if IvClean (rlo R) (ρout R) ![x₁.1, x₂.1, x₃.1, x₄.1] u.1 k then
            outerMixingDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (Ev R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
              ((T R).filter fun j => IvClean (rlo R) (ρout R) ![x₁.1, x₂.1, x₃.1, x₄.1] u.1 j) k
          else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Chain on clean blocks (P35-C12b, step 2).** As #122's `infVol4ReRootedClustering_of_blockEv`,
with outer mixing required only on clean blocks. With `ρ = 1 - c₀ a`, `a = 1 - e^{-t}`, the
error is `ε R = e^{t M R} (ρ^{#(T R)} + a (η₁ + η₂) R Σ_{i < #(T R)} ρ^i) / ρ^4 + γ R`. -/
theorem infVol4ReRootedClustering_of_blockEv_clean {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρout : ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (L R))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R)) {c₀ t : ℝ}
    {η₁ η₂ γ : ℕ → ℝ} (hc0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (M : ℕ → ℝ)
    (h₁ : InfVol4EvHitDeficit L T Ev c₀ η₁) (h₂ : InfVol4EvOuterMixingClean L T Ev rlo ρout η₂)
    (hg : InfVol4BlockGlue L T b Ev γ) :
    InfVol4ReRootedClustering L M fun R =>
      Real.exp (t * M R) * ((1 - c₀ * (1 - Real.exp (-t))) ^ (T R).card +
        (1 - Real.exp (-t)) * (η₁ R + η₂ R) *
          ∑ i ∈ Finset.range (T R).card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) /
        (1 - c₀ * (1 - Real.exp (-t))) ^ 4 + γ R := by
  classical
  filter_upwards [h₁, h₂, hg] with R hR₁ hR₂ hRg x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR₁ x₁ x₂ x₃ x₄ hsep, hR₂ x₁ x₂ x₃ x₄ hsep, hRg x₁ x₂ x₃ x₄ hsep] with
    n hn₁ hn₂ hng g₁ g₂ g₃ g₄
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, g₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, g₃⟩
  set xs : Fin 4 → Site 4 := ![x₁.1, x₂.1, x₃.1, x₄.1]
  set Zs := ivCard n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩
  set w := fun u => ivRW n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩ u
  set I : {v // v ∈ boxFinset 4 n} → Finset ℕ :=
    fun u => (T R).filter fun j => IvClean (rlo R) (ρout R) xs u.1 j
  set a := 1 - Real.exp (-t) with ha_def
  set ρ := 1 - c₀ * a with hρ_def
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha0 : 0 ≤ a := by linarith
  have hρpos : 0 < ρ := by
    have := Real.exp_pos (-t)
    nlinarith
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hw : ∀ u, Summable (w u) := fun u => summable_reRootedWeight G _ _ _ _ _ _ _ _ u
  have hw0 : ∀ u, ∀ q, 0 ≤ w u q := fun u =>
    reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u
  have hIS : ∀ u, I u ⊆ T R := fun u => Finset.filter_subset _ _
  have hID : ∀ u, (T R \ I u).card ≤ 4 := fun u =>
    card_sdiff_filter_ivClean_le (hord R) (T R) xs u.1
  -- the deficits on clean blocks
  set Dc : {v // v ∈ boxFinset 4 n} → ℕ → ℝ := fun u k =>
    if k ∈ I u then condHitDeficit (w u) (Ev R n X₁ X₃ u) (I u) c₀ k else 0
  have hDc : ∀ k ∈ T R, ∑ u, Dc u k ≤ (η₁ R + η₂ R) * Zs := by
    intro k hk
    rw [add_mul]
    have hpt : ∀ u, Dc u k ≤
        max 0 (c₀ * wInt (w u) (fun _ => 1) -
          wInt (w u) (fun q => if Ev R n X₁ X₃ u k q then 1 else 0)) +
        (if IvClean (rlo R) (ρout R) xs u.1 k then
          outerMixingDefect (w u) (Ev R n X₁ X₃ u) (I u) k else 0) := by
      intro u
      simp only [Dc]
      by_cases hku : k ∈ I u
      · have hcl : IvClean (rlo R) (ρout R) xs u.1 k := (Finset.mem_filter.1 hku).2
        rw [ite_eq_left hku, ite_eq_left hcl]
        exact condHitDeficit_le_hit_add_mixing (hw u) (hw0 u) _ (I u) c₀ k
      · rw [ite_eq_right hku]
        have : 0 ≤ if IvClean (rlo R) (ρout R) xs u.1 k then
            outerMixingDefect (w u) (Ev R n X₁ X₃ u) (I u) k else 0 := by
          split_ifs
          · exact outerMixingDefect_nonneg _ _ _ _
          · exact le_rfl
        have := le_max_left 0 (c₀ * wInt (w u) (fun _ => 1) -
          wInt (w u) (fun q => if Ev R n X₁ X₃ u k q then 1 else 0))
        linarith
    refine (Finset.sum_le_sum fun u _ => hpt u).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hn₁ g₁ g₂ g₃ g₄ k hk) (hn₂ g₁ g₂ g₃ g₄ k hk)
  have hDc0 : ∀ u k, 0 ≤ Dc u k := fun u k => by
    simp only [Dc]
    split_ifs
    · exact condHitDeficit_nonneg _ _ _ _ _
    · exact le_rfl
  -- per point: block reduction, glue, clean Chernoff
  have hu : ∀ u : {v // v ∈ boxFinset 4 n},
      ρ ^ 4 * wInt (w u) (fun q => if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R
          then 1 else 0) ≤
        Real.exp (t * M R) * (ρ ^ (T R).card * wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * Dc u k) := by
    intro u
    have := wInt_count_lt_le_clean (hw u) (hw0 u) (Ev R n X₁ X₃ u) hc0 hc₀ ht (hIS u) (hID u)
      (M R)
    refine this.trans (le_of_eq ?_)
    congr 2
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Dc]
    split_ifs
    · rfl
    · simp
  have hZu := sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ (pairSrc X₁ ⟨x₂.1, g₂⟩) ∅
    (pairSrc X₃ ⟨x₄.1, g₄⟩) ∅ X₁ X₃
  have hch : ρ ^ 4 * ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
        if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R then 1 else 0) ≤
      Real.exp (t * M R) * (ρ ^ (T R).card + a * (η₁ R + η₂ R) *
        ∑ i ∈ Finset.range (T R).card, ρ ^ i) * Zs := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u _ => hu u).trans ?_
    have hswap : ∑ u : {v // v ∈ boxFinset 4 n}, ∑ k ∈ T R,
          ρ ^ ((T R).filter (· < k)).card * Dc u k =
        ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ∑ u, Dc u k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    calc _ = Real.exp (t * M R) * (ρ ^ (T R).card * ∑ u, wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ∑ u, Dc u k) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hswap]
      _ ≤ Real.exp (t * M R) * (ρ ^ (T R).card * Zs +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ((η₁ R + η₂ R) * Zs)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_left hZu (pow_nonneg hρpos.le _)
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) ha0
            exact mul_le_mul_of_nonneg_left (hDc k hk) (pow_nonneg hρpos.le _)
      _ = _ := by
          rw [← Finset.sum_mul, sum_rank_pow_eq_geom]
          ring
  have hglue := hng g₁ g₂ g₃ g₄
  have hρ4 : 0 < ρ ^ 4 := pow_pos hρpos 4
  have hch' : ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
        if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R then 1 else 0) ≤
      Real.exp (t * M R) * (ρ ^ (T R).card + a * (η₁ R + η₂ R) *
        ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4 * Zs := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ4]
    linarith
  calc _ = ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
          if ((hitPattern (fun k q => ivHit n X₁ X₃ u k q) (ivScaleSet (L R)) q).card : ℝ) <
            M R then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => fourCurrentReRootedFewSum_eq_wInt G _ _ _ _ _ _ _ _ _ _ _ _
    _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
          if ((hitPattern (blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R)) (T R) q).card : ℝ) <
            M R then 1 else 0) :=
        Finset.sum_le_sum fun u _ =>
          wInt_mono (hw0 u) (summable_mul_of_abs_le (hw u) (hw0 u) fun ω => abs_ite_one_zero_le _)
            (summable_mul_of_abs_le (hw u) (hw0 u) fun ω => abs_ite_one_zero_le _)
            fun q => ite_card_lt_le_block _ (b R) (T R) (ivScaleSet (L R)) (hb R) (hd R) (M R) q
    _ ≤ ∑ u : {v // v ∈ boxFinset 4 n},
          (wInt (w u) (fun q => if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R
              then 1 else 0) +
            ∑ j ∈ T R, wInt (w u) (fun q => if Ev R n X₁ X₃ u j q ∧
              ¬ blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R) j q then 1 else 0)) :=
        Finset.sum_le_sum fun u _ => wInt_count_lt_le_glue (hw u) (hw0 u) _ _ (T R) (M R)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, add_mul]
        exact add_le_add hch' hglue

/-- **Reduction with a vanishing error on clean blocks (P35-C12b).** As #122's
`exists_reRootedClustering_of_blockEv`, with outer mixing only on clean blocks. -/
theorem exists_reRootedClustering_of_blockEv_clean {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρout : ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (L R))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η₁ η₂ γ : ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R)
    (hη₂ : ∀ R, 0 ≤ η₂ R) (hγ : ∀ R, 0 ≤ γ R) (hη₁t : Tendsto η₁ atTop (nhds 0))
    (hη₂t : Tendsto η₂ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (h₁ : InfVol4EvHitDeficit L T Ev c₀ η₁) (h₂ : InfVol4EvOuterMixingClean L T Ev rlo ρout η₂)
    (hg : InfVol4BlockGlue L T b Ev γ) :
    ∃ M ε : ℕ → ℝ, (∀ R, 0 < M R) ∧ Tendsto M atTop atTop ∧ (∀ R, 0 ≤ ε R) ∧
      Tendsto ε atTop (nhds 0) ∧ InfVol4ReRootedClustering L M ε := by
  set η : ℕ → ℝ := fun R => η₁ R + η₂ R with hηdef
  have hη : ∀ R, 0 ≤ η R := fun R => add_nonneg (hη₁ R) (hη₂ R)
  have hηt : Tendsto η atTop (nhds 0) := by simpa using hη₁t.add hη₂t
  set ρ := 1 - c₀ * (1 - Real.exp (-1)) with hρ
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hρ0 : 0 < ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  have hρ4 : 0 < ρ ^ 4 := pow_pos hρ0 4
  set f : ℕ → ℝ := fun R => ρ ^ (T R).card + η R / c₀ with hf
  have hf0 : ∀ R, 0 < f R := fun R => by
    have := hη R
    have : 0 ≤ η R / c₀ := div_nonneg this hc₀.le
    have := pow_pos hρ0 (T R).card
    simp only [hf]; linarith
  have hft : Tendsto f atTop (nhds 0) := by
    have h1 : Tendsto (fun R => ρ ^ (T R).card) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hTt
    have h2 : Tendsto (fun R => η R / c₀) atTop (nhds 0) := by
      simpa using hηt.div_const c₀
    simpa [hf] using h1.add h2
  set g : ℕ → ℝ := fun R => Real.sqrt (f R) with hg'
  have hg0 : ∀ R, 0 < g R := fun R => Real.sqrt_pos.2 (hf0 R)
  have hgsq : ∀ R, g R ^ 2 = f R := fun R => Real.sq_sqrt (hf0 R).le
  have hgt : Tendsto g atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hft
    rw [Real.sqrt_zero] at this
    exact this
  set M : ℕ → ℝ := fun R => max 1 (Real.log (g R)⁻¹) with hM
  have hX0 : ∀ R, 0 ≤ Real.exp (1 * M R) * (ρ ^ (T R).card +
      (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) := fun R => by
    have := hη R
    have ha : 0 ≤ 1 - Real.exp (-1) := by linarith
    simp only [hηdef] at *
    positivity
  refine ⟨M, fun R => Real.exp (1 * M R) * (ρ ^ (T R).card +
      (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4 +
        γ R,
    fun R => lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun R => ?_, ?_,
    infVol4ReRootedClustering_of_blockEv_clean hord hb hd hc₀.le hc₁ zero_le_one M h₁ h₂ hg⟩
  · have hg'' : Tendsto g atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, Eventually.of_forall hg0⟩
    have hlog : Tendsto (fun R => Real.log (g R)⁻¹) atTop atTop :=
      Real.tendsto_log_atTop.comp hg''.inv_tendsto_nhdsGT_zero
    exact tendsto_atTop_mono (fun R => le_max_right _ _) hlog
  · exact add_nonneg (div_nonneg (hX0 R) hρ4.le) (hγ R)
  · have hup : Tendsto (fun R => (Real.exp 1 * f R + g R) / ρ ^ 4 + γ R) atTop (nhds 0) := by
      simpa using (((hft.const_mul (Real.exp 1)).add hgt).div_const (ρ ^ 4)).add hγt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun R => add_nonneg (div_nonneg (hX0 R) hρ4.le) (hγ R)) fun R => ?_
    have hmain : Real.exp (1 * M R) * (ρ ^ (T R).card +
        (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) ≤
        Real.exp 1 * f R + g R :=
      calc _ ≤ Real.exp (M R) * f R := mixingError_le hc₀ hc₁ (hη R) _
        _ = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [hgsq]
        _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
        _ = Real.exp 1 * f R + g R := by rw [hgsq]
    have := div_le_div_of_nonneg_right hmain hρ4.le
    linarith

/-! ## D. Near sources: single-current mixing with both sources inside the inner ball -/

open Classical in
/-- **Named Prop (P35-C12b-N): near-source single-current box mixing.** As #125's
`InfVol4SingleCurrentBoxMixing`, for a source `x ∈ B_{2R}` **near** `u` (`|x - u|_∞ < rlo R j`, so
both sources of the current lie inside `B(u, ρin)`). `ε ≡ 1` is proved. -/
def InfVol4NearSingleCurrentBoxMixing (T : ℕ → Finset ℕ) (rlo ρin ρout : ℕ → ℕ → ℕ)
    (ε : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    x.1 ∈ boxFinset 4 (2 * R) → supDist u.1 x.1 < rlo R j →
      ∀ A B : Set (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ),
      |innerOuterDefect (ivSingleW n x u) (restrictCur _ (ivInnerEdge n u (ρin R j)))
          (restrictCur _ (ivOuterEdge n u (ρout R j))) A B| ≤
        ε R * wInt (ivSingleW n x u) (fun _ => 1)

/-- **Sanity:** near-source single-current box mixing holds with `ε ≡ 1`. -/
theorem nearSingleCurrentBoxMixing_one (T : ℕ → Finset ℕ) (rlo ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4NearSingleCurrentBoxMixing T rlo ρin ρout fun _ => 1 := by
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ _ A B => ?_
  rw [one_mul]
  exact abs_innerOuterDefect_le (summable_singleW _ _ _ _) (singleW_nonneg _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) _) _ _ _ _

open Classical in
/-- **Named Prop (P35-C12b-X): two disjoint buffer crossings, near source.** #130's
`InfVol4BufferTwoDisjointCrossings` for a source `x ∈ B_{2R}` with `|x - u|_∞ < rlo R j`. -/
def InfVol4NearBufferTwoDisjointCrossings (T : ℕ → Finset ℕ) (rlo ρin ρout : ℕ → ℕ → ℕ)
    (ε : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    x.1 ∈ boxFinset 4 (2 * R) → supDist u.1 x.1 < rlo R j →
      wInt (pairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) (pairSrc x u))
        (fun p => if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n))
            (ivInnerEdge n u (ρin R j)) (ivOuterEdge n u (ρout R j))
            (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
        ε R * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

/-- **Near-source mixing from near-source two crossings** (#127's coupling and #130's geometric
form, which do not use where the sources are). -/
theorem nearSingleCurrentBoxMixing_of_twoCrossings {T : ℕ → Finset ℕ}
    {rlo ρin ρout : ℕ → ℕ → ℕ} {ε : ℕ → ℝ} (hρ : ∀ R j, ρin R j ≤ ρout R j)
    (h : InfVol4NearBufferTwoDisjointCrossings T rlo ρin ρout ε) :
    InfVol4NearSingleCurrentBoxMixing T rlo ρin ρout ε := by
  classical
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hxR hux A B
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  have hkey := abs_innerOuterDefect_singleW_mul_le G hβ hJ (ivInnerEdge n u (ρin R j))
    (ivOuterEdge n u (ρout R j)) (ivInner_ivOuter_disjoint u (hρ R j)) (pairSrc x u) A B
  have hfail := bufferFail_le_twoCrossings G hβ hJ (ivInnerEdge n u (ρin R j))
    (ivOuterEdge n u (ρout R j)) (ivInner_ivOuter_disjoint u (hρ R j))
    (ivInner_ivOuter_vertexDisjoint u (hρ R j)) (pairSrc x u)
  have hbad := hn j hj u x hxR hux
  have h0 := singleW_nonneg G hβ hJ (pairSrc x u)
  set Z := wInt (ivSingleW n x u) (fun _ => 1)
  have hZ0 : 0 ≤ Z := wInt_nonneg h0 fun _ => zero_le_one
  rcases hZ0.lt_or_eq with hZ | hZ
  · have : |innerOuterDefect (ivSingleW n x u) (restrictCur _ (ivInnerEdge n u (ρin R j)))
        (restrictCur _ (ivOuterEdge n u (ρout R j))) A B| * Z ≤ ε R * Z * Z := by
      calc _ ≤ _ := hkey
        _ ≤ _ := hfail
        _ ≤ ε R * Z ^ 2 := hbad
        _ = ε R * Z * Z := by ring
    exact le_of_mul_le_mul_right this hZ
  · have := abs_innerOuterDefect_le (summable_singleW G _ _ _) h0
      (restrictCur _ (ivInnerEdge n u (ρin R j))) (restrictCur _ (ivOuterEdge n u (ρout R j))) A B
    rw [← hZ, mul_zero]
    exact this.trans_eq hZ.symm

/-! ## E. Box mixing for sum events on clean blocks -/

open Classical in
/-- **Named Prop shape: sum box mixing on clean blocks.** #125's `InfVol4ReRootedSumBoxMixing`,
summed only over the points `u` for which block `k` is clean. -/
def InfVol4ReRootedSumBoxMixingClean (L : ℕ → ℕ) (T : ℕ → Finset ℕ)
    (rlo ρin ρout : ℕ → ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ T R,
      ∀ A B : {v // v ∈ boxFinset 4 n} →
        Set ((Sym2 {v // v ∈ boxFinset 4 n} → ℕ) × (Sym2 {v // v ∈ boxFinset 4 n} → ℕ)),
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if IvClean (rlo R) (ρout R) ![x₁.1, x₂.1, x₃.1, x₄.1] u.1 k then
            |innerOuterDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B u)| else 0) ≤
        δ R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Outer mixing on clean blocks from sum box mixing on clean blocks** (as #125's
`evOuterMixing_of_sumBoxMixing`, with the hit patterns on `T_clean(u)`). -/
theorem evOuterMixingClean_of_sumBoxMixingClean {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {Ev : IvEventFamily} {rlo ρin ρout : ℕ → ℕ → ℕ} {δ : ℕ → ℝ}
    (hloc : IvEvSumLocal T Ev ρin ρout) (hM : InfVol4ReRootedSumBoxMixingClean L T rlo ρin ρout δ) :
    InfVol4EvOuterMixingClean L T Ev rlo ρout fun R => 2 * δ R := by
  classical
  filter_upwards [hM] with R hMR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hMR x₁ x₂ x₃ x₄ hsep] with n hMn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set xs : Fin 4 → Site 4 := ![x₁.1, x₂.1, x₃.1, x₄.1]
  set I : {v // v ∈ boxFinset 4 n} → Finset ℕ :=
    fun u => (T R).filter fun j => IvClean (rlo R) (ρout R) xs u.1 j
  set A := fun u : {v // v ∈ boxFinset 4 n} =>
    {s | ∃ q', ivSumIn n u (ρin R k) q' = s ∧ Ev R n X₁ X₃ u k q'}
  set B := fun (u : {v // v ∈ boxFinset 4 n}) (j : ℕ) =>
    {s | ∃ q', ivSumOut n u (ρout R k) q' = s ∧ Ev R n X₁ X₃ u j q'}
  have hloc' : ∀ u : {v // v ∈ boxFinset 4 n}, ∃ B₁ B₂,
      outerMixingDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u) (I u) k ≤
        |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) B₁| +
          |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) B₂| := by
    intro u
    obtain ⟨B₁, B₂, hB⟩ := outerMixingDefect_le_of_local
      (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
      (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) (Ev R n X₁ X₃ u) (I u) k
      (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B u)
    refine ⟨B₁, B₂, hB.trans (le_of_eq ?_)⟩
    have ha : wSymmDiff (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u k)
        (fun q => ivSumIn n u (ρin R k) q ∈ A u) = 0 :=
      wSymmDiff_eq_zero_of_iff fun q => iff_mem_image_of_const _ _
        (fun q q' hqq => (hloc R n X₁ X₃ u k hk q q').1 hqq) q
    have hb : ∑ j ∈ (I u).filter (k < ·),
        wSymmDiff (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u j)
          (fun q => ivSumOut n u (ρout R k) q ∈ B u j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        obtain ⟨hjI, hkj⟩ := Finset.mem_filter.1 hj
        have hjS : j ∈ T R := (Finset.mem_filter.1 hjI).1
        exact wSymmDiff_eq_zero_of_iff fun q => iff_mem_image_of_const _ _
          (fun q q' hqq => (hloc R n X₁ X₃ u k hk q q').2 j hjS hkj hqq) q
    rw [ha, hb]
    ring
  choose B₁ B₂ hB using hloc'
  have m1 := hMn h₁ h₂ h₃ h₄ k hk A B₁
  have m2 := hMn h₁ h₂ h₃ h₄ k hk A B₂
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      (if IvClean (rlo R) (ρout R) xs u.1 k then
        outerMixingDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u) (I u) k
        else 0) ≤
      (if IvClean (rlo R) (ρout R) xs u.1 k then
        |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B₁ u)| else 0) +
      (if IvClean (rlo R) (ρout R) xs u.1 k then
        |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B₂ u)| else 0) := by
    intro u
    split_ifs
    · exact hB u
    · simp
  refine (Finset.sum_le_sum fun u _ => hpt u).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

/-- **Sum box mixing on clean blocks from far and near single-current mixing (P35-C12b).** On a
clean block every source is far (`≥ ρout`, #125's Prop with `ε`) or near (`< rlo`, the near Prop
with `ε'`), so the four-current defect at `u` is at most `4 (ε + ε') Z_u[1]`. No buffer weight. -/
theorem sumBoxMixingClean_of_singleCurrent {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {rlo ρin ρout : ℕ → ℕ → ℕ} {ε ε' : ℕ → ℝ} (hε : ∀ R, 0 ≤ ε R) (hε' : ∀ R, 0 ≤ ε' R)
    (hS : InfVol4SingleCurrentBoxMixing T ρin ρout ε)
    (hN : InfVol4NearSingleCurrentBoxMixing T rlo ρin ρout ε') :
    InfVol4ReRootedSumBoxMixingClean L T rlo ρin ρout fun R => 4 * (ε R + ε' R) := by
  classical
  filter_upwards [hS, hN] with R hSR hNR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hSR, hNR] with n hSn hNn h₁ h₂ h₃ h₄ k hk A B
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set xs : Fin 4 → Site 4 := ![x₁.1, x₂.1, x₃.1, x₄.1]
  set Z : {v // v ∈ boxFinset 4 n} → ℝ := fun u => wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1)
  have hZ0 : ∀ u, 0 ≤ Z u := fun u =>
    wInt_nonneg (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) fun _ => zero_le_one
  have hone : ∀ u x : {v // v ∈ boxFinset 4 n}, x.1 ∈ boxFinset 4 (2 * R) →
      (supDist u.1 x.1 < rlo R k ∨ ρout R k ≤ supDist u.1 x.1) →
      ∀ A' B' : Set (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ),
        |innerOuterDefect (ivSingleW n x u) (restrictCur _ (ivInnerEdge n u (ρin R k)))
          (restrictCur _ (ivOuterEdge n u (ρout R k))) A' B'| ≤
        (ε R + ε' R) * wInt (ivSingleW n x u) (fun _ => 1) := by
    intro u x hxR hx A' B'
    have hZx : 0 ≤ wInt (ivSingleW n x u) (fun _ => 1) :=
      wInt_nonneg (singleW_nonneg G betaC_four_pos.le hJ _) fun _ => zero_le_one
    rcases hx with hx | hx
    · have := hNn k hk u x hxR hx A' B'
      nlinarith [mul_nonneg (hε R) hZx]
    · have := hSn k hk u x hx A' B'
      nlinarith [mul_nonneg (hε' R) hZx]
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      (if IvClean (rlo R) (ρout R) xs u.1 k then
        |innerOuterDefect (ivRW n X₁ X₂ X₃ X₄ u) (ivSumIn n u (ρin R k))
          (ivSumOut n u (ρout R k)) (A u) (B u)| else 0) ≤ 4 * (ε R + ε' R) * Z u := by
    intro u
    split_ifs with hcl
    · have hc : ∀ i : Fin 4, supDist u.1 (xs i) < rlo R k ∨ ρout R k ≤ supDist u.1 (xs i) :=
        fun i => by have := hcl i; omega
      have hsw := innerOuterDefect_reRooted_sum_eq G betaC_four_pos.le hJ (pairSrc X₁ X₂)
        (pairSrc X₃ X₄) X₁ X₃ u (ivInnerEdge n u (ρin R k)) (ivOuterEdge n u (ρout R k))
        (A u) (B u)
      rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc] at hsw
      have hZ := wInt_reRootedWeight_sumEvent G betaC_four_pos.le hJ (pairSrc X₁ X₂)
        (pairSrc X₃ X₄) X₁ X₃ u fun _ => True
      simp only [ite_true] at hZ
      rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc] at hZ
      have h4 := innerOuterDefect_fourCurrent_le G betaC_four_pos.le hJ (pairSrc X₂ u)
        (pairSrc X₁ u) (pairSrc X₄ u) (pairSrc X₃ u) (ivInnerEdge n u (ρin R k))
        (ivOuterEdge n u (ρout R k)) (hone u X₂ x₂.2 (hc 1)) (hone u X₁ x₁.2 (hc 0))
        (hone u X₄ x₄.2 (hc 3)) (hone u X₃ x₃.2 (hc 2)) (sumData G ⁻¹' A u) (sumData G ⁻¹' B u)
      calc _ = _ := congrArg abs hsw
        _ ≤ _ := h4
        _ = 4 * (ε R + ε' R) * Z u := by rw [← hZ]; ring
    · exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hε R) (hε' R))) (hZ0 u)
  have hsumZ : ∑ u, Z u ≤ ivCard n X₁ X₂ X₃ X₄ :=
    sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _
  calc _ ≤ ∑ u, 4 * (ε R + ε' R) * Z u := Finset.sum_le_sum fun u _ => hpt u
    _ = 4 * (ε R + ε' R) * ∑ u, Z u := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumZ
        (mul_nonneg (by norm_num) (add_nonneg (hε R) (hε' R)))

/-! ## F. Headlines on #134's growing-exponent blocks: no source buffer weight -/

/-- **Headline (P35-C12b):** at `L R = ⌊R^{1/4}⌋`, exponent `m(R) = max 4 ⌊log₂ ⌊log₄ L⌋⌋` and
trimmed blocks `T(R)` (#134): the wide moment ratio on good points (`η → 0`), the bad-source
weight (`η' → 0`), far single-current box mixing (`ε → 0`) and **near**-source single-current box
mixing (`ε' → 0`) give the 4D block-spin Wick limit and `m₂ → ∞`. #125's
`InfVol4SourceBufferWeight` is not assumed: the buffer points of each block are dropped from that
point's Chernoff count (`T_clean(u)`, at most four blocks, cost `ρ^{-4}`). -/
theorem adc_4d_infinite_volume_block_wick_of_growingExponent_clean
    {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε ε' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hε' : ∀ R, 0 ≤ ε' R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hε't : Tendsto ε' atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε)
    (hnear : InfVol4NearSingleCurrentBoxMixing
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  have hm1 : ∀ R, 1 ≤ ivGrowM (Nat.sqrt (Nat.sqrt R)) := fun R =>
    le_trans (by norm_num) (four_le_ivGrowM _)
  obtain ⟨γ, hγ, hγt, hglue⟩ := infVol4BlockGlue_growingAnnuli
  obtain ⟨M, ε₀, hM, hMt, hε₀, hε₀t, hcl⟩ := exists_reRootedClustering_of_blockEv_clean
    (fun R j j' h => ivGeo_annuli_ordered (hm1 R) j j' h)
    (fun R j _ => ivGeoBlock_subset (Nat.sqrt (Nat.sqrt R)) _ _)
    (fun R => ivGeoBlock_disjoint (hm1 R) (Nat.sqrt (Nat.sqrt R)) _)
    (tendsto_card_ivGeoIndexTrim_grow hL) hc₀ hc₁
    (fun R => mul_nonneg hc₀.le (add_nonneg (hη R) (hη' R)))
    (fun R => mul_nonneg zero_le_two (mul_nonneg (by norm_num) (add_nonneg (hε R) (hε' R)))) hγ
    (by simpa using (hηt.add hη't).const_mul c₀)
    (by simpa using ((hεt.add hε't).const_mul 4).const_mul 2) hγt
    (evHitDeficit_of_wideMomentRatio hc₀.le (wideMomentRatio_of_on_of_bad hon hbad))
    (evOuterMixingClean_of_sumBoxMixingClean (ivGeo_sumLocal_grow _ hm1 _ _)
      (sumBoxMixingClean_of_singleCurrent hε hε' hsingle hnear)) hglue
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted hM hε₀ hMt hε₀t hcl

/-- **Headline (P35-C12b, two-crossings form):** as
`adc_4d_infinite_volume_block_wick_of_growingExponent_clean`, with #130's far two disjoint buffer
crossings (`ε`) and the near ones (`ε'`) in place of the two single-current mixing Props. -/
theorem adc_4d_infinite_volume_block_wick_of_growingExponent_clean_twoCrossings
    {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε ε' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hε' : ∀ R, 0 ≤ ε' R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hε't : Tendsto ε' atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hcross : InfVol4BufferTwoDisjointCrossings
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε)
    (hnear : InfVol4NearBufferTwoDisjointCrossings
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hρ : ∀ R j, ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j ≤
      ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j := fun R j =>
    ivGeoHi_le_out (le_trans (by norm_num) (four_le_ivGrowM _)) j
  exact adc_4d_infinite_volume_block_wick_of_growingExponent_clean hc₀ hc₁ hη hη' hε hε'
    hηt hη't hεt hε't hon hbad (singleCurrentBoxMixing_of_twoCrossings hρ hcross)
    (nearSingleCurrentBoxMixing_of_twoCrossings hρ hnear)

end InfiniteVolume

end Triviality
end Ising
end StatMech
