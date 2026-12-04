/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCLocalAnnulusEvent

/-!
# Wide super-exponential annuli and the constant-`c₀` chain (P35-C6a)

#119 (log-sparse dyadic scales) showed that a per-scale *additive* mixing error `η₂` costs
`#S · η₂` once the hit probability decays like `1/k`, and that Aizenman–Duminil-Copin 2021,
Thm 6.4 (additive error `s (log (N/n))^{-c}`, valid only for `N ≥ n^α`) cannot pay that on
dyadic annuli with a gap `o(k)`. ADC's own route uses **wide** annuli whose radii grow
super-exponentially (`ℓ_{j+1} ≥ ℓ_j^α`, §6.1), on which Lemma 6.2 gives a **constant** hit
probability for sources in a regular scale. This file re-wires #115's constant-`c₀` chain on
such annuli.

## Blocks of dyadic scales

The target Prop `InfVol4ReRootedClustering` (#103) counts *dyadic regular* scales
`k ∈ ivScaleSet (L R)` whose annulus `A_k(u)` meets `C₁ ∩ C₂`. A wide annulus is encoded as a
**block** `b R j ⊆ ivScaleSet (L R)` of dyadic regular scales; blocks with different indices
`j ∈ T R` are disjoint. A hit of the block (`blockHit`: some `A_k(u)`, `k ∈ b R j`, meets
`C₁ ∩ C₂`) gives a hit of a dyadic regular scale of its own, so

  `#{dyadic regular hits} ≥ #{block hits}` (`card_hitPattern_blockHit_le`),

and "fewer than `M` dyadic hits" implies "fewer than `M` block hits". Restricting a wide annulus
to its regular dyadic slices is how the regular-scale condition of ADC Def 5.11 enters on the
annulus side.

## The chain on blocks (proved)

`infVol4ReRootedClustering_of_blockEv`: for any event family `Ev` indexed by block indices, its
hit deficit `η₁` and outer mixing `η₂` (#115's `InfVol4EvHitDeficit` / `InfVol4EvOuterMixing`,
which never look at dyadic scales) and a one-sided **block glue** error `γ`
(`InfVol4BlockGlue`: `Ev_j` without a block hit) give the re-rooted clustering Prop with the
**constant-`c₀`** error `e^{tM}(ρ^{#T} + a (η₁ + η₂) Σ_{i<#T} ρ^i) + γ`, `ρ = 1 - c₀(1 - e^{-t})`.
So an additive per-block mixing error costs `η₂ / c₀`, not `#T · η₂`.

## Wide shell events (proved local)

`ivWideShellCount n u B r₁ r₂` counts the `v` in `⋃_{k ∈ B} A_k(u)` through which a crossing
cluster of the shell-restricted `n₁ + n₁'` and one of the shell-restricted `n₂ + n₂'` both pass
(#115's shell event with the single dyadic annulus replaced by a block). It only sees the shell
edges, so it is local at any radii that contain the shell (`ivWideShellEv_local`).

## Concrete geometric blocks (proved)

For an integer `m ≥ 2` (the exponent `α ≤ m` of Thm 6.4), block `j` is the set of regular dyadic
scales `k` with `m^{2j} ≤ k` and `k + 1 ≤ m^{2j+1}`; its annuli lie in the shell
`[4^{m^{2j}}, 4^{m^{2j+1}})` (`ivAnnulus_subset_geoShell`). The mixing radii are
`ρin = 4^{m^{2j+1}}` and `ρout = 4^{m^{2j+2}}`, so

* `ρout = ρin^m` (`ivGeoHi_pow`): the hypothesis `N ≥ n^α` of Thm 6.4 holds for `α ≤ m`;
* the shells are local (`ivGeo_local`) and the blocks are disjoint (`ivGeoBlock_disjoint`);
* the index set is the **top half** `T = [⌊J/2⌋, J)`, `J = ⌊log_{m²} ⌊log₄ L⌋⌋`, so
  `#T → ∞` (`tendsto_card_ivGeoIndex`) and every index is `≥ ⌊J/2⌋ → ∞`; uniformly over `T`,
  `ρin · 4^{⌊J/2⌋} ≤ ρout` (`ivGeoHi_mul_le_out`), so `log (ρout/ρin) → ∞` on every chosen block
  and Thm 6.4's error `s (log (ρout/ρin))^{-c}` tends to `0` uniformly.

## Regular sources (proved split)

ADC Lemma 6.2 gives the constant hit probability only for sources in a regular scale.
`wideMomentRatio_of_on_of_bad` splits the moment-ratio Prop into its restriction to a set
`Good` of re-rooting points (where Lemma 6.2 applies) plus the re-rooted weight of the other
points, which enters additively in `η₁`.

## Headlines

* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_localBlockEv` (any local block family);
* `adc_4d_infinite_volume_block_wick_of_wideAnnuli` (geometric blocks, `m ≥ 2`);
* `adc_4d_infinite_volume_block_wick_of_wideAnnuli_regularSources` (with the regular-source
  split).

## Named Props (each with a proved trivial value)

* `InfVol4WideMomentRatio L T b rlo rhi c₀ η` (`η ≡ 1` proved): the second-moment input of
  Lemma 6.2 for the wide shell count. Its content is `η → 0` at a fixed `c₀ > 0`.
* `InfVol4WideMomentRatioOn` / `InfVol4BadSourceWeight`: the same, restricted to `Good` points,
  and the weight of the rest (`η' = 1` proved trivially for the latter via the former's shape).
* `InfVol4BlockGlue L T b Ev γ` (`γ R = #(T R)` proved): crossing uniqueness on the wide shells.
* #112's `InfVol4ReRootedBoxMixing` at `ρin = 4^{m^{2j+1}}`, `ρout = ρin^m`: Thm 6.4.

## What stays open

All analytic content: `η → 0` (Lemma 6.2's moment ratio on wide annuli, which needs
`E[N²] ≤ C E[N]²` from a tree-diagram bound), `δ → 0` (Thm 6.4 transported to the re-rooted
weight), `γ → 0` (crossing uniqueness), and that the geometric blocks contain enough regular
scales for the moment ratio (regular scales have density `≥ 1/2`, `ivChi_regular_scales_ge`).

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §§5–6.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Abstract: block hits -/

section Abstract

variable {Ω : Type*}

/-- **Block hit:** some scale `k` of the block `b j` has `E k`. -/
def blockHit (E : ℕ → Ω → Prop) (b : ℕ → Finset ℕ) (j : ℕ) (ω : Ω) : Prop :=
  ∃ k ∈ b j, E k ω

open Classical in
/-- **Disjoint blocks:** the number of hit blocks is at most the number of hit scales. -/
lemma card_hitPattern_blockHit_le (E : ℕ → Ω → Prop) (b : ℕ → Finset ℕ) (T I : Finset ℕ)
    (hb : ∀ j ∈ T, b j ⊆ I) (hd : (T : Set ℕ).PairwiseDisjoint b) (ω : Ω) :
    (hitPattern (blockHit E b) T ω).card ≤ (hitPattern E I ω).card := by
  set P := hitPattern (blockHit E b) T ω with hPdef
  have hP : ∀ j ∈ P, j ∈ T ∧ blockHit E b j ω := fun j hj => by
    simpa [hPdef, hitPattern] using hj
  have hPT : P ⊆ T := fun j hj => (hP j hj).1
  have hdP : (P : Set ℕ).PairwiseDisjoint fun j => (b j).filter (E · ω) :=
    fun i hi j hj hij => Finset.disjoint_filter_filter (hd (hPT hi) (hPT hj) hij)
  calc P.card = ∑ j ∈ P, 1 := by simp
    _ ≤ ∑ j ∈ P, ((b j).filter (E · ω)).card := Finset.sum_le_sum fun j hj => by
        obtain ⟨k, hk, hE⟩ := (hP j hj).2
        exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, hE⟩⟩
    _ = (P.biUnion fun j => (b j).filter (E · ω)).card := (Finset.card_biUnion hdP).symm
    _ ≤ (hitPattern E I ω).card := by
        refine Finset.card_le_card (Finset.biUnion_subset.2 fun j hj k hk => ?_)
        rw [Finset.mem_filter] at hk
        unfold hitPattern
        exact Finset.mem_filter.2 ⟨hb j (hP j hj).1 hk.1, hk.2⟩

open Classical in
/-- Pointwise: fewer than `M` hit scales means fewer than `M` hit blocks. -/
lemma ite_card_lt_le_block (E : ℕ → Ω → Prop) (b : ℕ → Finset ℕ) (T I : Finset ℕ)
    (hb : ∀ j ∈ T, b j ⊆ I) (hd : (T : Set ℕ).PairwiseDisjoint b) (M : ℝ) (ω : Ω) :
    (if ((hitPattern E I ω).card : ℝ) < M then (1 : ℝ) else 0) ≤
      (if ((hitPattern (blockHit E b) T ω).card : ℝ) < M then (1 : ℝ) else 0) := by
  have hc : ((hitPattern (blockHit E b) T ω).card : ℝ) ≤ (hitPattern E I ω).card := by
    exact_mod_cast card_hitPattern_blockHit_le E b T I hb hd ω
  by_cases hM : ((hitPattern E I ω).card : ℝ) < M
  · rw [ite_eq_left hM, ite_eq_left (lt_of_le_of_lt hc hM)]
  · rw [ite_eq_right hM]
    split_ifs <;> norm_num

end Abstract

/-! ## B. Infinite volume: the chain on blocks -/

section InfiniteVolume

open Classical in
/-- **Named Prop (P35-C6a-G): block glue.** Eventually in `R`, for every `L R`-separated
quadruple, eventually in `n`:
`Σ_u Σ_{j ∈ T R} Z_u[Ev_j(u) ∧ no A_k(u), k ∈ b R j, meets C₁ ∩ C₂] ≤ γ R · Z[#(C₁ ∩ C₂)]`. -/
def InfVol4BlockGlue (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (Ev : IvEventFamily) (γ : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n),
      ∑ u : {v // v ∈ boxFinset 4 n}, ∑ j ∈ T R,
          wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
            (fun q => if Ev R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j q ∧
                ¬ blockHit (fun k q => ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q) (b R) j q
              then 1 else 0) ≤
        γ R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Sanity:** the block glue Prop always holds with `γ R = #(T R)`; its content is `γ → 0`. -/
theorem blockGlue_card (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (Ev : IvEventFamily) : InfVol4BlockGlue L T b Ev fun R => (T R).card := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hZ := sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩)
    ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩
  calc _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, ((T R).card : ℝ) *
        wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩
          ⟨x₃.1, h₃⟩ u
        have hw0 := reRootedWeight_nonneg G betaC_four_pos.le hJ (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩)
          ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u
        calc _ ≤ ∑ j ∈ T R,
              wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) :=
              Finset.sum_le_sum fun j _ =>
                wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _)
                  (summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by norm_num) fun ω => by
                    split_ifs <;> norm_num
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)

/-- **Chain on blocks (P35-C6a):** for blocks `b R j ⊆ ivScaleSet (L R)` that are pairwise
disjoint over `j ∈ T R`, `c₀ ≤ 1`, `t ≥ 0` and any `M`, the hit deficit (`η₁`) and outer mixing
(`η₂`) of a block event family `Ev` together with its block glue error `γ` give the re-rooted
clustering Prop with
`ε R = e^{t M R} (ρ^{#(T R)} + a (η₁ + η₂) R Σ_{i < #(T R)} ρ^i) + γ R`. -/
theorem infVol4ReRootedClustering_of_blockEv {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily}
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (L R))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R)) {c₀ t : ℝ}
    {η₁ η₂ γ : ℕ → ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (M : ℕ → ℝ)
    (h₁ : InfVol4EvHitDeficit L T Ev c₀ η₁) (h₂ : InfVol4EvOuterMixing L T Ev η₂)
    (hg : InfVol4BlockGlue L T b Ev γ) :
    InfVol4ReRootedClustering L M fun R =>
      Real.exp (t * M R) * ((1 - c₀ * (1 - Real.exp (-t))) ^ (T R).card +
        (1 - Real.exp (-t)) * (η₁ R + η₂ R) *
          ∑ i ∈ Finset.range (T R).card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) + γ R := by
  classical
  filter_upwards [h₁, h₂, hg] with R hR₁ hR₂ hRg x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR₁ x₁ x₂ x₃ x₄ hsep, hR₂ x₁ x₂ x₃ x₄ hsep, hRg x₁ x₂ x₃ x₄ hsep] with
    n hn₁ hn₂ hng g₁ g₂ g₃ g₄
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, g₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, g₃⟩
  set w := fun u => ivRW n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩ u
  have hw : ∀ u, Summable (w u) := fun u => summable_reRootedWeight G _ _ _ _ _ _ _ _ u
  have hw0 : ∀ u, ∀ q, 0 ≤ w u q := fun u =>
    reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u
  have hD : ∀ k ∈ T R, ∑ u : {v // v ∈ boxFinset 4 n},
      condHitDeficit (w u) (Ev R n X₁ X₃ u) (T R) c₀ k ≤
        (η₁ R + η₂ R) * ivCard n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩ := by
    intro k hk
    rw [add_mul]
    refine le_trans (Finset.sum_le_sum fun u _ => condHitDeficit_le_hit_add_mixing (hw u)
      (hw0 u) _ (T R) c₀ k) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hn₁ g₁ g₂ g₃ g₄ k hk) (hn₂ g₁ g₂ g₃ g₄ k hk)
  have hch := sum_wInt_count_lt_le_mixing G betaC_four_pos.le hJ _ _ _ _ (T R) X₁ X₃
    (fun u => Ev R n X₁ X₃ u) hc₀ ht hD (M R)
  have hglue := hng g₁ g₂ g₃ g₄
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
        exact add_le_add hch hglue

/-- **Reduction with a vanishing error on blocks (P35-C6a):** disjoint blocks of regular scales
with `#(T R) → ∞`, `0 < c₀ ≤ 1`, a block family `Ev` with hit deficit `η₁ → 0`, outer mixing
`η₂ → 0` and block glue `γ → 0` (all `≥ 0`) give `InfVol4ReRootedClustering L M ε` with
`M → ∞`, `ε → 0`. -/
theorem exists_reRootedClustering_of_blockEv {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily}
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (L R))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η₁ η₂ γ : ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R)
    (hη₂ : ∀ R, 0 ≤ η₂ R) (hγ : ∀ R, 0 ≤ γ R) (hη₁t : Tendsto η₁ atTop (nhds 0))
    (hη₂t : Tendsto η₂ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (h₁ : InfVol4EvHitDeficit L T Ev c₀ η₁) (h₂ : InfVol4EvOuterMixing L T Ev η₂)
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
  refine ⟨M, fun R => Real.exp (1 * M R) * (ρ ^ (T R).card +
      (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) + γ R,
    fun R => lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun R => ?_, ?_,
    infVol4ReRootedClustering_of_blockEv hb hd hc₁ zero_le_one M h₁ h₂ hg⟩
  · have hg'' : Tendsto g atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, Eventually.of_forall hg0⟩
    have hlog : Tendsto (fun R => Real.log (g R)⁻¹) atTop atTop :=
      Real.tendsto_log_atTop.comp hg''.inv_tendsto_nhdsGT_zero
    exact tendsto_atTop_mono (fun R => le_max_right _ _) hlog
  · have := hη R
    have := hγ R
    have ha : 0 ≤ 1 - Real.exp (-1) := by linarith
    simp only [hηdef] at *
    positivity
  · have hup : Tendsto (fun R => Real.exp 1 * f R + g R + γ R) atTop (nhds 0) := by
      simpa using ((hft.const_mul (Real.exp 1)).add hgt).add hγt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun R => ?_) fun R => ?_
    · have := hη R
      have := hγ R
      have ha : 0 ≤ 1 - Real.exp (-1) := by linarith
      simp only [hηdef] at *
      positivity
    · have hmain : Real.exp (1 * M R) * (ρ ^ (T R).card +
          (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) ≤
          Real.exp 1 * f R + g R :=
        calc _ ≤ Real.exp (M R) * f R := mixingError_le hc₀ hc₁ (hη R) _
          _ = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [hgsq]
          _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
          _ = Real.exp 1 * f R + g R := by rw [hgsq]
      linarith

/-- **Headline (generic local block family):** at `L R = ⌊R^{1/4}⌋`, for disjoint blocks of
regular scales with `#(T R) → ∞` and a block family `Ev` local at `ρin, ρout`, the hit deficit
(`η → 0`), #112's box mixing (`δ → 0`) and the block glue (`γ → 0`), with `0 < c₀ ≤ 1`, give
the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_localBlockEv
    {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ}
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop) {Ev : IvEventFamily}
    {ρin ρout : ℕ → ℕ → ℕ} (hloc : IvEvLocal T Ev ρin ρout) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) {η δ γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hδ : ∀ R, 0 ≤ δ R)
    (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hγt : Tendsto γ atTop (nhds 0))
    (hhit : InfVol4EvHitDeficit (fun R => Nat.sqrt (Nat.sqrt R)) T Ev c₀ η)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R)) T ρin ρout δ)
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R)) T b Ev γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨M, ε, hM, hMt, hε, hεt, hcl⟩ := exists_reRootedClustering_of_blockEv hb hd hTt hc₀
    hc₁ hη (fun R => mul_nonneg zero_le_two (hδ R)) hγ hηt (by simpa using hδt.const_mul 2) hγt
    hhit (evOuterMixing_of_boxMixing hloc hmix) hglue
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted hM hε hMt hεt hcl

/-! ### The wide shell event -/

open Classical in
/-- **Wide shell intersection count:** the number of `v ∈ ⋃_{k ∈ B} A_k(u)` through which a
crossing cluster of the shell-restricted `n₁ + n₁'` and one of the shell-restricted `n₂ + n₂'`
both pass (shell `{r₁ ≤ |· - u|_∞ < r₂}`). A function of the shell currents only. -/
noncomputable def ivWideShellCount (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (B : Finset ℕ)
    (r₁ r₂ : ℕ) (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) : ℝ :=
  (((B.biUnion fun k => ivAnnulus n u.1 k).filter fun v =>
    ivShellCrosses n u r₁ r₂
        (fun e => ofEdgeFun _ (restrictConfig _ (ivShellEdge n u r₁ r₂) q).1.1 e +
          ofEdgeFun _ (restrictConfig _ (ivShellEdge n u r₁ r₂) q).1.2 e) v ∧
      ivShellCrosses n u r₁ r₂
        (fun e => ofEdgeFun _ (restrictConfig _ (ivShellEdge n u r₁ r₂) q).2.1 e +
          ofEdgeFun _ (restrictConfig _ (ivShellEdge n u r₁ r₂) q).2.2 e) v).card : ℝ)

lemma ivWideShellCount_nonneg (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (B : Finset ℕ)
    (r₁ r₂ : ℕ) (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    0 ≤ ivWideShellCount n u B r₁ r₂ q :=
  Nat.cast_nonneg _

lemma ivWideShellCount_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (B : Finset ℕ)
    (r₁ r₂ : ℕ) (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    ivWideShellCount n u B r₁ r₂ q ≤ (B.biUnion fun k => ivAnnulus n u.1 k).card := by
  classical
  unfold ivWideShellCount
  exact_mod_cast Finset.card_filter_le _ _

/-- The wide count only sees the shell: restricting first to a larger edge set changes
nothing. -/
lemma ivWideShellCount_restrict {n : ℕ} {u : {v // v ∈ boxFinset 4 n}} {B : Finset ℕ}
    {r₁ r₂ : ℕ} {P : Sym2 {v // v ∈ boxFinset 4 n} → Prop}
    (hP : ∀ e, ivShellEdge n u r₁ r₂ e → P e)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    ivWideShellCount n u B r₁ r₂ (restrictConfig _ P q) = ivWideShellCount n u B r₁ r₂ q := by
  unfold ivWideShellCount
  rw [restrictConfig_restrictConfig _ hP]

/-- **The wide shell family** on blocks `b`, radii `rlo R j ≤ rhi R j`:
`E^w_j(u) = {N^w_j(u) > 0}`. -/
def ivWideShellEv (b : ℕ → ℕ → Finset ℕ) (rlo rhi : ℕ → ℕ → ℕ) : IvEventFamily :=
  fun R n _ _ u j q => 0 < ivWideShellCount n u (b R j) (rlo R j) (rhi R j) q

/-- **The wide shell family is local** as soon as each shell lies inside `B(u, ρin R j)` and
every larger chosen shell lies outside `B(u, ρout R j)`. -/
theorem ivWideShellEv_local {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ}
    {rlo rhi ρin ρout : ℕ → ℕ → ℕ} (hin : ∀ R, ∀ j ∈ T R, rhi R j ≤ ρin R j)
    (hout : ∀ R, ∀ j ∈ T R, ∀ j' ∈ T R, j < j' → ρout R j ≤ rlo R j') :
    IvEvLocal T (ivWideShellEv b rlo rhi) ρin ρout := by
  intro R n x₁ x₃ u j hj q
  refine ⟨?_, fun j' hj' hjj' => ?_⟩
  · simp only [ivWideShellEv]
    rw [ivWideShellCount_restrict (ivShellEdge_inner (hin R j hj))]
  · simp only [ivWideShellEv]
    rw [ivWideShellCount_restrict (ivShellEdge_outer (hout R j hj j' hj' hjj'))]

/-! ### Moment ratio on wide shells, and the regular-source split -/

/-- **Named Prop (P35-C6a-M): moment ratio for the wide shell count** (the second-moment input
of ADC Lemma 6.2): `Σ_u momentRatioBad(Z_u, N^w_j, c₀) ≤ η R · Z[#(C₁ ∩ C₂)]` for every
chosen block. -/
def InfVol4WideMomentRatio (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (c₀ : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          momentRatioBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
            (ivWideShellCount n u (b R j) (rlo R j) (rhi R j)) c₀ ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Sanity:** the wide moment ratio holds with `η ≡ 1`; its content is `η → 0`. -/
theorem wideMomentRatio_one (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (c₀ : ℝ) : InfVol4WideMomentRatio L T b rlo rhi c₀ fun _ => 1 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ j _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine (Finset.sum_le_sum fun u _ => momentRatioBad_le
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ c₀).trans ?_
  exact sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _

/-- **Paley–Zygmund for the wide count:** the wide moment ratio with `η` gives the wide hit
deficit with `c₀ · η`, for `c₀ ≥ 0`. -/
theorem evHitDeficit_of_wideMomentRatio {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {rlo rhi : ℕ → ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {η : ℕ → ℝ}
    (h : InfVol4WideMomentRatio L T b rlo rhi c₀ η) :
    InfVol4EvHitDeficit L T (ivWideShellEv b rlo rhi) c₀ fun R => c₀ * η R := by
  classical
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ j hj
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine (Finset.sum_le_sum fun u _ => hitDeficit_le_momentRatioBad
    (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
    (ivWideShellCount_nonneg n u (b R j) (rlo R j) (rhi R j))
    (ivWideShellCount_le n u (b R j) (rlo R j) (rhi R j)) hc₀ fun q => ?_).trans ?_
  · simp only [ivWideShellEv]
    by_cases hq : 0 < ivWideShellCount n u (b R j) (rlo R j) (rhi R j) q <;> simp [hq]
  · rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn h₁ h₂ h₃ h₄ j hj) hc₀

/-- A predicate selecting the re-rooting points `u` at which the constant-probability input
applies (ADC Lemma 6.2 needs sources in a regular scale), per block `j`. -/
abbrev IvGoodPoint : Type :=
  (R n : ℕ) → (x₁ x₃ u : {v // v ∈ boxFinset 4 n}) → ℕ → Prop

open Classical in
/-- **Named Prop (P35-C6a-M'): the wide moment ratio restricted to good points.** -/
def InfVol4WideMomentRatioOn (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (Good : IvGoodPoint) (c₀ : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j then
            momentRatioBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivWideShellCount n u (b R j) (rlo R j) (rhi R j)) c₀ else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

open Classical in
/-- **Named Prop (P35-C6a-B): weight of the bad points.**
`Σ_{u not good} Z_u[1] ≤ η' R · Z[#(C₁ ∩ C₂)]` for every chosen block. -/
def InfVol4BadSourceWeight (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (Good : IvGoodPoint)
    (η' : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j then 0 else
            wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1)) ≤
        η' R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Sanity:** with every point good the bad weight is `0`. -/
theorem badSourceWeight_all_good (L : ℕ → ℕ) (T : ℕ → Finset ℕ) :
    InfVol4BadSourceWeight L T (fun _ _ _ _ _ _ => True) fun _ => 0 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ j _ => ?_
  simp

/-- **Regular-source split (P35-C6a):** the moment ratio on good points (`η`) and the weight of
the bad points (`η'`) give the full wide moment ratio with `η + η'`. -/
theorem wideMomentRatio_of_on_of_bad {L : ℕ → ℕ} {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ}
    {rlo rhi : ℕ → ℕ → ℕ} {Good : IvGoodPoint} {c₀ : ℝ} {η η' : ℕ → ℝ}
    (hon : InfVol4WideMomentRatioOn L T b rlo rhi Good c₀ η)
    (hbad : InfVol4BadSourceWeight L T Good η') :
    InfVol4WideMomentRatio L T b rlo rhi c₀ fun R => η R + η' R := by
  classical
  filter_upwards [hon, hbad] with R hR hR' x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep, hR' x₁ x₂ x₃ x₄ hsep] with n hn hn' h₁ h₂ h₃ h₄ j hj
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [add_mul]
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    ((Finset.sum_add_distrib).le.trans (add_le_add (hn h₁ h₂ h₃ h₄ j hj) (hn' h₁ h₂ h₃ h₄ j hj)))
  split_ifs
  · simp
  · simpa using momentRatioBad_le (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
      (ivWideShellCount n u (b R j) (rlo R j) (rhi R j)) c₀

/-! ### Concrete geometric blocks -/

/-- Inner shell radius of block `j`: `4^{m^{2j}}`. -/
def ivGeoLo (m j : ℕ) : ℕ := 4 ^ m ^ (2 * j)

/-- Outer shell radius of block `j`, also the inner mixing radius: `4^{m^{2j+1}}`. -/
def ivGeoHi (m j : ℕ) : ℕ := 4 ^ m ^ (2 * j + 1)

/-- Outer mixing radius of block `j`: `4^{m^{2j+2}} = ρin^m`. -/
def ivGeoOut (m j : ℕ) : ℕ := 4 ^ m ^ (2 * j + 2)

/-- **Block `j`:** the regular dyadic scales `k < log₄ L - 1` with `m^{2j} ≤ k ≤ m^{2j+1} - 1`. -/
noncomputable def ivGeoBlock (L m j : ℕ) : Finset ℕ :=
  (ivScaleSet L).filter fun k => m ^ (2 * j) ≤ k ∧ k + 1 ≤ m ^ (2 * j + 1)

/-- Number of geometric blocks below `log₄ L`: `J = ⌊log_{m²} ⌊log₄ L⌋⌋`. -/
noncomputable def ivGeoJ (m L : ℕ) : ℕ := Nat.log (m ^ 2) (Nat.log 4 L)

/-- **The top half of the blocks:** `T = [⌊J/2⌋, J)`. -/
noncomputable def ivGeoIndex (m L : ℕ) : Finset ℕ := Finset.Ico (ivGeoJ m L / 2) (ivGeoJ m L)

lemma ivGeoBlock_subset (L m j : ℕ) : ivGeoBlock L m j ⊆ ivScaleSet L :=
  Finset.filter_subset _ _

/-- **Blocks are disjoint** for `m ≥ 1`. -/
theorem ivGeoBlock_disjoint {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (T : Set ℕ) :
    T.PairwiseDisjoint (ivGeoBlock L m) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro k hki hkj
  simp only [ivGeoBlock, Finset.mem_filter] at hki hkj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : m ^ (2 * i + 1) ≤ m ^ (2 * j) := Nat.pow_le_pow_right hm (by omega)
    omega
  · have : m ^ (2 * j + 1) ≤ m ^ (2 * i) := Nat.pow_le_pow_right hm (by omega)
    omega

/-- The annuli of block `j` lie in its shell `[4^{m^{2j}}, 4^{m^{2j+1}})`. -/
theorem ivAnnulus_subset_geoShell {n L m j k : ℕ} (x : Site 4) (hk : k ∈ ivGeoBlock L m j)
    {v : {v // v ∈ boxFinset 4 n}} (hv : v ∈ ivAnnulus n x k) :
    ivGeoLo m j ≤ supDist x v.1 ∧ supDist x v.1 < ivGeoHi m j := by
  simp only [ivGeoBlock, Finset.mem_filter] at hk
  simp only [ivAnnulus, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  refine ⟨le_trans (Nat.pow_le_pow_right (by norm_num) hk.2.1) hv.1,
    lt_of_lt_of_le hv.2 (Nat.pow_le_pow_right (by norm_num) hk.2.2)⟩

/-- **Thm 6.4's scale condition holds exactly:** `ρout = ρin^m`. -/
theorem ivGeoHi_pow (m j : ℕ) : ivGeoHi m j ^ m = ivGeoOut m j := by
  unfold ivGeoHi ivGeoOut
  rw [← pow_mul, ← pow_succ]

/-- The shell itself spans a power: `ρin = (4^{m^{2j}})^m`. -/
theorem ivGeoLo_pow (m j : ℕ) : ivGeoLo m j ^ m = ivGeoHi m j := by
  unfold ivGeoLo ivGeoHi
  rw [← pow_mul, ← pow_succ]

/-- **The geometric shells are local** at `ρin = ivGeoHi`, `ρout = ivGeoOut` (`m ≥ 1`), for any
choice of block indices. -/
theorem ivGeo_local {m : ℕ} (hm : 1 ≤ m) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ) :
    IvEvLocal T (ivWideShellEv b (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j)
      (fun _ j => ivGeoHi m j) fun _ j => ivGeoOut m j := by
  refine ivWideShellEv_local (fun R j _ => le_rfl) fun R j _ j' _ hjj' => ?_
  unfold ivGeoOut ivGeoLo
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hm (by omega))

/-- `⌊x/2⌋ → ∞` along any sequence of naturals tending to `∞`. -/
lemma tendsto_half_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun R => f R / 2) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [tendsto_atTop.1 hf (2 * c)] with R hR
  omega

lemma ivGeoIndex_ge {m L j : ℕ} (hj : j ∈ ivGeoIndex m L) : ivGeoJ m L / 2 ≤ j :=
  (Finset.mem_Ico.1 hj).1

/-- `J → ∞` as `L → ∞`, for `m ≥ 2`. -/
theorem tendsto_ivGeoJ {m : ℕ} (hm : 2 ≤ m) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivGeoJ m (L R)) atTop atTop := by
  have hm2 : 1 < m ^ 2 := by nlinarith
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [tendsto_atTop.1 hL (4 ^ (m ^ 2) ^ c)] with R hR
  unfold ivGeoJ
  exact Nat.le_log_of_pow_le hm2 (Nat.le_log_of_pow_le (by norm_num) hR)

/-- **Enough blocks:** `#T = J - ⌊J/2⌋ → ∞`. -/
theorem tendsto_card_ivGeoIndex {m : ℕ} (hm : 2 ≤ m) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => (ivGeoIndex m (L R)).card) atTop atTop := by
  refine tendsto_atTop_mono (fun R => ?_) (tendsto_half_atTop (tendsto_ivGeoJ hm hL))
  unfold ivGeoIndex
  rw [Nat.card_Ico]
  omega

/-- **Smallest block index → ∞**, so every chosen block is at a large scale. -/
theorem tendsto_ivGeoJ_half {m : ℕ} (hm : 2 ≤ m) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivGeoJ m (L R) / 2) atTop atTop :=
  tendsto_half_atTop (tendsto_ivGeoJ hm hL)

/-- **Uniform mixing ratio:** on every chosen block, `ρin · 4^{⌊J/2⌋} ≤ ρout`; so
`log₄ (ρout / ρin) ≥ ⌊J/2⌋ → ∞` uniformly over `T`. -/
theorem ivGeoHi_mul_le_out {m : ℕ} (hm : 2 ≤ m) {L j : ℕ} (hj : j ∈ ivGeoIndex m L) :
    ivGeoHi m j * 4 ^ (ivGeoJ m L / 2) ≤ ivGeoOut m j := by
  have hjJ := ivGeoIndex_ge hj
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ m ^ j := Nat.pow_le_pow_left hm j
  have h3 : m ^ j ≤ m ^ (2 * j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : m ^ (2 * j + 2) = m ^ (2 * j + 1) * m := by
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, pow_succ]
  have h5 : m ^ (2 * j + 1) * 2 ≤ m ^ (2 * j + 1) * m := Nat.mul_le_mul_left _ hm
  unfold ivGeoHi ivGeoOut
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The chosen blocks sit below `log₄ L`:** for `j < J`, `m^{2j+1} ≤ ⌊log₄ L⌋`. -/
theorem ivGeo_top_le_log {m : ℕ} (hm : 2 ≤ m) {L j : ℕ} (hL : 4 ≤ L) (hj : j ∈ ivGeoIndex m L) :
    m ^ (2 * j + 1) ≤ Nat.log 4 L := by
  have hjJ : j < ivGeoJ m L := (Finset.mem_Ico.1 hj).2
  have hlog : Nat.log 4 L ≠ 0 := by
    have : 1 ≤ Nat.log 4 L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hL)
    omega
  calc m ^ (2 * j + 1) ≤ m ^ (2 * ivGeoJ m L) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (m ^ 2) ^ ivGeoJ m L := by rw [← pow_mul]
    _ ≤ Nat.log 4 L := Nat.pow_log_le_self _ hlog

/-! ### Headlines on geometric blocks -/

/-- **Headline (P35-C6a, geometric wide annuli):** at `L R = ⌊R^{1/4}⌋`, for `m ≥ 2`, with the
top-half block indices `T = ivGeoIndex m L`, blocks `[m^{2j}, m^{2j+1})` of regular dyadic scales,
shells `[4^{m^{2j}}, 4^{m^{2j+1}})` and mixing radii `ρin = 4^{m^{2j+1}}`, `ρout = ρin^m`: the
wide moment ratio at a constant `0 < c₀ ≤ 1` (`η → 0`), box mixing (`δ → 0`) and block glue
(`γ → 0`) give the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_of_wideAnnuli
    {m : ℕ} (hm : 2 ≤ m) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η δ γ : ℕ → ℝ}
    (hη : ∀ R, 0 ≤ η R) (hδ : ∀ R, 0 ≤ δ R) (hγ : ∀ R, 0 ≤ γ R)
    (hηt : Tendsto η atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hγt : Tendsto γ atTop (nhds 0))
    (hmom : InfVol4WideMomentRatio (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) c₀ η)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi m j) (fun _ j => ivGeoOut m j) δ)
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
        (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_localBlockEv
    (fun R j _ => ivGeoBlock_subset _ _ _) (fun R => ivGeoBlock_disjoint (by omega) _ _)
    (tendsto_card_ivGeoIndex hm hL) (ivGeo_local (by omega) _ _) hc₀ hc₁
    (fun R => mul_nonneg hc₀.le (hη R)) hδ hγ (by simpa using hηt.const_mul c₀) hδt hγt
    (evHitDeficit_of_wideMomentRatio hc₀.le hmom) hmix hglue

/-- **Headline with the regular-source split:** as above, with the moment ratio required only
at good re-rooting points (`η → 0`, ADC Lemma 6.2's regular sources) and the weight of the other
points (`η' → 0`) paid additively. -/
theorem adc_4d_infinite_volume_block_wick_of_wideAnnuli_regularSources
    {m : ℕ} (hm : 2 ≤ m) {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' δ γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hδ : ∀ R, 0 ≤ δ R)
    (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0)) (hη't : Tendsto η' atTop (nhds 0))
    (hδt : Tendsto δ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R))) Good η')
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi m j) (fun _ j => ivGeoOut m j) δ)
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
        (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_wideAnnuli
    hm hc₀ hc₁ (fun R => add_nonneg (hη R) (hη' R)) hδ hγ (by simpa using hηt.add hη't) hδt
    hγt (wideMomentRatio_of_on_of_bad hon hbad) hmix hglue

end InfiniteVolume

end Triviality
end Ising
end StatMech
