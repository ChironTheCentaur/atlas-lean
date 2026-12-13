/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRandomCurrentMixing

/-!
# Emergent tree intersection: sparse scales, hit bound and outer mixing (P35-C3)

PR #104 (`ADCRandomCurrentMixing`) reduced the 4D critical Wick limit to the named Prop
`InfVol4ScaleMixingHit L c₀ η` with `η → 0`: for **every** regular `4`-adic scale
`k ∈ ivScaleSet (L R)`, the deficit of the hit event `E_k = {A_k(u) meets C₁ ∩ C₂}`, conditioned
on the hit pattern of **all** larger regular annuli around `u`, sums over `u` to at most
`η R · Z[#(C₁ ∩ C₂)]`.

## Form check (rung 1)

The outer pattern for scale `k` contains the annulus `A_{k+1}(u)`, whose radii are `4` times
those of `A_k(u)`. A random-current mixing estimate (Aizenman–Duminil-Copin 2021, Thm 6.4,
`d ≥ 4`: events depending on the currents inside `Λ_n` and outside `Λ_N`) has an error that is
small only when `N / n` is large; at the fixed ratio `4` it is a fixed constant, and at
criticality it does not improve with the scale. So a mixing argument cannot give `η → 0` in
#104's form: ADC run their multi-scale argument on a **sparse** subfamily of scales, with large
gaps between consecutive chosen scales.

This file re-specifies the target on an arbitrary subfamily `S R ⊆ ivScaleSet (L R)` and splits it
into the two inputs ADC actually supply.

## Proved without hypotheses

* `condHitDeficit_le_coarse` (any `Ω`, summable `w ≥ 0`): conditioning on fewer outer scales
  never increases the deficit, `D^S_k ≤ D^I_k` for `S ⊆ I`. Hence #104's Prop implies the sparse
  one for **every** `S ⊆ ivScaleSet`, with the same `η` (`sparseScaleMixingHit_of_scaleMixingHit`):
  the sparse Prop is a weaker, better target.
* `condHitDeficit_le_hit_add_mixing` (any `Ω`, summable `w ≥ 0`): with `p = Z[E_k] / Z[1]`,
  `D_k ≤ (c₀ Z[1] - Z[E_k])⁺ + Σ_T |Z[E_k, T] - p Z[T]|`.
  The first term is an unconditional single-annulus hit deficit; the second is the total mixing
  defect between `E_k` and the outer hit pattern.
* `fourCurrentReRootedFewSum_anti` (finite graphs): counting hits on fewer scales only enlarges
  `{N_u < M}`.

## Named Props

* `InfVol4SparseScaleMixingHit L S c₀ η`: #104's Prop with `ivScaleSet (L R)` replaced by `S R`.
* `InfVol4AnnulusHitDeficit L S c₀ η₁`: for every `k ∈ S R`,
  `Σ_u (c₀ Z_u[1] - Z_u[A_k(u) meets C₁ ∩ C₂])⁺ ≤ η₁ R · Z[#(C₁ ∩ C₂)]` (ADC's intersection
  property for one annulus centred at the intersection point; `η₁ ≡ c₀` is proved).
* `InfVol4AnnulusOuterMixing L S η₂`: for every `k ∈ S R`, the summed mixing defect between
  `E_k` and the hit pattern of the chosen scales above `k` is at most `η₂ R · Z[#(C₁ ∩ C₂)]`
  (ADC's mixing property, applied across the gap between consecutive chosen scales).

## Headlines

* `sparseScaleMixingHit_of_hitDeficit_of_outerMixing`: the two inputs give the sparse Prop with
  `η = η₁ + η₂`.
* `exists_reRootedClustering_of_sparseScaleMixingHit`: for `S R ⊆ ivScaleSet (L R)` with
  `#(S R) → ∞`, `0 < c₀ ≤ 1`, `η ≥ 0`, `η → 0`, the re-rooted clustering Prop of #71 holds with
  `M → ∞`, `ε → 0`.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_hitDeficit_of_outerMixing`: at
  `L R = ⌊R^{1/4}⌋`, a scale family with `#(S R) → ∞` plus the two named inputs with
  `η₁, η₂ → 0` give the 4D block-spin Wick limit and `m₂ → ∞`.

What stays open: proving the two named inputs (and choosing `S` with large gaps and
`#(S R) → ∞`), i.e. ADC §§5–6. The events `{A_k(u) meets C₁ ∩ C₂}` are not measurable with
respect to the currents inside or outside one box, which is where ADC's work lies.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §§5–6 (Thm 6.4).
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Abstract deficit bounds -/

section Abstract

variable {Ω : Type*}

open Classical in
/-- **Outer mixing defect at scale `k`:**
`Σ_{T ⊆ {j ∈ I : k < j}} |Z[E_k, hits above k = T] - (Z[E_k] / Z[1]) Z[hits above k = T]|`. -/
noncomputable def outerMixingDefect (w : Ω → ℝ) (E : ℕ → Ω → Prop) (I : Finset ℕ) (k : ℕ) :
    ℝ :=
  ∑ T ∈ (I.filter (k < ·)).powerset,
    |wInt w (fun ω => if E k ω ∧ hitPattern E (I.filter (k < ·)) ω = T then 1 else 0) -
      wInt w (fun ω => if E k ω then 1 else 0) / wInt w (fun _ => 1) *
        wInt w (fun ω => if hitPattern E (I.filter (k < ·)) ω = T then 1 else 0)|

lemma outerMixingDefect_nonneg (w : Ω → ℝ) (E : ℕ → Ω → Prop) (I : Finset ℕ) (k : ℕ) :
    0 ≤ outerMixingDefect w E I k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

open Classical in
/-- The hit patterns on a finite set partition the total weight. -/
lemma sum_wInt_hitPattern_eq {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) (s : Finset ℕ) (f : Ω → ℝ) (hf : ∀ ω, |f ω| ≤ 1) :
    ∑ T ∈ s.powerset, wInt w (fun ω => if hitPattern E s ω = T then f ω else 0) =
      wInt w f := by
  have hsum : ∀ T ∈ s.powerset,
      Summable fun ω => w ω * (if hitPattern E s ω = T then f ω else 0) := fun T _ =>
    summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by
      split_ifs
      · exact hf ω
      · simp
  rw [← wInt_finsetSum _ _ hsum]
  congr 1
  funext ω
  rw [Finset.sum_ite_eq s.powerset (hitPattern E s ω)]
  rw [ite_eq_left (hitPattern_mem_powerset E s ω)]

open Classical in
/-- **Hit bound plus mixing.** With `p = Z[E_k] / Z[1]`:
`D_k ≤ (c₀ Z[1] - Z[E_k])⁺ + Σ_T |Z[E_k, T] - p Z[T]|`. -/
theorem condHitDeficit_le_hit_add_mixing {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) (I : Finset ℕ) (c₀ : ℝ) (k : ℕ) :
    condHitDeficit w E I c₀ k ≤
      max 0 (c₀ * wInt w (fun _ => 1) - wInt w (fun ω => if E k ω then 1 else 0)) +
        outerMixingDefect w E I k := by
  set s := I.filter (k < ·)
  set Z1 := wInt w (fun _ => 1)
  set ZE := wInt w (fun ω => if E k ω then 1 else 0)
  set p := ZE / Z1
  set ZT := fun T : Finset ℕ => wInt w (fun ω => if hitPattern E s ω = T then 1 else 0)
  set ZET := fun T : Finset ℕ =>
    wInt w (fun ω => if E k ω ∧ hitPattern E s ω = T then 1 else 0)
  have hZT0 : ∀ T, 0 ≤ ZT T := fun T => wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num
  have hZ10 : 0 ≤ Z1 := wInt_nonneg hw0 fun _ => zero_le_one
  have hZE0 : 0 ≤ ZE := wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num
  have hpart : ∑ T ∈ s.powerset, ZT T = Z1 := by
    have := sum_wInt_hitPattern_eq hw hw0 E s (fun _ => 1) fun _ => by norm_num
    simpa [ZT, Z1] using this
  -- termwise bound
  have hterm : ∀ T, max 0 (c₀ * ZT T - ZET T) ≤
      max 0 (c₀ - p) * ZT T + |ZET T - p * ZT T| := by
    intro T
    have h1 : (c₀ - p) * ZT T ≤ max 0 (c₀ - p) * ZT T :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hZT0 T)
    have h2 : -(ZET T - p * ZT T) ≤ |ZET T - p * ZT T| := neg_le_abs _
    have h3 : 0 ≤ max 0 (c₀ - p) * ZT T := mul_nonneg (le_max_left _ _) (hZT0 T)
    refine max_le (by positivity) ?_
    nlinarith
  have hmain : condHitDeficit w E I c₀ k ≤
      max 0 (c₀ - p) * Z1 + outerMixingDefect w E I k := by
    unfold condHitDeficit outerMixingDefect
    calc ∑ T ∈ s.powerset, max 0 (c₀ * ZT T - ZET T)
        ≤ ∑ T ∈ s.powerset, (max 0 (c₀ - p) * ZT T + |ZET T - p * ZT T|) :=
          Finset.sum_le_sum fun T _ => hterm T
      _ = max 0 (c₀ - p) * Z1 + ∑ T ∈ s.powerset, |ZET T - p * ZT T| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpart]
  refine hmain.trans (add_le_add ?_ le_rfl)
  rcases hZ10.lt_or_eq with hpos | hzero
  · rw [max_mul_of_nonneg _ _ hpos.le, zero_mul]
    refine max_le_max le_rfl (le_of_eq ?_)
    simp only [p]
    field_simp
  · rw [← hzero, mul_zero]
    exact le_max_left _ _

open Classical in
lemma hitPattern_filter_mem {E : ℕ → Ω → Prop} {s i : Finset ℕ} (hsi : s ⊆ i) (ω : Ω) :
    (hitPattern E i ω).filter (· ∈ s) = hitPattern E s ω := by
  unfold hitPattern
  ext j
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, h⟩, hj⟩
    exact ⟨hj, h⟩
  · rintro ⟨hj, h⟩
    exact ⟨⟨hsi hj, h⟩, hj⟩

open Classical in
/-- **Coarsening:** conditioning on the hit pattern of fewer outer scales does not increase the
deficit. For `S ⊆ I`, `D^S_k ≤ D^I_k`. -/
theorem condHitDeficit_le_coarse {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {S I : Finset ℕ} (hSI : S ⊆ I) (c₀ : ℝ) (k : ℕ) :
    condHitDeficit w E S c₀ k ≤ condHitDeficit w E I c₀ k := by
  set s := S.filter (k < ·)
  set i := I.filter (k < ·)
  have hsi : s ⊆ i := Finset.filter_subset_filter _ hSI
  have hpat : ∀ ω, (hitPattern E i ω).filter (· ∈ s) = hitPattern E s ω :=
    hitPattern_filter_mem hsi
  -- the summand of the deficit, as a function of the event indicator
  set f : Finset ℕ → ℝ := fun T =>
    c₀ * wInt w (fun ω => if hitPattern E i ω = T then 1 else 0) -
      wInt w (fun ω => if E k ω ∧ hitPattern E i ω = T then 1 else 0)
  have hfib : ∀ T' : Finset ℕ,
      c₀ * wInt w (fun ω => if hitPattern E s ω = T' then 1 else 0) -
          wInt w (fun ω => if E k ω ∧ hitPattern E s ω = T' then 1 else 0) =
        ∑ T ∈ i.powerset.filter (fun T => T.filter (· ∈ s) = T'), f T := by
    intro T'
    have hind : ∀ g : Ω → ℝ, (∀ ω, |g ω| ≤ 1) →
        wInt w (fun ω => if hitPattern E s ω = T' then g ω else 0) =
          ∑ T ∈ i.powerset.filter (fun T => T.filter (· ∈ s) = T'),
            wInt w (fun ω => if hitPattern E i ω = T then g ω else 0) := by
      intro g hg
      have hsum : ∀ T ∈ i.powerset.filter (fun T => T.filter (· ∈ s) = T'),
          Summable fun ω => w ω * (if hitPattern E i ω = T then g ω else 0) := fun T _ =>
        summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by
          split_ifs
          · exact hg ω
          · simp
      rw [← wInt_finsetSum _ _ hsum]
      congr 1
      funext ω
      rw [Finset.sum_ite_eq]
      have hmem : hitPattern E i ω ∈ i.powerset := hitPattern_mem_powerset E i ω
      by_cases h : hitPattern E s ω = T'
      · rw [ite_eq_left h, ite_eq_left]
        exact Finset.mem_filter.2 ⟨hmem, by rw [hpat ω, h]⟩
      · rw [ite_eq_right h, ite_eq_right]
        rintro hm
        exact h (by rw [← hpat ω]; exact (Finset.mem_filter.1 hm).2)
    have h1 := hind (fun _ => 1) fun _ => by norm_num
    have h2 := hind (fun ω => if E k ω then 1 else 0) fun ω => by split_ifs <;> norm_num
    have e1 : (fun ω => if hitPattern E s ω = T' then (1 : ℝ) else 0) =
        fun ω => if hitPattern E s ω = T' then (fun _ => (1 : ℝ)) ω else 0 := rfl
    have e2 : (fun ω => if E k ω ∧ hitPattern E s ω = T' then (1 : ℝ) else 0) =
        fun ω => if hitPattern E s ω = T' then (if E k ω then (1 : ℝ) else 0) else 0 := by
      funext ω; by_cases a : E k ω <;> by_cases b : hitPattern E s ω = T' <;> simp [a, b]
    have e3 : ∀ T : Finset ℕ,
        (fun ω => if E k ω ∧ hitPattern E i ω = T then (1 : ℝ) else 0) =
          fun ω => if hitPattern E i ω = T then (if E k ω then (1 : ℝ) else 0) else 0 := by
      intro T
      funext ω; by_cases a : E k ω <;> by_cases b : hitPattern E i ω = T <;> simp [a, b]
    rw [e1, e2, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [f, e3]
  unfold condHitDeficit
  calc ∑ T' ∈ s.powerset, max 0 (c₀ * wInt w (fun ω => if hitPattern E s ω = T' then 1 else 0) -
          wInt w (fun ω => if E k ω ∧ hitPattern E s ω = T' then 1 else 0))
      = ∑ T' ∈ s.powerset,
          max 0 (∑ T ∈ i.powerset.filter (fun T => T.filter (· ∈ s) = T'), f T) := by
        refine Finset.sum_congr rfl fun T' _ => ?_
        rw [hfib T']
    _ ≤ ∑ T' ∈ s.powerset,
          ∑ T ∈ i.powerset.filter (fun T => T.filter (· ∈ s) = T'), max 0 (f T) := by
        refine Finset.sum_le_sum fun T' _ => max_le ?_ ?_
        · exact Finset.sum_nonneg fun _ _ => le_max_left _ _
        · exact Finset.sum_le_sum fun _ _ => le_max_right _ _
    _ = ∑ T ∈ i.powerset, max 0 (f T) := by
        have hmaps : ∀ T ∈ i.powerset, T.filter (· ∈ s) ∈ s.powerset := by
          intro T _
          rw [Finset.mem_powerset]
          intro j hj
          exact (Finset.mem_filter.1 hj).2
        exact Finset.sum_fiberwise_of_maps_to (s := i.powerset) (t := s.powerset)
          (g := fun T => T.filter (· ∈ s)) hmaps (fun T => max 0 (f T))

end Abstract

/-! ## B. Finite graphs: fewer scales, larger few-hit event -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
open Classical in
/-- Counting hits on a subfamily of scales gives fewer hits. -/
lemma reRootedHitCount_mono {ι : Type*} {S I : Finset ι} (hSI : S ⊆ I) (A : V → ι → Finset V)
    (m₁ m₂ : Current V) (x₁ x₃ u : V) :
    reRootedHitCount G S A m₁ m₂ x₁ x₃ u ≤ reRootedHitCount G I A m₁ m₂ x₁ x₃ u := by
  unfold reRootedHitCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ hSI)

open Classical in
/-- **Antitonicity:** `Z[u ∈ C₁ ∩ C₂, N^I_u < M] ≤ Z[u ∈ C₁ ∩ C₂, N^S_u < M]` for `S ⊆ I`. -/
theorem fourCurrentReRootedFewSum_anti {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) {S I : Finset ℕ}
    (hSI : S ⊆ I) (A : V → ℕ → Finset V) (M : ℝ) (x₁ x₃ u : V) :
    fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u ≤
      fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ S A M x₁ x₃ u := by
  rw [fourCurrentReRootedFewSum_eq_wInt, fourCurrentReRootedFewSum_eq_wInt]
  have hw := summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u
  have hw0 := reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u
  refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun q => abs_ite_one_zero_le _)
    (summable_mul_of_abs_le hw hw0 fun q => abs_ite_one_zero_le _) fun q => ?_
  have hle : ((hitPattern (fun k q => reRootedHit G A x₁ x₃ u k q) S q).card : ℝ) ≤
      (hitPattern (fun k q => reRootedHit G A x₁ x₃ u k q) I q).card := by
    rw [card_hitPattern_reRootedHit, card_hitPattern_reRootedHit]
    exact_mod_cast reRootedHitCount_mono G hSI A _ _ x₁ x₃ u
  by_cases h : ((hitPattern (fun k q => reRootedHit G A x₁ x₃ u k q) I q).card : ℝ) < M
  · rw [ite_eq_left h, ite_eq_left (lt_of_le_of_lt hle h)]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end FiniteGraph

/-! ## C. Infinite volume: sparse-scale Props and the reduction -/

section InfiniteVolume

/-- **Named Prop (P35-C3): sparse-scale hitting with a summed mixing deficit.** #104's
`InfVol4ScaleMixingHit` with the regular scales `ivScaleSet (L R)` replaced by a chosen
subfamily `S R` (both as the scales `k` and as the outer scales conditioned on). -/
def InfVol4SparseScaleMixingHit (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (c₀ : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          condHitDeficit
            (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
              (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
            (fun k q => reRootedHit (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q)
            (S R) c₀ k ≤
        η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

open Classical in
/-- **Named Prop (P35-C3a): single-annulus hit deficit around the intersection point.**
Eventually in `R`, for every `L R`-separated quadruple in `B_{2R}`, eventually in `n`, in `B_n`
at `β_c(4)`, for every chosen scale `k ∈ S R`:
`Σ_u (c₀ Z_u[1] - Z_u[A_k(u) meets C₁ ∩ C₂])⁺ ≤ η R · Z[#(C₁ ∩ C₂)]`,
where `Z_u` is the four-current weight restricted to `{u ∈ C₁ ∩ C₂}`. No conditioning. -/
def InfVol4AnnulusHitDeficit (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (c₀ : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          max 0 (c₀ * wInt
              (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
                (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
                (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
                ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u) (fun _ => 1) -
            wInt
              (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
                (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
                (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
                ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
              (fun q => if reRootedHit (graphS 4 (boxFinset 4 n))
                  (fun u k => ivAnnulus n u.1 k) ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q then 1 else 0)) ≤
        η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- **Named Prop (P35-C3b): outer mixing for the hit events.** Eventually in `R`, for every
`L R`-separated quadruple in `B_{2R}`, eventually in `n`, in `B_n` at `β_c(4)`, for every chosen
scale `k ∈ S R`, the summed mixing defect between `{A_k(u) meets C₁ ∩ C₂}` and the hit pattern of
the chosen scales above `k` is at most `η R · Z[#(C₁ ∩ C₂)]`. -/
def InfVol4AnnulusOuterMixing (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          outerMixingDefect
            (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
              (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
            (fun k q => reRootedHit (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q)
            (S R) k ≤
        η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- `S = ivScaleSet` recovers #104's Prop exactly. -/
theorem sparseScaleMixingHit_ivScaleSet_iff {L : ℕ → ℕ} {c₀ : ℝ} {η : ℕ → ℝ} :
    InfVol4SparseScaleMixingHit L (fun R => ivScaleSet (L R)) c₀ η ↔
      InfVol4ScaleMixingHit L c₀ η :=
  Iff.rfl

/-- **The sparse Prop is weaker:** #104's Prop gives it for every subfamily
`S R ⊆ ivScaleSet (L R)`, with the same `c₀` and `η`. -/
theorem sparseScaleMixingHit_of_scaleMixingHit {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (hS : ∀ R, S R ⊆ ivScaleSet (L R)) {c₀ : ℝ} {η : ℕ → ℝ}
    (h : InfVol4ScaleMixingHit L c₀ η) : InfVol4SparseScaleMixingHit L S c₀ η := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine le_trans (Finset.sum_le_sum fun u _ => condHitDeficit_le_coarse
    (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ (hS R) c₀ k)
    (hn h₁ h₂ h₃ h₄ k (hS R hk))

/-- **Sanity:** for `c₀ ≥ 0` the hit deficit holds with `η ≡ c₀`; its content is `η → 0`. -/
theorem annulusHitDeficit_self (L : ℕ → ℕ) (S : ℕ → Finset ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    InfVol4AnnulusHitDeficit L S c₀ fun _ => c₀ := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hb : ∀ u, max 0 (c₀ * wInt (reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
        (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
        ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u) (fun _ => 1) -
      wInt (reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
        (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
        ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
        (fun q => if reRootedHit G (fun u k => ivAnnulus n u.1 k) ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q
          then 1 else 0)) ≤
      c₀ * wInt (reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
        (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
        ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u) (fun _ => 1) := by
    intro u
    have hw0 := reRootedWeight_nonneg G betaC_four_pos.le hJ
      (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
      ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u
    have h1 := wInt_nonneg hw0 (f := fun _ => (1 : ℝ)) fun _ => zero_le_one
    have h2 := wInt_nonneg hw0
      (f := fun q => if reRootedHit G (fun u k => ivAnnulus n u.1 k) ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q
        then (1 : ℝ) else 0) fun q => by split_ifs <;> norm_num
    exact max_le (mul_nonneg hc₀ h1) (by linarith)
  refine (Finset.sum_le_sum fun u _ => hb u).trans ?_
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _) hc₀

/-- **Split (P35-C3a + P35-C3b ⇒ sparse Prop):** the single-annulus hit deficit with `η₁` and
the outer mixing with `η₂` give the sparse-scale mixing-hit Prop with `η₁ + η₂`. -/
theorem sparseScaleMixingHit_of_hitDeficit_of_outerMixing {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {c₀ : ℝ} {η₁ η₂ : ℕ → ℝ} (h₁ : InfVol4AnnulusHitDeficit L S c₀ η₁)
    (h₂ : InfVol4AnnulusOuterMixing L S η₂) :
    InfVol4SparseScaleMixingHit L S c₀ fun R => η₁ R + η₂ R := by
  classical
  filter_upwards [h₁, h₂] with R hR₁ hR₂ x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR₁ x₁ x₂ x₃ x₄ hsep, hR₂ x₁ x₂ x₃ x₄ hsep] with n hn₁ hn₂ g₁ g₂ g₃ g₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have a := hn₁ g₁ g₂ g₃ g₄ k hk
  have b := hn₂ g₁ g₂ g₃ g₄ k hk
  rw [add_mul]
  refine le_trans (Finset.sum_le_sum fun u _ => condHitDeficit_le_hit_add_mixing
    (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ (S R) c₀ k) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add a b

/-- **Reduction:** for `S R ⊆ ivScaleSet (L R)`, `c₀ ≤ 1`, `t ≥ 0` and any `M`, the sparse Prop
gives the re-rooted clustering Prop with
`ε R = e^{t M R} (ρ^{#(S R)} + a η R Σ_{i < #(S R)} ρ^i)`, `a = 1 - e^{-t}`, `ρ = 1 - c₀ a`. -/
theorem infVol4ReRootedClustering_of_sparseScaleMixingHit {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (hS : ∀ R, S R ⊆ ivScaleSet (L R)) {c₀ t : ℝ} {η : ℕ → ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t)
    (M : ℕ → ℝ) (h : InfVol4SparseScaleMixingHit L S c₀ η) :
    InfVol4ReRootedClustering L M fun R =>
      Real.exp (t * M R) * ((1 - c₀ * (1 - Real.exp (-t))) ^ (S R).card +
        (1 - Real.exp (-t)) * η R *
          ∑ i ∈ Finset.range (S R).card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine le_trans (Finset.sum_le_sum fun u _ => fourCurrentReRootedFewSum_anti G
    betaC_four_pos.le hJ _ _ _ _ (hS R) _ (M R) _ _ u) ?_
  exact sum_fourCurrentReRootedFewSum_le_mixing _ betaC_four_pos.le hJ _ _ _ _ _ _ _ _ hc₀ ht
    (hn h₁ h₂ h₃ h₄) (M R)

/-- **Reduction with a vanishing error:** for `S R ⊆ ivScaleSet (L R)` with `#(S R) → ∞`,
`0 < c₀ ≤ 1`, `η ≥ 0`, `η → 0`, there are `M > 0` with `M → ∞` and `ε ≥ 0` with `ε → 0` such
that `InfVol4ReRootedClustering L M ε`. -/
theorem exists_reRootedClustering_of_sparseScaleMixingHit {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (hS : ∀ R, S R ⊆ ivScaleSet (L R)) (hSt : Tendsto (fun R => (S R).card) atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R)
    (hηt : Tendsto η atTop (nhds 0)) (h : InfVol4SparseScaleMixingHit L S c₀ η) :
    ∃ M ε : ℕ → ℝ, (∀ R, 0 < M R) ∧ Tendsto M atTop atTop ∧ (∀ R, 0 ≤ ε R) ∧
      Tendsto ε atTop (nhds 0) ∧ InfVol4ReRootedClustering L M ε := by
  set ρ := 1 - c₀ * (1 - Real.exp (-1)) with hρ
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hρ0 : 0 < ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  set f : ℕ → ℝ := fun R => ρ ^ (S R).card + η R / c₀ with hf
  have hf0 : ∀ R, 0 < f R := fun R => by
    have := hη R
    have : 0 ≤ η R / c₀ := div_nonneg this hc₀.le
    have := pow_pos hρ0 (S R).card
    simp only [hf]; linarith
  have hft : Tendsto f atTop (nhds 0) := by
    have h1 : Tendsto (fun R => ρ ^ (S R).card) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hSt
    have h2 : Tendsto (fun R => η R / c₀) atTop (nhds 0) := by
      simpa using hηt.div_const c₀
    simpa [hf] using h1.add h2
  set g : ℕ → ℝ := fun R => Real.sqrt (f R) with hg
  have hg0 : ∀ R, 0 < g R := fun R => Real.sqrt_pos.2 (hf0 R)
  have hgsq : ∀ R, g R ^ 2 = f R := fun R => Real.sq_sqrt (hf0 R).le
  have hgt : Tendsto g atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hft
    rw [Real.sqrt_zero] at this
    exact this
  set M : ℕ → ℝ := fun R => max 1 (Real.log (g R)⁻¹) with hM
  refine ⟨M, fun R => Real.exp (1 * M R) * (ρ ^ (S R).card +
      (1 - Real.exp (-1)) * η R * ∑ i ∈ Finset.range (S R).card, ρ ^ i),
    fun R => lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun R => ?_, ?_,
    infVol4ReRootedClustering_of_sparseScaleMixingHit hS hc₁ zero_le_one M h⟩
  · have hg' : Tendsto g atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, Eventually.of_forall hg0⟩
    have hlog : Tendsto (fun R => Real.log (g R)⁻¹) atTop atTop :=
      Real.tendsto_log_atTop.comp hg'.inv_tendsto_nhdsGT_zero
    exact tendsto_atTop_mono (fun R => le_max_right _ _) hlog
  · have := hη R
    have ha : 0 ≤ 1 - Real.exp (-1) := by linarith
    positivity
  · have hup : Tendsto (fun R => Real.exp 1 * f R + g R) atTop (nhds 0) := by
      simpa using (hft.const_mul (Real.exp 1)).add hgt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun R => ?_) fun R => ?_
    · have := hη R
      have ha : 0 ≤ 1 - Real.exp (-1) := by linarith
      positivity
    · calc _ ≤ Real.exp (M R) * f R := mixingError_le hc₀ hc₁ (hη R) _
        _ = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [hgsq]
        _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
        _ = Real.exp 1 * f R + g R := by rw [hgsq]

/-- **Headline (sparse scales):** at `L R = ⌊R^{1/4}⌋`, for a scale family
`S R ⊆ ivScaleSet (L R)` with `#(S R) → ∞`, the sparse Prop with `0 < c₀ ≤ 1`, `η ≥ 0`,
`η → 0` gives the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_sparseScaleMixingHit
    {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hSt : Tendsto (fun R => (S R).card) atTop atTop) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hηt : Tendsto η atTop (nhds 0))
    (h : InfVol4SparseScaleMixingHit (fun R => Nat.sqrt (Nat.sqrt R)) S c₀ η) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨M, ε, hM, hMt, hε, hεt, hcl⟩ :=
    exists_reRootedClustering_of_sparseScaleMixingHit hS hSt hc₀ hc₁ hη hηt h
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted hM hε hMt hεt hcl

/-- **Headline (P35-C3a + P35-C3b):** at `L R = ⌊R^{1/4}⌋`, for a scale family
`S R ⊆ ivScaleSet (L R)` with `#(S R) → ∞`, the single-annulus hit deficit (`η₁ → 0`) and the
outer mixing (`η₂ → 0`) with `0 < c₀ ≤ 1` give the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_hitDeficit_of_outerMixing
    {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hSt : Tendsto (fun R => (S R).card) atTop atTop) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η₁ η₂ : ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R) (hη₂ : ∀ R, 0 ≤ η₂ R)
    (hη₁t : Tendsto η₁ atTop (nhds 0)) (hη₂t : Tendsto η₂ atTop (nhds 0))
    (hhit : InfVol4AnnulusHitDeficit (fun R => Nat.sqrt (Nat.sqrt R)) S c₀ η₁)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R)) S η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_sparseScaleMixingHit hS hSt hc₀ hc₁
    (fun R => add_nonneg (hη₁ R) (hη₂ R)) (by simpa using hη₁t.add hη₂t)
    (sparseScaleMixingHit_of_hitDeficit_of_outerMixing hhit hmix)

end InfiniteVolume

end Triviality
end Ising
end StatMech
