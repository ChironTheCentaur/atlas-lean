/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCEmergentTreeIntersection

/-!
# Outer mixing for the annulus hit events: box-measurable reduction and sparse scales (P35-C3b)

PR #108 (`ADCEmergentTreeIntersection`) reduced the 4D critical Wick limit to two named Props on a
chosen subfamily `S R ⊆ ivScaleSet (L R)` with `#(S R) → ∞`. This file treats the second one,
`InfVol4AnnulusOuterMixing L S η₂`: for every chosen scale `k`, the summed mixing defect
`Σ_u Σ_T |Z_u[E_k, T] - p Z_u[T]|` between the hit event `E_k = {A_k(u) meets C₁ ∩ C₂}` and the
hit pattern `T` of the chosen scales above `k` is at most `η₂ R · Z[#(C₁ ∩ C₂)]`.

The random-current mixing theorem (Aizenman–Duminil-Copin 2021, Thm 6.4) is a statement about
events measurable with respect to the currents **inside** a box `Λ_n` and **outside** a box `Λ_N`,
with an error that vanishes as `N / n → ∞`. The hit events are not of that form (connection to the
sources `x₁, x₃` can run anywhere). So the reduction has two named inputs:

* a **box mixing** bound for the re-rooted weight (the Thm 6.4 shape, with `u` as the inner source
  after switching), uniform over *all* inner/outer events, summed over `u`;
* a **localization** bound: `E_k` is close, in symmetric-difference weight, to an event of the
  currents inside the ball of radius `ρ_in` around `u`, and every `E_j` (`j ∈ S R`, `j > k`) is
  close to an event of the currents outside the ball of radius `ρ_out`.

## Proved without hypotheses

* `patternMixing_le` (any `Ω`, summable `w ≥ 0`): when the outer pattern is a function of the
  outer data, the pattern-summed defect is at most the sum of two single inner/outer defects (the
  patterns with nonnegative defect unite into one outer event, the rest into another). No `2^{#S}`
  loss.
* `outerMixingDefect_le_of_local`: for any inner/outer data maps `ι, o`,
  `outerMixingDefect ≤ |d(B₁)| + |d(B₂)| + 3a + 4b` for two outer events `B₁, B₂`, where `a` is the
  symmetric-difference weight of `E_k` against its inner approximant and `b` the summed
  symmetric-difference weights of the outer `E_j` against their outer approximants.
* Sparse scales: `sparseScales g I` (every `g`-th element of `I` by rank) has
  `#I ≤ g · #(sparseScales g I)` and any two chosen scales differ by at least `g`; with
  `g = ⌊√(ivScaleCount L)⌋` both `#(S R)` and the gap tend to infinity when `L R → ∞`.

## Named Props

* `InfVol4ReRootedBoxMixing L S ρin ρout δ`: for every chosen `k`, every family of inner events (of
  the currents on edges inside the sup-ball `B(u, ρin R k)`) and outer events (edges outside
  `B(u, ρout R k)`), `Σ_u |Z_u[A ∩ B] - Z_u[A] Z_u[B] / Z_u[1]| ≤ δ R · Z[#(C₁ ∩ C₂)]`.
  `δ ≡ 1` is proved (`reRootedBoxMixing_one`), so the content is `δ → 0`.
* `InfVol4HitLocalization L S ρin ρout a b`: the hit events are close to inner/outer events in that
  sense. `a ≡ 1` with `b ≡ #(S R)` is proved (`hitLocalization_trivial`).

## Headlines

* `annulusOuterMixing_of_boxMixing_of_localization`: the two named inputs give
  `InfVol4AnnulusOuterMixing L S (2δ + 3a + 4b)`.
* `adc_4d_..._of_hitDeficit_of_boxMixing_of_localization`: at `L R = ⌊R^{1/4}⌋` with the concrete
  sparse family `ivSparseScaleSet`, #108's hit deficit (`η₁ → 0`) plus box mixing (`δ → 0`) and
  localization (`a, b → 0`) give the 4D block-spin Wick limit and `m₂ → ∞`.

## What stays open

`δ → 0` is Thm 6.4 transported to the re-rooted weight through the switching lemma, at radius
ratio `ρout / ρin = 4^{g - 1} → ∞` (with the concrete choice `ρin = 4^{k+1}`, `ρout = 4^{k+g}`).
`a, b → 0` is the core of ADC §6: the hit events must be replaced by annulus-local events (ADC work
with clusters restricted to annuli). Whether the *global* hit events of #103–#108 are close to local
ones in this summed sense is not settled here; if not, the next step is to re-spec `E_k` itself as
an annulus-local event (the Chernoff and split steps of #103–#108 are event-agnostic).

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

/-! ## A. Abstract: pattern mixing from single-event mixing and approximation -/

section Abstract

variable {Ω α β : Type*}

open Classical in
/-- Symmetric-difference weight `Z[P Δ Q]`. -/
noncomputable def wSymmDiff (w : Ω → ℝ) (P Q : Ω → Prop) : ℝ :=
  wInt w (fun ω => if (P ω ↔ Q ω) then 0 else 1)

lemma wSymmDiff_nonneg {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (P Q : Ω → Prop) :
    0 ≤ wSymmDiff w P Q :=
  wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num

lemma wInt_sub_eq {w : Ω → ℝ} {f g : Ω → ℝ} (hf : Summable fun ω => w ω * f ω)
    (hg : Summable fun ω => w ω * g ω) :
    wInt w (fun ω => f ω - g ω) = wInt w f - wInt w g := by
  unfold wInt
  simp_rw [mul_sub]
  exact Summable.tsum_sub hf hg

lemma abs_wInt_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) {f : Ω → ℝ} {C : ℝ}
    (hf : ∀ ω, |f ω| ≤ C) : |wInt w f| ≤ wInt w (fun ω => |f ω|) := by
  unfold wInt
  have h1 : Summable fun ω => w ω * f ω := summable_mul_of_abs_le hw hw0 hf
  have h2 : Summable fun ω => w ω * |f ω| :=
    summable_mul_of_abs_le hw hw0 (C := C) fun ω => by rw [abs_abs]; exact hf ω
  have : (fun ω => w ω * |f ω|) = fun ω => ‖w ω * f ω‖ := by
    funext ω; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 ω)]
  rw [this] at h2 ⊢
  simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h2

lemma abs_wInt_sub_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) {f g : Ω → ℝ}
    {C D : ℝ} (hf : ∀ ω, |f ω| ≤ C) (hg : ∀ ω, |g ω| ≤ D) :
    |wInt w f - wInt w g| ≤ wInt w (fun ω => |f ω - g ω|) := by
  rw [← wInt_sub_eq (summable_mul_of_abs_le hw hw0 hf) (summable_mul_of_abs_le hw hw0 hg)]
  exact abs_wInt_le hw hw0 (C := C + D) fun ω =>
    (abs_sub _ _).trans (add_le_add (hf ω) (hg ω))

open Classical in
/-- Summing a pattern-indexed integrand over a family `Ps` of patterns. -/
lemma sum_wInt_pattern_mem {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (F : ℕ → Ω → Prop) (s : Finset ℕ) (Ps : Finset (Finset ℕ)) (f : Ω → ℝ)
    (hf : ∀ ω, |f ω| ≤ 1) :
    ∑ T ∈ Ps, wInt w (fun ω => if hitPattern F s ω = T then f ω else 0) =
      wInt w (fun ω => if hitPattern F s ω ∈ Ps then f ω else 0) := by
  have hsum : ∀ T ∈ Ps, Summable fun ω => w ω * (if hitPattern F s ω = T then f ω else 0) :=
    fun T _ => summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by
      split_ifs
      · exact hf ω
      · simp
  rw [← wInt_finsetSum _ _ hsum]
  congr 1
  funext ω
  exact Finset.sum_ite_eq Ps (hitPattern F s ω) _

/-- `Σ_T |x_T| = Σ_{x_T ≥ 0} x_T - Σ_{x_T < 0} x_T`. -/
lemma sum_abs_eq_pos_sub_neg {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ T ∈ s, |x T| = ∑ T ∈ s.filter (fun T => 0 ≤ x T), x T -
      ∑ T ∈ s.filter (fun T => ¬ 0 ≤ x T), x T := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun T => 0 ≤ x T) fun T => |x T|]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun T hT => abs_of_nonneg (Finset.mem_filter.1 hT).2
  · exact Finset.sum_congr rfl fun T hT => abs_of_neg (not_le.1 (Finset.mem_filter.1 hT).2)

open Classical in
/-- The single inner/outer defect `Z[ι ∈ A, o ∈ B] - (Z[ι ∈ A] / Z[1]) Z[o ∈ B]`. -/
noncomputable def innerOuterDefect (w : Ω → ℝ) (ι : Ω → α) (o : Ω → β) (A : Set α)
    (B : Set β) : ℝ :=
  wInt w (fun ω => if ι ω ∈ A ∧ o ω ∈ B then 1 else 0) -
    wInt w (fun ω => if ι ω ∈ A then 1 else 0) / wInt w (fun _ => 1) *
      wInt w (fun ω => if o ω ∈ B then 1 else 0)

lemma abs_sub_div_mul_le {X P Q Z : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ Z) (hP0 : 0 ≤ P)
    (hP1 : P ≤ Z) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ Z) : |X - P / Z * Q| ≤ Z := by
  have hZ : 0 ≤ Z := hX0.trans hX1
  have hr0 : 0 ≤ P / Z := div_nonneg hP0 hZ
  have hr1 : P / Z ≤ 1 := by
    rcases hZ.lt_or_eq with h | h
    · exact (div_le_one h).2 hP1
    · rw [← h, div_zero]; norm_num
  have m0 := mul_nonneg hr0 hQ0
  have m1 : P / Z * Q ≤ Z := (mul_le_of_le_one_left hQ0 hr1).trans hQ1
  rw [abs_sub_le_iff]
  constructor <;> linarith

open Classical in
/-- Any single inner/outer defect is at most the total weight. -/
lemma abs_innerOuterDefect_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (ι : Ω → α) (o : Ω → β) (A : Set α) (B : Set β) :
    |innerOuterDefect w ι o A B| ≤ wInt w (fun _ => 1) := by
  have hle : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) → 0 ≤ wInt w f ∧
      wInt w f ≤ wInt w (fun _ => 1) := fun f hf =>
    ⟨wInt_nonneg hw0 fun ω => (hf ω).1,
      wInt_mono hw0 (summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by
          rw [abs_of_nonneg (hf ω).1]; exact (hf ω).2)
        (summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by norm_num) fun ω => (hf ω).2⟩
  unfold innerOuterDefect
  refine abs_sub_div_mul_le (hle _ ?_).1 (hle _ ?_).2 (hle _ ?_).1 (hle _ ?_).2 (hle _ ?_).1
    (hle _ ?_).2 <;> intro ω <;> split_ifs <;> norm_num

open Classical in
/-- **Pattern mixing from two single outer events.** If the outer pattern is the hit pattern of
events `o ω ∈ B j` of the outer data, the pattern-summed defect is at most the sum of the absolute
single-event defects of two outer events (the union of the patterns with nonnegative defect, and
the union of the rest). No `2^{#s}` loss. -/
theorem patternMixing_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (ι : Ω → α) (o : Ω → β) (A : Set α) (B : ℕ → Set β) (s : Finset ℕ) :
    ∃ B₁ B₂ : Set β, ∑ T ∈ s.powerset,
        |wInt w (fun ω => if ι ω ∈ A ∧ hitPattern (fun j ω => o ω ∈ B j) s ω = T then 1 else 0) -
          wInt w (fun ω => if ι ω ∈ A then 1 else 0) / wInt w (fun _ => 1) *
            wInt w (fun ω => if hitPattern (fun j ω => o ω ∈ B j) s ω = T then 1 else 0)| ≤
      |innerOuterDefect w ι o A B₁| + |innerOuterDefect w ι o A B₂| := by
  set F : ℕ → Ω → Prop := fun j ω => o ω ∈ B j
  set p := wInt w (fun ω => if ι ω ∈ A then 1 else 0) / wInt w (fun _ => 1)
  set x : Finset ℕ → ℝ := fun T =>
    wInt w (fun ω => if ι ω ∈ A ∧ hitPattern F s ω = T then 1 else 0) -
      p * wInt w (fun ω => if hitPattern F s ω = T then 1 else 0)
  -- the sum of `x` over a family `Ps` is a single outer-event defect
  have hfam : ∀ Ps : Finset (Finset ℕ), ∑ T ∈ Ps, x T =
      innerOuterDefect w ι o A {y | hitPattern (fun j y => y ∈ B j) s y ∈ Ps} := by
    intro Ps
    have e1 := sum_wInt_pattern_mem hw hw0 F s Ps (fun ω => if ι ω ∈ A then 1 else 0)
      fun ω => by split_ifs <;> norm_num
    have e2 := sum_wInt_pattern_mem hw hw0 F s Ps (fun _ => 1) fun ω => by norm_num
    have r1 : ∀ T : Finset ℕ, (fun ω => if ι ω ∈ A ∧ hitPattern F s ω = T then (1 : ℝ) else 0) =
        fun ω => if hitPattern F s ω = T then (if ι ω ∈ A then (1 : ℝ) else 0) else 0 := by
      intro T; funext ω
      by_cases a : ι ω ∈ A <;> by_cases b : hitPattern F s ω = T <;> simp [a, b]
    have L1 : ∑ T ∈ Ps, wInt w (fun ω => if ι ω ∈ A ∧ hitPattern F s ω = T then 1 else 0) =
        wInt w (fun ω => if hitPattern F s ω ∈ Ps then (if ι ω ∈ A then 1 else 0) else 0) := by
      simp_rw [r1]; exact e1
    have hpat : ∀ ω, hitPattern F s ω = hitPattern (fun j y => y ∈ B j) s (o ω) := fun _ => rfl
    unfold innerOuterDefect
    simp only [x]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, L1, e2]
    congr 1
    · unfold wInt
      refine tsum_congr fun ω => ?_
      congr 1
      dsimp only
      have h' : (o ω ∈ {y | hitPattern (fun j y => y ∈ B j) s y ∈ Ps}) ↔
          hitPattern F s ω ∈ Ps := Iff.rfl
      split_ifs <;> simp_all
    · congr 1
      unfold wInt
      refine tsum_congr fun ω => ?_
      congr 1
      dsimp only
      have h' : (o ω ∈ {y | hitPattern (fun j y => y ∈ B j) s y ∈ Ps}) ↔
          hitPattern F s ω ∈ Ps := Iff.rfl
      split_ifs <;> simp_all
  refine ⟨{y | hitPattern (fun j y => y ∈ B j) s y ∈ s.powerset.filter fun T => 0 ≤ x T},
    {y | hitPattern (fun j y => y ∈ B j) s y ∈ s.powerset.filter fun T => ¬ 0 ≤ x T}, ?_⟩
  change ∑ T ∈ s.powerset, |x T| ≤ _
  rw [sum_abs_eq_pos_sub_neg, hfam, hfam]
  linarith [le_abs_self (innerOuterDefect w ι o A
      {y | hitPattern (fun j y => y ∈ B j) s y ∈ s.powerset.filter fun T => 0 ≤ x T}),
    neg_abs_le (innerOuterDefect w ι o A
      {y | hitPattern (fun j y => y ∈ B j) s y ∈ s.powerset.filter fun T => ¬ 0 ≤ x T})]

open Classical in
lemma sum_ite_and_pattern_le_one (F : ℕ → Ω → Prop) (s : Finset ℕ) (ω : Ω) (P : Prop) :
    ∑ T ∈ s.powerset, (if P ∧ hitPattern F s ω = T then (1 : ℝ) else 0) ≤ 1 := by
  calc ∑ T ∈ s.powerset, (if P ∧ hitPattern F s ω = T then (1 : ℝ) else 0)
      ≤ ∑ T ∈ s.powerset, (if hitPattern F s ω = T then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun T _ => by split_ifs <;> simp_all
    _ = 1 := by rw [Finset.sum_ite_eq, ite_eq_left (hitPattern_mem_powerset F s ω)]

open Classical in
/-- Pointwise: the pattern-indexed indicators of `E ∧ pat = T` and `E' ∧ pat' = T` differ in
total by at most `2·1[E Δ E'] + 2·1[pat ≠ pat']`. -/
lemma sum_abs_ind_pattern_le (F F' : ℕ → Ω → Prop) (s : Finset ℕ) (P P' : Ω → Prop) (ω : Ω) :
    ∑ T ∈ s.powerset, |(if P ω ∧ hitPattern F s ω = T then (1 : ℝ) else 0) -
        (if P' ω ∧ hitPattern F' s ω = T then (1 : ℝ) else 0)| ≤
      2 * (if (P ω ↔ P' ω) then 0 else 1) +
        2 * (if hitPattern F s ω = hitPattern F' s ω then 0 else 1) := by
  by_cases h : (P ω ↔ P' ω) ∧ hitPattern F s ω = hitPattern F' s ω
  · have : ∀ T, |(if P ω ∧ hitPattern F s ω = T then (1 : ℝ) else 0) -
        (if P' ω ∧ hitPattern F' s ω = T then (1 : ℝ) else 0)| = 0 := by
      intro T
      rw [h.2]
      by_cases a : P ω <;> by_cases b : hitPattern F' s ω = T <;> simp_all
    rw [Finset.sum_congr rfl fun T _ => this T, Finset.sum_const_zero]
    have h1 : (0 : ℝ) ≤ if (P ω ↔ P' ω) then 0 else 1 := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if hitPattern F s ω = hitPattern F' s ω then 0 else 1 := by
      split_ifs <;> norm_num
    linarith
  · have hR : 2 ≤ 2 * (if (P ω ↔ P' ω) then (0 : ℝ) else 1) +
        2 * (if hitPattern F s ω = hitPattern F' s ω then 0 else 1) := by
      by_cases a : (P ω ↔ P' ω)
      · have b : ¬ hitPattern F s ω = hitPattern F' s ω := fun b => h ⟨a, b⟩
        simp [a, b]
      · have h2 : (0 : ℝ) ≤ if hitPattern F s ω = hitPattern F' s ω then 0 else 1 := by
          split_ifs <;> norm_num
        simp only [a, ite_false]; linarith
    refine le_trans ?_ hR
    calc ∑ T ∈ s.powerset, |(if P ω ∧ hitPattern F s ω = T then (1 : ℝ) else 0) -
          (if P' ω ∧ hitPattern F' s ω = T then (1 : ℝ) else 0)|
        ≤ ∑ T ∈ s.powerset, ((if P ω ∧ hitPattern F s ω = T then (1 : ℝ) else 0) +
          (if P' ω ∧ hitPattern F' s ω = T then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun T _ => by split_ifs <;> norm_num
      _ ≤ 1 + 1 := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (sum_ite_and_pattern_le_one F s ω _)
            (sum_ite_and_pattern_le_one F' s ω _)
      _ = 2 := by norm_num

open Classical in
/-- Pointwise: two hit patterns differ only if some scale's events differ. -/
lemma ite_pattern_ne_le (F F' : ℕ → Ω → Prop) (s : Finset ℕ) (ω : Ω) :
    (if hitPattern F s ω = hitPattern F' s ω then (0 : ℝ) else 1) ≤
      ∑ j ∈ s, (if (F j ω ↔ F' j ω) then 0 else 1) := by
  split_ifs with h
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · have : ∃ j ∈ s, ¬ (F j ω ↔ F' j ω) := by
      by_contra hc
      push Not at hc
      apply h
      unfold hitPattern
      exact Finset.filter_congr fun j hj => hc j hj
    obtain ⟨j, hj, hne⟩ := this
    calc (1 : ℝ) = if (F j ω ↔ F' j ω) then 0 else 1 := by rw [ite_eq_right hne]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if (F j ω ↔ F' j ω) then (0 : ℝ) else 1)
          (fun _ _ => by split_ifs <;> norm_num) hj

/-- Termwise integration: `Σ_T |Z f_T - Z g_T| ≤ Z[Σ_T |f_T - g_T|]` for `|f_T|, |g_T| ≤ 1`. -/
lemma sum_abs_wInt_sub_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) {ι : Type*}
    (S : Finset ι) (f g : ι → Ω → ℝ) (hf : ∀ i ω, |f i ω| ≤ 1) (hg : ∀ i ω, |g i ω| ≤ 1) :
    ∑ i ∈ S, |wInt w (f i) - wInt w (g i)| ≤ wInt w (fun ω => ∑ i ∈ S, |f i ω - g i ω|) := by
  rw [wInt_finsetSum]
  · exact Finset.sum_le_sum fun i _ => abs_wInt_sub_le hw hw0 (hf i) (hg i)
  · intro i _
    exact summable_mul_of_abs_le hw hw0 (C := 2) fun ω => by
      rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hf i ω, hg i ω])

open Classical in
/-- **Outer mixing defect from local approximants.** Let `ι, o` be inner/outer data with every
single inner/outer defect at most `δ`. If `E_k` is approximated by `{ι ∈ A}` and each `E_j`
(`j ∈ I`, `j > k`) by `{o ∈ B_j}`, then
`outerMixingDefect ≤ 2δ + 3 Z[E_k Δ {ι ∈ A}] + 4 Σ_j Z[E_j Δ {o ∈ B_j}]`. -/
theorem outerMixingDefect_le_of_local {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) (I : Finset ℕ) (k : ℕ) (ι : Ω → α) (o : Ω → β) (A : Set α)
    (B : ℕ → Set β) :
    ∃ B₁ B₂ : Set β, outerMixingDefect w E I k ≤
      |innerOuterDefect w ι o A B₁| + |innerOuterDefect w ι o A B₂| +
        3 * wSymmDiff w (E k) (fun ω => ι ω ∈ A) +
          4 * ∑ j ∈ I.filter (k < ·), wSymmDiff w (E j) (fun ω => o ω ∈ B j) := by
  set s := I.filter (k < ·)
  set F : ℕ → Ω → Prop := fun j ω => o ω ∈ B j
  set Z1 := wInt w (fun _ => 1)
  set p := wInt w (fun ω => if E k ω then 1 else 0) / Z1
  set p' := wInt w (fun ω => if ι ω ∈ A then 1 else 0) / Z1
  set a := wSymmDiff w (E k) (fun ω => ι ω ∈ A)
  set b := ∑ j ∈ s, wSymmDiff w (E j) (fun ω => o ω ∈ B j)
  set X : Finset ℕ → ℝ := fun T =>
    wInt w (fun ω => if E k ω ∧ hitPattern E s ω = T then 1 else 0)
  set X' : Finset ℕ → ℝ := fun T =>
    wInt w (fun ω => if ι ω ∈ A ∧ hitPattern F s ω = T then 1 else 0)
  set Y : Finset ℕ → ℝ := fun T => wInt w (fun ω => if hitPattern E s ω = T then 1 else 0)
  set Y' : Finset ℕ → ℝ := fun T => wInt w (fun ω => if hitPattern F s ω = T then 1 else 0)
  have hZ10 : 0 ≤ Z1 := wInt_nonneg hw0 fun _ => zero_le_one
  have hY0 : ∀ T, 0 ≤ Y T := fun T => wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num
  have hYsum : ∑ T ∈ s.powerset, Y T = Z1 := by
    have := sum_wInt_hitPattern_eq hw hw0 E s (fun _ => 1) fun _ => by norm_num
    simpa [Y, Z1] using this
  -- `|p'| ≤ 1`
  have hp' : |p'| ≤ 1 := by
    have h0 : 0 ≤ wInt w (fun ω => if ι ω ∈ A then (1 : ℝ) else 0) :=
      wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num
    have h1 : wInt w (fun ω => if ι ω ∈ A then (1 : ℝ) else 0) ≤ Z1 :=
      wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _)
        (summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by norm_num) fun ω => by
          split_ifs <;> norm_num
    rw [abs_of_nonneg (div_nonneg h0 hZ10)]
    rcases hZ10.lt_or_eq with hpos | hz
    · exact (div_le_one hpos).2 h1
    · simp [← hz]
  -- `|p - p'| Z1 ≤ a`
  have hpp : |p - p'| * Z1 ≤ a := by
    have ha := abs_wInt_sub_le hw hw0 (f := fun ω => if E k ω then (1 : ℝ) else 0)
      (g := fun ω => if ι ω ∈ A then (1 : ℝ) else 0) (fun ω => abs_ite_one_zero_le _)
      (fun ω => abs_ite_one_zero_le _)
    have heq : (fun ω => |(if E k ω then (1 : ℝ) else 0) - (if ι ω ∈ A then (1 : ℝ) else 0)|) =
        fun ω => if (E k ω ↔ ι ω ∈ A) then 0 else 1 := by
      funext ω; by_cases x : E k ω <;> by_cases y : ι ω ∈ A <;> simp [x, y]
    rw [heq] at ha
    rcases hZ10.lt_or_eq with hpos | hz
    · have e : |p - p'| * Z1 = |p * Z1 - p' * Z1| := by
        rw [← sub_mul, abs_mul, abs_of_pos hpos]
      rw [e]
      simp only [p, p']
      rw [div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne']
      exact ha
    · rw [← hz, mul_zero]; exact wSymmDiff_nonneg hw0 _ _
  -- pattern-difference weight `≤ b`
  have hpat : wInt w (fun ω => if hitPattern E s ω = hitPattern F s ω then 0 else 1) ≤ b := by
    have hs : ∀ j ∈ s, Summable fun ω => w ω * (if (E j ω ↔ F j ω) then (0 : ℝ) else 1) :=
      fun j _ => summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by split_ifs <;> norm_num
    calc _ ≤ wInt w (fun ω => ∑ j ∈ s, (if (E j ω ↔ F j ω) then (0 : ℝ) else 1)) :=
          wInt_mono hw0 (summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by
              split_ifs <;> norm_num)
            (summable_mul_of_abs_le hw hw0 (C := s.card) fun ω => by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
              calc _ ≤ ∑ j ∈ s, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by
                    split_ifs <;> norm_num
                _ = s.card := by simp)
            fun ω => ite_pattern_ne_le E F s ω
      _ = b := by rw [wInt_finsetSum _ _ hs]; rfl
  have hpat0 : 0 ≤ wInt w (fun ω => if hitPattern E s ω = hitPattern F s ω then 0 else 1) :=
    wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num
  -- `Σ_T |X - X'| ≤ 2a + 2b`
  have hXX : ∑ T ∈ s.powerset, |X T - X' T| ≤ 2 * a + 2 * b := by
    refine (sum_abs_wInt_sub_le hw hw0 s.powerset _ _ (fun T ω => abs_ite_one_zero_le _)
      (fun T ω => abs_ite_one_zero_le _)).trans ?_
    have hA : Summable fun ω => w ω * (if (E k ω ↔ ι ω ∈ A) then (0 : ℝ) else 1) :=
      summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by split_ifs <;> norm_num
    have hB : Summable fun ω => w ω *
        (if hitPattern E s ω = hitPattern F s ω then (0 : ℝ) else 1) :=
      summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by split_ifs <;> norm_num
    calc _ ≤ wInt w (fun ω => 2 * (if (E k ω ↔ ι ω ∈ A) then 0 else 1) +
          2 * (if hitPattern E s ω = hitPattern F s ω then 0 else 1)) :=
          wInt_mono hw0
            (summable_mul_of_abs_le hw hw0 (C := 2 * s.powerset.card) fun ω => by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
              calc _ ≤ ∑ T ∈ s.powerset, (2 : ℝ) := Finset.sum_le_sum fun _ _ => by
                    split_ifs <;> norm_num
                _ = 2 * s.powerset.card := by simp [mul_comm])
            ((hA.mul_left 2).add (hB.mul_left 2) |>.congr fun ω => by ring)
            fun ω => sum_abs_ind_pattern_le E F s (E k) (fun ω => ι ω ∈ A) ω
      _ = 2 * a + 2 * wInt w (fun ω => if hitPattern E s ω = hitPattern F s ω then 0 else 1) := by
          unfold wInt
          simp_rw [mul_add]
          rw [Summable.tsum_add ((hA.mul_left 2).congr fun ω => by ring)
            ((hB.mul_left 2).congr fun ω => by ring)]
          simp_rw [show ∀ ω, w ω * (2 * (if (E k ω ↔ ι ω ∈ A) then (0 : ℝ) else 1)) =
              2 * (w ω * (if (E k ω ↔ ι ω ∈ A) then (0 : ℝ) else 1)) from fun ω => by ring,
            show ∀ ω, w ω * (2 * (if hitPattern E s ω = hitPattern F s ω then (0 : ℝ) else 1)) =
              2 * (w ω * (if hitPattern E s ω = hitPattern F s ω then (0 : ℝ) else 1)) from
              fun ω => by ring]
          rw [tsum_mul_left, tsum_mul_left]
          rfl
      _ ≤ 2 * a + 2 * b := by linarith
  -- `Σ_T |Y - Y'| ≤ 2b`
  have hYY : ∑ T ∈ s.powerset, |Y T - Y' T| ≤ 2 * b := by
    refine (sum_abs_wInt_sub_le hw hw0 s.powerset _ _ (fun T ω => abs_ite_one_zero_le _)
      (fun T ω => abs_ite_one_zero_le _)).trans ?_
    have hB : Summable fun ω => w ω *
        (if hitPattern E s ω = hitPattern F s ω then (0 : ℝ) else 1) :=
      summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by split_ifs <;> norm_num
    calc _ ≤ wInt w (fun ω => 2 * (if hitPattern E s ω = hitPattern F s ω then 0 else 1)) :=
          wInt_mono hw0
            (summable_mul_of_abs_le hw hw0 (C := 2 * s.powerset.card) fun ω => by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
              calc _ ≤ ∑ T ∈ s.powerset, (2 : ℝ) := Finset.sum_le_sum fun _ _ => by
                    split_ifs <;> norm_num
                _ = 2 * s.powerset.card := by simp [mul_comm])
            ((hB.mul_left 2).congr fun ω => by ring)
            fun ω => by
              have := sum_abs_ind_pattern_le E F s (fun _ => True) (fun _ => True) ω
              simpa using this
      _ = 2 * wInt w (fun ω => if hitPattern E s ω = hitPattern F s ω then 0 else 1) := by
          unfold wInt
          simp_rw [show ∀ ω, w ω * (2 * (if hitPattern E s ω = hitPattern F s ω then (0 : ℝ)
              else 1)) = 2 * (w ω * (if hitPattern E s ω = hitPattern F s ω then (0 : ℝ)
              else 1)) from fun ω => by ring]
          rw [tsum_mul_left]
      _ ≤ 2 * b := by linarith
  -- the main mixing term
  obtain ⟨B₁, B₂, hM⟩ := patternMixing_le hw hw0 ι o A B s
  refine ⟨B₁, B₂, ?_⟩
  set δ := |innerOuterDefect w ι o A B₁| + |innerOuterDefect w ι o A B₂|
  -- assemble
  unfold outerMixingDefect
  have hterm : ∀ T, |X T - p * Y T| ≤
      |X' T - p' * Y' T| + |X T - X' T| + |p - p'| * Y T + |p'| * |Y T - Y' T| := by
    intro T
    have e : X T - p * Y T =
        (X' T - p' * Y' T) + (X T - X' T) - (p - p') * Y T - p' * (Y T - Y' T) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)) ?_
    · rw [abs_mul, abs_of_nonneg (hY0 T)]
    · rw [abs_mul]
  calc ∑ T ∈ s.powerset, |X T - p * Y T|
      ≤ ∑ T ∈ s.powerset, (|X' T - p' * Y' T| + |X T - X' T| + |p - p'| * Y T +
          |p'| * |Y T - Y' T|) := Finset.sum_le_sum fun T _ => hterm T
    _ = ∑ T ∈ s.powerset, |X' T - p' * Y' T| + ∑ T ∈ s.powerset, |X T - X' T| +
          |p - p'| * ∑ T ∈ s.powerset, Y T + |p'| * ∑ T ∈ s.powerset, |Y T - Y' T| := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.mul_sum]
    _ ≤ δ + (2 * a + 2 * b) + a + 1 * (2 * b) := by
        rw [hYsum]
        have hYY0 : 0 ≤ ∑ T ∈ s.powerset, |Y T - Y' T| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have := mul_le_mul hp' hYY hYY0 zero_le_one
        exact add_le_add (add_le_add (add_le_add hM hXX) hpp) this
    _ = δ + 3 * a + 4 * b := by ring

end Abstract

/-! ## B. Sparse scales: every `g`-th scale by rank -/

section Sparse

/-- Every `g`-th element of `I` in increasing order: the elements of rank `0, g, 2g, …`
(`#I / g` of them). -/
noncomputable def sparseScales (g : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (Finset.range (I.card / g)).image fun t =>
    if h : g * t < I.card then I.orderEmbOfFin rfl ⟨g * t, h⟩ else 0

lemma sparseScales_subset (g : ℕ) (I : Finset ℕ) : sparseScales g I ⊆ I := by
  intro k hk
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
  have : g * t < I.card := by
    have := Finset.mem_range.1 ht
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg; simp at this
    · calc g * t < g * (I.card / g) := by gcongr
        _ ≤ I.card := Nat.mul_div_le _ _
  rw [dite_eq_left this]
  exact Finset.orderEmbOfFin_mem _ _ _

/-- A strictly increasing enumeration moves by at least the index gap. -/
lemma orderEmbOfFin_sub_ge (I : Finset ℕ) (i j : Fin I.card) :
    (j : ℕ) - i ≤ I.orderEmbOfFin rfl j - I.orderEmbOfFin rfl i := by
  have hinj : Set.InjOn (I.orderEmbOfFin rfl) (Finset.Ico i j : Set (Fin I.card)) :=
    fun a _ b _ h => (I.orderEmbOfFin rfl).injective h
  have hmaps : ∀ a ∈ Finset.Ico i j,
      I.orderEmbOfFin rfl a ∈ Finset.Ico (I.orderEmbOfFin rfl i) (I.orderEmbOfFin rfl j) := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ha
    exact Finset.mem_Ico.2 ⟨(I.orderEmbOfFin rfl).monotone h1,
      (I.orderEmbOfFin rfl).strictMono h2⟩
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Fin.card_Ico, Nat.card_Ico] at this
  exact this

/-- **Gap:** two chosen scales differ by at least `g`. -/
theorem sparseScales_gap {g : ℕ} {I : Finset ℕ} {k j : ℕ} (hk : k ∈ sparseScales g I)
    (hj : j ∈ sparseScales g I) (hkj : k < j) : k + g ≤ j := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hj
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp at ht
  have hlt : ∀ t, t < I.card / g → g * t < I.card := fun t h =>
    calc g * t < g * (I.card / g) := by gcongr
      _ ≤ I.card := Nat.mul_div_le _ _
  rw [dite_eq_left (hlt t (Finset.mem_range.1 ht))] at hkj ⊢
  rw [dite_eq_left (hlt t' (Finset.mem_range.1 ht'))] at hkj ⊢
  set e := I.orderEmbOfFin rfl
  have htt : t < t' := by
    by_contra hc
    push Not at hc
    have : (⟨g * t', hlt t' (Finset.mem_range.1 ht')⟩ : Fin I.card) ≤
        ⟨g * t, hlt t (Finset.mem_range.1 ht)⟩ := by
      change g * t' ≤ g * t; exact Nat.mul_le_mul_left _ hc
    exact absurd (e.monotone this) (not_le.2 hkj)
  have hle : (⟨g * t, hlt t (Finset.mem_range.1 ht)⟩ : Fin I.card) ≤
      ⟨g * t', hlt t' (Finset.mem_range.1 ht')⟩ := by
    change g * t ≤ g * t'; exact Nat.mul_le_mul_left _ htt.le
  have h1 : g * t' - g * t ≤ e ⟨g * t', hlt t' (Finset.mem_range.1 ht')⟩ -
      e ⟨g * t, hlt t (Finset.mem_range.1 ht)⟩ :=
    orderEmbOfFin_sub_ge I ⟨g * t, hlt t (Finset.mem_range.1 ht)⟩
      ⟨g * t', hlt t' (Finset.mem_range.1 ht')⟩
  have h2 : g ≤ g * t' - g * t := by
    rw [← Nat.mul_sub]; exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt htt)
  have h3 : e ⟨g * t, hlt t (Finset.mem_range.1 ht)⟩ ≤
      e ⟨g * t', hlt t' (Finset.mem_range.1 ht')⟩ := e.monotone hle
  omega

/-- **Count:** `#(sparseScales g I) = #I / g` for `g ≥ 1`. -/
theorem card_sparseScales {g : ℕ} (hg : 0 < g) (I : Finset ℕ) :
    (sparseScales g I).card = I.card / g := by
  unfold sparseScales
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro t ht t' ht' h
  have hlt : ∀ t, t < I.card / g → g * t < I.card := fun t h =>
    calc g * t < g * (I.card / g) := by gcongr
      _ ≤ I.card := Nat.mul_div_le _ _
  simp only [Finset.coe_range, Set.mem_Iio] at ht ht'
  simp only [dite_eq_left (hlt t ht), dite_eq_left (hlt t' ht')] at h
  have := Fin.mk.inj_iff.1 ((I.orderEmbOfFin rfl).injective h)
  exact Nat.eq_of_mul_eq_mul_left hg this

/-- The gap parameter `g = max 1 ⌊√(ivScaleCount L)⌋`. -/
noncomputable def ivSparseGap (L : ℕ) : ℕ := max 1 (Nat.sqrt (ivScaleCount L))

/-- **The concrete sparse family:** every `g`-th regular scale, `g = ivSparseGap L`. -/
noncomputable def ivSparseScaleSet (L : ℕ) : Finset ℕ :=
  sparseScales (ivSparseGap L) (ivScaleSet L)

lemma ivSparseScaleSet_subset (L : ℕ) : ivSparseScaleSet L ⊆ ivScaleSet L :=
  sparseScales_subset _ _

lemma ivSparseScaleSet_gap {L k j : ℕ} (hk : k ∈ ivSparseScaleSet L)
    (hj : j ∈ ivSparseScaleSet L) (hkj : k < j) : k + ivSparseGap L ≤ j :=
  sparseScales_gap hk hj hkj

lemma sqrt_le_div_sqrt (m : ℕ) : Nat.sqrt m ≤ m / max 1 (Nat.sqrt m) := by
  rcases Nat.eq_zero_or_pos (Nat.sqrt m) with h | h
  · rw [h]; exact Nat.zero_le _
  · rw [max_eq_right h, Nat.le_div_iff_mul_le h]
    exact Nat.sqrt_le m

lemma tendsto_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b * b)] with m hm
  exact Nat.le_sqrt.2 hm

/-- `#(ivSparseScaleSet (L R)) → ∞` when `L R → ∞`. -/
theorem tendsto_card_ivSparseScaleSet {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => (ivSparseScaleSet (L R)).card) atTop atTop := by
  have hK := tendsto_sqrt_atTop.comp (tendsto_ivScaleCount.comp hL)
  refine tendsto_atTop_mono (fun R => ?_) hK
  simp only [Function.comp, ivSparseScaleSet, ivSparseGap]
  rw [card_sparseScales (lt_max_of_lt_left one_pos), ivScaleSet_card]
  exact sqrt_le_div_sqrt _

/-- The gap `ivSparseGap (L R) → ∞` when `L R → ∞`. -/
theorem tendsto_ivSparseGap {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivSparseGap (L R)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _)
    (tendsto_sqrt_atTop.comp (tendsto_ivScaleCount.comp hL))

end Sparse

/-! ## C. Finite graphs: inner and outer restrictions of a four-current -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- The four-current restricted to the edges satisfying `P` (the others set to `0`). -/
noncomputable def restrictConfig (P : Sym2 V → Prop) (q : FourCurrentConfig G) :
    FourCurrentConfig G :=
  ((fun e => if P e.1 then q.1.1 e else 0, fun e => if P e.1 then q.1.2 e else 0),
    (fun e => if P e.1 then q.2.1 e else 0, fun e => if P e.1 then q.2.2 e else 0))

end FiniteGraph

/-! ## D. Infinite volume: box mixing and localization -/

section InfiniteVolume

/-- Edges with both endpoints at sup-distance `< r` from `u` (inside the ball `B(u, r)`). -/
def ivInnerEdge (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ)
    (e : Sym2 {v // v ∈ boxFinset 4 n}) : Prop :=
  ∀ v ∈ e, supDist u.1 v.1 < r

/-- Edges with both endpoints at sup-distance `≥ r` from `u` (outside the ball `B(u, r)`). -/
def ivOuterEdge (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ)
    (e : Sym2 {v // v ∈ boxFinset 4 n}) : Prop :=
  ∀ v ∈ e, r ≤ supDist u.1 v.1

/-- The re-rooted four-current weight of `B_n` at `β_c(4)` around `u`. -/
noncomputable abbrev ivRW (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n}) :
    FourCurrentConfig (graphS 4 (boxFinset 4 n)) → ℝ :=
  reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u

/-- The hit events `E_k(u) = {A_k(u) meets C₁ ∩ C₂}` in `B_n`. -/
abbrev ivHit (n : ℕ) (x₁ x₃ u : {v // v ∈ boxFinset 4 n}) (k : ℕ)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) : Prop :=
  reRootedHit (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k) x₁ x₃ u k q

/-- `Z[#(C₁ ∩ C₂)]` in `B_n` at `β_c(4)`. -/
noncomputable abbrev ivCard (n : ℕ) (x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 n}) : ℝ :=
  fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃

/-- **Named Prop (P35-C3b-M): box mixing for the re-rooted weight.** Eventually in `R`, for every
`L R`-separated quadruple in `B_{2R}`, eventually in `n`, for every chosen scale `k ∈ S R` and all
families of inner events `A u` (of the currents on edges inside `B(u, ρin R k)`) and outer events
`B u` (edges outside `B(u, ρout R k)`):
`Σ_u |Z_u[A, B] - Z_u[A] Z_u[B] / Z_u[1]| ≤ δ R · Z[#(C₁ ∩ C₂)]`.
This is the shape of ADC Thm 6.4 (inner source `u` after switching); `δ ≡ 1` is proved. -/
def InfVol4ReRootedBoxMixing (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ)
    (δ : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∀ A B : {v // v ∈ boxFinset 4 n} → Set (FourCurrentConfig (graphS 4 (boxFinset 4 n))),
      ∑ u : {v // v ∈ boxFinset 4 n},
          |innerOuterDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
            (restrictConfig _ (ivInnerEdge n u (ρin R k)))
            (restrictConfig _ (ivOuterEdge n u (ρout R k))) (A u) (B u)| ≤
        δ R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Named Prop (P35-C3b-L): localization of the hit events.** Eventually in `R`, for every
`L R`-separated quadruple, eventually in `n`, for every chosen `k ∈ S R` there are inner events
`A u` (radius `ρin R k`) and outer events `B u j` (radius `ρout R k`) with
`Σ_u Z_u[E_k Δ A u] ≤ a R · Z[#]` and `Σ_u Σ_{j ∈ S R, j > k} Z_u[E_j Δ B u j] ≤ b R · Z[#]`. -/
def InfVol4HitLocalization (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ)
    (a b : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∃ (A : {v // v ∈ boxFinset 4 n} → Set (FourCurrentConfig (graphS 4 (boxFinset 4 n))))
        (B : {v // v ∈ boxFinset 4 n} → ℕ → Set (FourCurrentConfig (graphS 4 (boxFinset 4 n)))),
        ∑ u : {v // v ∈ boxFinset 4 n},
            wSymmDiff (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k)
              (fun q => restrictConfig _ (ivInnerEdge n u (ρin R k)) q ∈ A u) ≤
          a R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ ∧
        ∑ u : {v // v ∈ boxFinset 4 n}, ∑ j ∈ (S R).filter (k < ·),
            wSymmDiff (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j)
              (fun q => restrictConfig _ (ivOuterEdge n u (ρout R k)) q ∈ B u j) ≤
          b R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Headline (P35-C3b reduction):** box mixing with `δ` and localization with `a, b` give #108's
outer mixing Prop with `η₂ = 2δ + 3a + 4b`. -/
theorem annulusOuterMixing_of_boxMixing_of_localization {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {ρin ρout : ℕ → ℕ → ℕ} {δ a b : ℕ → ℝ} (hM : InfVol4ReRootedBoxMixing L S ρin ρout δ)
    (hL : InfVol4HitLocalization L S ρin ρout a b) :
    InfVol4AnnulusOuterMixing L S fun R => 2 * δ R + 3 * a R + 4 * b R := by
  classical
  filter_upwards [hM, hL] with R hMR hLR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hMR x₁ x₂ x₃ x₄ hsep, hLR x₁ x₂ x₃ x₄ hsep] with n hMn hLn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  obtain ⟨A, B, ha, hb⟩ := hLn h₁ h₂ h₃ h₄ k hk
  have hloc : ∀ u : {v // v ∈ boxFinset 4 n}, ∃ B₁ B₂ : Set (FourCurrentConfig G),
      outerMixingDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
        (ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u) (S R) k ≤
      |innerOuterDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
          (restrictConfig _ (ivInnerEdge n u (ρin R k)))
          (restrictConfig _ (ivOuterEdge n u (ρout R k))) (A u) B₁| +
        |innerOuterDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
          (restrictConfig _ (ivInnerEdge n u (ρin R k)))
          (restrictConfig _ (ivOuterEdge n u (ρout R k))) (A u) B₂| +
        3 * wSymmDiff (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
          (ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k)
          (fun q => restrictConfig _ (ivInnerEdge n u (ρin R k)) q ∈ A u) +
        4 * ∑ j ∈ (S R).filter (k < ·),
          wSymmDiff (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
            (ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j)
            (fun q => restrictConfig _ (ivOuterEdge n u (ρout R k)) q ∈ B u j) := fun u =>
    outerMixingDefect_le_of_local (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
      (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ (S R) k
      (restrictConfig _ (ivInnerEdge n u (ρin R k)))
      (restrictConfig _ (ivOuterEdge n u (ρout R k))) (A u) (B u)
  choose B₁ B₂ hB using hloc
  have m1 := hMn h₁ h₂ h₃ h₄ k hk A B₁
  have m2 := hMn h₁ h₂ h₃ h₄ k hk A B₂
  refine (Finset.sum_le_sum fun u _ => hB u).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have := add_le_add (add_le_add (add_le_add m1 m2) (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0 : ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4))
  refine this.trans (le_of_eq ?_)
  ring

/-- **Sanity:** box mixing always holds with `δ ≡ 1`; its content is `δ → 0`. -/
theorem reRootedBoxMixing_one (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4ReRootedBoxMixing L S ρin ρout fun _ => 1 := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ A B => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine (Finset.sum_le_sum fun u _ => abs_innerOuterDefect_le
    (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ _ (A u) (B u)).trans ?_
  exact sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _

/-- **Sanity:** localization always holds with `a ≡ 1`, `b R = #(S R)` (approximate every event
by the empty event); its content is `a, b → 0`. -/
theorem hitLocalization_trivial (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4HitLocalization L S ρin ρout (fun _ => 1) fun R => (S R).card := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ => ⟨fun _ => ∅, fun _ _ => ∅, ?_, ?_⟩
  all_goals
    set G := graphS 4 (boxFinset 4 n)
    have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
      unitEdgeCoupling_nonneg G e
    have hZ := sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩)
      ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩
    have hsd : ∀ u (P : FourCurrentConfig G → Prop),
        wSymmDiff (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) P (fun _ => False) ≤
          wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) := by
      intro u P
      have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
        (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩
        ⟨x₃.1, h₃⟩ u
      have hw0 := reRootedWeight_nonneg G betaC_four_pos.le hJ (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩)
        ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u
      exact wInt_mono hw0 (summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by
          split_ifs <;> norm_num)
        (summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by norm_num) fun ω => by
          split_ifs <;> norm_num
  · rw [one_mul]
    refine (Finset.sum_le_sum fun u _ => ?_).trans hZ
    simpa using hsd u (ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k)
  · calc _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, ((S R).card : ℝ) *
          wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) := by
          refine Finset.sum_le_sum fun u _ => ?_
          calc _ ≤ ∑ j ∈ (S R).filter (k < ·),
                wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) :=
                Finset.sum_le_sum fun j _ => by
                  simpa using hsd u (ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j)
            _ = ((S R).filter (k < ·)).card *
                wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_right ?_ (wInt_nonneg
                  (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) fun _ => zero_le_one)
                exact_mod_cast Finset.card_filter_le _ _
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)

/-- **Headline (concrete sparse scales):** at `L R = ⌊R^{1/4}⌋`, with `S = ivSparseScaleSet`,
#108's single-annulus hit deficit (`η₁ → 0`), box mixing (`δ → 0`) and localization
(`a, b → 0`) at any radii, with `0 < c₀ ≤ 1`, give the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_hitDeficit_of_boxMixing_of_localization
    {ρin ρout : ℕ → ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η₁ δ a b : ℕ → ℝ}
    (hη₁ : ∀ R, 0 ≤ η₁ R) (hδ : ∀ R, 0 ≤ δ R) (ha : ∀ R, 0 ≤ a R) (hb : ∀ R, 0 ≤ b R)
    (hη₁t : Tendsto η₁ atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hat : Tendsto a atTop (nhds 0)) (hbt : Tendsto b atTop (nhds 0))
    (hhit : InfVol4AnnulusHitDeficit (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R))) c₀ η₁)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R))) ρin ρout δ)
    (hloc : InfVol4HitLocalization (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R))) ρin ρout a b) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  refine adc_4d_infinite_volume_block_wick_tendsto_zero_of_hitDeficit_of_outerMixing
    (fun R => ivSparseScaleSet_subset _) (tendsto_card_ivSparseScaleSet hL) hc₀ hc₁ hη₁
    (fun R => by have := hδ R; have := ha R; have := hb R; positivity) hη₁t ?_ hhit
    (annulusOuterMixing_of_boxMixing_of_localization hmix hloc)
  simpa using ((hδt.const_mul 2).add (hat.const_mul 3)).add (hbt.const_mul 4)

end InfiniteVolume

end Triviality
end Ising
end StatMech
