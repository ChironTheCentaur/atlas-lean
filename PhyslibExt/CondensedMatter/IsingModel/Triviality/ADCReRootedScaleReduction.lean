/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedClustering

/-!
# Scale reduction of the re-rooted clustering Prop (P35-C1)

PR #71 (`ADCReRootedClustering`) reduced the 4D critical Wick limit to the named Prop
`InfVol4ReRootedClustering L M ε`: a point `u` of the cluster intersection `C₁ ∩ C₂` around which
fewer than `M` regular annuli `A_k(u)` meet `C₁ ∩ C₂` is rare, with relative weight `ε → 0`.

This file reduces that Prop, with ADC's multiplicity `M = δ · #(regular scales)`, to a
**single-scale conditional hitting lower bound**: given `u ∈ C₁ ∩ C₂` and the hit pattern of the
scales outside `k`, the annulus `A_k(u)` meets `C₁ ∩ C₂` with conditional weight at least `c₀`.
The step across scales is a sequential Chernoff bound, proved here for any summable non-negative
weight.

## Proved without hypotheses

* `wInt_exp_hitCount_le` (any type `Ω`, summable `w ≥ 0`, events `E k`, finite `I ⊆ ℕ`): if for
  every `k ∈ I` and every pattern `T`,
  `c₀ · Z[hits on {j ∈ I : k < j} = T] ≤ Z[E_k, hits on {j ∈ I : k < j} = T]`
  (`OuterCondHit`), then for `t ≥ 0`, `c₀ ≤ 1`,
  `Z[exp(-t N)] ≤ (1 - c₀ (1 - e^{-t}))^{#I} Z[1]`, where `N = #{k ∈ I : E_k}`.
* `wInt_hitCount_lt_le`: hence `Z[N < M] ≤ e^{t M} (1 - c₀ (1 - e^{-t}))^{#I} Z[1]`.
* `sum_fourCurrentReRootedFewSum_le_chernoff` (finite graphs): with `w_u = Z[u ∈ C₁ ∩ C₂, ·]`
  and `E_k = {A u k meets C₁ ∩ C₂}`, if `OuterCondHit w_u E I c₀` for every `u`, then
  `Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] ≤ e^{t M} (1 - c₀ (1 - e^{-t}))^{#I} Z[#(C₁ ∩ C₂)]`.

## Named Prop

`InfVol4ScaleConditionalHit L c₀`: eventually in `R`, for every `L R`-separated quadruple in
`B_{2R}`, eventually in `n`, at `β_c(4)` in `B_n`, for every `u ∈ B_n`,
`OuterCondHit w_u E_u (ivScaleSet (L R)) c₀`, with `E_u k = {A_k(u) ∩ C₁ ∩ C₂ ≠ ∅}`.
In words: conditionally on `u ∈ C₁ ∩ C₂` and on which of the larger regular annuli around `u`
meet `C₁ ∩ C₂`, the annulus `A_k(u)` meets `C₁ ∩ C₂` with probability at least `c₀`.
`c₀ = 0` always holds (`infVol4ScaleConditionalHit_zero`); the content is `c₀ > 0`.

This is the shape of the single-scale input of Aizenman–Duminil-Copin (2021, §§5–6). It is
**not** literally their statement: ADC condition on the currents outside a box rather than on
the hit pattern of the outer annuli, and their lower bound comes with mixing errors. Whether
ADC's estimates give `InfVol4ScaleConditionalHit` with a uniform `c₀ > 0` (for every `u ∈ B_n`,
including `u` near the sources or the box boundary) is not checked here.

## Headlines

* `infVol4ReRootedClustering_of_scaleConditionalHit`: for `0 ≤ t`, `c₀ ≤ 1` and any `M`,
  `InfVol4ScaleConditionalHit L c₀` gives `InfVol4ReRootedClustering L M ε` with
  `ε R = e^{t M R} (1 - c₀ (1 - e^{-t}))^{K R}`, `K R` the number of regular scales.
* `exists_reRootedClustering_ivAmpMult_of_scaleConditionalHit`: for `0 < c₀ ≤ 1` and
  `L → ∞` there is `δ > 0` and `ε → 0` with `InfVol4ReRootedClustering L (ivAmpMult δ L) ε`.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_scaleConditionalHit`: at
  `L R = ⌊R^{1/4}⌋`, `InfVol4ScaleConditionalHit L c₀` with `0 < c₀ ≤ 1` alone gives the 4D
  block-spin Wick limit and `m₂ → ∞`.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §§5–6.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. A sequential Chernoff bound for a summable weight -/

section Chernoff

variable {Ω : Type*}

/-- `Z_w[f] = Σ_ω w ω · f ω`. -/
noncomputable def wInt (w : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑' ω, w ω * f ω

open Classical in
/-- The set of scales `k ∈ I` at which the event `E k` occurs. -/
noncomputable def hitPattern (E : ℕ → Ω → Prop) (I : Finset ℕ) (ω : Ω) : Finset ℕ :=
  I.filter fun k => E k ω

open Classical in
/-- **Outer conditional hitting bound.** For every `k ∈ I` and every pattern `T`, the weight of
`{E_k} ∩ {hits on the scales of I above k = T}` is at least `c₀` times the weight of
`{hits on the scales of I above k = T}`. -/
def OuterCondHit (w : Ω → ℝ) (E : ℕ → Ω → Prop) (I : Finset ℕ) (c₀ : ℝ) : Prop :=
  ∀ k ∈ I, ∀ T : Finset ℕ,
    c₀ * wInt w (fun ω => if hitPattern E (I.filter (k < ·)) ω = T then 1 else 0) ≤
      wInt w (fun ω => if E k ω ∧ hitPattern E (I.filter (k < ·)) ω = T then 1 else 0)

lemma summable_mul_of_abs_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {f : Ω → ℝ} {C : ℝ} (hf : ∀ ω, |f ω| ≤ C) : Summable fun ω => w ω * f ω := by
  refine Summable.of_norm_bounded (hw.mul_right C) fun ω => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 ω)]
  exact mul_le_mul_of_nonneg_left (hf ω) (hw0 ω)

lemma abs_ite_one_zero_le (p : Prop) [Decidable p] : |(if p then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> norm_num

lemma wInt_mono {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {f g : Ω → ℝ}
    (hf : Summable fun ω => w ω * f ω) (hg : Summable fun ω => w ω * g ω)
    (h : ∀ ω, f ω ≤ g ω) : wInt w f ≤ wInt w g :=
  Summable.tsum_le_tsum (fun ω => mul_le_mul_of_nonneg_left (h ω) (hw0 ω)) hf hg

lemma wInt_nonneg {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ wInt w f :=
  tsum_nonneg fun ω => mul_nonneg (hw0 ω) (hf ω)

/-- Linearity used in the induction step. -/
lemma wInt_const_mul_sub {w : Ω → ℝ} {f g : Ω → ℝ} (hf : Summable fun ω => w ω * f ω)
    (hg : Summable fun ω => w ω * g ω) (c a : ℝ) :
    wInt w (fun ω => c * (f ω - a * g ω)) = c * (wInt w f - a * wInt w g) := by
  unfold wInt
  have : ∀ ω, w ω * (c * (f ω - a * g ω)) = c * (w ω * f ω) - (c * a) * (w ω * g ω) :=
    fun ω => by ring
  simp_rw [this]
  rw [Summable.tsum_sub (hf.mul_left c) (hg.mul_left _), tsum_mul_left, tsum_mul_left]
  ring

lemma wInt_finsetSum {w : Ω → ℝ} {ι : Type*} (S : Finset ι) (F : ι → Ω → ℝ)
    (hF : ∀ i ∈ S, Summable fun ω => w ω * F i ω) :
    wInt w (fun ω => ∑ i ∈ S, F i ω) = ∑ i ∈ S, wInt w (F i) := by
  unfold wInt
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum hF

open Classical in
lemma hitPattern_mem_powerset (E : ℕ → Ω → Prop) (I : Finset ℕ) (ω : Ω) :
    hitPattern E I ω ∈ I.powerset :=
  Finset.mem_powerset.2 (Finset.filter_subset _ _)

open Classical in
lemma card_hitPattern_insert (E : ℕ → Ω → Prop) {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) (ω : Ω) :
    ((hitPattern E (insert a s) ω).card : ℝ) =
      (hitPattern E s ω).card + (if E a ω then 1 else 0) := by
  unfold hitPattern
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun hm => ha (Finset.mem_filter.1 hm).1]
    push_cast; ring
  · simp

lemma filter_insert_lt_self {a : ℕ} {s : Finset ℕ} (hmin : ∀ x ∈ s, a < x) :
    (insert a s).filter (a < ·) = s := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, hmin x hx⟩

lemma filter_insert_lt_of_mem {a j : ℕ} {s : Finset ℕ} (hmin : ∀ x ∈ s, a < x) (hj : j ∈ s) :
    (insert a s).filter (j < ·) = s.filter (j < ·) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd (hmin j hj) (not_lt.2 hlt.le)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

/-- `OuterCondHit` passes from `insert a s` to `s` when `a` is below every element of `s`. -/
lemma OuterCondHit.of_insert {w : Ω → ℝ} {E : ℕ → Ω → Prop} {a : ℕ} {s : Finset ℕ} {c₀ : ℝ}
    (hmin : ∀ x ∈ s, a < x) (h : OuterCondHit w E (insert a s) c₀) : OuterCondHit w E s c₀ := by
  intro j hj T
  have := h j (Finset.mem_insert_of_mem hj) T
  rwa [filter_insert_lt_of_mem hmin hj] at this

/-- `c₀ = 0` always satisfies `OuterCondHit`. -/
lemma outerCondHit_zero {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (E : ℕ → Ω → Prop) (I : Finset ℕ) :
    OuterCondHit w E I 0 := by
  intro k _ T
  rw [zero_mul]
  exact wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num

lemma abs_exp_neg_mul_card_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |Real.exp (-t * n)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

open Classical in
/-- The pattern decomposition used in the induction step: for any `b`,
`Σ_{T ⊆ s} e^{-t#T} (1[hits_s = T] - b 1[E_a, hits_s = T]) = e^{-t N_s} (1 - b 1[E_a])`. -/
lemma sum_powerset_pattern (E : ℕ → Ω → Prop) (a : ℕ) (s : Finset ℕ) (t b : ℝ) (ω : Ω) :
    ∑ T ∈ s.powerset, Real.exp (-t * T.card) *
        ((if hitPattern E s ω = T then (1 : ℝ) else 0) -
          b * (if E a ω ∧ hitPattern E s ω = T then (1 : ℝ) else 0)) =
      Real.exp (-t * (hitPattern E s ω).card) * (1 - b * (if E a ω then 1 else 0)) := by
  have : ∀ T : Finset ℕ, Real.exp (-t * T.card) *
      ((if hitPattern E s ω = T then (1 : ℝ) else 0) -
        b * (if E a ω ∧ hitPattern E s ω = T then (1 : ℝ) else 0)) =
      if hitPattern E s ω = T then
        Real.exp (-t * T.card) * (1 - b * (if E a ω then 1 else 0)) else 0 := by
    intro T
    by_cases hT : hitPattern E s ω = T
    · by_cases hE : E a ω <;> simp [hT, hE]
    · simp [hT]
  simp_rw [this]
  rw [Finset.sum_ite_eq (s.powerset) (hitPattern E s ω)]
  rw [ite_eq_left_iff.2 fun hn => absurd (hitPattern_mem_powerset E s ω) hn]

open Classical in
/-- **Sequential Chernoff bound (moment generating function).** Under `OuterCondHit w E I c₀`
with `c₀ ≤ 1` and `t ≥ 0`, `Z[e^{-t N}] ≤ (1 - c₀ (1 - e^{-t}))^{#I} Z[1]`, where
`N = #{k ∈ I : E_k}`. -/
theorem wInt_exp_hitCount_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {c₀ t : ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (I : Finset ℕ)
    (h : OuterCondHit w E I c₀) :
    wInt w (fun ω => Real.exp (-t * (hitPattern E I ω).card)) ≤
      (1 - c₀ * (1 - Real.exp (-t))) ^ I.card * wInt w (fun _ => 1) := by
  set a := 1 - Real.exp (-t) with ha_def
  have ha0 : 0 ≤ a := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have ha1 : a ≤ 1 := by have := Real.exp_pos (-t); linarith
  have hρ : 0 ≤ 1 - c₀ * a := by
    rcases le_or_gt 0 c₀ with hc | hc
    · nlinarith
    · nlinarith
  have hsum : ∀ (f : Ω → ℝ), (∀ ω, |f ω| ≤ 1) → Summable fun ω => w ω * f ω :=
    fun f hf => summable_mul_of_abs_le hw hw0 hf
  induction I using Finset.induction_on_min with
  | empty =>
    simp [hitPattern]
  | insert x s hmin ih =>
    have hxs : x ∉ s := fun hx => lt_irrefl x (hmin x hx)
    have hs := ih (h.of_insert hmin)
    have hcond : ∀ T : Finset ℕ,
        c₀ * wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) ≤
          wInt w (fun ω => if E x ω ∧ hitPattern E s ω = T then 1 else 0) := by
      intro T
      have := h x (Finset.mem_insert_self x s) T
      rwa [filter_insert_lt_self hmin] at this
    -- integrands
    set F : ℝ → Finset ℕ → Ω → ℝ := fun b T ω => Real.exp (-t * T.card) *
        ((if hitPattern E s ω = T then (1 : ℝ) else 0) -
          b * (if E x ω ∧ hitPattern E s ω = T then (1 : ℝ) else 0)) with hF
    have hdec : ∀ b, wInt w (fun ω => Real.exp (-t * (hitPattern E s ω).card) *
        (1 - b * (if E x ω then 1 else 0))) =
        ∑ T ∈ s.powerset, Real.exp (-t * T.card) *
          (wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) -
            b * wInt w (fun ω => if E x ω ∧ hitPattern E s ω = T then 1 else 0)) := by
      intro b
      have : (fun ω => Real.exp (-t * (hitPattern E s ω).card) *
          (1 - b * (if E x ω then 1 else 0))) = fun ω => ∑ T ∈ s.powerset, F b T ω := by
        funext ω
        rw [hF]
        exact (sum_powerset_pattern E x s t b ω).symm
      rw [this, wInt_finsetSum]
      · refine Finset.sum_congr rfl fun T _ => ?_
        exact wInt_const_mul_sub (hsum _ fun ω => abs_ite_one_zero_le _)
          (hsum _ fun ω => abs_ite_one_zero_le _) _ _
      · intro T _
        refine summable_mul_of_abs_le hw hw0 (C := 1 + |b|) fun ω => ?_
        rw [hF]
        simp only
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-t * T.card) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)])
        have hab : |(if hitPattern E s ω = T then (1 : ℝ) else 0) -
            b * (if E x ω ∧ hitPattern E s ω = T then (1 : ℝ) else 0)| ≤ 1 + |b| := by
          refine (abs_sub _ _).trans (add_le_add (abs_ite_one_zero_le _) ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg b) (abs_ite_one_zero_le _)
        calc Real.exp (-t * T.card) * _ ≤ 1 * (1 + |b|) :=
              mul_le_mul he hab (abs_nonneg _) zero_le_one
          _ = 1 + |b| := one_mul _
    have hpt : (fun ω => Real.exp (-t * (hitPattern E (insert x s) ω).card)) =
        fun ω => Real.exp (-t * (hitPattern E s ω).card) * (1 - a * (if E x ω then 1 else 0)) := by
      funext ω
      rw [card_hitPattern_insert E hxs ω, ha_def]
      split_ifs
      · rw [mul_add, Real.exp_add]; ring_nf
      · simp
    have h0 : (fun ω => Real.exp (-t * (hitPattern E s ω).card)) =
        fun ω => Real.exp (-t * (hitPattern E s ω).card) * (1 - 0 * (if E x ω then 1 else 0)) := by
      funext ω; ring
    rw [hpt, hdec a, Finset.card_insert_of_notMem hxs, pow_succ]
    calc ∑ T ∈ s.powerset, Real.exp (-t * T.card) *
          (wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) -
            a * wInt w (fun ω => if E x ω ∧ hitPattern E s ω = T then 1 else 0))
        ≤ ∑ T ∈ s.powerset, Real.exp (-t * T.card) *
          ((1 - c₀ * a) * wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) -
            0 * wInt w (fun ω => if E x ω ∧ hitPattern E s ω = T then 1 else 0)) := by
          refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := mul_le_mul_of_nonneg_left (hcond T) ha0
          nlinarith
      _ = (1 - c₀ * a) * wInt w (fun ω => Real.exp (-t * (hitPattern E s ω).card)) := by
          rw [h0, hdec 0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by ring
      _ ≤ (1 - c₀ * a) * ((1 - c₀ * a) ^ s.card * wInt w (fun _ => 1)) :=
          mul_le_mul_of_nonneg_left hs hρ
      _ = _ := by ring

open Classical in
/-- **Sequential Chernoff bound.** Under `OuterCondHit w E I c₀` with `c₀ ≤ 1`, `t ≥ 0`:
`Z[N < M] ≤ e^{t M} (1 - c₀ (1 - e^{-t}))^{#I} Z[1]`. -/
theorem wInt_hitCount_lt_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {c₀ t : ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (I : Finset ℕ)
    (h : OuterCondHit w E I c₀) (M : ℝ) :
    wInt w (fun ω => if ((hitPattern E I ω).card : ℝ) < M then 1 else 0) ≤
      Real.exp (t * M) * (1 - c₀ * (1 - Real.exp (-t))) ^ I.card * wInt w (fun _ => 1) := by
  have hmgf := wInt_exp_hitCount_le hw hw0 E hc₀ ht I h
  have hsE : Summable fun ω => w ω * Real.exp (-t * (hitPattern E I ω).card) :=
    summable_mul_of_abs_le hw hw0 fun ω => abs_exp_neg_mul_card_le ht _
  have hle : wInt w (fun ω => if ((hitPattern E I ω).card : ℝ) < M then 1 else 0) ≤
      wInt w (fun ω => Real.exp (t * M) * Real.exp (-t * (hitPattern E I ω).card)) := by
    refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _)
      (by simpa [mul_left_comm] using hsE.mul_left (Real.exp (t * M))) fun ω => ?_
    split_ifs with hlt
    · rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  have hpull : wInt w (fun ω => Real.exp (t * M) * Real.exp (-t * (hitPattern E I ω).card)) =
      Real.exp (t * M) * wInt w (fun ω => Real.exp (-t * (hitPattern E I ω).card)) := by
    unfold wInt
    rw [← tsum_mul_left]
    exact tsum_congr fun ω => by ring
  calc _ ≤ _ := hle
    _ = _ := hpull
    _ ≤ Real.exp (t * M) * ((1 - c₀ * (1 - Real.exp (-t))) ^ I.card * wInt w (fun _ => 1)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = _ := by ring

end Chernoff

/-! ## B. Finite graphs: Chernoff across the annuli around each point -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The four-current configuration space. -/
abbrev FourCurrentConfig : Type _ :=
  ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) × ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))

open Classical in
/-- The four-current weight restricted to `{u ∈ C₁ ∩ C₂}`. -/
noncomputable def reRootedWeight (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    (x₁ x₃ u : V) (q : FourCurrentConfig G) : ℝ :=
  fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
    (if CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
        CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u
      then 1 else 0)

/-- The event that the set `A u k` meets `C₁ ∩ C₂`. -/
def reRootedHit (A : V → ℕ → Finset V) (x₁ x₃ u : V) (k : ℕ) (q : FourCurrentConfig G) :
    Prop :=
  ∃ v ∈ A u k, CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ v ∧
    CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ v

lemma reRootedWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ u : V)
    (q : FourCurrentConfig G) : 0 ≤ reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u q :=
  mul_nonneg (fourCurrentWeight_nonneg_pz G hβ hJ A₁ B₁ A₂ B₂ q) (by split_ifs <;> norm_num)

open Classical in
lemma summable_reRootedWeight (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    (x₁ x₃ u : V) : Summable (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) :=
  summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _

open Classical in
lemma card_hitPattern_reRootedHit (I : Finset ℕ) (A : V → ℕ → Finset V) (x₁ x₃ u : V)
    (q : FourCurrentConfig G) :
    (hitPattern (fun k q => reRootedHit G A x₁ x₃ u k q) I q).card =
      reRootedHitCount G I A (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
        (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ u := by
  unfold hitPattern reRootedHitCount reRootedHit
  congr 1
  ext j
  simp only [Finset.mem_filter]

open Classical in
lemma fourCurrentReRootedFewSum_eq_wInt (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    (I : Finset ℕ) (A : V → ℕ → Finset V) (M : ℝ) (x₁ x₃ u : V) :
    fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u =
      wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (fun q =>
        if ((hitPattern (fun k q => reRootedHit G A x₁ x₃ u k q) I q).card : ℝ) < M
          then 1 else 0) := by
  unfold fourCurrentReRootedFewSum wInt reRootedWeight
  refine tsum_congr fun q => ?_
  beta_reduce
  rw [card_hitPattern_reRootedHit, mul_assoc]
  congr 1
  split_ifs <;> simp_all

open Classical in
/-- `Σ_u Z[u ∈ C₁ ∩ C₂] ≤ Z[#(C₁ ∩ C₂)]`. -/
lemma sum_wInt_reRootedWeight_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) :
    ∑ u : V, wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (fun _ => 1) ≤
      fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ := by
  unfold wInt fourCurrentIntersectionCardSum
  simp_rw [mul_one]
  rw [← Summable.tsum_finsetSum fun u _ => summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u]
  refine Summable.tsum_le_tsum (fun q => ?_)
    (summable_sum fun u _ => summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
    (summable_fourCurrent_mul_card G β J (hβ := hβ) hJ A₁ B₁ A₂ B₂ x₁ x₃)
  unfold reRootedWeight
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (fourCurrentWeight_nonneg_pz G hβ hJ A₁ B₁ A₂ B₂ q)
  unfold fourCurrentClusterIntersectionCard
  rw [Finset.natCast_card_filter]

open Classical in
/-- **Finite-graph scale reduction.** If around every `u` the hits of `C₁ ∩ C₂` in the sets
`A u k` (`k ∈ I`) satisfy the outer conditional bound with constant `c₀ ≤ 1`, then for `t ≥ 0`,
`Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] ≤ e^{t M} (1 - c₀ (1 - e^{-t}))^{#I} Z[#(C₁ ∩ C₂)]`. -/
theorem sum_fourCurrentReRootedFewSum_le_chernoff {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (I : Finset ℕ)
    (A : V → ℕ → Finset V) (x₁ x₃ : V) {c₀ t : ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t)
    (h : ∀ u, OuterCondHit (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
      (fun k q => reRootedHit G A x₁ x₃ u k q) I c₀) (M : ℝ) :
    ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u ≤
      Real.exp (t * M) * (1 - c₀ * (1 - Real.exp (-t))) ^ I.card *
        fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ := by
  have hK : 0 ≤ Real.exp (t * M) * (1 - c₀ * (1 - Real.exp (-t))) ^ I.card := by
    have ha1 : 1 - Real.exp (-t) ≤ 1 := by have := Real.exp_pos (-t); linarith
    have ha0 : 0 ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have : 0 ≤ 1 - c₀ * (1 - Real.exp (-t)) := by
      rcases le_or_gt 0 c₀ with hc | hc <;> nlinarith
    positivity
  calc ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u
      ≤ ∑ u : V, Real.exp (t * M) * (1 - c₀ * (1 - Real.exp (-t))) ^ I.card *
          wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (fun _ => 1) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [fourCurrentReRootedFewSum_eq_wInt]
        exact wInt_hitCount_lt_le (summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
          (reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u) _ hc₀ ht I (h u) M
    _ = Real.exp (t * M) * (1 - c₀ * (1 - Real.exp (-t))) ^ I.card *
          ∑ u : V, wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (fun _ => 1) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_wInt_reRootedWeight_le G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃) hK

end FiniteGraph

/-! ## C. Infinite volume: the single-scale Prop and the reduction -/

section InfiniteVolume

/-- **Named Prop (P35-C1): single-scale conditional hitting at regular scales.**
Eventually in `R`, for every quadruple in `B_{2R}` with six pairwise sup-distances `≥ L R`,
eventually in the box size `n`, in the free box `B_n` at `β_c(4)`, for every `u ∈ B_n`: given
`u ∈ C₁ ∩ C₂` and the pattern of which larger regular annuli `A_j(u)` (`j ∈ ivScaleSet (L R)`,
`j > k`) meet `C₁ ∩ C₂`, the annulus `A_k(u)` meets `C₁ ∩ C₂` with conditional weight `≥ c₀`. -/
def InfVol4ScaleConditionalHit (L : ℕ → ℕ) (c₀ : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n) (u : {v // v ∈ boxFinset 4 n}),
      OuterCondHit
        (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
        (fun k q => reRootedHit (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q)
        (ivScaleSet (L R)) c₀

/-- Sanity: `c₀ = 0` always holds, so the Prop has content only for `c₀ > 0`. -/
theorem infVol4ScaleConditionalHit_zero (L : ℕ → ℕ) : InfVol4ScaleConditionalHit L 0 :=
  Eventually.of_forall fun _ _ _ _ _ _ => Eventually.of_forall fun _ _ _ _ _ _ =>
    outerCondHit_zero (reRootedWeight_nonneg _ betaC_four_pos.le
      (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ _) _ _

lemma ivScaleSet_card (L : ℕ) : (ivScaleSet L).card = ivScaleCount L := rfl

/-- **Reduction (P35-C1):** for `c₀ ≤ 1`, `t ≥ 0` and any `M`, the single-scale Prop gives the
re-rooted clustering Prop with `ε R = e^{t M R} (1 - c₀ (1 - e^{-t}))^{K R}`, where `K R` is the
number of regular scales below `log₄ (L R) - 1`. -/
theorem infVol4ReRootedClustering_of_scaleConditionalHit {L : ℕ → ℕ} {c₀ t : ℝ}
    (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (M : ℕ → ℝ) (h : InfVol4ScaleConditionalHit L c₀) :
    InfVol4ReRootedClustering L M fun R =>
      Real.exp (t * M R) * (1 - c₀ * (1 - Real.exp (-t))) ^ ivScaleCount (L R) := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄
  rw [← ivScaleSet_card]
  exact sum_fourCurrentReRootedFewSum_le_chernoff _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ _ _ hc₀ ht (hn h₁ h₂ h₃ h₄) (M R)

/-- A choice of `δ > 0` with `e^δ ρ < 1`, for `0 < ρ < 1`. -/
lemma exists_exp_mul_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ Real.exp δ * ρ < 1 := by
  refine ⟨Real.log (1 / ρ) / 2, ?_, ?_⟩
  · have : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
    linarith
  · have hpos : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
    have hlt : Real.exp (Real.log (1 / ρ) / 2) < Real.exp (Real.log (1 / ρ)) :=
      Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_log (by positivity)] at hlt
    calc Real.exp (Real.log (1 / ρ) / 2) * ρ < 1 / ρ * ρ := mul_lt_mul_of_pos_right hlt hρ0
      _ = 1 := by field_simp

/-- With `M = ivAmpMult δ L`, `t = 1` and `e^δ ρ < 1`, the error `ε R` of
`infVol4ReRootedClustering_of_scaleConditionalHit` tends to `0`. -/
lemma tendsto_scaleChernoff_error {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ0 : 0 ≤ ρ) (hlt : Real.exp δ * ρ < 1) :
    Tendsto (fun R => Real.exp (1 * ivAmpMult δ L R) * ρ ^ ivScaleCount (L R)) atTop
      (nhds 0) := by
  set q := Real.exp δ * ρ with hq
  have hq0 : 0 ≤ q := by positivity
  have hK : Tendsto (fun R => ivScaleCount (L R)) atTop atTop := tendsto_ivScaleCount.comp hL
  have hup : Tendsto (fun R => Real.exp 1 * q ^ ivScaleCount (L R)) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hlt).comp hK).const_mul
      (Real.exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun R => by positivity) fun R => ?_
  have hmax : ivAmpMult δ L R ≤ 1 + δ * ivScaleCount (L R) := by
    unfold ivAmpMult
    refine max_le (by nlinarith [(Nat.cast_nonneg (ivScaleCount (L R)) : (0 : ℝ) ≤ _)]) ?_
    linarith
  calc Real.exp (1 * ivAmpMult δ L R) * ρ ^ ivScaleCount (L R)
      ≤ Real.exp (1 + δ * ivScaleCount (L R)) * ρ ^ ivScaleCount (L R) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = Real.exp 1 * q ^ ivScaleCount (L R) := by
        rw [Real.exp_add, hq, mul_pow, mul_comm δ, Real.exp_nat_mul]
        ring

/-- **Reduction with ADC's multiplicity:** for `0 < c₀ ≤ 1` and `L → ∞`, the single-scale Prop
gives `δ > 0` and `ε ≥ 0`, `ε → 0`, with `InfVol4ReRootedClustering L (ivAmpMult δ L) ε`. -/
theorem exists_reRootedClustering_ivAmpMult_of_scaleConditionalHit {L : ℕ → ℕ}
    (hL : Tendsto L atTop atTop) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (h : InfVol4ScaleConditionalHit L c₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℕ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (nhds 0) ∧
      InfVol4ReRootedClustering L (ivAmpMult δ L) ε := by
  set ρ := 1 - c₀ * (1 - Real.exp (-1)) with hρ
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hρ0 : 0 < ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  obtain ⟨δ, hδ, hlt⟩ := exists_exp_mul_lt_one hρ0 hρ1
  refine ⟨δ, hδ, fun R => Real.exp (1 * ivAmpMult δ L R) * ρ ^ ivScaleCount (L R),
    fun R => by positivity, tendsto_scaleChernoff_error hL hδ hρ0.le hlt, ?_⟩
  exact infVol4ReRootedClustering_of_scaleConditionalHit hc₁ zero_le_one (ivAmpMult δ L) h

/-- **Headline (P35-C1 single-scale input only):** at `L R = ⌊R^{1/4}⌋`, if
`InfVol4ScaleConditionalHit L c₀` holds for some `0 < c₀ ≤ 1`, then the normalised Wick
deviation of the block spin `T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free state
tends to `0`, and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_scaleConditionalHit {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (h : InfVol4ScaleConditionalHit (fun R => Nat.sqrt (Nat.sqrt R)) c₀) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨δ, hδ, ε, hε, hεt, hcl⟩ := exists_reRootedClustering_ivAmpMult_of_scaleConditionalHit
    (tendsto_nat_sqrt_atTop.comp tendsto_nat_sqrt_atTop) hc₀ hc₁ h
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted_scales hδ hε hεt hcl

end InfiniteVolume

end Triviality
end Ising
end StatMech
