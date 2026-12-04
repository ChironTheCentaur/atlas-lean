/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedScaleReduction

/-!
# Single-scale hitting with a mixing error (P35-C2)

PR #103 (`ADCReRootedScaleReduction`) reduced the 4D critical Wick limit to the named Prop
`InfVol4ScaleConditionalHit L c₀`: for every `u ∈ B_n`, every regular scale `k` and **every**
hit pattern `T` of the larger annuli around `u`,
`c₀ · Z_u[hits above k = T] ≤ Z_u[A_k(u) meets C₁ ∩ C₂, hits above k = T]`,
where `Z_u` is the four-current weight restricted to `{u ∈ C₁ ∩ C₂}`.

## Why that form is re-specified here

That Prop has no error term and asks for every pattern `T` separately. A pattern of weight
`Z_u[T] ≪ Z_u[1]` (for instance "no larger annulus is hit") is exactly the kind of event an
additive mixing estimate, `|P[E ∩ F] - P[E] P[F]| ≤ η`, says nothing about: for `P[F] ≤ η` the
estimate is empty. Lower bounds obtained by mixing therefore do not give #103's form.

What one additive estimate does give is a bound on the **total deficit** over the patterns: the
patterns with `c₀ Z_u[T] > Z_u[E_k, T]` unite into a single outer event `F₊`, so
`Σ_T (c₀ Z_u[T] - Z_u[E_k, T])⁺ = c₀ Z_u[F₊] - Z_u[E_k ∩ F₊]`, which `P[E_k] ≥ c₀` plus mixing
bounds by `η Z_u[1]`. Summing over `u` against `Σ_u Z_u[1] ≤ Z[#(C₁ ∩ C₂)]` also absorbs the
points `u` near the sources or the box boundary, which #103's Prop had to treat uniformly.

## Proved without hypotheses

* `wInt_exp_hitCount_le_deficit` (any type `Ω`, summable `w ≥ 0`): with
  `D_k = condHitDeficit w E I c₀ k = Σ_T (c₀ Z[T] - Z[E_k, T])⁺`, `a = 1 - e^{-t}`,
  `ρ = 1 - c₀ a`, `t ≥ 0`, `c₀ ≤ 1`:
  `Z[e^{-t N}] ≤ ρ^{#I} Z[1] + a Σ_{k ∈ I} ρ^{#{j ∈ I : j < k}} D_k`.
  With all `D_k = 0` this is #103's `wInt_exp_hitCount_le`.
* `sum_rank_pow_eq_geom`: `Σ_{k ∈ I} ρ^{#{j ∈ I : j < k}} = Σ_{i < #I} ρ^i`.
* `sum_fourCurrentReRootedFewSum_le_mixing` (finite graphs): if for every `k ∈ I`,
  `Σ_u D_{u,k} ≤ η Z[#(C₁ ∩ C₂)]`, then
  `Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] ≤ e^{t M} (ρ^{#I} + a η Σ_{i < #I} ρ^i) Z[#(C₁ ∩ C₂)]`.

## Named Prop

`InfVol4ScaleMixingHit L c₀ η`: eventually in `R`, for every `L R`-separated quadruple in
`B_{2R}`, eventually in `n`, in `B_n` at `β_c(4)`, for every regular scale `k`,
`Σ_{u ∈ B_n} D_{u,k} ≤ η R · Z[#(C₁ ∩ C₂)]`.

* `infVol4ScaleMixingHit_of_scaleConditionalHit`: #103's Prop with `c₀` gives this one with
  `η = 0`, so the new Prop is weaker (a better target).
* `infVol4ScaleMixingHit_self`: for `c₀ ≥ 0`, `η ≡ c₀` always holds. The content is `η → 0`.

## Headlines

* `infVol4ReRootedClustering_of_scaleMixingHit`: the Prop gives
  `InfVol4ReRootedClustering L M ε` with `ε = e^{t M} (ρ^K + a η Σ_{i<K} ρ^i)`.
* `exists_reRootedClustering_of_scaleMixingHit`: for `0 < c₀ ≤ 1`, `η ≥ 0`, `η → 0` and
  `L → ∞`, there are `M > 0`, `M → ∞` and `ε ≥ 0`, `ε → 0`, with the re-rooted clustering Prop.
  (`M` grows like `log (ρ^K + η / c₀)^{-1/2}`, slower than ADC's `δ K` when `η` decays slowly;
  #71 needs only `M → ∞`.)
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_scaleMixingHit`: at `L R = ⌊R^{1/4}⌋`,
  `InfVol4ScaleMixingHit L c₀ η` with `0 < c₀ ≤ 1`, `η ≥ 0`, `η → 0` alone gives the 4D
  block-spin Wick limit and `m₂ → ∞`.

What stays open is the analytic input itself: an unconditional single-annulus hit lower bound
plus a random-current mixing estimate strong enough to give `η → 0` for the cluster events
`{A_k(u) meets C₁ ∩ C₂}` (Aizenman–Duminil-Copin 2021, §§5–6). Those cluster events are not
measurable with respect to the currents in a box or outside it, which is where the work in
ADC's §6 lies.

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

/-! ## A. Sequential Chernoff with a summed deficit -/

section Deficit

variable {Ω : Type*}

open Classical in
/-- **Conditional hitting deficit at scale `k`:**
`D_k = Σ_{T ⊆ {j ∈ I : k < j}} (c₀ Z[hits above k = T] - Z[E_k, hits above k = T])⁺`. -/
noncomputable def condHitDeficit (w : Ω → ℝ) (E : ℕ → Ω → Prop) (I : Finset ℕ) (c₀ : ℝ)
    (k : ℕ) : ℝ :=
  ∑ T ∈ (I.filter (k < ·)).powerset,
    max 0 (c₀ * wInt w (fun ω => if hitPattern E (I.filter (k < ·)) ω = T then 1 else 0) -
      wInt w (fun ω => if E k ω ∧ hitPattern E (I.filter (k < ·)) ω = T then 1 else 0))

lemma condHitDeficit_nonneg (w : Ω → ℝ) (E : ℕ → Ω → Prop) (I : Finset ℕ) (c₀ : ℝ)
    (k : ℕ) : 0 ≤ condHitDeficit w E I c₀ k :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- `OuterCondHit` (#103) makes every deficit vanish. -/
lemma condHitDeficit_eq_zero_of_outerCondHit {w : Ω → ℝ} {E : ℕ → Ω → Prop} {I : Finset ℕ}
    {c₀ : ℝ} (h : OuterCondHit w E I c₀) {k : ℕ} (hk : k ∈ I) :
    condHitDeficit w E I c₀ k = 0 := by
  unfold condHitDeficit
  refine Finset.sum_eq_zero fun T _ => ?_
  exact max_eq_left (by linarith [h k hk T])

/-- The deficit is at most `c₀ Z[1]` when `c₀ ≥ 0`. -/
lemma condHitDeficit_le_self {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) (I : Finset ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ) :
    condHitDeficit w E I c₀ k ≤ c₀ * wInt w (fun _ => 1) := by
  classical
  set s := I.filter (k < ·)
  have hsum : ∀ T : Finset ℕ,
      Summable fun ω => w ω * (if hitPattern E s ω = T then (1 : ℝ) else 0) :=
    fun T => summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _
  have hpart : wInt w (fun _ => 1) =
      ∑ T ∈ s.powerset, wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) := by
    rw [← wInt_finsetSum _ _ fun T _ => hsum T]
    congr 1
    funext ω
    rw [Finset.sum_ite_eq s.powerset (hitPattern E s ω)]
    rw [ite_eq_left (hitPattern_mem_powerset E s ω)]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => max_le ?_ ?_
  · exact mul_nonneg hc₀ (wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num)
  · have : 0 ≤ wInt w (fun ω => if E k ω ∧ hitPattern E s ω = T then 1 else 0) :=
      wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num
    linarith

lemma filter_insert_lt_lt_of_mem {a k : ℕ} {s : Finset ℕ} (hmin : ∀ x ∈ s, a < x)
    (hk : k ∈ s) : (insert a s).filter (· < k) = insert a (s.filter (· < k)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hlt⟩
  · rintro (rfl | ⟨hx, hlt⟩)
    · exact ⟨Or.inl rfl, hmin k hk⟩
    · exact ⟨Or.inr hx, hlt⟩

lemma filter_insert_lt_min {a : ℕ} {s : Finset ℕ} (hmin : ∀ x ∈ s, a < x) :
    (insert a s).filter (· < a) = ∅ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
  rintro (rfl | hx) hlt
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt (hmin x hx)

lemma card_filter_insert_lt_of_mem {a k : ℕ} {s : Finset ℕ} (hmin : ∀ x ∈ s, a < x)
    (hk : k ∈ s) :
    ((insert a s).filter (· < k)).card = (s.filter (· < k)).card + 1 := by
  rw [filter_insert_lt_lt_of_mem hmin hk, Finset.card_insert_of_notMem]
  intro hm
  exact lt_irrefl a (hmin a (Finset.mem_filter.1 hm).1)

lemma condHitDeficit_insert_of_mem {w : Ω → ℝ} {E : ℕ → Ω → Prop} {a k : ℕ} {s : Finset ℕ}
    {c₀ : ℝ} (hmin : ∀ x ∈ s, a < x) (hk : k ∈ s) :
    condHitDeficit w E (insert a s) c₀ k = condHitDeficit w E s c₀ k := by
  unfold condHitDeficit
  rw [filter_insert_lt_of_mem hmin hk]

/-- **Rank sum is geometric:** `Σ_{k ∈ I} ρ^{#{j ∈ I : j < k}} = Σ_{i < #I} ρ^i`. -/
theorem sum_rank_pow_eq_geom (ρ : ℝ) (I : Finset ℕ) :
    ∑ k ∈ I, ρ ^ (I.filter (· < k)).card = ∑ i ∈ Finset.range I.card, ρ ^ i := by
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert x s hmin ih =>
    have hxs : x ∉ s := fun hx => lt_irrefl x (hmin x hx)
    rw [Finset.sum_insert hxs, filter_insert_lt_min hmin, Finset.card_empty, pow_zero,
      Finset.card_insert_of_notMem hxs, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.sum_congr rfl fun k hk => by rw [card_filter_insert_lt_of_mem hmin hk]]
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ih]

/-- For `0 ≤ ρ < 1`: `(1 - ρ) Σ_{i < K} ρ^i ≤ 1`. -/
lemma one_sub_mul_geom_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (K : ℕ) :
    (1 - ρ) * ∑ i ∈ Finset.range K, ρ ^ i ≤ 1 := by
  rw [mul_neg_geom_sum]
  have := pow_nonneg hρ0 K
  linarith

open Classical in
/-- The pattern decomposition of #103's induction step, as a lemma:
`Z[e^{-t N_s} (1 - b 1[E_a])] = Σ_{T ⊆ s} e^{-t #T} (Z[T] - b Z[E_a, T])`. -/
lemma wInt_exp_step_decomp {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) (a : ℕ) (s : Finset ℕ) (t b : ℝ) :
    wInt w (fun ω => Real.exp (-t * (hitPattern E s ω).card) *
        (1 - b * (if E a ω then 1 else 0))) =
      ∑ T ∈ s.powerset, Real.exp (-t * T.card) *
        (wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) -
          b * wInt w (fun ω => if E a ω ∧ hitPattern E s ω = T then 1 else 0)) := by
  have hsum : ∀ (f : Ω → ℝ), (∀ ω, |f ω| ≤ 1) → Summable fun ω => w ω * f ω :=
    fun f hf => summable_mul_of_abs_le hw hw0 hf
  set F : Finset ℕ → Ω → ℝ := fun T ω => Real.exp (-t * T.card) *
      ((if hitPattern E s ω = T then (1 : ℝ) else 0) -
        b * (if E a ω ∧ hitPattern E s ω = T then (1 : ℝ) else 0)) with hF
  have : (fun ω => Real.exp (-t * (hitPattern E s ω).card) *
      (1 - b * (if E a ω then 1 else 0))) = fun ω => ∑ T ∈ s.powerset, F T ω := by
    funext ω
    rw [hF]
    exact (sum_powerset_pattern E a s t b ω).symm
  rw [this, wInt_finsetSum]
  · refine Finset.sum_congr rfl fun T _ => ?_
    exact wInt_const_mul_sub (hsum _ fun ω => abs_ite_one_zero_le _)
      (hsum _ fun ω => abs_ite_one_zero_le _) _ _
  · intro T _
    refine summable_mul_of_abs_le hw hw0 (C := (1 + |b|) * Real.exp (-t * T.card))
      fun ω => ?_
    rw [hF]
    simp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (abs_sub _ _).trans (add_le_add (abs_ite_one_zero_le _) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg b) (abs_ite_one_zero_le _)

open Classical in
/-- **Sequential Chernoff with a deficit (moment generating function).** For `c₀ ≤ 1`,
`t ≥ 0`, `a = 1 - e^{-t}`, `ρ = 1 - c₀ a`:
`Z[e^{-t N}] ≤ ρ^{#I} Z[1] + a Σ_{k ∈ I} ρ^{#{j ∈ I : j < k}} D_k`. No conditional bound is
assumed: the deficits `D_k` carry all the failure. -/
theorem wInt_exp_hitCount_le_deficit {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {c₀ t : ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (I : Finset ℕ) :
    wInt w (fun ω => Real.exp (-t * (hitPattern E I ω).card)) ≤
      (1 - c₀ * (1 - Real.exp (-t))) ^ I.card * wInt w (fun _ => 1) +
        (1 - Real.exp (-t)) * ∑ k ∈ I, (1 - c₀ * (1 - Real.exp (-t))) ^
          (I.filter (· < k)).card * condHitDeficit w E I c₀ k := by
  set a := 1 - Real.exp (-t) with ha_def
  set ρ := 1 - c₀ * a with hρ_def
  have ha0 : 0 ≤ a := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have ha1 : a ≤ 1 := by have := Real.exp_pos (-t); linarith
  have hρ : 0 ≤ ρ := by
    rcases le_or_gt 0 c₀ with hc | hc
    · nlinarith
    · nlinarith
  induction I using Finset.induction_on_min with
  | empty =>
    simp [hitPattern]
  | insert x s hmin ih =>
    have hxs : x ∉ s := fun hx => lt_irrefl x (hmin x hx)
    -- the deficit at the new (smallest) scale
    have hDx : condHitDeficit w E (insert x s) c₀ x =
        ∑ T ∈ s.powerset, max 0
          (c₀ * wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) -
            wInt w (fun ω => if E x ω ∧ hitPattern E s ω = T then 1 else 0)) := by
      unfold condHitDeficit
      rw [filter_insert_lt_self hmin]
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
    have hstep : wInt w (fun ω => Real.exp (-t * (hitPattern E (insert x s) ω).card)) ≤
        ρ * wInt w (fun ω => Real.exp (-t * (hitPattern E s ω).card)) +
          a * condHitDeficit w E (insert x s) c₀ x := by
      rw [hpt, wInt_exp_step_decomp hw hw0 E x s t a, hDx, h0,
        wInt_exp_step_decomp hw hw0 E x s t 0, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ => ?_
      set Z := wInt w (fun ω => if hitPattern E s ω = T then 1 else 0)
      set ZE := wInt w (fun ω => if E x ω ∧ hitPattern E s ω = T then 1 else 0)
      have he0 : 0 < Real.exp (-t * T.card) := Real.exp_pos _
      have he1 : Real.exp (-t * T.card) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)])
      have hm0 : 0 ≤ max 0 (c₀ * Z - ZE) := le_max_left _ _
      have hm1 : c₀ * Z - ZE ≤ max 0 (c₀ * Z - ZE) := le_max_right _ _
      have hkey : Z - a * ZE ≤ ρ * (Z - 0 * ZE) + a * max 0 (c₀ * Z - ZE) := by
        rw [hρ_def]; nlinarith [mul_le_mul_of_nonneg_left hm1 ha0]
      calc Real.exp (-t * T.card) * (Z - a * ZE)
          ≤ Real.exp (-t * T.card) * (ρ * (Z - 0 * ZE) + a * max 0 (c₀ * Z - ZE)) :=
            mul_le_mul_of_nonneg_left hkey he0.le
        _ = ρ * (Real.exp (-t * T.card) * (Z - 0 * ZE)) +
              Real.exp (-t * T.card) * (a * max 0 (c₀ * Z - ZE)) := by ring
        _ ≤ ρ * (Real.exp (-t * T.card) * (Z - 0 * ZE)) + a * max 0 (c₀ * Z - ZE) := by
            have : 0 ≤ a * max 0 (c₀ * Z - ZE) := mul_nonneg ha0 hm0
            nlinarith
    have hrank : ∑ k ∈ insert x s, ρ ^ ((insert x s).filter (· < k)).card *
          condHitDeficit w E (insert x s) c₀ k =
        condHitDeficit w E (insert x s) c₀ x +
          ρ * ∑ k ∈ s, ρ ^ (s.filter (· < k)).card * condHitDeficit w E s c₀ k := by
      rw [Finset.sum_insert hxs, filter_insert_lt_min hmin, Finset.card_empty, pow_zero,
        one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [card_filter_insert_lt_of_mem hmin hk, condHitDeficit_insert_of_mem hmin hk, pow_succ]
      ring
    rw [hrank, Finset.card_insert_of_notMem hxs, pow_succ]
    calc _ ≤ _ := hstep
      _ ≤ ρ * (ρ ^ s.card * wInt w (fun _ => 1) +
            a * ∑ k ∈ s, ρ ^ (s.filter (· < k)).card * condHitDeficit w E s c₀ k) +
            a * condHitDeficit w E (insert x s) c₀ x := by
          have := mul_le_mul_of_nonneg_left ih hρ
          linarith
      _ = _ := by ring

open Classical in
/-- From a moment-generating bound to the lower tail: `Z[N < M] ≤ e^{t M} B` whenever
`Z[e^{-t N}] ≤ B`. -/
lemma wInt_hitCount_lt_le_of_mgf {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {t : ℝ} (ht : 0 ≤ t) (I : Finset ℕ) {B : ℝ}
    (hmgf : wInt w (fun ω => Real.exp (-t * (hitPattern E I ω).card)) ≤ B) (M : ℝ) :
    wInt w (fun ω => if ((hitPattern E I ω).card : ℝ) < M then 1 else 0) ≤
      Real.exp (t * M) * B := by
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
    _ ≤ _ := mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le

end Deficit

/-! ## B. Finite graphs: summed deficit around every point -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Finite-graph scale reduction with a mixing deficit.** If for every `k ∈ I` the deficits
around all points sum to at most `η Z[#(C₁ ∩ C₂)]`, then for `c₀ ≤ 1`, `t ≥ 0`:
`Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] ≤ e^{t M} (ρ^{#I} + a η Σ_{i < #I} ρ^i) Z[#(C₁ ∩ C₂)]`. -/
theorem sum_fourCurrentReRootedFewSum_le_mixing {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (I : Finset ℕ)
    (A : V → ℕ → Finset V) (x₁ x₃ : V) {c₀ t η : ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t)
    (h : ∀ k ∈ I, ∑ u : V, condHitDeficit (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
      (fun k q => reRootedHit G A x₁ x₃ u k q) I c₀ k ≤
        η * fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃) (M : ℝ) :
    ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u ≤
      Real.exp (t * M) * ((1 - c₀ * (1 - Real.exp (-t))) ^ I.card +
        (1 - Real.exp (-t)) * η *
          ∑ i ∈ Finset.range I.card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) *
        fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ := by
  set a := 1 - Real.exp (-t) with ha_def
  set ρ := 1 - c₀ * a with hρ_def
  set Zs := fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃
  set w := fun u => reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u
  set D := fun u k => condHitDeficit (w u) (fun k q => reRootedHit G A x₁ x₃ u k q) I c₀ k
  have ha0 : 0 ≤ a := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hρ : 0 ≤ ρ := by
    have ha1 : a ≤ 1 := by have := Real.exp_pos (-t); linarith
    rcases le_or_gt 0 c₀ with hc | hc <;> nlinarith
  have hZu := sum_wInt_reRootedWeight_le G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃
  calc ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u
      ≤ ∑ u : V, Real.exp (t * M) * (ρ ^ I.card * wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ I, ρ ^ (I.filter (· < k)).card * D u k) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [fourCurrentReRootedFewSum_eq_wInt]
        exact wInt_hitCount_lt_le_of_mgf (summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
          (reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u) _ ht I
          (wInt_exp_hitCount_le_deficit (summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
            (reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u) _ hc₀ ht I) M
    _ = Real.exp (t * M) * (ρ ^ I.card * ∑ u : V, wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ I, ρ ^ (I.filter (· < k)).card * ∑ u : V, D u k) := by
        have hswap : ∑ u : V, ∑ k ∈ I, ρ ^ (I.filter (· < k)).card * D u k =
            ∑ k ∈ I, ρ ^ (I.filter (· < k)).card * ∑ u : V, D u k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap]
    _ ≤ Real.exp (t * M) * (ρ ^ I.card * Zs +
          a * ∑ k ∈ I, ρ ^ (I.filter (· < k)).card * (η * Zs)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
        · exact mul_le_mul_of_nonneg_left hZu (pow_nonneg hρ _)
        · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) ha0
          exact mul_le_mul_of_nonneg_left (h k hk) (pow_nonneg hρ _)
    _ = _ := by
        rw [← Finset.sum_mul, sum_rank_pow_eq_geom]
        ring

end FiniteGraph

/-! ## C. Infinite volume: the mixing-deficit Prop and the reduction -/

section InfiniteVolume

/-- **Named Prop (P35-C2): single-scale hitting with a summed mixing deficit.**
Eventually in `R`, for every quadruple in `B_{2R}` with six pairwise sup-distances `≥ L R`,
eventually in the box size `n`, in the free box `B_n` at `β_c(4)`, for every regular scale
`k ∈ ivScaleSet (L R)`: `Σ_{u ∈ B_n} D_{u,k} ≤ η R · Z[#(C₁ ∩ C₂)]`, where
`D_{u,k} = Σ_T (c₀ Z_u[hits above k = T] - Z_u[A_k(u) meets C₁ ∩ C₂, hits above k = T])⁺` and
`Z_u` is the four-current weight restricted to `{u ∈ C₁ ∩ C₂}`. -/
def InfVol4ScaleMixingHit (L : ℕ → ℕ) (c₀ : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ ivScaleSet (L R),
      ∑ u : {v // v ∈ boxFinset 4 n},
          condHitDeficit
            (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
              (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
            (fun k q => reRootedHit (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q)
            (ivScaleSet (L R)) c₀ k ≤
        η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- **#103's Prop is the zero-deficit case:** `InfVol4ScaleConditionalHit L c₀` gives
`InfVol4ScaleMixingHit L c₀ 0`. -/
theorem infVol4ScaleMixingHit_of_scaleConditionalHit {L : ℕ → ℕ} {c₀ : ℝ}
    (h : InfVol4ScaleConditionalHit L c₀) : InfVol4ScaleMixingHit L c₀ fun _ => 0 := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk
  rw [zero_mul]
  refine le_of_eq (Finset.sum_eq_zero fun u _ => ?_)
  exact condHitDeficit_eq_zero_of_outerCondHit (hn h₁ h₂ h₃ h₄ u) hk

/-- **Sanity:** for `c₀ ≥ 0`, `η ≡ c₀` always holds; the content of the Prop is `η → 0`. -/
theorem infVol4ScaleMixingHit_self (L : ℕ → ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    InfVol4ScaleMixingHit L c₀ fun _ => c₀ := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine (Finset.sum_le_sum fun u _ => condHitDeficit_le_self
    (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ _ hc₀ k).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _) hc₀

/-- **Reduction (P35-C2):** for `c₀ ≤ 1`, `t ≥ 0` and any `M`, the mixing-deficit Prop gives
the re-rooted clustering Prop with
`ε R = e^{t M R} (ρ^{K R} + a η R Σ_{i < K R} ρ^i)`, `a = 1 - e^{-t}`, `ρ = 1 - c₀ a`,
`K R` the number of regular scales below `log₄ (L R) - 1`. -/
theorem infVol4ReRootedClustering_of_scaleMixingHit {L : ℕ → ℕ} {c₀ t : ℝ} {η : ℕ → ℝ}
    (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (M : ℕ → ℝ) (h : InfVol4ScaleMixingHit L c₀ η) :
    InfVol4ReRootedClustering L M fun R =>
      Real.exp (t * M R) * ((1 - c₀ * (1 - Real.exp (-t))) ^ ivScaleCount (L R) +
        (1 - Real.exp (-t)) * η R *
          ∑ i ∈ Finset.range (ivScaleCount (L R)), (1 - c₀ * (1 - Real.exp (-t))) ^ i) := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄
  rw [← ivScaleSet_card]
  exact sum_fourCurrentReRootedFewSum_le_mixing _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ _ _ hc₀ ht (hn h₁ h₂ h₃ h₄) (M R)

/-- The error with `t = 1` is at most `e^{M} (ρ^K + η / c₀)` for `0 < c₀`, `η ≥ 0`. -/
lemma mixingError_le {c₀ η m : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hη : 0 ≤ η) (K : ℕ) :
    Real.exp (1 * m) * ((1 - c₀ * (1 - Real.exp (-1))) ^ K +
        (1 - Real.exp (-1)) * η *
          ∑ i ∈ Finset.range K, (1 - c₀ * (1 - Real.exp (-1))) ^ i) ≤
      Real.exp m * ((1 - c₀ * (1 - Real.exp (-1))) ^ K + η / c₀) := by
  set a := 1 - Real.exp (-1)
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have ha0 : 0 < a := by simp only [a]; linarith
  have ha1 : a ≤ 1 := by simp only [a]; linarith
  have hρ0 : 0 ≤ 1 - c₀ * a := by nlinarith
  have hgeom := one_sub_mul_geom_le_one hρ0 K
  have hS : a * ∑ i ∈ Finset.range K, (1 - c₀ * a) ^ i ≤ 1 / c₀ := by
    rw [le_div_iff₀ hc₀]
    have : (1 - (1 - c₀ * a)) = c₀ * a := by ring
    rw [this] at hgeom
    linarith
  rw [one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have : a * η * ∑ i ∈ Finset.range K, (1 - c₀ * a) ^ i ≤ η / c₀ := by
    calc a * η * ∑ i ∈ Finset.range K, (1 - c₀ * a) ^ i
        = η * (a * ∑ i ∈ Finset.range K, (1 - c₀ * a) ^ i) := by ring
      _ ≤ η * (1 / c₀) := mul_le_mul_of_nonneg_left hS hη
      _ = η / c₀ := by ring
  linarith

/-- `e^{max 1 (log g⁻¹)} g² ≤ e g² + g` for `g > 0`. -/
lemma exp_max_log_inv_mul_sq_le {g : ℝ} (hg : 0 < g) :
    Real.exp (max 1 (Real.log g⁻¹)) * g ^ 2 ≤ Real.exp 1 * g ^ 2 + g := by
  have hsplit : Real.exp (max 1 (Real.log g⁻¹)) ≤ Real.exp 1 + Real.exp (Real.log g⁻¹) := by
    rcases le_total 1 (Real.log g⁻¹) with h | h
    · rw [max_eq_right h]; linarith [Real.exp_pos 1]
    · rw [max_eq_left h]; linarith [Real.exp_pos (Real.log g⁻¹)]
  rw [Real.exp_log (inv_pos.2 hg)] at hsplit
  have : g⁻¹ * g ^ 2 = g := by field_simp
  nlinarith [sq_nonneg g]

/-- **Reduction with a vanishing mixing error:** for `0 < c₀ ≤ 1`, `η ≥ 0`, `η → 0` and
`L → ∞`, there are `M > 0` with `M → ∞` and `ε ≥ 0` with `ε → 0` such that
`InfVol4ReRootedClustering L M ε`. -/
theorem exists_reRootedClustering_of_scaleMixingHit {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R)
    (hηt : Tendsto η atTop (nhds 0)) (h : InfVol4ScaleMixingHit L c₀ η) :
    ∃ M ε : ℕ → ℝ, (∀ R, 0 < M R) ∧ Tendsto M atTop atTop ∧ (∀ R, 0 ≤ ε R) ∧
      Tendsto ε atTop (nhds 0) ∧ InfVol4ReRootedClustering L M ε := by
  set ρ := 1 - c₀ * (1 - Real.exp (-1)) with hρ
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hρ0 : 0 < ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  set f : ℕ → ℝ := fun R => ρ ^ ivScaleCount (L R) + η R / c₀ with hf
  have hf0 : ∀ R, 0 < f R := fun R => by
    have := hη R
    have : 0 ≤ η R / c₀ := div_nonneg this hc₀.le
    have := pow_pos hρ0 (ivScaleCount (L R))
    simp only [hf]; linarith
  have hft : Tendsto f atTop (nhds 0) := by
    have hK : Tendsto (fun R => ivScaleCount (L R)) atTop atTop :=
      tendsto_ivScaleCount.comp hL
    have h1 : Tendsto (fun R => ρ ^ ivScaleCount (L R)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hK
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
  refine ⟨M, fun R => Real.exp (1 * M R) * (ρ ^ ivScaleCount (L R) +
      (1 - Real.exp (-1)) * η R * ∑ i ∈ Finset.range (ivScaleCount (L R)), ρ ^ i),
    fun R => lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun R => ?_, ?_,
    infVol4ReRootedClustering_of_scaleMixingHit hc₁ zero_le_one M h⟩
  · -- `M → ∞`
    have hg' : Tendsto g atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, Eventually.of_forall hg0⟩
    have hlog : Tendsto (fun R => Real.log (g R)⁻¹) atTop atTop :=
      Real.tendsto_log_atTop.comp hg'.inv_tendsto_nhdsGT_zero
    exact tendsto_atTop_mono (fun R => le_max_right _ _) hlog
  · have := hη R
    have ha : 0 ≤ 1 - Real.exp (-1) := by linarith
    positivity
  · -- `ε → 0`, squeezed by `e f + g`
    have hup : Tendsto (fun R => Real.exp 1 * f R + g R) atTop (nhds 0) := by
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

/-- **Headline (P35-C2 mixing input only):** at `L R = ⌊R^{1/4}⌋`, if
`InfVol4ScaleMixingHit L c₀ η` holds for some `0 < c₀ ≤ 1` and some `η ≥ 0` with `η → 0`, then
the normalised Wick deviation of the block spin `T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical
infinite-volume free state tends to `0`, and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_scaleMixingHit {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R)
    (hηt : Tendsto η atTop (nhds 0))
    (h : InfVol4ScaleMixingHit (fun R => Nat.sqrt (Nat.sqrt R)) c₀ η) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨M, ε, hM, hMt, hε, hεt, hcl⟩ := exists_reRootedClustering_of_scaleMixingHit
    (tendsto_nat_sqrt_atTop.comp tendsto_nat_sqrt_atTop) hc₀ hc₁ hη hηt h
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted hM hε hMt hεt hcl

end InfiniteVolume

end Triviality
end Ising
end StatMech
