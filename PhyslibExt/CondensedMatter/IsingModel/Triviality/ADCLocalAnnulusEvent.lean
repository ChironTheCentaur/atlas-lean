/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusOuterMixing
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusHitDeficit

/-!
# Annulus-local hit events: zero localization error (P35-C4a)

PR #112 (`ADCAnnulusOuterMixing`) reduced #108's outer-mixing Prop to a box-mixing Prop (the
shape of Aizenman–Duminil-Copin 2021, Thm 6.4) plus a **localization** Prop with errors `a, b`:
the hit events `E_k(u) = {A_k(u) meets C₁ ∩ C₂}` use the *global* clusters, so they are not
measurable with respect to the currents inside or outside a ball around `u`. This file re-specs
the scale events as **annulus-local** events and re-wires the Chernoff / split chain of
#103–#112 on them.

## Form check (rung 1): `a = b = 0` and exact inclusion cannot both hold

The outer-mixing step uses **one** event family `E` in two roles: at the current scale `k`,
`E_k` is compared with an event of the currents **inside** `B(u, ρin k)`; at every larger chosen
scale `j > k`, `E_j` is compared with an event of the currents **outside** `B(u, ρout k)`.
So `a = b = 0` needs every `E_j` to be a function of the currents in a shell around `A_j(u)`
that avoids a ball around `u`. Such an event cannot imply `A_j(u) meets C₁ ∩ C₂` for every
configuration with `u ∈ C₁ ∩ C₂`: membership of `v` in `C₁` is a connection to `x₁` (or to `u`)
that can leave the shell. The two natural choices therefore trade one error for another:

| event | inner error `a` | outer error `b` | inclusion in `E_k` on `u ∈ C₁ ∩ C₂` |
|---|---|---|---|
| global hit `E_k` (#103–#112) | open (named) | open (named) | exact |
| `u`-rooted ball event (`v ↔ u` in `B(u, ρ)`) | `0` | open (arm to `u` crosses `ρout`) | exact |
| **shell event** (this file) | `0` (proved) | `0` (proved) | **glue error `γ`** (named) |

This file takes the shell event, so `#112`'s localization Prop disappears, at the price of a
one-sided **glue** Prop: the weight of `{shell event at k} \ {A_k(u) meets C₁ ∩ C₂}` summed over
`u` and the chosen scales. The chain only needs the inclusion one way (more local hits than global
hits would be harmless), so the glue error enters additively in the clustering error.

## The shell event

For a chosen scale `k` and radii `r₁ = rlo R k`, `r₂ = rhi R k`, keep only the currents on the
edges of the shell `{r₁ ≤ |·-u|_∞ < r₂}`. The event `E^sh_k(u)` is that some `v ∈ A_k(u)` is joined,
in the restricted `n₁ + n₁'`, to both the inner boundary `{|·-u|_∞ = r₁}` and the outer boundary
`{|·-u|_∞ = r₂ - 1}`, and the same holds in the restricted `n₂ + n₂'` (two crossing clusters
meeting in `A_k(u)`). `N^sh_k(u)` counts those `v`, and `E^sh_k = {N^sh_k > 0}`.

* **Inner measurability:** `rhi R k ≤ ρin R k` makes `E^sh_k` a function of the currents inside
  `B(u, ρin R k)` (`restrictConfig_restrictConfig`).
* **Outer measurability:** `ρout R k ≤ rlo R j` for chosen `k < j` makes `E^sh_j` a function of
  the currents outside `B(u, ρout R k)`.
* **Concrete radii** on `ivSparseScaleSet` (gap `g`, `h = ⌊(g - 1)/3⌋`): `rlo = 4^{k-h}`,
  `rhi = ρin = 4^{k+1+h}`, `ρout = 4^{k+1+2h}`. Both conditions hold (`ivShell_local`); the shell
  aspect ratio `4^{2h+1}` and the mixing ratio `ρout / ρin = 4^h` both tend to infinity.

## Proved without hypotheses

* `wInt_count_lt_le_glue` (any `Ω`): `Z[#hits of E < M] ≤ Z[#hits of E' < M] + Σ_k Z[E'_k \ E_k]`.
* `sum_wInt_count_lt_le_mixing` (finite graphs, any event family): #104's Chernoff-with-deficits
  for an arbitrary family of scale events around each point.
* `evOuterMixing_of_boxMixing`: for any family that is inner/outer measurable at the chosen
  scales, #112's box mixing with `δ` gives the outer-mixing defect bound `2δ` (`a = b = 0`).
* `ivShellEv_local`, `ivShell_local`: the shell family is inner/outer measurable.
* `evHitDeficit_of_shellMomentRatio`: Paley–Zygmund (#111) for the shell count.

## Named Props (all with a proved trivial value)

* `InfVol4ShellMomentRatio L S rlo rhi c₀ η` (`η ≡ 1` proved): #111's moment ratio for `N^sh_k`.
* `InfVol4EvGlue L S Ev γ` (`γ R = #(S R)` proved): the one-sided inclusion error.
* `InfVol4ReRootedBoxMixing` from #112 is reused unchanged at the shell radii.

## Headline

`adc_4d_..._of_shellMomentRatio_of_boxMixing_of_glue`: at `L R = ⌊R^{1/4}⌋` with
`S = ivSparseScaleSet` and the concrete shell radii, the shell moment ratio (`η → 0`), box mixing
(`δ → 0`) and the glue Prop (`γ → 0`) give the 4D block-spin Wick limit and `m₂ → ∞`.
`InfVol4HitLocalization` is no longer an input.

## What stays open

* `γ → 0` is a crossing-uniqueness statement: when `u ∈ C₁ ∩ C₂`, two crossing clusters of the
  restricted currents that meet in `A_k(u)` belong to `C₁` and `C₂`. Summed over `#(S R) → ∞`
  scales, the per-scale failure must be `o(1 / #(S R))`; the wide shells (aspect `4^{2h+1}`,
  `h ≍ √K / 3`) are chosen for that. Whether ADC §6 gives this bound is not settled here.
* `η → 0` for the shell count, and `δ → 0` (Thm 6.4 through switching).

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

/-! ## A. Abstract: comparing hit counts of two event families -/

section Abstract

variable {Ω : Type*}

lemma wInt_add_eq {w : Ω → ℝ} {f g : Ω → ℝ} (hf : Summable fun ω => w ω * f ω)
    (hg : Summable fun ω => w ω * g ω) :
    wInt w (fun ω => f ω + g ω) = wInt w f + wInt w g := by
  unfold wInt
  simp_rw [mul_add]
  exact Summable.tsum_add hf hg

lemma wSymmDiff_eq_zero_of_iff {w : Ω → ℝ} {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) :
    wSymmDiff w P Q = 0 := by
  classical
  unfold wSymmDiff wInt
  have : ∀ ω, w ω * (if (P ω ↔ Q ω) then (0 : ℝ) else 1) = 0 := fun ω => by
    rw [ite_eq_left (h ω), mul_zero]
  simp_rw [this]
  exact tsum_zero

open Classical in
/-- Pointwise: fewer than `M` hits of `E` means fewer than `M` hits of `E'`, unless some scale
has `E'_k` without `E_k`. -/
lemma ite_card_lt_le_glue (E E' : ℕ → Ω → Prop) (I : Finset ℕ) (M : ℝ) (ω : Ω) :
    (if ((hitPattern E I ω).card : ℝ) < M then (1 : ℝ) else 0) ≤
      (if ((hitPattern E' I ω).card : ℝ) < M then (1 : ℝ) else 0) +
        ∑ k ∈ I, (if E' k ω ∧ ¬ E k ω then (1 : ℝ) else 0) := by
  have hs0 : 0 ≤ ∑ k ∈ I, (if E' k ω ∧ ¬ E k ω then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hi0 : (0 : ℝ) ≤ if ((hitPattern E' I ω).card : ℝ) < M then 1 else 0 := by
    split_ifs <;> norm_num
  by_cases h : ∀ k ∈ I, E' k ω → E k ω
  · have hsub : hitPattern E' I ω ⊆ hitPattern E I ω := by
      intro k hk
      unfold hitPattern at hk ⊢
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, h k hk.1 hk.2⟩
    have hc : ((hitPattern E' I ω).card : ℝ) ≤ (hitPattern E I ω).card := by
      exact_mod_cast Finset.card_le_card hsub
    by_cases hM : ((hitPattern E I ω).card : ℝ) < M
    · rw [ite_eq_left hM, ite_eq_left (lt_of_le_of_lt hc hM)]
      linarith
    · rw [ite_eq_right hM]
      linarith
  · push Not at h
    obtain ⟨k, hk, h1, h2⟩ := h
    have hone : (1 : ℝ) ≤ ∑ k ∈ I, (if E' k ω ∧ ¬ E k ω then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = if E' k ω ∧ ¬ E k ω then 1 else 0 := by rw [ite_eq_left ⟨h1, h2⟩]
        _ ≤ _ := Finset.single_le_sum (f := fun k => if E' k ω ∧ ¬ E k ω then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hk
    have hle : (if ((hitPattern E I ω).card : ℝ) < M then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    linarith

open Classical in
/-- **Glue comparison:** `Z[#hits of E < M] ≤ Z[#hits of E' < M] + Σ_k Z[E'_k ∧ ¬E_k]`. -/
theorem wInt_count_lt_le_glue {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E E' : ℕ → Ω → Prop) (I : Finset ℕ) (M : ℝ) :
    wInt w (fun ω => if ((hitPattern E I ω).card : ℝ) < M then 1 else 0) ≤
      wInt w (fun ω => if ((hitPattern E' I ω).card : ℝ) < M then 1 else 0) +
        ∑ k ∈ I, wInt w (fun ω => if E' k ω ∧ ¬ E k ω then 1 else 0) := by
  have hs : ∀ k ∈ I, Summable fun ω => w ω * (if E' k ω ∧ ¬ E k ω then (1 : ℝ) else 0) :=
    fun k _ => summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _
  have hsI : Summable fun ω =>
      w ω * (if ((hitPattern E' I ω).card : ℝ) < M then (1 : ℝ) else 0) :=
    summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _
  have hsS : Summable fun ω =>
      w ω * ∑ k ∈ I, (if E' k ω ∧ ¬ E k ω then (1 : ℝ) else 0) := by
    simp_rw [Finset.mul_sum]
    exact summable_sum hs
  rw [← wInt_finsetSum _ _ hs, ← wInt_add_eq hsI hsS]
  refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _)
    (by simpa [mul_add] using hsI.add hsS) fun ω => ite_card_lt_le_glue E E' I M ω

end Abstract

/-! ## B. Finite graphs: restrictions and Chernoff for any event family -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
open Classical in
/-- Restricting twice is restricting to the smaller edge set. -/
lemma restrictConfig_restrictConfig {P Q : Sym2 V → Prop} (h : ∀ e, P e → Q e)
    (q : FourCurrentConfig G) :
    restrictConfig G P (restrictConfig G Q q) = restrictConfig G P q := by
  unfold restrictConfig
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext e <;> dsimp only <;>
    by_cases hp : P e.1
  all_goals first
    | simp [hp, h e.1 hp]
    | simp [hp]

open Classical in
/-- **Chernoff with deficits for an arbitrary event family.** If for every `k ∈ I` the deficits
of the events `E u k` around all points sum to at most `η Z[#(C₁ ∩ C₂)]`, then for `c₀ ≤ 1`,
`t ≥ 0`: `Σ_u Z_u[#hits of E u < M] ≤ e^{t M} (ρ^{#I} + a η Σ_{i < #I} ρ^i) Z[#(C₁ ∩ C₂)]`. -/
theorem sum_wInt_count_lt_le_mixing {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (I : Finset ℕ) (x₁ x₃ : V)
    (E : V → ℕ → FourCurrentConfig G → Prop) {c₀ t η : ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t)
    (h : ∀ k ∈ I, ∑ u : V, condHitDeficit (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (E u) I c₀ k ≤
        η * fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃) (M : ℝ) :
    ∑ u : V, wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
        (fun q => if ((hitPattern (E u) I q).card : ℝ) < M then 1 else 0) ≤
      Real.exp (t * M) * ((1 - c₀ * (1 - Real.exp (-t))) ^ I.card +
        (1 - Real.exp (-t)) * η *
          ∑ i ∈ Finset.range I.card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) *
        fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ := by
  set a := 1 - Real.exp (-t) with ha_def
  set ρ := 1 - c₀ * a with hρ_def
  set Zs := fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃
  set w := fun u => reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u
  set D := fun u k => condHitDeficit (w u) (E u) I c₀ k
  have ha0 : 0 ≤ a := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hρ : 0 ≤ ρ := by
    have ha1 : a ≤ 1 := by have := Real.exp_pos (-t); linarith
    rcases le_or_gt 0 c₀ with hc | hc <;> nlinarith
  have hZu := sum_wInt_reRootedWeight_le G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃
  calc ∑ u : V, wInt (w u) (fun q => if ((hitPattern (E u) I q).card : ℝ) < M then 1 else 0)
      ≤ ∑ u : V, Real.exp (t * M) * (ρ ^ I.card * wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ I, ρ ^ (I.filter (· < k)).card * D u k) := by
        refine Finset.sum_le_sum fun u _ => ?_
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

/-! ## C. Infinite volume: event families, the generic chain, and box mixing at `a = b = 0` -/

section InfiniteVolume

/-- A family of scale events around each point of `B_n`, indexed by `R`, `n`, the roots
`x₁, x₃`, the centre `u` and the scale `k`. -/
abbrev IvEventFamily : Type :=
  (R n : ℕ) → (x₁ x₃ u : {v // v ∈ boxFinset 4 n}) → ℕ →
    FourCurrentConfig (graphS 4 (boxFinset 4 n)) → Prop

open Classical in
/-- **Named Prop shape: single-scale hit deficit for an event family `Ev`** (#108's
`InfVol4AnnulusHitDeficit` with `E_k` replaced by `Ev`). -/
def InfVol4EvHitDeficit (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (Ev : IvEventFamily) (c₀ : ℝ)
    (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          max 0 (c₀ * wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) -
            wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (fun q => if Ev R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q then 1 else 0)) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Named Prop shape: outer mixing for an event family `Ev`** (#108's
`InfVol4AnnulusOuterMixing` with `E_k` replaced by `Ev`). -/
def InfVol4EvOuterMixing (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (Ev : IvEventFamily) (η : ℕ → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          outerMixingDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
            (Ev R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u) (S R) k ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

open Classical in
/-- **Named Prop (P35-C4a-G): glue.** Eventually in `R`, for every `L R`-separated quadruple,
eventually in `n`: `Σ_u Σ_{k ∈ S R} Z_u[Ev_k(u) ∧ A_k(u) misses C₁ ∩ C₂] ≤ γ R · Z[#(C₁ ∩ C₂)]`.
One-sided: local hits that are also global hits cost nothing. -/
def InfVol4EvGlue (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (Ev : IvEventFamily) (γ : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n),
      ∑ u : {v // v ∈ boxFinset 4 n}, ∑ k ∈ S R,
          wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
            (fun q => if Ev R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q ∧
                ¬ ivHit n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q then 1 else 0) ≤
        γ R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- The global hit events are a family with zero glue error. -/
theorem evGlue_ivHit (L : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    InfVol4EvGlue L S (fun _ n x₁ x₃ u k q => ivHit n x₁ x₃ u k q) fun _ => 0 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ => ?_
  rw [zero_mul]
  refine le_of_eq (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun k _ => ?_)
  unfold wInt
  simp

/-- **Sanity:** the glue Prop always holds with `γ R = #(S R)`; its content is `γ → 0`. -/
theorem evGlue_card (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (Ev : IvEventFamily) :
    InfVol4EvGlue L S Ev fun R => (S R).card := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hZ := sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩)
    ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩
  calc _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, ((S R).card : ℝ) *
        wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩
          ⟨x₃.1, h₃⟩ u
        have hw0 := reRootedWeight_nonneg G betaC_four_pos.le hJ (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩)
          ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u
        calc _ ≤ ∑ k ∈ S R,
              wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) :=
              Finset.sum_le_sum fun k _ =>
                wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _)
                  (summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by norm_num) fun ω => by
                    split_ifs <;> norm_num
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)

/-- **Chain on an event family (P35-C4a):** for `S R ⊆ ivScaleSet (L R)`, `c₀ ≤ 1`, `t ≥ 0` and
any `M`, the hit deficit (`η₁`) and outer mixing (`η₂`) of a family `Ev` together with its glue
error `γ` give the re-rooted clustering Prop with
`ε R = e^{t M R} (ρ^{#(S R)} + a (η₁ + η₂) R Σ_{i < #(S R)} ρ^i) + γ R`. -/
theorem infVol4ReRootedClustering_of_ev {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {Ev : IvEventFamily}
    (hS : ∀ R, S R ⊆ ivScaleSet (L R)) {c₀ t : ℝ} {η₁ η₂ γ : ℕ → ℝ} (hc₀ : c₀ ≤ 1)
    (ht : 0 ≤ t) (M : ℕ → ℝ) (h₁ : InfVol4EvHitDeficit L S Ev c₀ η₁)
    (h₂ : InfVol4EvOuterMixing L S Ev η₂) (hg : InfVol4EvGlue L S Ev γ) :
    InfVol4ReRootedClustering L M fun R =>
      Real.exp (t * M R) * ((1 - c₀ * (1 - Real.exp (-t))) ^ (S R).card +
        (1 - Real.exp (-t)) * (η₁ R + η₂ R) *
          ∑ i ∈ Finset.range (S R).card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) + γ R := by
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
  -- the summed deficits of `Ev`
  have hD : ∀ k ∈ S R, ∑ u : {v // v ∈ boxFinset 4 n},
      condHitDeficit (w u) (Ev R n X₁ X₃ u) (S R) c₀ k ≤
        (η₁ R + η₂ R) * ivCard n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩ := by
    intro k hk
    rw [add_mul]
    refine le_trans (Finset.sum_le_sum fun u _ => condHitDeficit_le_hit_add_mixing (hw u)
      (hw0 u) _ (S R) c₀ k) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hn₁ g₁ g₂ g₃ g₄ k hk) (hn₂ g₁ g₂ g₃ g₄ k hk)
  have hch := sum_wInt_count_lt_le_mixing G betaC_four_pos.le hJ _ _ _ _ (S R) X₁ X₃
    (fun u => Ev R n X₁ X₃ u) hc₀ ht hD (M R)
  have hglue := hng g₁ g₂ g₃ g₄
  calc _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, fourCurrentReRootedFewSum G (Ising.betaC 4)
          (unitEdgeCoupling G) (pairSrc X₁ ⟨x₂.1, g₂⟩) ∅ (pairSrc X₃ ⟨x₄.1, g₄⟩) ∅ (S R)
          (fun u k => ivAnnulus n u.1 k) (M R) X₁ X₃ u :=
        Finset.sum_le_sum fun u _ => fourCurrentReRootedFewSum_anti G betaC_four_pos.le hJ
          _ _ _ _ (hS R) _ (M R) _ _ u
    _ ≤ ∑ u : {v // v ∈ boxFinset 4 n},
          (wInt (w u) (fun q => if ((hitPattern (Ev R n X₁ X₃ u) (S R) q).card : ℝ) < M R
              then 1 else 0) +
            ∑ k ∈ S R, wInt (w u) (fun q => if Ev R n X₁ X₃ u k q ∧
              ¬ ivHit n X₁ X₃ u k q then 1 else 0)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [fourCurrentReRootedFewSum_eq_wInt]
        exact wInt_count_lt_le_glue (hw u) (hw0 u) _ _ (S R) (M R)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, add_mul]
        exact add_le_add hch hglue

/-- **Localization at zero error:** a family is *local* at the radii `ρin, ρout` if at every
chosen scale `k` the event `Ev_k(u)` only depends on the currents inside `B(u, ρin R k)`, and
every `Ev_j(u)` at a larger chosen scale only depends on the currents outside `B(u, ρout R k)`. -/
def IvEvLocal (S : ℕ → Finset ℕ) (Ev : IvEventFamily) (ρin ρout : ℕ → ℕ → ℕ) : Prop :=
  ∀ R n (x₁ x₃ u : {v // v ∈ boxFinset 4 n}), ∀ k ∈ S R,
    ∀ q : FourCurrentConfig (graphS 4 (boxFinset 4 n)),
      (Ev R n x₁ x₃ u k (restrictConfig _ (ivInnerEdge n u (ρin R k)) q) ↔
          Ev R n x₁ x₃ u k q) ∧
        ∀ j ∈ S R, k < j →
          (Ev R n x₁ x₃ u j (restrictConfig _ (ivOuterEdge n u (ρout R k)) q) ↔
            Ev R n x₁ x₃ u j q)

/-- **Outer mixing from box mixing, no localization error (P35-C4a):** for a local family, #112's
box-mixing Prop with `δ` gives the outer-mixing Prop with `2δ` (`a = b = 0` in #112's
`outerMixingDefect_le_of_local`). -/
theorem evOuterMixing_of_boxMixing {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {Ev : IvEventFamily}
    {ρin ρout : ℕ → ℕ → ℕ} {δ : ℕ → ℝ} (hloc : IvEvLocal S Ev ρin ρout)
    (hM : InfVol4ReRootedBoxMixing L S ρin ρout δ) :
    InfVol4EvOuterMixing L S Ev fun R => 2 * δ R := by
  classical
  filter_upwards [hM] with R hMR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hMR x₁ x₂ x₃ x₄ hsep] with n hMn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set A : {v // v ∈ boxFinset 4 n} → Set (FourCurrentConfig G) :=
    fun u => {q | Ev R n X₁ X₃ u k q}
  set B : {v // v ∈ boxFinset 4 n} → ℕ → Set (FourCurrentConfig G) :=
    fun u j => {q | Ev R n X₁ X₃ u j q}
  have hloc' : ∀ u : {v // v ∈ boxFinset 4 n}, ∃ B₁ B₂ : Set (FourCurrentConfig G),
      outerMixingDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u) (S R) k ≤
        |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (restrictConfig _ (ivInnerEdge n u (ρin R k)))
            (restrictConfig _ (ivOuterEdge n u (ρout R k))) (A u) B₁| +
          |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (restrictConfig _ (ivInnerEdge n u (ρin R k)))
            (restrictConfig _ (ivOuterEdge n u (ρout R k))) (A u) B₂| := by
    intro u
    obtain ⟨B₁, B₂, hB⟩ := outerMixingDefect_le_of_local
      (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
      (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) (Ev R n X₁ X₃ u) (S R) k
      (restrictConfig _ (ivInnerEdge n u (ρin R k)))
      (restrictConfig _ (ivOuterEdge n u (ρout R k))) (A u) (B u)
    refine ⟨B₁, B₂, hB.trans (le_of_eq ?_)⟩
    have ha : wSymmDiff (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u k)
        (fun q => restrictConfig _ (ivInnerEdge n u (ρin R k)) q ∈ A u) = 0 :=
      wSymmDiff_eq_zero_of_iff fun q => ((hloc R n X₁ X₃ u k hk q).1).symm
    have hb : ∑ j ∈ (S R).filter (k < ·),
        wSymmDiff (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u j)
          (fun q => restrictConfig _ (ivOuterEdge n u (ρout R k)) q ∈ B u j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        obtain ⟨hjS, hkj⟩ := Finset.mem_filter.1 hj
        exact wSymmDiff_eq_zero_of_iff fun q =>
          ((hloc R n X₁ X₃ u k hk q).2 j hjS hkj).symm
    rw [ha, hb]
    ring
  choose B₁ B₂ hB using hloc'
  have m1 := hMn h₁ h₂ h₃ h₄ k hk A B₁
  have m2 := hMn h₁ h₂ h₃ h₄ k hk A B₂
  refine (Finset.sum_le_sum fun u _ => hB u).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

/-- **Reduction with a vanishing error (P35-C4a):** for `S R ⊆ ivScaleSet (L R)` with
`#(S R) → ∞`, `0 < c₀ ≤ 1`, a family `Ev` with hit deficit `η₁ → 0`, outer mixing `η₂ → 0` and
glue error `γ → 0` (all `≥ 0`) gives `InfVol4ReRootedClustering L M ε` with `M → ∞`, `ε → 0`. -/
theorem exists_reRootedClustering_of_ev {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {Ev : IvEventFamily}
    (hS : ∀ R, S R ⊆ ivScaleSet (L R)) (hSt : Tendsto (fun R => (S R).card) atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η₁ η₂ γ : ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R)
    (hη₂ : ∀ R, 0 ≤ η₂ R) (hγ : ∀ R, 0 ≤ γ R) (hη₁t : Tendsto η₁ atTop (nhds 0))
    (hη₂t : Tendsto η₂ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (h₁ : InfVol4EvHitDeficit L S Ev c₀ η₁) (h₂ : InfVol4EvOuterMixing L S Ev η₂)
    (hg : InfVol4EvGlue L S Ev γ) :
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
  set g : ℕ → ℝ := fun R => Real.sqrt (f R) with hg'
  have hg0 : ∀ R, 0 < g R := fun R => Real.sqrt_pos.2 (hf0 R)
  have hgsq : ∀ R, g R ^ 2 = f R := fun R => Real.sq_sqrt (hf0 R).le
  have hgt : Tendsto g atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hft
    rw [Real.sqrt_zero] at this
    exact this
  set M : ℕ → ℝ := fun R => max 1 (Real.log (g R)⁻¹) with hM
  refine ⟨M, fun R => Real.exp (1 * M R) * (ρ ^ (S R).card +
      (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (S R).card, ρ ^ i) + γ R,
    fun R => lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun R => ?_, ?_,
    infVol4ReRootedClustering_of_ev hS hc₁ zero_le_one M h₁ h₂ hg⟩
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
    · have hmain : Real.exp (1 * M R) * (ρ ^ (S R).card +
          (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (S R).card, ρ ^ i) ≤
          Real.exp 1 * f R + g R :=
        calc _ ≤ Real.exp (M R) * f R := mixingError_le hc₀ hc₁ (hη R) _
          _ = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [hgsq]
          _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
          _ = Real.exp 1 * f R + g R := by rw [hgsq]
      linarith

/-! ### The shell event -/

/-- Edges with both endpoints at sup-distance in `[r₁, r₂)` from `u` (the shell around `u`). -/
def ivShellEdge (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ)
    (e : Sym2 {v // v ∈ boxFinset 4 n}) : Prop :=
  ∀ v ∈ e, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂

/-- `v` is joined, by current `m`, to a vertex at sup-distance exactly `r₁` from `u` and to a
vertex at sup-distance exactly `r₂ - 1` (the inner and outer boundaries of the shell). -/
def ivShellCrosses (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ)
    (m : Current {v // v ∈ boxFinset 4 n}) (v : {v // v ∈ boxFinset 4 n}) : Prop :=
  (∃ a : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = r₁ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n)) m v a) ∧
    ∃ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = r₂ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n)) m v b

open Classical in
/-- **Shell intersection count** `N^sh_k(u)`: the number of `v ∈ A_k(u)` through which a
crossing cluster of the shell-restricted `n₁ + n₁'` and one of the shell-restricted `n₂ + n₂'`
both pass. A function of the currents on the shell edges only. -/
noncomputable def ivShellCount (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (k r₁ r₂ : ℕ)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) : ℝ :=
  (((ivAnnulus n u.1 k).filter fun v =>
    ivShellCrosses n u r₁ r₂
        (fun e => ofEdgeFun _ (restrictConfig _ (ivShellEdge n u r₁ r₂) q).1.1 e +
          ofEdgeFun _ (restrictConfig _ (ivShellEdge n u r₁ r₂) q).1.2 e) v ∧
      ivShellCrosses n u r₁ r₂
        (fun e => ofEdgeFun _ (restrictConfig _ (ivShellEdge n u r₁ r₂) q).2.1 e +
          ofEdgeFun _ (restrictConfig _ (ivShellEdge n u r₁ r₂) q).2.2 e) v).card : ℝ)

lemma ivShellCount_nonneg (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (k r₁ r₂ : ℕ)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) : 0 ≤ ivShellCount n u k r₁ r₂ q :=
  Nat.cast_nonneg _

lemma ivShellCount_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (k r₁ r₂ : ℕ)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    ivShellCount n u k r₁ r₂ q ≤ (ivAnnulus n u.1 k).card := by
  classical
  unfold ivShellCount
  exact_mod_cast Finset.card_filter_le _ _

/-- **The shell family** with radii `rlo R k ≤ rhi R k`: `E^sh_k(u) = {N^sh_k(u) > 0}`. It does
not look at the sources `x₁, x₃`. -/
def ivShellEv (rlo rhi : ℕ → ℕ → ℕ) : IvEventFamily :=
  fun R n _ _ u k q => 0 < ivShellCount n u k (rlo R k) (rhi R k) q

/-- The count only sees the shell: restricting first to any larger edge set changes nothing. -/
lemma ivShellCount_restrict {n : ℕ} {u : {v // v ∈ boxFinset 4 n}} {k r₁ r₂ : ℕ}
    {P : Sym2 {v // v ∈ boxFinset 4 n} → Prop} (hP : ∀ e, ivShellEdge n u r₁ r₂ e → P e)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    ivShellCount n u k r₁ r₂ (restrictConfig _ P q) = ivShellCount n u k r₁ r₂ q := by
  unfold ivShellCount
  rw [restrictConfig_restrictConfig _ hP]

lemma ivShellEdge_inner {n : ℕ} {u : {v // v ∈ boxFinset 4 n}} {r₁ r₂ ρ : ℕ} (h : r₂ ≤ ρ)
    (e : Sym2 {v // v ∈ boxFinset 4 n}) (he : ivShellEdge n u r₁ r₂ e) :
    ivInnerEdge n u ρ e :=
  fun v hv => lt_of_lt_of_le (he v hv).2 h

lemma ivShellEdge_outer {n : ℕ} {u : {v // v ∈ boxFinset 4 n}} {r₁ r₂ ρ : ℕ} (h : ρ ≤ r₁)
    (e : Sym2 {v // v ∈ boxFinset 4 n}) (he : ivShellEdge n u r₁ r₂ e) :
    ivOuterEdge n u ρ e :=
  fun v hv => le_trans h (he v hv).1

/-- **The shell family is local** as soon as each shell lies inside `B(u, ρin R k)` and every
larger chosen shell lies outside `B(u, ρout R k)`. -/
theorem ivShellEv_local {S : ℕ → Finset ℕ} {rlo rhi ρin ρout : ℕ → ℕ → ℕ}
    (hin : ∀ R, ∀ k ∈ S R, rhi R k ≤ ρin R k)
    (hout : ∀ R, ∀ k ∈ S R, ∀ j ∈ S R, k < j → ρout R k ≤ rlo R j) :
    IvEvLocal S (ivShellEv rlo rhi) ρin ρout := by
  intro R n x₁ x₃ u k hk q
  refine ⟨?_, fun j hj hkj => ?_⟩
  · simp only [ivShellEv]
    rw [ivShellCount_restrict (ivShellEdge_inner (hin R k hk))]
  · simp only [ivShellEv]
    rw [ivShellCount_restrict (ivShellEdge_outer (hout R k hk j hj hkj))]

/-! ### Concrete shells on the sparse scales -/

/-- Half-width exponent `h = ⌊(g - 1) / 3⌋` of the shells, `g = ivSparseGap L`. -/
noncomputable def ivShellH (L : ℕ) : ℕ := (ivSparseGap L - 1) / 3

/-- Inner shell radius `4^{k - h}`. -/
noncomputable def ivShellLo (L : ℕ → ℕ) (R k : ℕ) : ℕ := 4 ^ (k - ivShellH (L R))

/-- Outer shell radius `4^{k + 1 + h}` (also the inner mixing radius `ρin`). -/
noncomputable def ivShellHi (L : ℕ → ℕ) (R k : ℕ) : ℕ := 4 ^ (k + 1 + ivShellH (L R))

/-- Outer mixing radius `ρout = 4^{k + 1 + 2h}`; `ρout / ρin = 4^h`. -/
noncomputable def ivShellOut (L : ℕ → ℕ) (R k : ℕ) : ℕ := 4 ^ (k + 1 + 2 * ivShellH (L R))

/-- **The concrete shells are local** on `ivSparseScaleSet` with `ρin = ivShellHi`,
`ρout = ivShellOut`. -/
theorem ivShell_local (L : ℕ → ℕ) :
    IvEvLocal (fun R => ivSparseScaleSet (L R)) (ivShellEv (ivShellLo L) (ivShellHi L))
      (ivShellHi L) (ivShellOut L) := by
  refine ivShellEv_local (fun R k _ => le_rfl) fun R k hk j hj hkj => ?_
  have hgap := ivSparseScaleSet_gap hk hj hkj
  have hg1 : 1 ≤ ivSparseGap (L R) := le_max_left _ _
  unfold ivShellOut ivShellLo
  refine Nat.pow_le_pow_right (by norm_num) ?_
  unfold ivShellH
  omega

/-- The shell aspect ratio exponent and the mixing ratio exponent `h → ∞` when `L R → ∞`. -/
theorem tendsto_ivShellH {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivShellH (L R)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 (tendsto_ivSparseGap hL) (3 * b + 1)] with R hR
  unfold ivShellH
  omega

/-! ### Shell moment ratio -/

/-- **Named Prop (P35-C4a-M): moment ratio for the shell count.** #111's
`InfVol4ReRootedAnnulusMomentRatio` with `N_k = #(A_k(u) ∩ C₁ ∩ C₂)` replaced by the shell
count `N^sh_k(u)`: `Σ_u momentRatioBad(Z_u, N^sh_k, c₀) ≤ η R · Z[#(C₁ ∩ C₂)]`. -/
def InfVol4ShellMomentRatio (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (rlo rhi : ℕ → ℕ → ℕ) (c₀ : ℝ)
    (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          momentRatioBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
            (ivShellCount n u k (rlo R k) (rhi R k)) c₀ ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Sanity:** the shell moment ratio holds with `η ≡ 1`; its content is `η → 0`. -/
theorem shellMomentRatio_one (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (rlo rhi : ℕ → ℕ → ℕ) (c₀ : ℝ) :
    InfVol4ShellMomentRatio L S rlo rhi c₀ fun _ => 1 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine (Finset.sum_le_sum fun u _ => momentRatioBad_le
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ c₀).trans ?_
  exact sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _

/-- **Paley–Zygmund for the shell count:** the shell moment ratio with `η` gives the shell hit
deficit with `c₀ · η`, for `c₀ ≥ 0`. -/
theorem evHitDeficit_of_shellMomentRatio {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {rlo rhi : ℕ → ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {η : ℕ → ℝ}
    (h : InfVol4ShellMomentRatio L S rlo rhi c₀ η) :
    InfVol4EvHitDeficit L S (ivShellEv rlo rhi) c₀ fun R => c₀ * η R := by
  classical
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine (Finset.sum_le_sum fun u _ => hitDeficit_le_momentRatioBad
    (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
    (ivShellCount_nonneg n u k (rlo R k) (rhi R k))
    (ivShellCount_le n u k (rlo R k) (rhi R k)) hc₀ fun q => ?_).trans ?_
  · simp only [ivShellEv]
    by_cases hq : 0 < ivShellCount n u k (rlo R k) (rhi R k) q <;> simp [hq]
  · rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn h₁ h₂ h₃ h₄ k hk) hc₀

/-! ### Headlines -/

/-- **Headline (generic local family):** at `L R = ⌊R^{1/4}⌋`, for `S R ⊆ ivScaleSet (L R)` with
`#(S R) → ∞` and any family `Ev` that is local at the radii `ρin, ρout`, the hit deficit of `Ev`
(`η → 0`), #112's box mixing (`δ → 0`) and the glue Prop (`γ → 0`), with `0 < c₀ ≤ 1`, give the
4D block-spin Wick limit and `m₂ → ∞`. No localization Prop. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_localEv
    {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hSt : Tendsto (fun R => (S R).card) atTop atTop) {Ev : IvEventFamily}
    {ρin ρout : ℕ → ℕ → ℕ} (hloc : IvEvLocal S Ev ρin ρout) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) {η δ γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hδ : ∀ R, 0 ≤ δ R)
    (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hγt : Tendsto γ atTop (nhds 0))
    (hhit : InfVol4EvHitDeficit (fun R => Nat.sqrt (Nat.sqrt R)) S Ev c₀ η)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R)) S ρin ρout δ)
    (hglue : InfVol4EvGlue (fun R => Nat.sqrt (Nat.sqrt R)) S Ev γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨M, ε, hM, hMt, hε, hεt, hcl⟩ := exists_reRootedClustering_of_ev hS hSt hc₀ hc₁ hη
    (fun R => mul_nonneg zero_le_two (hδ R)) hγ hηt (by simpa using hδt.const_mul 2) hγt hhit
    (evOuterMixing_of_boxMixing hloc hmix) hglue
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted hM hε hMt hεt hcl

/-- **Headline (P35-C4a, concrete shells):** at `L R = ⌊R^{1/4}⌋`, with `S = ivSparseScaleSet`
and the shells `[4^{k-h}, 4^{k+1+h})` (`h = ⌊(g - 1)/3⌋`), the shell moment ratio (`η → 0`), box
mixing at `ρin = 4^{k+1+h}`, `ρout = 4^{k+1+2h}` (`δ → 0`) and the glue Prop (`γ → 0`), with
`0 < c₀ ≤ 1`, give the 4D block-spin Wick limit and `m₂ → ∞`. #112's localization Prop is not
an input. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_shellMomentRatio_of_boxMixing_of_glue
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η δ γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R)
    (hδ : ∀ R, 0 ≤ δ R) (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0))
    (hδt : Tendsto δ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (hmom : InfVol4ShellMomentRatio (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R)))
      (ivShellLo fun R => Nat.sqrt (Nat.sqrt R)) (ivShellHi fun R => Nat.sqrt (Nat.sqrt R)) c₀ η)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R)))
      (ivShellHi fun R => Nat.sqrt (Nat.sqrt R)) (ivShellOut fun R => Nat.sqrt (Nat.sqrt R)) δ)
    (hglue : InfVol4EvGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R)))
      (ivShellEv (ivShellLo fun R => Nat.sqrt (Nat.sqrt R))
        (ivShellHi fun R => Nat.sqrt (Nat.sqrt R))) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_localEv
    (fun R => ivSparseScaleSet_subset _) (tendsto_card_ivSparseScaleSet hL)
    (ivShell_local fun R => Nat.sqrt (Nat.sqrt R)) hc₀ hc₁
    (fun R => mul_nonneg hc₀.le (hη R)) hδ hγ (by simpa using hηt.const_mul c₀) hδt hγt
    (evHitDeficit_of_shellMomentRatio hc₀.le hmom) hmix hglue

end InfiniteVolume

end Triviality
end Ising
end StatMech
