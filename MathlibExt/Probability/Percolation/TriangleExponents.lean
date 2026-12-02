/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.Susceptibility
public import MathlibExt.Probability.Percolation.PcNontrivial
public import MathlibExt.Probability.Percolation.PcUpperOriented
public import MathlibExt.Probability.Percolation.BarskyGrimmettNewman
public import MathlibExt.Probability.Percolation.SharpnessTheorem
public import MathlibExt.Probability.Percolation.VanDenBergKeane
public import MathlibExt.Probability.Percolation.InfiniteClusterCount
public import MathlibExt.Probability.Percolation.Universality.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The triangle diagram and the susceptibility exponent `γ` of bond percolation

The susceptibility `χ(p) = ∑_x ℙ_p(0 ↔ x)` of Bernoulli bond percolation on `ℤ^d`, the triangle
diagram `∇(p) = ∑_{x,y} ℙ_p(0 ↔ x) ℙ_p(x ↔ y) ℙ_p(y ↔ 0)`, and the two differential inequalities
that pin the exponent `γ` in `χ(p) ≈ (p_c - p)^{-γ}`.

## i. Overview

Two differential inequalities control `χ` below `p_c`:

* **Russo + BK (unconditional).** `χ'(p) ≤ 2d χ(p)²` on `[0, p_c)` (Aizenman–Newman 1984,
  Lemma 3.1; Grimmett 1999, (6.5)). Then `(1/χ)' ≥ -2d`, and since `χ(p) → ∞` as `p ↑ p_c`,
  `χ(p) ≥ (2d (p_c - p))⁻¹`: the exponent bound `γ ≥ 1`.
* **Aizenman–Newman (conditional).** If the triangle condition `∇(p_c) < ∞` holds, then
  `χ'(p) ≥ c χ(p)²` on some `[p₀, p_c)` with `c > 0` (Aizenman–Newman 1984, Proposition 6.1). Then
  `(1/χ)' ≤ -c` and `χ(p) ≤ (c (p_c - p))⁻¹`; together with the first bound, `γ = 1`.

This file proves the analysis that turns those inequalities into exponents, in full and without
hypotheses (section A), defines `χ` and `∇` for percolation on `ℤ^d` and proves `χ ≥ 1` below `p_c`
(section B), states the three probabilistic inputs as named propositions (section C), and proves
the second of them for `d ≥ 2` (section D):

* `tri_RussoBKBound d`: the integrated form `1/χ(p) - 1/χ(q) ≤ 2d (q - p)` for `0 ≤ p ≤ q < p_c`;
* `tri_ChiBlowsUp d`: `χ(p) → ∞` as `p ↑ p_c`;
* `tri_AizenmanNewmanTheorem d`: `∇(p_c) < ∞ ⇒` the integrated form of `χ' ≥ c χ²` near `p_c`.

All three are theorems in the literature. `tri_ChiBlowsUp` **is proved here** for every `d` with
`p_c(d) < 1`, so for every `d ≥ 2` (`tri_chiBlowsUp`), from `p̃_c = p_c`
(Duminil-Copin–Tassion) and continuity of `φ_p(Λ_n)` in `p`. The other two are **not proved
here**. So `γ ≥ 1` (`tri_gamma_ge_one_of_russoBK`, `d ≥ 2`) rests on `tri_RussoBKBound` alone,
and `γ = 1` (`tri_gamma_eq_one_of_triangle_of_russoBK`) on that, the Aizenman–Newman theorem and
the triangle condition.

Section E reduces `tri_RussoBKBound` to the one-step increment bound
`tri_ChiIncrementBound d`: `χ(q) - χ(p) ≤ 2d (q - p) χ(q)²` for `0 ≤ p ≤ q < p_c`, which is what
Russo's formula and BK give on each finite box (proved in `TriangleBoxRusso`,
`tri_chiIncrementBound`). The reduction uses that `χ` is
nondecreasing (`tri_chi_monotoneOn`, proved by the monotone coupling) and a Dini-derivative
comparison (`tri_inv_sub_inv_le_of_increment`). The conditional and
unconditional statements are kept separate: only `tri_gamma_eq_one_of_triangle` and
`tri_chi_le_of_triangle` use `∇(p_c) < ∞`.

The integrated forms are used because they are what the exponent arguments need and they follow from
the derivative forms by `tri_inv_sub_inv_le_of_deriv_le` and `tri_le_inv_sub_inv_of_le_deriv`.

### Note on the form of the Aizenman–Newman inequality

The lower inequality is `χ' ≥ c χ²` with a constant `c > 0` that depends on how small a truncated
triangle `∇_{p_c}(r)` is for large `r`; it is not literally `χ' ≥ c χ² / ∇(p)`. Any version with
`c > 0` uniform on `[p₀, p_c)` gives the same exponent, which is all this file uses.

### Conventions

`p` is real; the measure is taken at `p.toNNReal`, and the connection probability is `0` when
`p > 1`. `χ(p)` is a real `tsum`, so it is `0` where the family is not summable, in particular at
and above `p_c`. Every statement here is about `p < p_c`, where `χ` is the honest sum
(`tri_summable_conn`).

## ii. Key results

- `tri_inv_sub_inv_le_of_deriv_le` : `f' ≤ C f²` gives `1/f(p) - 1/f(q) ≤ C (q - p)`
- `tri_le_inv_sub_inv_of_le_deriv` : `f' ≥ c f²` gives `1/f(p) - 1/f(q) ≥ c (q - p)`
- `tri_ge_of_inv_sub_inv_le` : the integrated upper inequality and blow-up give `f ≥ (C(b - p))⁻¹`
- `tri_le_of_le_inv_sub_inv` : the integrated lower inequality gives `f ≤ (c(b - p))⁻¹`
- `tri_log_ratio_tendsto_one` : two-sided `1/(b - p)` bounds give exponent `1`
- `tri_one_le_chi` : `χ(p) ≥ 1` for `0 ≤ p < p_c`
- `tri_chi_ge` : `χ(p) ≥ (2d (p_c - p))⁻¹` under `tri_RussoBKBound` and `tri_ChiBlowsUp`
- `tri_gamma_ge_one` : `log χ(p) / log (1/(p_c - p)) ≥ 1 - ε` near `p_c`, same hypotheses
- `tri_chi_le_of_triangle` : `χ(p) ≤ (c (p_c - p))⁻¹` under the triangle condition and A–N
- `tri_gamma_eq_one_of_triangle` : `log χ(p) / log (1/(p_c - p)) → 1` as `p ↑ p_c`
- `tri_sum_phi_box_le` : `∑_{n ≤ N} φ_p(Λ_n) ≤ 2d χ(p)` for `0 ≤ p < p_c`
- `tri_chiBlowsUp_of_pc_lt_one`, `tri_chiBlowsUp` : `χ(p) → ∞` as `p ↑ p_c` (`p_c < 1`; `d ≥ 2`)
- `tri_gamma_ge_one_of_russoBK` : `γ ≥ 1` for `d ≥ 2` from `tri_RussoBKBound` alone
- `tri_chi_monotoneOn` : `χ` is nondecreasing on `[0, p_c)`
- `tri_inv_sub_inv_le_of_increment` : increment form `⇒` integrated `1/f` form
- `tri_russoBKBound_of_increment` : `tri_ChiIncrementBound d ⇒ tri_RussoBKBound d`

## iii. Table of contents

- A. From differential inequalities to exponents
- B. Susceptibility and triangle diagram of bond percolation
- C. The exponent `γ`
- D. Divergence of `χ` at `p_c`
- E. Reducing the Russo–BK bound to a one-step increment bound

## iv. References

- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation models*,
  J. Stat. Phys. 36 (1984) 107–143
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Sections 6.3 and 10.3
- M. Heydenreich, R. van der Hofstad, *Progress in High-Dimensional Percolation and Random Graphs*,
  CRM Short Courses, Springer (2017), Chapter 4
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace StatMech

namespace Percolation

open StatMech.Lattice

/-! ## A. From differential inequalities to exponents -/

/-- **Integrating `f' ≤ C f²`.** If `f > 0` has derivative `f'` on `[a, b)` with `f' ≤ C f²`,
then `1/f(p) - 1/f(q) ≤ C (q - p)` for `a ≤ p ≤ q < b`. -/
theorem tri_inv_sub_inv_le_of_deriv_le {f f' : ℝ → ℝ} {a b C : ℝ}
    (hf : ∀ t ∈ Ico a b, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ico a b, 0 < f t)
    (hle : ∀ t ∈ Ico a b, f' t ≤ C * f t ^ 2) {p q : ℝ} (hap : a ≤ p) (hpq : p ≤ q)
    (hqb : q < b) : (f p)⁻¹ - (f q)⁻¹ ≤ C * (q - p) := by
  have hderiv : ∀ t ∈ Ico a b,
      HasDerivAt (fun s => (f s)⁻¹ + C * s) (-f' t / f t ^ 2 + C) t := by
    intro t ht
    have h1 := (hf t ht).inv (hpos t ht).ne'
    have h2 := (hasDerivAt_id t).const_mul C
    simp only [id, mul_one] at h2
    exact h1.add h2
  have hmono : MonotoneOn (fun s => (f s)⁻¹ + C * s) (Ico a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico a b)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have hf2 : 0 < f t ^ 2 := by have := hpos t ht'; positivity
    have : f' t / f t ^ 2 ≤ C := by rw [div_le_iff₀ hf2]; exact hle t ht'
    rw [neg_div]; linarith
  have := hmono ⟨hap, hpq.trans_lt hqb⟩ ⟨hap.trans hpq, hqb⟩ hpq
  simp only at this
  linarith

/-- **Integrating `f' ≥ c f²`.** If `f > 0` has derivative `f'` on `[a, b)` with `c f² ≤ f'`,
then `c (q - p) ≤ 1/f(p) - 1/f(q)` for `a ≤ p ≤ q < b`. -/
theorem tri_le_inv_sub_inv_of_le_deriv {f f' : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ t ∈ Ico a b, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ico a b, 0 < f t)
    (hle : ∀ t ∈ Ico a b, c * f t ^ 2 ≤ f' t) {p q : ℝ} (hap : a ≤ p) (hpq : p ≤ q)
    (hqb : q < b) : c * (q - p) ≤ (f p)⁻¹ - (f q)⁻¹ := by
  have hderiv : ∀ t ∈ Ico a b,
      HasDerivAt (fun s => (f s)⁻¹ + c * s) (-f' t / f t ^ 2 + c) t := by
    intro t ht
    have h1 := (hf t ht).inv (hpos t ht).ne'
    have h2 := (hasDerivAt_id t).const_mul c
    simp only [id, mul_one] at h2
    exact h1.add h2
  have hanti : AntitoneOn (fun s => (f s)⁻¹ + c * s) (Ico a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico a b)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have hf2 : 0 < f t ^ 2 := by have := hpos t ht'; positivity
    have : c ≤ f' t / f t ^ 2 := by rw [le_div_iff₀ hf2]; exact hle t ht'
    rw [neg_div]; linarith
  have := hanti ⟨hap, hpq.trans_lt hqb⟩ ⟨hap.trans hpq, hqb⟩ hpq
  simp only at this
  linarith

/-- **Lower bound from the upper inequality and blow-up.** If `f > 0` on `[a, b)`,
`1/f(p) - 1/f(q) ≤ C (q - p)` for `a ≤ p ≤ q < b` and `f → ∞` as `p ↑ b`, then
`f(p) ≥ (C (b - p))⁻¹` on `[a, b)`. -/
theorem tri_ge_of_inv_sub_inv_le {f : ℝ → ℝ} {a b C : ℝ} (hC : 0 < C)
    (hpos : ∀ t ∈ Ico a b, 0 < f t)
    (hint : ∀ p q, a ≤ p → p ≤ q → q < b → (f p)⁻¹ - (f q)⁻¹ ≤ C * (q - p))
    (hblow : Tendsto f (𝓝[<] b) atTop) {p : ℝ} (hap : a ≤ p) (hpb : p < b) :
    (C * (b - p))⁻¹ ≤ f p := by
  have hlim : Tendsto (fun q => C * (q - p) + (f q)⁻¹) (𝓝[<] b) (𝓝 (C * (b - p) + 0)) := by
    refine Tendsto.add ?_ hblow.inv_tendsto_atTop
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto b).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ q in 𝓝[<] b, (f p)⁻¹ ≤ C * (q - p) + (f q)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT hpb] with q hq
    have := hint p q hap hq.1.le hq.2
    linarith
  have hle : (f p)⁻¹ ≤ C * (b - p) := by
    simpa using ge_of_tendsto hlim hev
  have hfp := hpos p ⟨hap, hpb⟩
  have hb : 0 < C * (b - p) := mul_pos hC (sub_pos.mpr hpb)
  exact (inv_le_comm₀ hfp hb).mp hle

/-- **Upper bound from the lower inequality.** If `f > 0` on `[a, b)` and
`c (q - p) ≤ 1/f(p) - 1/f(q)` for `a ≤ p ≤ q < b` with `c > 0`, then `f(p) ≤ (c (b - p))⁻¹` on
`[a, b)`. No blow-up hypothesis is needed. -/
theorem tri_le_of_le_inv_sub_inv {f : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hpos : ∀ t ∈ Ico a b, 0 < f t)
    (hint : ∀ p q, a ≤ p → p ≤ q → q < b → c * (q - p) ≤ (f p)⁻¹ - (f q)⁻¹)
    {p : ℝ} (hap : a ≤ p) (hpb : p < b) :
    f p ≤ (c * (b - p))⁻¹ := by
  have hlim : Tendsto (fun q => c * (q - p)) (𝓝[<] b) (𝓝 (c * (b - p))) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto b).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ q in 𝓝[<] b, c * (q - p) ≤ (f p)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT hpb] with q hq
    have h1 := hint p q hap hq.1.le hq.2
    have h2 : 0 < (f q)⁻¹ := inv_pos.mpr (hpos q ⟨hap.trans hq.1.le, hq.2⟩)
    linarith
  have hle : c * (b - p) ≤ (f p)⁻¹ := le_of_tendsto hlim hev
  have hfp := hpos p ⟨hap, hpb⟩
  have hb : 0 < c * (b - p) := mul_pos hc (sub_pos.mpr hpb)
  exact (le_inv_comm₀ hb hfp).mp hle

/-- `log (1 / (b - p)) → ∞` as `p ↑ b`. -/
theorem tri_tendsto_log_inv_sub (b : ℝ) :
    Tendsto (fun p : ℝ => Real.log (1 / (b - p))) (𝓝[<] b) atTop := by
  have h0 : Tendsto (fun p : ℝ => b - p) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun p : ℝ => b - p) (𝓝 b) (𝓝 (b - b)) :=
        (continuous_const.sub continuous_id).tendsto b
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact sub_pos.mpr hp
  have h1 : Tendsto (fun p : ℝ => 1 / (b - p)) (𝓝[<] b) atTop := by
    have := tendsto_inv_nhdsGT_zero.comp h0
    simpa [Function.comp_def, one_div] using this
  exact Real.tendsto_log_atTop.comp h1

/-- For `0 < k` and `p < b`: `log (k / (b - p)) = log k + log (1 / (b - p))`. -/
theorem tri_log_div_sub {k b p : ℝ} (hk : 0 < k) (hpb : p < b) :
    Real.log (k / (b - p)) = Real.log k + Real.log (1 / (b - p)) := by
  have hbp : 0 < b - p := sub_pos.mpr hpb
  rw [div_eq_mul_one_div k (b - p), Real.log_mul hk.ne' (by positivity)]

/-- **Exponent at least one.** If `f(p) ≥ k / (b - p)` near `b⁻` with `k > 0`, then for every
`ε > 0`, eventually `log f(p) / log (1/(b - p)) ≥ 1 - ε`. -/
theorem tri_log_ratio_ge {f : ℝ → ℝ} {b k : ℝ} (hk : 0 < k)
    (hlo : ∀ᶠ p in 𝓝[<] b, k / (b - p) ≤ f p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[<] b, 1 - ε ≤ Real.log (f p) / Real.log (1 / (b - p)) := by
  have hL := tri_tendsto_log_inv_sub b
  have hsmall : Tendsto (fun p => Real.log k / Real.log (1 / (b - p))) (𝓝[<] b) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hev1 : ∀ᶠ p in 𝓝[<] b, -ε < Real.log k / Real.log (1 / (b - p)) :=
    hsmall.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hlo, hev1, hL.eventually_gt_atTop 0, self_mem_nhdsWithin]
    with p hp h1 hLpos hpb
  have hbp : 0 < b - p := sub_pos.mpr hpb
  have hlog : Real.log k + Real.log (1 / (b - p)) ≤ Real.log (f p) := by
    rw [← tri_log_div_sub hk hpb]
    exact Real.log_le_log (by positivity) hp
  rw [le_div_iff₀ hLpos]
  have : Real.log k = Real.log k / Real.log (1 / (b - p)) * Real.log (1 / (b - p)) := by
    field_simp
  nlinarith

/-- **Exponent exactly one.** If `k₁ / (b - p) ≤ f(p) ≤ k₂ / (b - p)` near `b⁻` with
`k₁, k₂ > 0`, then `log f(p) / log (1/(b - p)) → 1` as `p ↑ b`. -/
theorem tri_log_ratio_tendsto_one {f : ℝ → ℝ} {b k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hlo : ∀ᶠ p in 𝓝[<] b, k₁ / (b - p) ≤ f p) (hhi : ∀ᶠ p in 𝓝[<] b, f p ≤ k₂ / (b - p)) :
    Tendsto (fun p => Real.log (f p) / Real.log (1 / (b - p))) (𝓝[<] b) (𝓝 1) := by
  have hL := tri_tendsto_log_inv_sub b
  have hside : ∀ k : ℝ, Tendsto (fun p => 1 + Real.log k / Real.log (1 / (b - p)))
      (𝓝[<] b) (𝓝 1) := by
    intro k
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hside k₁) (hside k₂) ?_ ?_
  · filter_upwards [hlo, hL.eventually_gt_atTop 0, self_mem_nhdsWithin] with p hp hLpos hpb
    have hbp : 0 < b - p := sub_pos.mpr hpb
    have hlog : Real.log k₁ + Real.log (1 / (b - p)) ≤ Real.log (f p) := by
      rw [← tri_log_div_sub hk₁ hpb]
      exact Real.log_le_log (by positivity) hp
    rw [one_add_div hLpos.ne']
    gcongr
    linarith
  · filter_upwards [hlo, hhi, hL.eventually_gt_atTop 0, self_mem_nhdsWithin]
      with p hp hq hLpos hpb
    have hbp : 0 < b - p := sub_pos.mpr hpb
    have hlog : Real.log (f p) ≤ Real.log k₂ + Real.log (1 / (b - p)) := by
      rw [← tri_log_div_sub hk₂ hpb]
      exact Real.log_le_log (lt_of_lt_of_le (by positivity) hp) hq
    rw [one_add_div hLpos.ne']
    gcongr
    linarith

/-! ## B. Susceptibility and triangle diagram of bond percolation -/

variable {d : ℕ}

/-- **Connection probability** `τ_p(x, y) = ℙ_p(x ↔ y)` for Bernoulli bond percolation on `ℤ^d`
with real density `p`, read at `p.toNNReal`; it is `0` when `p > 1`. -/
noncomputable def tri_conn (d : ℕ) (p : ℝ) (x y : Site d) : ℝ :=
  if hp : p.toNNReal ≤ 1 then
    (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp).real {ω | Connected d ω x y}
  else 0

/-- **Susceptibility** `χ(p) = ∑_x ℙ_p(0 ↔ x)`, the expected size of the open cluster of the
origin, as a real `tsum` (so `0` where the family is not summable). -/
noncomputable def tri_chi (d : ℕ) (p : ℝ) : ℝ :=
  ∑' x : Site d, tri_conn d p (origin d) x

/-- **Triangle diagram** `∇(p) = ∑_{x,y} ℙ_p(0 ↔ x) ℙ_p(x ↔ y) ℙ_p(y ↔ 0)`, as an extended
nonnegative real. -/
noncomputable def tri_triangle (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∑' x : Site d, ∑' y : Site d, ENNReal.ofReal (tri_conn d p (origin d) x) *
    ENNReal.ofReal (tri_conn d p x y) * ENNReal.ofReal (tri_conn d p y (origin d))

/-- **The triangle condition** `∇(p_c) < ∞` (Aizenman–Newman 1984). -/
def tri_TriangleCondition (d : ℕ) : Prop :=
  tri_triangle d (pc d) < ⊤

theorem tri_conn_nonneg (d : ℕ) (p : ℝ) (x y : Site d) : 0 ≤ tri_conn d p x y := by
  unfold tri_conn
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

theorem tri_conn_of_le_one {p : ℝ} (hp1 : p ≤ 1) (x y : Site d) :
    tri_conn d p x y = (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal
      (by rwa [Real.toNNReal_le_one])).real {ω | Connected d ω x y} := by
  have h : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  simp [tri_conn, h]

/-- `ℙ_p(x ↔ x) = 1` for `0 ≤ p ≤ 1`. -/
theorem tri_conn_self {p : ℝ} (hp1 : p ≤ 1) (x : Site d) :
    tri_conn d p x x = 1 := by
  rw [tri_conn_of_le_one hp1]
  have : {ω : ConfigSpace (Sym2 (Site d)) | Connected d ω x x} = univ :=
    eq_univ_of_forall fun ω => connected_refl ω x
  rw [this, probReal_univ]

theorem tri_pc_le_one (d : ℕ) : (pc d : ℝ) ≤ 1 := by
  exact_mod_cast pc_le_one

/-- **Summability below `p_c`.** For `d ≥ 1` and `0 ≤ p < p_c`, `x ↦ ℙ_p(0 ↔ x)` is summable, so
`tri_chi d p` is the honest sum. -/
theorem tri_summable_conn (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    Summable fun x : Site d => tri_conn d p (origin d) x := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hlt : p.toNNReal < pc d := by
    rw [Real.toNNReal_lt_iff_lt_coe hp0]; exact hp
  have hs := summable_connProb_of_lt_pc hd (by rwa [Real.toNNReal_le_one]) hlt
  refine hs.congr fun x => ?_
  rw [tri_conn_of_le_one hp1]

/-- **`χ ≥ 1` below `p_c`**: the origin is connected to itself. -/
theorem tri_one_le_chi (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    1 ≤ tri_chi d p := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have h := (tri_summable_conn hd hp0 hp).le_tsum (origin d)
    (fun x _ => tri_conn_nonneg d p _ x)
  rw [tri_conn_self hp1] at h
  exact h

theorem tri_chi_pos (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) : 0 < tri_chi d p :=
  lt_of_lt_of_le one_pos (tri_one_le_chi hd hp0 hp)

/-! ## C. The exponent `γ` -/

/-- **Russo–BK upper inequality, integrated form.** `1/χ(p) - 1/χ(q) ≤ 2d (q - p)` for
`0 ≤ p ≤ q < p_c`. This is the integral of `χ' ≤ 2d χ²` (Aizenman–Newman 1984, Lemma 3.1;
Grimmett 1999, (6.5)), which follows from Russo's formula and the BK inequality. This file uses it
as a hypothesis; it is proved for `d ≥ 1` in `TriangleBoxRusso` (`tri_russoBKBound`). -/
def tri_RussoBKBound (d : ℕ) : Prop :=
  ∀ p q : ℝ, 0 ≤ p → p ≤ q → q < pc d → (tri_chi d p)⁻¹ - (tri_chi d q)⁻¹ ≤ 2 * d * (q - p)

/-- **Divergence of `χ` at `p_c`.** `χ(p) → ∞` as `p ↑ p_c` (Aizenman–Newman 1984; it follows from
`p_c = p̃_c`, Duminil-Copin–Tassion 2016). Proved below for `p_c(d) < 1`, in particular for
`d ≥ 2` (`tri_chiBlowsUp`). -/
def tri_ChiBlowsUp (d : ℕ) : Prop :=
  Tendsto (tri_chi d) (𝓝[<] (pc d : ℝ)) atTop

/-- **Aizenman–Newman lower inequality, integrated form**, with constant `c` on `[p₀, p_c)`:
`c (q - p) ≤ 1/χ(p) - 1/χ(q)` for `p₀ ≤ p ≤ q < p_c`, the integral of `χ' ≥ c χ²`. -/
def tri_AizenmanNewmanBound (d : ℕ) (c p₀ : ℝ) : Prop :=
  ∀ p q : ℝ, p₀ ≤ p → p ≤ q → q < pc d → c * (q - p) ≤ (tri_chi d p)⁻¹ - (tri_chi d q)⁻¹

/-- **The Aizenman–Newman theorem** (J. Stat. Phys. 36 (1984), Proposition 6.1): the triangle
condition gives the lower inequality with some `c > 0` on some `[p₀, p_c)`, `0 ≤ p₀`. A theorem
in the literature, **not proved here**. -/
def tri_AizenmanNewmanTheorem (d : ℕ) : Prop :=
  tri_TriangleCondition d →
    ∃ c > 0, ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc d ∧ tri_AizenmanNewmanBound d c p₀

/-- **Mean-field lower bound** `χ(p) ≥ (2d (p_c - p))⁻¹` for `0 ≤ p < p_c`, from the Russo–BK
inequality and the divergence of `χ` at `p_c`. No triangle condition is used. -/
theorem tri_chi_ge (hd : 0 < d) (hR : tri_RussoBKBound d) (hB : tri_ChiBlowsUp d) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < pc d) :
    (2 * d * ((pc d : ℝ) - p))⁻¹ ≤ tri_chi d p := by
  have hC : (0 : ℝ) < 2 * d := mul_pos two_pos (Nat.cast_pos.mpr hd)
  exact tri_ge_of_inv_sub_inv_le hC (fun t ht => tri_chi_pos hd ht.1 ht.2)
    (fun p q hp hpq hq => hR p q hp hpq hq) hB hp0 hp

/-- **`γ ≥ 1`.** Under the Russo–BK inequality and the divergence of `χ` at `p_c` (no triangle
condition): for every `ε > 0`, eventually as `p ↑ p_c`,
`log χ(p) / log (1/(p_c - p)) ≥ 1 - ε`. -/
theorem tri_gamma_ge_one (hd : 0 < d) (hR : tri_RussoBKBound d) (hB : tri_ChiBlowsUp d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[<] (pc d : ℝ),
      1 - ε ≤ Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine tri_log_ratio_ge (k := (2 * d)⁻¹) (by positivity) ?_ hε
  have hpos : (0 : ℝ) < pc d := by exact_mod_cast pc_pos hd
  filter_upwards [Ioo_mem_nhdsLT hpos] with p hp
  have h := tri_chi_ge hd hR hB hp.1.le hp.2
  have hbp : 0 < (pc d : ℝ) - p := sub_pos.mpr hp.2
  calc (2 * (d : ℝ))⁻¹ / ((pc d : ℝ) - p) = (2 * d * ((pc d : ℝ) - p))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv]
    _ ≤ tri_chi d p := h

/-- **Mean-field upper bound under the triangle condition.** If `∇(p_c) < ∞`, then (by the
Aizenman–Newman theorem, taken as a hypothesis) there are `c > 0` and `p₀ ∈ [0, p_c)` with
`χ(p) ≤ (c (p_c - p))⁻¹` for all `p ∈ [p₀, p_c)`. -/
theorem tri_chi_le_of_triangle (hd : 0 < d) (hAN : tri_AizenmanNewmanTheorem d)
    (hT : tri_TriangleCondition d) :
    ∃ c > 0, ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc d ∧
      ∀ p, p₀ ≤ p → p < pc d → tri_chi d p ≤ (c * ((pc d : ℝ) - p))⁻¹ := by
  obtain ⟨c, hc, p₀, hp₀, hp₀pc, hbound⟩ := hAN hT
  refine ⟨c, hc, p₀, hp₀, hp₀pc, fun p hp hpc => ?_⟩
  exact tri_le_of_le_inv_sub_inv hc (fun t ht => tri_chi_pos hd (hp₀.trans ht.1) ht.2)
    hbound hp hpc

/-- **`γ = 1` under the triangle condition.** Under the Russo–BK inequality, the divergence of `χ`
at `p_c`, the Aizenman–Newman theorem and the triangle condition `∇(p_c) < ∞`:
`log χ(p) / log (1/(p_c - p)) → 1` as `p ↑ p_c`. -/
theorem tri_gamma_eq_one_of_triangle (hd : 0 < d) (hR : tri_RussoBKBound d)
    (hB : tri_ChiBlowsUp d) (hAN : tri_AizenmanNewmanTheorem d) (hT : tri_TriangleCondition d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < pc d := by exact_mod_cast pc_pos hd
  obtain ⟨c, hc, p₀, hp₀, hp₀pc, hup⟩ := tri_chi_le_of_triangle hd hAN hT
  refine tri_log_ratio_tendsto_one (k₁ := (2 * d)⁻¹) (k₂ := c⁻¹) (by positivity)
    (by positivity) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hpos] with p hp
    have h := tri_chi_ge hd hR hB hp.1.le hp.2
    calc (2 * (d : ℝ))⁻¹ / ((pc d : ℝ) - p) = (2 * d * ((pc d : ℝ) - p))⁻¹ := by
          rw [div_eq_mul_inv, ← mul_inv]
      _ ≤ tri_chi d p := h
  · filter_upwards [Ioo_mem_nhdsLT hp₀pc] with p hp
    have h := hup p hp.1.le hp.2
    calc tri_chi d p ≤ (c * ((pc d : ℝ) - p))⁻¹ := h
      _ = c⁻¹ / ((pc d : ℝ) - p) := by rw [mul_inv, div_eq_mul_inv]

/-! ## D. Divergence of `χ` at `p_c` -/

/-- A site `x ∈ Λ_n` with a lattice neighbour outside `Λ_n` has `‖x‖_∞ = n`. -/
theorem tri_supNorm_eq_of_shift_not_mem {n : ℕ} {x : Site d} (hx : x ∈ boxFinset d n)
    {i : Fin d} {b : Bool} (hout : coordShift x i (stepSign b) ∉ boxFinset d n) :
    supNorm x = n := by
  have hle : supNorm x ≤ n := (supNorm_le_iff).mpr ((mem_boxFinset).mp hx)
  refine le_antisymm hle ?_
  by_contra hlt
  rw [not_le] at hlt
  apply hout
  rw [mem_boxFinset, mem_box]
  intro j
  have hj : (x j).natAbs ≤ supNorm x :=
    Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ j)
  unfold coordShift
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self]
    have hs : (stepSign b).natAbs = 1 := by cases b <;> rfl
    have := Int.natAbs_add_le (x j) (stepSign b)
    omega
  · rw [Function.update_of_ne hji]
    omega

/-- **Boundary sums are shell sums.** For `g ≥ 0`,
`∑_{(x,y) ∈ ∂Λ_n} g(x) ≤ 2d ∑_{x ∈ Λ_n, ‖x‖_∞ = n} g(x)`. -/
theorem tri_sum_boundaryEdges_le (n : ℕ) (g : Site d → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ e ∈ boundaryEdges d (boxFinset d n), g e.1 ≤
      2 * d * ∑ x ∈ (boxFinset d n).filter (fun x => supNorm x = n), g x := by
  classical
  set T := ((boxFinset d n ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool)).filter
    (fun t => coordShift t.1 t.2.1 (stepSign t.2.2) ∉ boxFinset d n)) with hT
  have hB : boundaryEdges d (boxFinset d n) =
      T.image (fun t => (t.1, coordShift t.1 t.2.1 (stepSign t.2.2))) := by
    unfold boundaryEdges; rw [hT]
  have hsub : T ⊆ (boxFinset d n).filter (fun x => supNorm x = n) ×ˢ
      (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool) := by
    intro t ht
    rw [hT, Finset.mem_filter, Finset.mem_product] at ht
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true]
    exact ⟨ht.1.1, tri_supNorm_eq_of_shift_not_mem ht.1.1 ht.2⟩
  calc ∑ e ∈ boundaryEdges d (boxFinset d n), g e.1
      ≤ ∑ t ∈ T, g t.1 := by
        rw [hB]
        exact Finset.sum_image_le_of_nonneg (fun _ _ => hg _)
    _ ≤ ∑ t ∈ (boxFinset d n).filter (fun x => supNorm x = n) ×ˢ
          (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool), g t.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hg _)
    _ = 2 * d * ∑ x ∈ (boxFinset d n).filter (fun x => supNorm x = n), g x := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast; ring

/-- **Shells partition the box.** `∑_{n ≤ N} ∑_{‖x‖_∞ = n} g(x) ≤ ∑_{x ∈ Λ_N} g(x)` for `g ≥ 0`. -/
theorem tri_sum_shells_le (N : ℕ) (g : Site d → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ n ∈ Finset.range (N + 1), ∑ x ∈ (boxFinset d n).filter (fun x => supNorm x = n), g x ≤
      ∑ x ∈ boxFinset d N, g x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := boxFinset d N) (t := Finset.range (N + 1))
    (g := supNorm) (fun x hx => Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((supNorm_le_iff).mpr ((mem_boxFinset).mp hx))))]
  refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨?_, hx.2⟩
  rw [mem_boxFinset, ← supNorm_le_iff, hx.2]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)

/-- `ℙ_p(0 ↔ x inside S) ≤ ℙ_p(0 ↔ x)`. -/
theorem tri_connWithinProb_le_conn {p : ℝ} (hp1 : p ≤ 1) (hp' : p.toNNReal ≤ 1)
    (S : Finset (Site d)) (x : Site d) :
    connWithinProb d p.toNNReal hp' S x ≤ tri_conn d p (origin d) x := by
  classical
  rw [tri_conn_of_le_one hp1]
  unfold connWithinProb
  split_ifs with h0 hx
  · exact measureReal_mono fun ω hω => ConnectedWithin.connected hω
  · exact measureReal_nonneg
  · exact measureReal_nonneg

/-- **`φ` on boxes is controlled by `χ`.** For `d ≥ 1`, `0 ≤ p < p_c` and every `N`,
`∑_{n ≤ N} φ_p(Λ_n) ≤ 2d χ(p)`. -/
theorem tri_sum_phi_box_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (hp' : p.toNNReal ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), phi d p.toNNReal hp' (boxFinset d n) ≤ 2 * d * tri_chi d p := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  set τ : Site d → ℝ := fun x => tri_conn d p (origin d) x
  have hτ : ∀ x, 0 ≤ τ x := fun x => tri_conn_nonneg d p _ x
  have hpc : ((p.toNNReal : ℝ≥0) : ℝ) = p := Real.coe_toNNReal p hp0
  have hd2 : (0 : ℝ) ≤ 2 * d := by positivity
  have hstep : ∀ n, phi d p.toNNReal hp' (boxFinset d n) ≤
      2 * d * ∑ x ∈ (boxFinset d n).filter (fun x => supNorm x = n), τ x := by
    intro n
    unfold phi
    rw [hpc]
    have h1 : ∑ e ∈ boundaryEdges d (boxFinset d n), connWithinProb d p.toNNReal hp'
        (boxFinset d n) e.1 ≤ ∑ e ∈ boundaryEdges d (boxFinset d n), τ e.1 :=
      Finset.sum_le_sum fun e _ => tri_connWithinProb_le_conn hp1 hp' _ _
    have h2 := tri_sum_boundaryEdges_le n τ hτ
    have h3 : 0 ≤ ∑ e ∈ boundaryEdges d (boxFinset d n), connWithinProb d p.toNNReal hp'
        (boxFinset d n) e.1 := Finset.sum_nonneg fun e _ => connWithinProb_nonneg _ _ _ _ _
    calc p * _ ≤ 1 * ∑ e ∈ boundaryEdges d (boxFinset d n), connWithinProb d p.toNNReal hp'
          (boxFinset d n) e.1 := mul_le_mul_of_nonneg_right hp1 h3
      _ ≤ _ := by rw [one_mul]; exact h1.trans h2
  calc ∑ n ∈ Finset.range (N + 1), phi d p.toNNReal hp' (boxFinset d n)
      ≤ ∑ n ∈ Finset.range (N + 1),
          2 * d * ∑ x ∈ (boxFinset d n).filter (fun x => supNorm x = n), τ x :=
        Finset.sum_le_sum fun n _ => hstep n
    _ = 2 * d * ∑ n ∈ Finset.range (N + 1),
          ∑ x ∈ (boxFinset d n).filter (fun x => supNorm x = n), τ x := by
        rw [Finset.mul_sum]
    _ ≤ 2 * d * ∑ x ∈ boxFinset d N, τ x :=
        mul_le_mul_of_nonneg_left (tri_sum_shells_le N τ hτ) hd2
    _ ≤ 2 * d * tri_chi d p :=
        mul_le_mul_of_nonneg_left ((tri_summable_conn hd hp0 hp).sum_le_tsum _
          fun x _ => hτ x) hd2

/-- The path `t ↦ min(t⁺, 1)` into `[0, 1]`. -/
noncomputable def tri_clamp (t : ℝ) : {q : ℝ≥0 // q ≤ 1} :=
  ⟨min t.toNNReal 1, min_le_right _ _⟩

theorem tri_continuous_clamp : Continuous tri_clamp :=
  (continuous_real_toNNReal.min continuous_const).subtype_mk _

theorem tri_clamp_of_le_one {t : ℝ} (h : t.toNNReal ≤ 1) :
    tri_clamp t = ⟨t.toNNReal, h⟩ :=
  Subtype.ext (min_eq_left h)

/-- **`φ_p(S)` is continuous in `p ∈ [0, 1]`** for every finite `S`. -/
theorem tri_continuous_phi (S : Finset (Site d)) :
    Continuous (fun q : {q : ℝ≥0 // q ≤ 1} => phi d q.1 q.2 S) := by
  classical
  unfold phi
  refine (NNReal.continuous_coe.comp continuous_subtype_val).mul
    (continuous_finsetSum _ fun e _ => ?_)
  by_cases h0 : origin d ∈ S
  · by_cases hx : e.1 ∈ S
    · have heq : (fun q : {q : ℝ≥0 // q ≤ 1} => connWithinProb d q.1 q.2 S e.1) =
          fun q => (bernoulliProductMeasure (E := Sym2 (Site d)) q.1 q.2).real
            (withinConnEvent d (S : Set (Site d)) (origin d) e.1) := by
        funext q
        exact connWithinProb_eq q.1 q.2 S e.1 (by simpa using h0) (by simpa using hx)
      rw [heq]
      refine continuous_cylinder_prob _ (edgesWithinFinset S) ?_
      intro ω ω' h
      have hiff := withinConn_congr (d := d) S (origin d) e.1 (ω := ω) (ω' := ω')
        (fun e' he' => h e' he')
      by_cases hω : ω ∈ withinConnEvent d (S : Set (Site d)) (origin d) e.1
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h' => hω (hiff.mpr h'))]
    · have : (fun q : {q : ℝ≥0 // q ≤ 1} => connWithinProb d q.1 q.2 S e.1) = fun _ => 0 := by
        funext q; simp [connWithinProb, hx]
      rw [this]; exact continuous_const
  · have : (fun q : {q : ℝ≥0 // q ≤ 1} => connWithinProb d q.1 q.2 S e.1) = fun _ => 0 := by
      funext q; simp [connWithinProb, h0]
    rw [this]; exact continuous_const

/-- **`χ` diverges at `p_c` when `p_c < 1`.** For `d ≥ 1` with `p_c(d) < 1`, `χ(p) → ∞` as
`p ↑ p_c`. If not, `χ ≤ M` frequently near `p_c⁻`; then `∑_{n ≤ N} φ_p(Λ_n) ≤ 2dM` there, and by
continuity at `p_c`, so some `φ_{p_c}(Λ_n) < 1`. By continuity again `φ_q(Λ_n) < 1` for some
`q ∈ (p_c, 1)`, so `p̃_c ≥ q > p_c`, contradicting `p̃_c = p_c` (Duminil-Copin–Tassion,
`sharp_phase_transition`). -/
theorem tri_chiBlowsUp_of_pc_lt_one (hd : 0 < d) (hpc1 : (pc d : ℝ) < 1) :
    tri_ChiBlowsUp d := by
  classical
  have hpos : (0 : ℝ) < pc d := by exact_mod_cast pc_pos hd
  unfold tri_ChiBlowsUp
  rw [tendsto_atTop]
  by_contra hcon
  simp only [not_forall] at hcon
  obtain ⟨M, hM⟩ := hcon
  rw [Filter.not_eventually] at hM
  -- frequently `χ < M` on `(0, p_c)`
  have hfreq : ∃ᶠ t in 𝓝[<] (pc d : ℝ), tri_chi d t < M ∧ t ∈ Ioo 0 (pc d : ℝ) :=
    (hM.mono fun t ht => lt_of_not_ge ht).and_eventually (Ioo_mem_nhdsLT hpos)
  set Φ : ℕ → {q : ℝ≥0 // q ≤ 1} → ℝ := fun n q => phi d q.1 q.2 (boxFinset d n)
  have hΦc : ∀ n, Continuous (Φ n) := fun n => tri_continuous_phi _
  have hpcI : tri_clamp (pc d) = ⟨pc d, pc_le_one⟩ :=
    Subtype.ext (by simp [tri_clamp, Real.toNNReal_coe, pc_le_one])
  -- sums of `φ_{p_c}` over boxes are at most `2dM`
  have hsum : ∀ N, ∑ n ∈ Finset.range (N + 1), Φ n ⟨pc d, pc_le_one⟩ ≤ 2 * d * M := by
    intro N
    have hcont : Continuous fun t => ∑ n ∈ Finset.range (N + 1), Φ n (tri_clamp t) :=
      continuous_finsetSum _ fun n _ => (hΦc n).comp tri_continuous_clamp
    have hlim : Tendsto (fun t => ∑ n ∈ Finset.range (N + 1), Φ n (tri_clamp t))
        (𝓝[<] (pc d : ℝ)) (𝓝 (∑ n ∈ Finset.range (N + 1), Φ n ⟨pc d, pc_le_one⟩)) := by
      rw [← hpcI]; exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_frequently hlim (hfreq.mono fun t ⟨hχ, ht⟩ => ?_)
    have ht1 : t ≤ 1 := ht.2.le.trans (tri_pc_le_one d)
    have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
    rw [tri_clamp_of_le_one ht']
    have hb := tri_sum_phi_box_le hd ht.1.le ht.2 ht' N
    have hd2 : (0 : ℝ) ≤ 2 * d := by positivity
    exact hb.trans (mul_le_mul_of_nonneg_left hχ.le hd2)
  -- pigeonhole: some `φ_{p_c}(Λ_n) < 1`
  obtain ⟨n, hn⟩ : ∃ n, Φ n ⟨pc d, pc_le_one⟩ < 1 := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * d * M)
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.range (N + 1), Φ n ⟨pc d, pc_le_one⟩ := by
      have := Finset.sum_le_sum (s := Finset.range (N + 1)) fun n _ => hall n
      simpa using this
    have := hsum N
    push_cast at h1
    linarith
  -- push it to some `q ∈ (p_c, 1)`
  have hG : Continuous fun t => Φ n (tri_clamp t) := (hΦc n).comp tri_continuous_clamp
  have hev : ∀ᶠ t in 𝓝 (pc d : ℝ), Φ n (tri_clamp t) < 1 := by
    have hn' : Φ n (tri_clamp (pc d : ℝ)) < 1 := by rw [hpcI]; exact hn
    exact (hG.continuousAt (x := (pc d : ℝ))).eventually (gt_mem_nhds hn')
  obtain ⟨t, ht1, ht2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (pc d : ℝ)))).and
    (Ioo_mem_nhdsGT hpc1)).exists
  have ht' : t.toNNReal ≤ 1 := by rw [Real.toNNReal_le_one]; exact ht2.2.le
  rw [tri_clamp_of_le_one ht'] at ht1
  have hmem : t.toNNReal ∈ tildePcSet d :=
    ⟨ht', boxFinset d n, (mem_boxFinset).mpr fun i => by simp [origin], ht1⟩
  have hbdd : BddAbove (tildePcSet d) := ⟨1, fun q hq => hq.1⟩
  have hle : t.toNNReal ≤ tildePc d := le_csSup hbdd hmem
  rw [(sharp_phase_transition hd).1] at hle
  have : t ≤ pc d := by
    have h0 : 0 ≤ t := hpos.le.trans ht2.1.le
    rw [← Real.coe_toNNReal t h0]; exact_mod_cast hle
  linarith [ht2.1]

/-- **`χ(p) → ∞` as `p ↑ p_c` in every dimension `d ≥ 2`.** -/
theorem tri_chiBlowsUp (hd : 2 ≤ d) : tri_ChiBlowsUp d :=
  tri_chiBlowsUp_of_pc_lt_one (by omega)
    (by exact_mod_cast (pc_nontrivial_elementary hd).2)

/-- **Mean-field lower bound for `d ≥ 2`** from the Russo–BK inequality alone:
`χ(p) ≥ (2d (p_c - p))⁻¹` for `0 ≤ p < p_c`. -/
theorem tri_chi_ge_of_russoBK (hd : 2 ≤ d) (hR : tri_RussoBKBound d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < pc d) : (2 * d * ((pc d : ℝ) - p))⁻¹ ≤ tri_chi d p :=
  tri_chi_ge (by omega) hR (tri_chiBlowsUp hd) hp0 hp

/-- **`γ ≥ 1` for `d ≥ 2`** from the Russo–BK inequality alone (no triangle condition). -/
theorem tri_gamma_ge_one_of_russoBK (hd : 2 ≤ d) (hR : tri_RussoBKBound d) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[<] (pc d : ℝ),
      1 - ε ≤ Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)) :=
  tri_gamma_ge_one (by omega) hR (tri_chiBlowsUp hd) hε

/-- **`γ = 1` for `d ≥ 2` under the triangle condition**, from the Russo–BK inequality and the
Aizenman–Newman theorem. -/
theorem tri_gamma_eq_one_of_triangle_of_russoBK (hd : 2 ≤ d) (hR : tri_RussoBKBound d)
    (hAN : tri_AizenmanNewmanTheorem d) (hT : tri_TriangleCondition d) :
    Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) :=
  tri_gamma_eq_one_of_triangle (by omega) hR (tri_chiBlowsUp hd) hAN hT

/-! ## E. Reducing the Russo–BK bound to a one-step increment bound -/

/-- **The increment form is Lipschitz.** If `f` is monotone on `[a, b)` and
`f(q) - f(p) ≤ C (q - p) f(q)²` there, then on `[p₀, q₀] ⊆ [a, b)`,
`|f(s) - f(t)| ≤ C f(q₀)² |s - t|`. -/
theorem tri_dist_le_of_increment {f : ℝ → ℝ} {a b C : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ t ∈ Ico a b, 0 < f t) (hmono : MonotoneOn f (Ico a b))
    (hinc : ∀ p q, a ≤ p → p ≤ q → q < b → f q - f p ≤ C * (q - p) * f q ^ 2)
    {p₀ q₀ : ℝ} (hap : a ≤ p₀) (hqb : q₀ < b) :
    ∀ s ∈ Icc p₀ q₀, ∀ t ∈ Icc p₀ q₀, dist (f s) (f t) ≤ C * f q₀ ^ 2 * dist s t := by
  have hmem : ∀ u ∈ Icc p₀ q₀, u ∈ Ico a b := fun u hu => ⟨hap.trans hu.1, hu.2.trans_lt hqb⟩
  have hsq : ∀ u ∈ Icc p₀ q₀, f u ^ 2 ≤ f q₀ ^ 2 := fun u hu =>
    pow_le_pow_left₀ (hpos u (hmem u hu)).le
      (hmono (hmem u hu) (hmem q₀ ⟨hu.1.trans hu.2, le_rfl⟩) hu.2) 2
  have key : ∀ s ∈ Icc p₀ q₀, ∀ t ∈ Icc p₀ q₀, s ≤ t →
      dist (f s) (f t) ≤ C * f q₀ ^ 2 * dist s t := by
    intro s hs t ht hst
    have h1 := hinc s t (hap.trans hs.1) hst (ht.2.trans_lt hqb)
    have h2 : f s ≤ f t := hmono (hmem s hs) (hmem t ht) hst
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith),
      abs_sub_comm, abs_of_nonneg (by linarith)]
    calc f t - f s ≤ C * (t - s) * f t ^ 2 := h1
      _ ≤ C * (t - s) * f q₀ ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq t ht) (mul_nonneg hC (by linarith))
      _ = C * f q₀ ^ 2 * (t - s) := by ring
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact key s hs t ht hst
  · rw [dist_comm, dist_comm s]; exact key t ht s hs hts

/-- **From the increment form to the integrated `1/f` form.** If `f > 0` is monotone on `[a, b)`
with `f(q) - f(p) ≤ C (q - p) f(q)²`, then `1/f(p) - 1/f(q) ≤ C (q - p)` for `a ≤ p ≤ q < b`.
(The one-step bound loses a factor `f(q)/f(p)`; the Lipschitz continuity it implies lets a
Dini-derivative comparison remove it.) -/
theorem tri_inv_sub_inv_le_of_increment {f : ℝ → ℝ} {a b C : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ t ∈ Ico a b, 0 < f t) (hmono : MonotoneOn f (Ico a b))
    (hinc : ∀ p q, a ≤ p → p ≤ q → q < b → f q - f p ≤ C * (q - p) * f q ^ 2)
    {p q : ℝ} (hap : a ≤ p) (hpq : p ≤ q) (hqb : q < b) :
    (f p)⁻¹ - (f q)⁻¹ ≤ C * (q - p) := by
  have hmem : ∀ u ∈ Icc p q, u ∈ Ico a b := fun u hu => ⟨hap.trans hu.1, hu.2.trans_lt hqb⟩
  have hlip : LipschitzOnWith (Real.toNNReal (C * f q ^ 2)) f (Icc p q) :=
    LipschitzOnWith.of_dist_le' (tri_dist_le_of_increment hC hpos hmono hinc hap hqb)
  have hfc : ContinuousOn f (Icc p q) := hlip.continuousOn
  set G : ℝ → ℝ := fun t => -(f t)⁻¹ with hG
  have hGc : ContinuousOn G (Icc p q) :=
    (hfc.inv₀ fun t ht => (hpos t (hmem t ht)).ne').neg
  have hbound := image_le_of_liminf_slope_right_le_deriv_boundary (f := G) (a := p) (b := q)
    hGc (B := fun t => G p + C * (t - p)) (B' := fun _ => C) (by simp)
    ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))))
    (fun x _ => by
      have := ((hasDerivAt_id x).sub_const p).const_mul C
      simpa using (this.const_add (G p)).hasDerivWithinAt)
    (by
      intro x hx r hr
      have hxq := hx.2
      have hfx := hpos x (hmem x (Ico_subset_Icc_self hx))
      have hcw : ContinuousWithinAt f (Ioi x) x :=
        (hfc x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT hxq) fun z hz => ⟨hx.1.trans hz.1.le, hz.2.le⟩)
      have hlim : Tendsto (fun z => C * f z / f x) (𝓝[>] x) (𝓝 (C * f x / f x)) :=
        (tendsto_const_nhds.mul hcw).div_const _
      rw [mul_div_assoc, div_self hfx.ne', mul_one] at hlim
      have hev1 : ∀ᶠ z in 𝓝[>] x, C * f z / f x < r := hlim.eventually (gt_mem_nhds hr)
      have hev2 : ∀ᶠ z in 𝓝[>] x, slope G x z ≤ C * f z / f x := by
        filter_upwards [Ioo_mem_nhdsGT hxq] with z hz
        have hzm : z ∈ Ico a b := hmem z ⟨hx.1.trans hz.1.le, hz.2.le⟩
        have hfz := hpos z hzm
        have hxz : 0 < z - x := sub_pos.mpr hz.1
        have hinc' := hinc x z (hap.trans hx.1) hz.1.le (hz.2.trans hqb)
        rw [slope_def_field, hG]
        simp only
        rw [div_le_div_iff₀ hxz hfx]
        have e : (-(f z)⁻¹ - -(f x)⁻¹) = (f z - f x) / (f x * f z) := by
          field_simp
          ring
        rw [e, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hfx hfz)]
        nlinarith [mul_pos hfx hfz]
      exact ((hev1.and hev2).mono fun z h => lt_of_le_of_lt h.2 h.1).frequently)
    (right_mem_Icc.mpr hpq)
  simp only [hG] at hbound
  linarith

/-- `ℙ_p(x ↔ y)` is nondecreasing in `p ∈ [0, 1]`, by the monotone coupling of
`VanDenBergKeane` (`threshConfig`). -/
theorem tri_conn_mono {p q : ℝ} (hpq : p ≤ q) (hq1 : q ≤ 1) (x y : Site d) :
    tri_conn d p x y ≤ tri_conn d q x y := by
  have hp1 : p ≤ 1 := hpq.trans hq1
  rw [tri_conn_of_le_one hp1, tri_conn_of_le_one hq1]
  have hp' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  have hq' : q.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  have hle : p.toNNReal ≤ q.toNNReal := Real.toNNReal_le_toNNReal hpq
  have hA := measurableSet_connected (d := d) x y
  rw [← map_uniformProduct_threshConfig hp', ← map_uniformProduct_threshConfig hq',
    map_measureReal_apply (measurable_threshConfig _) hA,
    map_measureReal_apply (measurable_threshConfig _) hA]
  exact measureReal_mono fun u hu => Universality.connected_mono_dim (threshConfig_mono hle u) hu

/-- **`χ` is nondecreasing on `[0, p_c)`.** -/
theorem tri_chi_monotoneOn (hd : 0 < d) : MonotoneOn (tri_chi d) (Ico 0 (pc d : ℝ)) := by
  intro p hp q hq hpq
  have hq1 : q ≤ 1 := hq.2.le.trans (tri_pc_le_one d)
  exact Summable.tsum_le_tsum (fun x => tri_conn_mono hpq hq1 _ _)
    (tri_summable_conn hd hp.1 hp.2) (tri_summable_conn hd hq.1 hq.2)

/-- **One-step Russo–BK increment bound.** `χ(q) - χ(p) ≤ 2d (q - p) χ(q)²` for
`0 ≤ p ≤ q < p_c`: what Russo's formula and the BK inequality give on each finite box, uniformly in
the box (Aizenman–Newman 1984, Lemma 3.1). Proved for `d ≥ 1` in `TriangleBoxRusso`
(`tri_chiIncrementBound`). -/
def tri_ChiIncrementBound (d : ℕ) : Prop :=
  ∀ p q : ℝ, 0 ≤ p → p ≤ q → q < pc d →
    tri_chi d q - tri_chi d p ≤ 2 * d * (q - p) * tri_chi d q ^ 2

/-- **The Russo–BK bound from the one-step increment bound.** -/
theorem tri_russoBKBound_of_increment (hd : 0 < d) (hI : tri_ChiIncrementBound d) :
    tri_RussoBKBound d := by
  intro p q hp hpq hq
  have hC : (0 : ℝ) ≤ 2 * d := by positivity
  exact tri_inv_sub_inv_le_of_increment hC (fun t ht => tri_chi_pos hd ht.1 ht.2)
    (tri_chi_monotoneOn hd) (fun p q hp hpq hq => hI p q hp hpq hq) hp hpq hq

/-- **`γ ≥ 1` for `d ≥ 2` from the one-step increment bound.** -/
theorem tri_gamma_ge_one_of_increment (hd : 2 ≤ d) (hI : tri_ChiIncrementBound d) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[<] (pc d : ℝ),
      1 - ε ≤ Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)) :=
  tri_gamma_ge_one_of_russoBK hd (tri_russoBKBound_of_increment (by omega) hI) hε

end Percolation

end StatMech
