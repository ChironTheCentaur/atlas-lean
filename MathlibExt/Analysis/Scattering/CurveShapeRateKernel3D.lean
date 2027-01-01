/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Curve-shape freezing error: the rate bound from ray data (rungs 4d1b′ and 4d2′, bounds half)

Rung 4d1 compares the kernel `trueKer` of `B_F^* B_F` for a curved family of scattering curves with
the kernel frozen at the base point. Writing the curve-shape part of that difference as
`k(x, y) = g(x, y) / ‖x - y‖²`, where `g` vanishes on the diagonal (the frozen-at-`x` kernel
has the same blow-up profile at `y = x`), this module proves that bounds on `g` along rays from
each point give the two-sided rate bounds of the `RateKernel` class (`DecayKernelHalfSobolev3D`):

* `radial_small`, `radial_tail`, `radial_tail_pos`, `radial_rate`: a function `G` on `[0, ∞)`
  with `G 0 = 0`, `G → 0` at infinity and `|G'(s)| ≤ ε e^{-cs}` satisfies
  `|G r| ≤ 2 ε r e^{-(c/2) r}`.
* `rate_of_numerator`: the quotient step, `|g| ≤ B d e^{-cd}` and `‖Dg‖ ≤ B' e^{-cd}` give
  `|k| ≤ (B' + 4B) e^{-cd} / d` and `‖Dk‖ ≤ (B' + 4B) e^{-cd} / d²`, `d = ‖x - y‖`.
* `curveShape_rate` (headline): ray bounds `|∂_r g(x, x - rω)| ≤ ε e^{-cr}` and
  `|∂_r (Dg(x, x - rω) v)| ≤ ε' ‖v‖ e^{-cr}`, with decay at infinity and `g = 0` on the diagonal,
  give the four `RateKernel` fields at rate `c/2` with constant `ε'/c + 8ε`. With
  `ε = C x_j` and `ε' = C' x_j` (curves deviating from the osculating model by `O(x_j)` in the
  relative sense) the constant is `x_j (C'/c + 8C)`.
* `curveShape_rate_C1`: the same with `g` only `C¹` and `‖Dg‖ ≤ B' e^{-(c/2) d}` taken directly
  (constant `B' + 8ε`); this is the entry point for `C²` flow data.
* `rate_needs_diag`: control. Without `g = 0` on the diagonal (`g ≡ 1`) the kernel `1/d²` has no
  bound `A e^{-cd}/d` for any `A`, `c`.
* `rate_factor_fails`: control. A nonzero kernel that does not scale with `t` (curvature data
  independent of `x_j`) has no bound with constant `C t` for all `t > 0`.

## Scope

This is the bounds half of the curve-shape rung. The ray hypotheses on `g` are what the
true-kernel formula (the change of variables along the curved family, rung 4d0, not built here)
has to supply. The frame/bend variation across a box is NOT in this class
(`herglotz-d1/t3-a2/PAPER_4d1.md` §3): it is handled separately. The statement is in the field
form of `RateKernel` because that structure is not yet on this branch; each conjunct matches one
field (`A_nonneg`, `smooth`, `le`, `le'`).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open Real Filter Topology Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D

/-! ## Radial lemmas -/

/-- Near the diagonal: `G 0 = 0` and `|G'| ≤ ε` give `|G r| ≤ ε r`. -/
theorem radial_small {G G' : ℝ → ℝ} {ε : ℝ} (h0 : G 0 = 0) (hcont : ContinuousOn G (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt G (G' s) s) (hb : ∀ s, 0 < s → |G' s| ≤ ε)
    {r : ℝ} (hr : 0 ≤ r) : |G r| ≤ ε * r := by
  have hint : interior (Ici (0:ℝ)) = Ioi 0 := interior_Ici
  have hdiff (a : ℝ) : DifferentiableOn ℝ (fun s => G s + a * s) (interior (Ici 0)) := by
    rw [hint]; intro s hs
    exact ((hd s hs).add ((hasDerivAt_id s).const_mul a)).differentiableAt.differentiableWithinAt
  have hder (a : ℝ) (s : ℝ) (hs : s ∈ interior (Ici (0:ℝ))) :
      deriv (fun s => G s + a * s) s = G' s + a := by
    rw [hint] at hs
    have h : HasDerivAt (fun s => G s + a * s) (G' s + a * 1) s :=
      (hd s hs).add ((hasDerivAt_id s).const_mul a)
    simpa using h.deriv
  have hc (a : ℝ) : ContinuousOn (fun s => G s + a * s) (Ici 0) :=
    hcont.add (continuousOn_const.mul continuousOn_id)
  have h1 := antitoneOn_of_deriv_nonpos (convex_Ici 0) (hc (-ε)) (hdiff (-ε)) (fun s hs => by
    rw [hder _ _ hs]; have := hb s (by rwa [hint] at hs); linarith [le_abs_self (G' s)])
  have h2 := monotoneOn_of_deriv_nonneg (convex_Ici 0) (hc ε) (hdiff ε) (fun s hs => by
    rw [hder _ _ hs]; have := hb s (by rwa [hint] at hs); linarith [neg_abs_le (G' s)])
  have a1 := h1 (self_mem_Ici) (mem_Ici.2 hr) hr
  have a2 := h2 (self_mem_Ici) (mem_Ici.2 hr) hr
  simp only [h0, mul_zero, add_zero] at a1 a2
  rw [abs_le]; constructor <;> linarith

/-- Far from the diagonal: `G → 0` and `|G'(s)| ≤ ε e^{-cs}` give `|G r| ≤ (ε/c) e^{-cr}`. -/
theorem radial_tail {G G' : ℝ → ℝ} {ε c : ℝ} (hc : 0 < c) (hcont : ContinuousOn G (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt G (G' s) s) (hb : ∀ s, 0 < s → |G' s| ≤ ε * rexp (-(c * s)))
    (hlim : Tendsto G atTop (𝓝 0)) {r : ℝ} (hr : 0 ≤ r) : |G r| ≤ ε / c * rexp (-(c * r)) := by
  have hint : interior (Ici (0:ℝ)) = Ioi 0 := interior_Ici
  have hE (s : ℝ) : HasDerivAt (fun s => rexp (-(c * s))) (-(c * rexp (-(c * s)))) s := by
    have := ((hasDerivAt_id s).const_mul c).neg.exp
    simpa [mul_comm] using this
  have hh (a : ℝ) (s : ℝ) (hs : 0 < s) : HasDerivAt (fun s => G s + a * rexp (-(c * s)))
      (G' s + a * -(c * rexp (-(c * s)))) s := (hd s hs).add ((hE s).const_mul a)
  have hdiff (a : ℝ) : DifferentiableOn ℝ (fun s => G s + a * rexp (-(c * s)))
      (interior (Ici 0)) := by
    rw [hint]; intro s hs; exact (hh a s hs).differentiableAt.differentiableWithinAt
  have hcc (a : ℝ) : ContinuousOn (fun s => G s + a * rexp (-(c * s))) (Ici 0) :=
    hcont.add (continuousOn_const.mul (by fun_prop))
  have hl (a : ℝ) : Tendsto (fun s => G s + a * rexp (-(c * s))) atTop (𝓝 0) := by
    have : Tendsto (fun s => rexp (-(c * s))) atTop (𝓝 0) := by
      have := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hc))
      simpa [Function.comp_def] using this
    simpa using hlim.add (this.const_mul a)
  have hcε : ε / c * c = ε := by field_simp
  have h1 := antitoneOn_of_deriv_nonpos (convex_Ici 0) (hcc (ε / c)) (hdiff (ε / c))
    (fun s hs => by
      rw [hint] at hs; rw [(hh _ s hs).deriv]
      have := hb s hs
      have e : ε / c * -(c * rexp (-(c * s))) = -(ε * rexp (-(c * s))) := by
        field_simp
      rw [e]; linarith [le_abs_self (G' s)])
  have h2 := monotoneOn_of_deriv_nonneg (convex_Ici 0) (hcc (-(ε / c))) (hdiff (-(ε / c)))
    (fun s hs => by
      rw [hint] at hs; rw [(hh _ s hs).deriv]
      have := hb s hs
      have e : -(ε / c) * -(c * rexp (-(c * s))) = ε * rexp (-(c * s)) := by
        field_simp
      rw [e]; linarith [neg_abs_le (G' s)])
  have a1 : 0 ≤ G r + ε / c * rexp (-(c * r)) :=
    le_of_tendsto (hl _) (eventually_atTop.2 ⟨r, fun R hR =>
      h1 (mem_Ici.2 hr) (mem_Ici.2 (hr.trans hR)) hR⟩)
  have a2 : G r + -(ε / c) * rexp (-(c * r)) ≤ 0 :=
    ge_of_tendsto (hl _) (eventually_atTop.2 ⟨r, fun R hR =>
      h2 (mem_Ici.2 hr) (mem_Ici.2 (hr.trans hR)) hR⟩)
  rw [abs_le]; constructor <;> linarith

/-- Both regimes together: `|G r| ≤ 2 ε r e^{-(c/2) r}` for `r ≥ 0`. -/
theorem radial_rate {G G' : ℝ → ℝ} {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (h0 : G 0 = 0)
    (hcont : ContinuousOn G (Ici 0)) (hd : ∀ s, 0 < s → HasDerivAt G (G' s) s)
    (hb : ∀ s, 0 < s → |G' s| ≤ ε * rexp (-(c * s))) (hlim : Tendsto G atTop (𝓝 0))
    {r : ℝ} (hr : 0 ≤ r) : |G r| ≤ 2 * ε * r * rexp (-(c / 2 * r)) := by
  have hb1 : ∀ s, 0 < s → |G' s| ≤ ε := fun s hs => (hb s hs).trans
    (mul_le_of_le_one_right hε (exp_le_one_iff.2 (by nlinarith)))
  have hs := radial_small h0 hcont hd hb1 hr
  have ht := radial_tail hc hcont hd hb hlim hr
  have hE : rexp (-(c * r)) = rexp (-(c / 2 * r)) * rexp (-(c / 2 * r)) := by
    rw [← exp_add]; ring_nf
  have hpos := exp_pos (-(c / 2 * r))
  rcases le_total (c * r) 1 with h | h
  · have : 1 / 2 ≤ rexp (-(c / 2 * r)) := by
      have := add_one_le_exp (-(c / 2 * r)); linarith
    nlinarith [mul_nonneg hε hr]
  · have h1 : rexp (-(c / 2 * r)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have h2 : 1 / c ≤ r := by rw [div_le_iff₀ hc]; linarith
    calc |G r| ≤ ε / c * rexp (-(c * r)) := ht
      _ ≤ ε * (1 / c) * rexp (-(c / 2 * r)) := by
        rw [hE, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hpos.le h1)
          (mul_nonneg hε (by positivity))
      _ ≤ 2 * ε * r * rexp (-(c / 2 * r)) := by
        have := mul_le_mul_of_nonneg_left h2 hε
        nlinarith [mul_nonneg hε hr]

/-! ## Rays -/

/-- `radial_tail` on `(0, ∞)` only (no continuity at `0` needed). -/
theorem radial_tail_pos {G G' : ℝ → ℝ} {ε c : ℝ} (hc : 0 < c)
    (hd : ∀ s, 0 < s → HasDerivAt G (G' s) s) (hb : ∀ s, 0 < s → |G' s| ≤ ε * rexp (-(c * s)))
    (hlim : Tendsto G atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) : |G r| ≤ ε / c * rexp (-(c * r)) := by
  have hint : interior (Ioi (0:ℝ)) = Ioi 0 := interior_Ioi
  have hE (s : ℝ) : HasDerivAt (fun s => rexp (-(c * s))) (-(c * rexp (-(c * s)))) s := by
    have := ((hasDerivAt_id s).const_mul c).neg.exp
    simpa [mul_comm] using this
  have hh (a : ℝ) (s : ℝ) (hs : 0 < s) : HasDerivAt (fun s => G s + a * rexp (-(c * s)))
      (G' s + a * -(c * rexp (-(c * s)))) s := (hd s hs).add ((hE s).const_mul a)
  have hdiff (a : ℝ) : DifferentiableOn ℝ (fun s => G s + a * rexp (-(c * s)))
      (interior (Ioi 0)) := by
    rw [hint]; intro s hs; exact (hh a s hs).differentiableAt.differentiableWithinAt
  have hcc (a : ℝ) : ContinuousOn (fun s => G s + a * rexp (-(c * s))) (Ioi 0) :=
    fun s hs => (hh a s hs).continuousAt.continuousWithinAt
  have hl (a : ℝ) : Tendsto (fun s => G s + a * rexp (-(c * s))) atTop (𝓝 0) := by
    have : Tendsto (fun s => rexp (-(c * s))) atTop (𝓝 0) := by
      have := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hc))
      simpa [Function.comp_def] using this
    simpa using hlim.add (this.const_mul a)
  have h1 := antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hcc (ε / c)) (hdiff (ε / c))
    (fun s hs => by
      rw [hint] at hs; rw [(hh _ s hs).deriv]
      have := hb s hs
      have e : ε / c * -(c * rexp (-(c * s))) = -(ε * rexp (-(c * s))) := by field_simp
      rw [e]; linarith [le_abs_self (G' s)])
  have h2 := monotoneOn_of_deriv_nonneg (convex_Ioi 0) (hcc (-(ε / c))) (hdiff (-(ε / c)))
    (fun s hs => by
      rw [hint] at hs; rw [(hh _ s hs).deriv]
      have := hb s hs
      have e : -(ε / c) * -(c * rexp (-(c * s))) = ε * rexp (-(c * s)) := by field_simp
      rw [e]; linarith [neg_abs_le (G' s)])
  have a1 : 0 ≤ G r + ε / c * rexp (-(c * r)) :=
    le_of_tendsto (hl _) (eventually_atTop.2 ⟨r, fun R hR =>
      h1 (mem_Ioi.2 hr) (mem_Ioi.2 (hr.trans_le hR)) hR⟩)
  have a2 : G r + -(ε / c) * rexp (-(c * r)) ≤ 0 :=
    ge_of_tendsto (hl _) (eventually_atTop.2 ⟨r, fun R hR =>
      h2 (mem_Ioi.2 hr) (mem_Ioi.2 (hr.trans_le hR)) hR⟩)
  rw [abs_le]; constructor <;> linarith

/-- The ray from `x` in direction `-ω`: `‖x - (x - r ω)‖ = r` for a unit `ω`, `r ≥ 0`. -/
theorem norm_ray {x ω : E3} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖(x, x - r • ω).1 - (x, x - r • ω).2‖ = r := by
  simp [norm_smul, hω, abs_of_nonneg hr]

/-- Every off-diagonal pair lies on the ray from `p.1` in the unit direction of `p.1 - p.2`. -/
theorem ray_of_pair {p : E3 × E3} (hp : p.1 ≠ p.2) :
    ‖(‖p.1 - p.2‖⁻¹ • (p.1 - p.2))‖ = 1 ∧
    (p.1, p.1 - ‖p.1 - p.2‖ • (‖p.1 - p.2‖⁻¹ • (p.1 - p.2))) = p := by
  have hd : ‖p.1 - p.2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd]
  · rw [smul_smul, mul_inv_cancel₀ hd, one_smul, sub_sub_cancel]

/-- Points of a ray at positive distance are off the diagonal. -/
theorem ray_ne {x ω : E3} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 < r) :
    (x, x - r • ω).1 ≠ (x, x - r • ω).2 := by
  intro h
  have := norm_ray (x := x) hω hr.le
  rw [h, sub_self, norm_zero] at this
  exact hr.ne this

/-- The ray map `r ↦ (x, x - r ω)` has derivative `(0, -ω)`. -/
theorem hasDerivAt_ray (x ω : E3) (r : ℝ) :
    HasDerivAt (fun r : ℝ => ((x, x - r • ω) : E3 × E3)) ((0, -ω) : E3 × E3) r := by
  have h1 : HasDerivAt (fun _ : ℝ => x) 0 r := hasDerivAt_const r x
  have h2 : HasDerivAt (fun r : ℝ => x - r • ω) (-ω) r := by
    have := ((hasDerivAt_id r).smul_const ω).const_sub x
    simpa using this
  exact h1.prodMk h2

/-- A function differentiable at a ray point is differentiable along the ray there. -/
theorem differentiableAt_comp_ray {f : E3 × E3 → ℝ} {x ω : E3} {r : ℝ}
    (hf : DifferentiableAt ℝ f (x, x - r • ω)) :
    DifferentiableAt ℝ (fun r : ℝ => f (x, x - r • ω)) r :=
  hf.comp r (hasDerivAt_ray x ω r).differentiableAt

/-! ## The quotient step -/

/-- The derivative of `(x, y) ↦ ‖x - y‖⁻²` off the diagonal. -/
theorem hasFDerivAt_invDistSq {p : E3 × E3} (hp : p.1 ≠ p.2) :
    HasFDerivAt (fun q : E3 × E3 => (‖q.1 - q.2‖ ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((‖p.1 - p.2‖ ^ 2) ^ 2)⁻¹)).comp
        ((2:ℕ) • (innerSL ℝ (p.1 - p.2)).comp
        (ContinuousLinearMap.fst ℝ E3 E3 - ContinuousLinearMap.snd ℝ E3 E3))) p := by
  have h1 : HasFDerivAt (fun q : E3 × E3 => q.1 - q.2)
      (ContinuousLinearMap.fst ℝ E3 E3 - ContinuousLinearMap.snd ℝ E3 E3) p :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have h2 := h1.norm_sq
  have hne : ‖p.1 - p.2‖ ^ 2 ≠ 0 := by
    have : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    positivity
  exact (hasFDerivAt_inv hne).comp p h2

/-- `‖D(‖x - y‖⁻²)‖ ≤ 4 ‖x - y‖⁻³` off the diagonal. -/
theorem norm_fderiv_invDistSq_le {p : E3 × E3} (hp : p.1 ≠ p.2) :
    ‖fderiv ℝ (fun q : E3 × E3 => (‖q.1 - q.2‖ ^ 2)⁻¹) p‖ ≤ 4 * (‖p.1 - p.2‖ ^ 3)⁻¹ := by
  rw [(hasFDerivAt_invDistSq hp).fderiv]
  have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  have hL : ‖ContinuousLinearMap.fst ℝ E3 E3 - ContinuousLinearMap.snd ℝ E3 E3‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [ContinuousLinearMap.norm_fst_le ℝ E3 E3, ContinuousLinearMap.norm_snd_le ℝ E3 E3]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton, norm_neg, norm_inv,
    Real.norm_of_nonneg (by positivity)]
  have hc := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ (p.1 - p.2))
    (ContinuousLinearMap.fst ℝ E3 E3 - ContinuousLinearMap.snd ℝ E3 E3)
  rw [innerSL_apply_norm] at hc
  have : ‖(innerSL ℝ (p.1 - p.2)).comp
      (ContinuousLinearMap.fst ℝ E3 E3 - ContinuousLinearMap.snd ℝ E3 E3)‖ ≤ ‖p.1 - p.2‖ * 2 :=
    hc.trans (mul_le_mul_of_nonneg_left hL hd.le)
  have h2 : ‖(2:ℕ) • (innerSL ℝ (p.1 - p.2)).comp
      (ContinuousLinearMap.fst ℝ E3 E3 - ContinuousLinearMap.snd ℝ E3 E3)‖ ≤
      2 * (‖p.1 - p.2‖ * 2) := by
    rw [two_nsmul]; refine (norm_add_le _ _).trans ?_; linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  field_simp; ring

/-- Quotient step: a numerator `g` with `|g| ≤ B d e^{-cd}` and `‖Dg‖ ≤ B' e^{-cd}` (`d = ‖x - y‖`)
gives the kernel `g / d²` the rate bounds `|k| ≤ A e^{-cd}/d` and `‖Dk‖ ≤ A e^{-cd}/d²`,
with `A = B' + 4B`. -/
theorem rate_of_numerator {g : E3 × E3 → ℝ} {B B' c : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 g p)
    (hle : ∀ p : E3 × E3, p.1 ≠ p.2 → |g p| ≤ B * ‖p.1 - p.2‖ * rexp (-(c * ‖p.1 - p.2‖)))
    (hle' : ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ g p‖ ≤ B' * rexp (-(c * ‖p.1 - p.2‖))) :
    0 ≤ B' + 4 * B ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (fun q => g q * (‖q.1 - q.2‖ ^ 2)⁻¹) p) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → |g p * (‖p.1 - p.2‖ ^ 2)⁻¹| ≤
      (B' + 4 * B) * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ (fun q => g q * (‖q.1 - q.2‖ ^ 2)⁻¹) p‖ ≤
      (B' + 4 * B) * rexp (-(c * ‖p.1 - p.2‖)) * (‖p.1 - p.2‖ ^ 2)⁻¹) := by
  have hsm : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ContDiffAt ℝ 1 (fun q : E3 × E3 => (‖q.1 - q.2‖ ^ 2)⁻¹) p := fun p hp => by
    have hne : ‖p.1 - p.2‖ ^ 2 ≠ 0 := by
      have : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
      positivity
    exact ((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd)).contDiffAt.inv hne
  refine ⟨by positivity, fun p hp => (hs p hp).mul (hsm p hp), fun p hp => ?_, fun p hp => ?_⟩
  · have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    have he := exp_pos (-(c * ‖p.1 - p.2‖))
    rw [abs_mul, abs_of_pos (by positivity : 0 < (‖p.1 - p.2‖ ^ 2)⁻¹)]
    calc |g p| * (‖p.1 - p.2‖ ^ 2)⁻¹
        ≤ B * ‖p.1 - p.2‖ * rexp (-(c * ‖p.1 - p.2‖)) * (‖p.1 - p.2‖ ^ 2)⁻¹ := by
          gcongr; exact hle p hp
      _ = B * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹ := by field_simp
      _ ≤ (B' + 4 * B) * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹ := by
          gcongr; linarith
  · have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    have he := exp_pos (-(c * ‖p.1 - p.2‖))
    have hg := ((hs p hp).differentiableAt one_ne_zero).hasFDerivAt
    rw [(hg.fun_mul (hasFDerivAt_invDistSq hp)).fderiv, ← (hasFDerivAt_invDistSq hp).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (‖p.1 - p.2‖ ^ 2)⁻¹)]
    have a1 := mul_le_mul (hle p hp) (norm_fderiv_invDistSq_le hp) (norm_nonneg _)
      (by positivity)
    have a2 := mul_le_mul_of_nonneg_left (hle' p hp)
      (by positivity : (0:ℝ) ≤ (‖p.1 - p.2‖ ^ 2)⁻¹)
    have e1 : B * ‖p.1 - p.2‖ * rexp (-(c * ‖p.1 - p.2‖)) * (4 * (‖p.1 - p.2‖ ^ 3)⁻¹) =
        4 * B * rexp (-(c * ‖p.1 - p.2‖)) * (‖p.1 - p.2‖ ^ 2)⁻¹ := by field_simp
    have e2 : (‖p.1 - p.2‖ ^ 2)⁻¹ * (B' * rexp (-(c * ‖p.1 - p.2‖))) =
        B' * rexp (-(c * ‖p.1 - p.2‖)) * (‖p.1 - p.2‖ ^ 2)⁻¹ := by ring
    rw [e1] at a1; rw [e2] at a2
    nlinarith

/-! ## Headline -/

/-- **Curve-shape rate bound (4d1b′ size + 4d2′ derivative).** Let `g` be `C²` off the diagonal,
zero on it, and along every ray `r ↦ (x, x - r ω)` (`‖ω‖ = 1`) let
`|∂_r g| ≤ ε e^{-cr}` and `|∂_r (Dg · v)| ≤ ε' ‖v‖ e^{-cr}`, with `g → 0` and `Dg · v → 0` at
infinity. Then `k = g / ‖x - y‖²` satisfies the four `RateKernel` fields at rate `c/2` with
constant `ε'/c + 4 (2 ε)`. -/
theorem curveShape_rate {g : E3 × E3 → ℝ} {ε ε' c : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hc : 0 < c) (hs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 2 g p)
    (hdiag : ∀ x, g (x, x) = 0)
    (hcont : ∀ x ω : E3, ‖ω‖ = 1 → ContinuousOn (fun r : ℝ => g (x, x - r • ω)) (Ici 0))
    (hsize : ∀ x ω : E3, ‖ω‖ = 1 → ∀ r : ℝ, 0 < r →
      |deriv (fun r : ℝ => g (x, x - r • ω)) r| ≤ ε * rexp (-(c * r)))
    (hlim : ∀ x ω : E3, ‖ω‖ = 1 → Tendsto (fun r : ℝ => g (x, x - r • ω)) atTop (𝓝 0))
    (hgrad : ∀ x ω : E3, ‖ω‖ = 1 → ∀ (v : E3 × E3) (r : ℝ), 0 < r →
      |deriv (fun r : ℝ => fderiv ℝ g (x, x - r • ω) v) r| ≤ ε' * ‖v‖ * rexp (-(c * r)))
    (hglim : ∀ x ω : E3, ‖ω‖ = 1 → ∀ v : E3 × E3,
      Tendsto (fun r : ℝ => fderiv ℝ g (x, x - r • ω) v) atTop (𝓝 0)) :
    0 ≤ ε' / c + 4 * (2 * ε) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (fun q => g q * (‖q.1 - q.2‖ ^ 2)⁻¹) p) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → |g p * (‖p.1 - p.2‖ ^ 2)⁻¹| ≤
      (ε' / c + 4 * (2 * ε)) * rexp (-(c / 2 * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ (fun q => g q * (‖q.1 - q.2‖ ^ 2)⁻¹) p‖ ≤
      (ε' / c + 4 * (2 * ε)) * rexp (-(c / 2 * ‖p.1 - p.2‖)) * (‖p.1 - p.2‖ ^ 2)⁻¹) := by
  have hdiff : ∀ x ω : E3, ‖ω‖ = 1 → ∀ r : ℝ, 0 < r →
      HasDerivAt (fun r : ℝ => g (x, x - r • ω)) (deriv (fun r : ℝ => g (x, x - r • ω)) r) r :=
    fun x ω hω r hr => (differentiableAt_comp_ray
      ((hs _ (ray_ne hω hr)).differentiableAt (by norm_num))).hasDerivAt
  have hdiff' : ∀ x ω : E3, ‖ω‖ = 1 → ∀ (v : E3 × E3) (r : ℝ), 0 < r →
      HasDerivAt (fun r : ℝ => fderiv ℝ g (x, x - r • ω) v)
        (deriv (fun r : ℝ => fderiv ℝ g (x, x - r • ω) v) r) r := fun x ω hω v r hr => by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) (x, x - r • ω) :=
      (hs _ (ray_ne hω hr)).fderiv_right (by norm_num)
    have h2 : DifferentiableAt ℝ (fun q => fderiv ℝ g q v) (x, x - r • ω) :=
      (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const v)
    exact (differentiableAt_comp_ray h2).hasDerivAt
  have hsz : ∀ p : E3 × E3, p.1 ≠ p.2 →
      |g p| ≤ 2 * ε * ‖p.1 - p.2‖ * rexp (-(c / 2 * ‖p.1 - p.2‖)) := fun p hp => by
    obtain ⟨hω, hpe⟩ := ray_of_pair hp
    have h0 : (fun r : ℝ => g (p.1, p.1 - r • (‖p.1 - p.2‖⁻¹ • (p.1 - p.2)))) 0 = 0 := by
      simp [hdiag]
    have := radial_rate hε hc h0 (hcont _ _ hω) (hdiff _ _ hω) (hsize _ _ hω) (hlim _ _ hω)
      (norm_nonneg (p.1 - p.2))
    simpa only [hpe] using this
  have hgr : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ g p‖ ≤ ε' / c * rexp (-(c / 2 * ‖p.1 - p.2‖)) := fun p hp => by
    obtain ⟨hω, hpe⟩ := ray_of_pair hp
    have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    have hE : rexp (-(c * ‖p.1 - p.2‖)) ≤ rexp (-(c / 2 * ‖p.1 - p.2‖)) :=
      exp_le_exp.2 (by nlinarith)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    have := radial_tail_pos (ε := ε' * ‖v‖) hc (hdiff' p.1 _ hω v)
      (fun s hs => hgrad p.1 _ hω v s hs) (hglim p.1 _ hω v) hd
    simp only [hpe] at this
    rw [Real.norm_eq_abs]
    calc |fderiv ℝ g p v| ≤ ε' * ‖v‖ / c * rexp (-(c * ‖p.1 - p.2‖)) := this
      _ = ε' / c * rexp (-(c * ‖p.1 - p.2‖)) * ‖v‖ := by ring
      _ ≤ ε' / c * rexp (-(c / 2 * ‖p.1 - p.2‖)) * ‖v‖ := by gcongr
  exact rate_of_numerator (by positivity) (by positivity)
    (fun p hp => (hs p hp).of_le (by norm_num)) hsz hgr

/-- **Curve-shape rate bound, `C¹` entry (review note N1).** Same as `curveShape_rate`, but `g` only
`C¹` off the diagonal and the gradient bound `‖Dg‖ ≤ B' e^{-(c/2) d}` taken directly (as the
change-of-variables formula gives it from `C²` flow data), so no second derivative of `g` is used.
The constant is `B' + 4 (2 ε)`. -/
theorem curveShape_rate_C1 {g : E3 × E3 → ℝ} {ε B' c : ℝ} (hε : 0 ≤ ε) (hB' : 0 ≤ B')
    (hc : 0 < c) (hs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 g p)
    (hdiag : ∀ x, g (x, x) = 0)
    (hcont : ∀ x ω : E3, ‖ω‖ = 1 → ContinuousOn (fun r : ℝ => g (x, x - r • ω)) (Ici 0))
    (hsize : ∀ x ω : E3, ‖ω‖ = 1 → ∀ r : ℝ, 0 < r →
      |deriv (fun r : ℝ => g (x, x - r • ω)) r| ≤ ε * rexp (-(c * r)))
    (hlim : ∀ x ω : E3, ‖ω‖ = 1 → Tendsto (fun r : ℝ => g (x, x - r • ω)) atTop (𝓝 0))
    (hD : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ g p‖ ≤ B' * rexp (-(c / 2 * ‖p.1 - p.2‖))) :
    0 ≤ B' + 4 * (2 * ε) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (fun q => g q * (‖q.1 - q.2‖ ^ 2)⁻¹) p) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → |g p * (‖p.1 - p.2‖ ^ 2)⁻¹| ≤
      (B' + 4 * (2 * ε)) * rexp (-(c / 2 * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ (fun q => g q * (‖q.1 - q.2‖ ^ 2)⁻¹) p‖ ≤
      (B' + 4 * (2 * ε)) * rexp (-(c / 2 * ‖p.1 - p.2‖)) * (‖p.1 - p.2‖ ^ 2)⁻¹) := by
  have hdiff : ∀ x ω : E3, ‖ω‖ = 1 → ∀ r : ℝ, 0 < r →
      HasDerivAt (fun r : ℝ => g (x, x - r • ω)) (deriv (fun r : ℝ => g (x, x - r • ω)) r) r :=
    fun x ω hω r hr => (differentiableAt_comp_ray
      ((hs _ (ray_ne hω hr)).differentiableAt (by norm_num))).hasDerivAt
  have hsz : ∀ p : E3 × E3, p.1 ≠ p.2 →
      |g p| ≤ 2 * ε * ‖p.1 - p.2‖ * rexp (-(c / 2 * ‖p.1 - p.2‖)) := fun p hp => by
    obtain ⟨hω, hpe⟩ := ray_of_pair hp
    have h0 : (fun r : ℝ => g (p.1, p.1 - r • (‖p.1 - p.2‖⁻¹ • (p.1 - p.2)))) 0 = 0 := by
      simp [hdiag]
    have := radial_rate hε hc h0 (hcont _ _ hω) (hdiff _ _ hω) (hsize _ _ hω) (hlim _ _ hω)
      (norm_nonneg (p.1 - p.2))
    simpa only [hpe] using this
  exact rate_of_numerator (by positivity) hB' hs hsz hD

/-! ## Control -/

/-- **Control: the diagonal hypothesis is needed (review note N4).** For `g ≡ 1` (which meets
every other hypothesis of `curveShape_rate_C1` except decay and `g = 0` on the diagonal) the
kernel `1 / d²` has no bound `|k| ≤ A e^{-cd} / d` off the diagonal, for any `A` and `c`. -/
theorem rate_needs_diag (A c : ℝ) :
    ¬ ∀ p : E3 × E3, p.1 ≠ p.2 →
      |(1 : ℝ) * (‖p.1 - p.2‖ ^ 2)⁻¹| ≤ A * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹ := by
  intro h
  set M : ℝ := |A| * rexp |c| + 1 with hM
  have hM1 : 1 ≤ M := by have := mul_nonneg (abs_nonneg A) (exp_pos |c|).le; linarith
  set d : ℝ := M⁻¹ with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ hM1
  set e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖((0 : E3), -(d • e)).1 - ((0 : E3), -(d • e)).2‖ = d := by
    simp [norm_smul, he, abs_of_pos hd0]
  have hp : ((0 : E3), -(d • e)).1 ≠ ((0 : E3), -(d • e)).2 := fun h0 => by
    rw [h0, sub_self, norm_zero] at hn; exact hd0.ne hn
  have := h _ hp
  rw [hn, one_mul, abs_of_pos (by positivity)] at this
  have hE : rexp (-(c * d)) ≤ rexp |c| := exp_le_exp.2 (by
    nlinarith [neg_abs_le c, abs_nonneg c])
  have h2 : A * rexp (-(c * d)) ≤ |A| * rexp |c| :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_pos (exp_pos _)]; gcongr)
  -- 1/d² ≤ A e^{-cd}/d gives M = 1/d ≤ A e^{-cd} ≤ |A| e^{|c|} = M - 1
  have : d⁻¹ ≤ A * rexp (-(c * d)) := by
    have h3 : (d ^ 2)⁻¹ = d⁻¹ * d⁻¹ := by rw [sq, mul_inv]
    rw [h3] at this
    exact le_of_mul_le_mul_right this (by positivity)
  rw [hd, inv_inv] at this
  linarith


/-- **Control: the `x_j` factor fails without `x_j`-scaling.** A kernel value `k p ≠ 0` that does
not depend on `t` (curvature data independent of the box height `x_j = t`) has no bound
`|k p| ≤ C t e^{-cd}/d` valid for all `t > 0`. -/
theorem rate_factor_fails {k : E3 × E3 → ℝ} {p : E3 × E3} (hk : k p ≠ 0) (C c : ℝ) :
    ¬ ∀ t : ℝ, 0 < t →
      |k p| ≤ C * t * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹ := by
  intro h
  have hl : Tendsto (fun t : ℝ => C * t * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    have hc0 : Continuous (fun t : ℝ => C * t * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹) := by
      fun_prop
    have := hc0.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have : |k p| ≤ 0 := ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun t ht => h t ht)
  exact hk (abs_nonpos_iff.1 this)

end MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D
