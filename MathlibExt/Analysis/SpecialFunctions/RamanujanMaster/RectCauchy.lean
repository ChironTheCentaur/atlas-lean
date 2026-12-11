/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cauchy's integral formula on a rectangle, and rectangles exhausting a vertical strip

`rectInt f z w` is the counterclockwise integral of `f` over the boundary of the rectangle with
lower-left corner `z` and upper-right corner `w`, written exactly as in Mathlib's Cauchy–Goursat
theorem `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.

* `rectInt_inv_sub`: `∮ du/(u − s) = 2πi` for `s` in the open rectangle (explicit primitives: the
  principal logarithm of `u − s` on the bottom, right and top sides and of `s − u` on the left
  side; the two branches differ by `iπ` at the two left corners).
* `rectInt_div_sub`: **Cauchy's formula** `∮ g(u)/(u − s) du = 2πi g(s)` for `g` holomorphic on an
  open set containing the closed rectangle (Goursat applied to `dslope g s`).
* `tendsto_rectInt_strip`: if `f` is integrable on the lines `Re z = a`, `Re z = b` and tends to
  `0` uniformly on `a ≤ Re z ≤ b` as `|Im z| → ∞`, then the rectangles `[a, b] × [-T, T]` give
  `I * (∫ f(b + it) dt - ∫ f(a + it) dt)` in the limit `T → ∞`.

`MathlibExt.Analysis.Complex.RectilinearCycle` has the winding integral in its own rectangle API;
this file keeps the plain four-integral form used by Mathlib's Goursat theorem, and is the contour
tool for `MetaMathlibExt.Ramanujan_master_theorem`.
-/

open Complex Set intervalIntegral Real MeasureTheory Filter
open scoped Interval Topology

@[expose] public section

noncomputable section

namespace MetaMathlibExt.RectCauchy


/-- Counterclockwise boundary integral of `f` over the rectangle with corners `z` (lower left), `w`
(upper right), in the form of Mathlib's Cauchy–Goursat theorem. -/
def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

lemma log_sub_log_neg_of_im_pos {x : ℂ} (hx : 0 < x.im) : log x - log (-x) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hx]

lemma log_neg_sub_log_of_im_neg {x : ℂ} (hx : x.im < 0) : log (-x) - log x = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hx]

/-- FTC along a horizontal segment for `log (t + c)`. -/
lemma integral_horiz (c : ℂ) {a b : ℝ} (hc : ∀ t ∈ [[a, b]], (t : ℂ) + c ∈ slitPlane) :
    (∫ t : ℝ in a..b, ((t : ℂ) + c)⁻¹) = log (b + c) - log (a + c) := by
  have hd : ∀ t ∈ [[a, b]], HasDerivAt (fun t : ℝ => log ((t : ℂ) + c)) ((t : ℂ) + c)⁻¹ t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + c) 1 t := (hasDerivAt_id t).ofReal_comp.add_const c
    simpa [div_eq_inv_mul] using h1.clog_real (hc t ht)
  have hne : ∀ t ∈ [[a, b]], (t : ℂ) + c ≠ 0 := fun t ht => slitPlane_ne_zero (hc t ht)
  have hcont : ContinuousOn (fun t : ℝ => ((t : ℂ) + c)⁻¹) [[a, b]] :=
    ((continuous_ofReal.add continuous_const).continuousOn).inv₀ hne
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)

/-- FTC along a vertical segment for `log (c + t i)`: `i ∫ (c + ti)⁻¹ dt`. -/
lemma integral_vert (c : ℂ) {a b : ℝ} (hc : ∀ t ∈ [[a, b]], c + (t : ℂ) * I ∈ slitPlane) :
    I * (∫ t : ℝ in a..b, (c + (t : ℂ) * I)⁻¹) = log (c + b * I) - log (c + a * I) := by
  have hd : ∀ t ∈ [[a, b]], HasDerivAt (fun t : ℝ => log (c + (t : ℂ) * I))
      (I * (c + (t : ℂ) * I)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * I) I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add c
    simpa [div_eq_inv_mul, mul_comm] using h1.clog_real (hc t ht)
  have hne : ∀ t ∈ [[a, b]], c + (t : ℂ) * I ≠ 0 := fun t ht => slitPlane_ne_zero (hc t ht)
  have hcont : ContinuousOn (fun t : ℝ => I * (c + (t : ℂ) * I)⁻¹) [[a, b]] :=
    continuousOn_const.mul
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn.inv₀ hne)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

/-- FTC along a vertical segment for `log (s − (c + t i))` (the left side). -/
lemma integral_vert_left (c s : ℂ) {a b : ℝ} (hc : ∀ t ∈ [[a, b]], s - (c + (t : ℂ) * I) ∈ slitPlane) :
    I * (∫ t : ℝ in a..b, (c + (t : ℂ) * I - s)⁻¹) =
      log (s - (c + b * I)) - log (s - (c + a * I)) := by
  have hd : ∀ t ∈ [[a, b]], HasDerivAt (fun t : ℝ => log (s - (c + (t : ℂ) * I)))
      (I * (c + (t : ℂ) * I - s)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => s - (c + (t : ℂ) * I)) (-I) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add c).const_sub s
    have h2 := h1.clog_real (hc t ht)
    convert h2 using 1
    have hne : s - (c + (t : ℂ) * I) ≠ 0 := slitPlane_ne_zero (hc t ht)
    have hne' : c + (t : ℂ) * I - s ≠ 0 := by
      intro h; apply hne; linear_combination -h
    rw [div_eq_mul_inv, show s - (c + (t : ℂ) * I) = -(c + (t : ℂ) * I - s) by ring, inv_neg]
    ring
  have hne : ∀ t ∈ [[a, b]], c + (t : ℂ) * I - s ≠ 0 := by
    intro t ht h; apply slitPlane_ne_zero (hc t ht); linear_combination -h
  have hcont : ContinuousOn (fun t : ℝ => I * (c + (t : ℂ) * I - s)⁻¹) [[a, b]] :=
    continuousOn_const.mul
      (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn.inv₀ hne)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

/-- **The winding integral of a rectangle:** `∮ dw/(w − s) = 2πi` for `s` inside. -/
theorem rectInt_inv_sub {z w s : ℂ} (h1 : z.re < s.re) (h2 : s.re < w.re) (h3 : z.im < s.im)
    (h4 : s.im < w.im) : rectInt (fun u => (u - s)⁻¹) z w = 2 * π * I := by
  unfold rectInt
  have hb : (∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - s)⁻¹) =
      log ((w.re : ℂ) + z.im * I - s) - log ((z.re : ℂ) + z.im * I - s) := by
    have := integral_horiz (z.im * I - s) (a := z.re) (b := w.re) (fun t _ => by
      rw [mem_slitPlane_iff]; right; simp; linarith)
    simp only [add_sub_assoc] at this ⊢
    exact this
  have ht : (∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - s)⁻¹) =
      log ((w.re : ℂ) + w.im * I - s) - log ((z.re : ℂ) + w.im * I - s) := by
    have := integral_horiz (w.im * I - s) (a := z.re) (b := w.re) (fun t _ => by
      rw [mem_slitPlane_iff]; right; simp; linarith)
    simp only [add_sub_assoc] at this ⊢
    exact this
  have hr : I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - s)⁻¹) =
      log ((w.re : ℂ) + w.im * I - s) - log ((w.re : ℂ) + z.im * I - s) := by
    have := integral_vert ((w.re : ℂ) - s) (a := z.im) (b := w.im) (fun t _ => by
      rw [mem_slitPlane_iff]; left; simp; linarith)
    have e : ∀ y : ℝ, (w.re : ℂ) + y * I - s = (w.re : ℂ) - s + y * I := fun y => by ring
    simp only [e]
    exact this
  have hl : I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - s)⁻¹) =
      log (-((z.re : ℂ) + w.im * I - s)) - log (-((z.re : ℂ) + z.im * I - s)) := by
    have := integral_vert_left (z.re : ℂ) s (a := z.im) (b := w.im) (fun t _ => by
      rw [mem_slitPlane_iff]; left; simp; linarith)
    have e : ∀ y : ℝ, -((z.re : ℂ) + y * I - s) = s - ((z.re : ℂ) + y * I) := fun y => by ring
    simp only [e]
    exact this
  rw [hb, ht, hr, hl]
  have k1 := log_sub_log_neg_of_im_pos (x := (z.re : ℂ) + w.im * I - s) (by simp; linarith)
  have k2 := log_neg_sub_log_of_im_neg (x := (z.re : ℂ) + z.im * I - s) (by simp; linarith)
  linear_combination k1 + k2

/-- One side of the Cauchy formula: on a path avoiding `s`, `g/(u − s) = dslope g s + g(s)/(u − s)`. -/
lemma side_split {g : ℂ → ℂ} {s : ℂ} {S : Set ℂ} (hf : ContinuousOn (dslope g s) S) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {a b : ℝ} (hφS : ∀ t ∈ [[a, b]], φ t ∈ S) (hφs : ∀ t ∈ [[a, b]], φ t ≠ s) :
    (∫ t : ℝ in a..b, g (φ t) / (φ t - s)) =
      (∫ t : ℝ in a..b, dslope g s (φ t)) + g s * ∫ t : ℝ in a..b, (φ t - s)⁻¹ := by
  have hne : ∀ t ∈ [[a, b]], φ t - s ≠ 0 := fun t ht => sub_ne_zero.mpr (hφs t ht)
  have i1 : IntervalIntegrable (fun t => dslope g s (φ t)) MeasureTheory.volume a b :=
    (hf.comp hφ.continuousOn (fun t ht => hφS t ht)).intervalIntegrable
  have i2 : IntervalIntegrable (fun t => g s * (φ t - s)⁻¹) MeasureTheory.volume a b :=
    (continuousOn_const.mul ((hφ.sub continuous_const).continuousOn.inv₀ hne)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [dslope_of_ne _ (hφs t ht), slope_def_module, smul_eq_mul]
  field_simp [hne t ht]
  ring

/-- **Cauchy's integral formula on a rectangle.** If `g` is holomorphic on an open set containing the closed
rectangle with corners `z`, `w` and `s` lies in the open rectangle, `∮ g(u)/(u − s) du = 2πi g(s)`. -/
theorem rectInt_div_sub {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {z w s : ℂ} (hR : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (h1 : z.re < s.re) (h2 : s.re < w.re)
    (h3 : z.im < s.im) (h4 : s.im < w.im) :
    rectInt (fun u => g u / (u - s)) z w = 2 * π * I * g s := by
  set S := [[z.re, w.re]] ×ℂ [[z.im, w.im]]
  have hdiff : ∀ u ∈ S, DifferentiableAt ℂ g u := fun u hu => hg.differentiableAt (hU.mem_nhds (hR hu))
  have hc : ContinuousOn (dslope g s) S := by
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hus : u = s
    · subst hus; exact continuousAt_dslope_same.mpr (hdiff u hu)
    · exact (continuousAt_dslope_of_ne hus).mpr (hdiff u hu).continuousAt
  have hgoursat := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (dslope g s) z w {s} (countable_singleton s) hc (fun x hx => by
      have hxS : x ∈ S := by
        refine ⟨?_, ?_⟩
        · exact Ioo_subset_Icc_self hx.1.1
        · exact Ioo_subset_Icc_self hx.1.2
      exact (differentiableAt_dslope_of_ne (fun h => hx.2 h)).mpr (hdiff x hxS))
  simp only [smul_eq_mul] at hgoursat
  have hzw : z.re ≤ w.re := by linarith
  have hzw' : z.im ≤ w.im := by linarith
  have mem : ∀ x y : ℝ, x ∈ [[z.re, w.re]] → y ∈ [[z.im, w.im]] → (x : ℂ) + y * I ∈ S := by
    intro x y hx hy; exact ⟨by simpa using hx, by simpa using hy⟩
  have lo : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hi : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have lo' : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hi' : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have sb := side_split (g := g) hc (φ := fun x : ℝ => (x : ℂ) + z.im * I) (by fun_prop)
    (fun t ht => mem t _ ht lo') (fun t _ h => by have := congrArg Complex.im h; simp at this; linarith)
  have st := side_split (g := g) hc (φ := fun x : ℝ => (x : ℂ) + w.im * I) (by fun_prop)
    (fun t ht => mem t _ ht hi') (fun t _ h => by have := congrArg Complex.im h; simp at this; linarith)
  have sr := side_split (g := g) hc (φ := fun y : ℝ => (w.re : ℂ) + y * I) (by fun_prop)
    (fun t ht => mem _ t hi ht) (fun t _ h => by have := congrArg Complex.re h; simp at this; linarith)
  have sl := side_split (g := g) hc (φ := fun y : ℝ => (z.re : ℂ) + y * I) (by fun_prop)
    (fun t ht => mem _ t lo ht) (fun t _ h => by have := congrArg Complex.re h; simp at this; linarith)
  have hw := rectInt_inv_sub h1 h2 h3 h4
  unfold rectInt at hw ⊢
  rw [sb, st, sr, sl]
  linear_combination hgoursat + g s * hw


/-- A horizontal side of a strip rectangle tends to `0` when `f` tends to `0` uniformly on the strip. -/
lemma tendsto_horiz_zero {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Icc a b, ∀ t : ℝ, T₀ ≤ |t| → ‖f (x + t * I)‖ ≤ ε)
    {u : ℝ → ℝ} (hu : Tendsto (fun T => |u T|) atTop atTop) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, f (x + (u T : ℂ) * I)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hdec (ε / (b - a + 1)) (by positivity)
  filter_upwards [hu.eventually_ge_atTop T₀] with T hT
  rw [dist_zero_right]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := ε / (b - a + 1)) (f := fun x : ℝ => f (x + (u T : ℂ) * I)) (fun x hx => by
      rw [uIoc_of_le hab] at hx
      exact hT₀ x ⟨hx.1.le, hx.2⟩ _ hT)
  calc _ ≤ ε / (b - a + 1) * |b - a| := h
    _ < ε := by
      rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith

/-- **Rectangles exhausting a vertical strip.** If `f` is integrable on the lines `Re z = a` and
`Re z = b` and tends to `0` uniformly on `a ≤ Re z ≤ b` as `|Im z| → ∞`, the boundary integrals
over `[a, b] × [-T, T]` tend to `I * (∫ f(b + it) dt - ∫ f(a + it) dt)`. -/
theorem tendsto_rectInt_strip {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hia : Integrable (fun t : ℝ => f (a + t * I)))
    (hib : Integrable (fun t : ℝ => f (b + t * I)))
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Icc a b, ∀ t : ℝ, T₀ ≤ |t| → ‖f (x + t * I)‖ ≤ ε) :
    Tendsto (fun T : ℝ => rectInt f ⟨a, -T⟩ ⟨b, T⟩) atTop
      (𝓝 (I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)))) := by
  have hbot := tendsto_horiz_zero hab hdec (u := fun T => -T)
    (by simpa [abs_neg] using tendsto_abs_atTop_atTop)
  have htop := tendsto_horiz_zero hab hdec (u := fun T => T) tendsto_abs_atTop_atTop
  have hvb := intervalIntegral_tendsto_integral hib tendsto_neg_atTop_atBot tendsto_id
  have hva := intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot tendsto_id
  have := ((hbot.sub htop).add (hvb.const_mul I)).sub (hva.const_mul I)
  simp only [sub_zero, zero_add] at this
  rw [mul_sub]
  refine this.congr' (Eventually.of_forall fun T => ?_)
  simp only [rectInt, id]

end MetaMathlibExt.RectCauchy
