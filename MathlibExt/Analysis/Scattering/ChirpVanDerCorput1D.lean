/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# A van der Corput bound for a quadratic chirp (nonlinear rigidity W3c-3a)

The second-derivative test for the phase `a t² + β t`, in the form W3c-3a needs
(`br-nl/w3/NOTE_W3C3.md` §3): for `b ∈ C¹` with `b, b'` integrable,
`‖∫ b(t) e^{i(a t² + β t)} dt‖ ≤ 3 |a|^{-1/2} ‖b'‖₁`.

The route avoids the near/far split of the textbook proof: the Fresnel partial integral
`G(t) = ∫₀ᵗ e^{i a u²} du` is bounded by `3 |a|^{-1/2}` (`norm_fresnelPartial_le`, one
integration by parts on `[|a|^{-1/2}, t]`), and then `∫ b G' = -∫ b' G` on `ℝ`.

## Main results

* `fresnelPartial`, `norm_fresnelPartial_le`
* `norm_integral_mul_chirp_le`

Credit: the second-derivative test is classical (van der Corput; Stein, *Harmonic Analysis*,
VIII.1.2). No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChirpVanDerCorput1D

open Real MeasureTheory Set Filter intervalIntegral

/-- The chirp `t ↦ e^{i a t²}`. -/
def chirp (a t : ℝ) : ℂ := Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ))

theorem norm_chirp (a t : ℝ) : ‖chirp a t‖ = 1 := by
  unfold chirp
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_chirp (a : ℝ) : Continuous (chirp a) := by
  unfold chirp; fun_prop

theorem chirp_neg (a t : ℝ) : chirp a (-t) = chirp a t := by
  unfold chirp; rw [neg_sq]

/-- The Fresnel partial integral `G(t) = ∫₀ᵗ e^{i a u²} du`. -/
def fresnelPartial (a t : ℝ) : ℂ := ∫ u in (0 : ℝ)..t, chirp a u

theorem hasDerivAt_fresnelPartial (a t : ℝ) :
    HasDerivAt (fresnelPartial a) (chirp a t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_chirp a).intervalIntegrable _ _)
    ((continuous_chirp a).stronglyMeasurableAtFilter _ _) (continuous_chirp a).continuousAt

theorem continuous_fresnelPartial (a : ℝ) : Continuous (fresnelPartial a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_fresnelPartial a t).continuousAt

/-- The tail `∫_δ^t e^{i a u²}` with `δ = |a|^{-1/2} ≤ t`, by one integration by parts. -/
private theorem norm_integral_chirp_tail_le {a δ t : ℝ} (ha : a ≠ 0)
    (hδ : δ = 1 / Real.sqrt |a|) (hδt : δ ≤ t) :
    ‖∫ u in δ..t, chirp a u‖ ≤ 3 / 2 * δ := by
  have haa : 0 < |a| := abs_pos.2 ha
  have hsq : 0 < Real.sqrt |a| := Real.sqrt_pos.2 haa
  have hδp : 0 < δ := by rw [hδ]; positivity
  have hδa : |a| * δ ^ 2 = 1 := by
    rw [hδ, div_pow, Real.sq_sqrt haa.le]; field_simp
  have hpos : ∀ x ∈ uIcc δ t, 0 < x := fun x hx => by
    rw [uIcc_of_le hδt] at hx; exact lt_of_lt_of_le hδp hx.1
  -- `u x = 1 / (2 i a x)`, `v = chirp a`, `u v' = chirp a`.
  set U : ℝ → ℂ := fun x => 1 / (2 * Complex.I * (a : ℂ) * (x : ℂ))
  set U' : ℝ → ℂ := fun x => -(1 / (2 * Complex.I * (a : ℂ) * ((x : ℂ) ^ 2)))
  set V' : ℝ → ℂ := fun x => 2 * Complex.I * (a : ℂ) * (x : ℂ) * chirp a x
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have hU : ∀ x ∈ uIcc δ t, HasDerivAt U (U' x) x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos x hx).ne'
    have h1 : HasDerivAt (fun y : ℝ => 2 * Complex.I * (a : ℂ) * (y : ℂ))
        (2 * Complex.I * (a : ℂ)) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Complex.I * (a : ℂ)))
    have h2 := h1.inv (by simp [hI, ha', hx0])
    simp only [U, U', one_div]
    convert h2 using 1
    field_simp
  have hV : ∀ x ∈ uIcc δ t, HasDerivAt (chirp a) (V' x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => Complex.I * ((a * y ^ 2 : ℝ) : ℂ))
        (Complex.I * ((a * (2 * x) : ℝ) : ℂ)) x := by
      have h0 : HasDerivAt (fun y : ℝ => a * y ^ 2) (a * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul a
      exact (h0.ofReal_comp).const_mul Complex.I
    have h3 : HasDerivAt (chirp a) _ x := h1.cexp
    convert h3 using 1
    simp only [V', chirp]
    push_cast; ring
  have hUV' : ∀ x ∈ uIcc δ t, U x * V' x = chirp a x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos x hx).ne'
    simp only [U, V']
    field_simp
  have hcU : ContinuousOn U (uIcc δ t) := fun x hx => (hU x hx).continuousAt.continuousWithinAt
  have hcU' : ContinuousOn U' (uIcc δ t) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos x hx).ne'
    refine ContinuousAt.continuousWithinAt ?_
    simp only [U']
    refine (continuousAt_const.div (by fun_prop) (by simp [hI, ha', hx0])).neg
  have hcV' : Continuous V' := by simp only [V']; exact (by fun_prop : Continuous fun x : ℝ =>
    2 * Complex.I * (a : ℂ) * (x : ℂ)).mul (continuous_chirp a)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV
    (hcU'.intervalIntegrable) (hcV'.intervalIntegrable _ _)
  have hlhs : ∫ x in δ..t, U x * V' x = ∫ x in δ..t, chirp a x :=
    intervalIntegral.integral_congr hUV'
  rw [hlhs] at hibp
  rw [hibp]
  have hnU : ∀ x, 0 < x → ‖U x‖ = 1 / (2 * |a| * x) := by
    intro x hx
    simp only [U, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    ring
  have hδt' : 0 < t := lt_of_lt_of_le hδp hδt
  have hb1 : ‖U t * chirp a t‖ ≤ δ / 2 := by
    rw [norm_mul, norm_chirp, mul_one, hnU t hδt']
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul_of_nonneg_left hδt (le_of_lt (mul_pos haa hδp))]
  have hb2 : ‖U δ * chirp a δ‖ ≤ δ / 2 := by
    rw [norm_mul, norm_chirp, mul_one, hnU δ hδp]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  -- the remainder `∫ U' v`, bounded by `∫_δ^t 1 / (2 |a| x²) = (1/δ - 1/t) / (2 |a|)`
  have hrem : ‖∫ x in δ..t, U' x * chirp a x‖ ≤ δ / 2 := by
    have hbd : ∀ x ∈ uIoc δ t, ‖U' x * chirp a x‖ ≤ (1 / (2 * |a|)) * (x ^ 2)⁻¹ := by
      intro x hx
      rw [uIoc_of_le hδt] at hx
      have hx0 : 0 < x := lt_trans hδp hx.1
      rw [norm_mul, norm_chirp, mul_one]
      simp only [U', norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_of_pos hx0]
      rw [one_div, one_div, mul_inv, mul_inv]
      ring_nf; rfl
    have hint : ∫ x in δ..t, (1 / (2 * |a|)) * (x ^ 2)⁻¹ = (1 / (2 * |a|)) * (1 / δ - 1 / t) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hd : ∀ x ∈ uIcc δ t, HasDerivAt (fun y : ℝ => -y⁻¹) ((x ^ 2)⁻¹) x := by
        intro x hx
        have h := (hasDerivAt_inv (hpos x hx).ne').neg
        convert h using 1
        simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · ring
      · refine ContinuousOn.intervalIntegrable fun x hx => ?_
        exact ((continuous_pow 2).continuousAt.inv₀
          (pow_ne_zero 2 (hpos x hx).ne')).continuousWithinAt
    calc ‖∫ x in δ..t, U' x * chirp a x‖
        ≤ ∫ x in δ..t, (1 / (2 * |a|)) * (x ^ 2)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hδt (.of_forall fun x hx => ?_) ?_
          · exact hbd x (by rw [uIoc_of_le hδt]; exact hx)
          · refine ContinuousOn.intervalIntegrable fun x hx => ?_
            exact (continuousAt_const.mul ((continuous_pow 2).continuousAt.inv₀
              (pow_ne_zero 2 (hpos x hx).ne'))).continuousWithinAt
      _ = (1 / (2 * |a|)) * (1 / δ - 1 / t) := hint
      _ ≤ (1 / (2 * |a|)) * (1 / δ) := by
          gcongr; linarith [one_div_pos.2 hδt']
      _ = δ / 2 := by
          field_simp
          nlinarith [hδa]
  calc ‖U t * chirp a t - U δ * chirp a δ - ∫ x in δ..t, U' x * chirp a x‖
      ≤ ‖U t * chirp a t‖ + ‖U δ * chirp a δ‖ + ‖∫ x in δ..t, U' x * chirp a x‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ δ / 2 + δ / 2 + δ / 2 := by gcongr
    _ = 3 / 2 * δ := by ring

private theorem norm_fresnelPartial_le_of_nonneg {a t : ℝ} (ha : a ≠ 0) (ht : 0 ≤ t) :
    ‖fresnelPartial a t‖ ≤ 3 / Real.sqrt |a| := by
  set δ : ℝ := 1 / Real.sqrt |a| with hδ
  have hδp : 0 < δ := by rw [hδ]; have := Real.sqrt_pos.2 (abs_pos.2 ha); positivity
  have h3 : 3 / Real.sqrt |a| = 3 * δ := by rw [hδ]; ring
  rw [h3]
  have hsmall : ∀ s, 0 ≤ s → ‖∫ u in (0 : ℝ)..s, chirp a u‖ ≤ s := by
    intro s hs
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (f := chirp a) (C := 1) (fun x _ => (norm_chirp a x).le)
    simpa [abs_of_nonneg hs] using this
  unfold fresnelPartial
  rcases le_or_gt t δ with h | h
  · exact (hsmall t ht).trans (by linarith)
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_chirp a).intervalIntegrable 0 δ) ((continuous_chirp a).intervalIntegrable δ t)]
    calc ‖(∫ u in (0 : ℝ)..δ, chirp a u) + ∫ u in δ..t, chirp a u‖
        ≤ δ + 3 / 2 * δ := (norm_add_le _ _).trans
          (add_le_add (hsmall δ hδp.le) (norm_integral_chirp_tail_le ha hδ h.le))
      _ ≤ 3 * δ := by linarith

/-- **The Fresnel partial integral is bounded**: `‖∫₀ᵗ e^{i a u²} du‖ ≤ 3 |a|^{-1/2}`. -/
theorem norm_fresnelPartial_le {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ‖fresnelPartial a t‖ ≤ 3 / Real.sqrt |a| := by
  rcases le_or_gt 0 t with ht | ht
  · exact norm_fresnelPartial_le_of_nonneg ha ht
  · have heq : fresnelPartial a t = -fresnelPartial a (-t) := by
      unfold fresnelPartial
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (chirp a)
      simp only [chirp_neg, neg_zero] at h1
      rw [h1, intervalIntegral.integral_symm]
    rw [heq, norm_neg]
    exact norm_fresnelPartial_le_of_nonneg ha (by linarith)

/-- **W3c-3a: the van der Corput bound for a quadratic chirp.** For `b ∈ C¹` with `b` and `b'`
integrable and `a ≠ 0`, `‖∫ b(t) e^{i(a t² + β t)} dt‖ ≤ 3 |a|^{-1/2} ∫ ‖b'‖`. -/
theorem norm_integral_mul_chirp_le {a : ℝ} (ha : a ≠ 0) (β : ℝ) {b b' : ℝ → ℂ}
    (hb : ∀ t, HasDerivAt b (b' t) t) (hbi : Integrable b) (hb'i : Integrable b') :
    ‖∫ t, b t * Complex.exp (Complex.I * ((a * t ^ 2 + β * t : ℝ) : ℂ))‖ ≤
      3 / Real.sqrt |a| * ∫ t, ‖b' t‖ := by
  set t₀ : ℝ := β / (2 * a)
  set c : ℂ := Complex.exp (-(Complex.I * ((β ^ 2 / (4 * a) : ℝ) : ℂ)))
  set v : ℝ → ℂ := fun t => fresnelPartial a (t + t₀)
  set v' : ℝ → ℂ := fun t => chirp a (t + t₀)
  have hc : ‖c‖ = 1 := by
    simp only [c]
    rw [show -(Complex.I * ((β ^ 2 / (4 * a) : ℝ) : ℂ)) =
      ((-(β ^ 2 / (4 * a)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hphase : ∀ t, Complex.exp (Complex.I * ((a * t ^ 2 + β * t : ℝ) : ℂ)) = c * v' t := by
    intro t
    simp only [c, v', chirp]
    rw [← Complex.exp_add]
    congr 1
    have : a * (t + t₀) ^ 2 = a * t ^ 2 + β * t + β ^ 2 / (4 * a) := by
      simp only [t₀]; field_simp; ring
    rw [this]; push_cast; ring
  have hv : ∀ t, HasDerivAt v (v' t) t := fun t => by
    exact HasDerivAt.comp_add_const t t₀ (hasDerivAt_fresnelPartial a (t + t₀))
  have hvb : ∀ t, ‖v t‖ ≤ 3 / Real.sqrt |a| := fun t => norm_fresnelPartial_le ha _
  have hv'c : Continuous v' := (continuous_chirp a).comp (continuous_id.add continuous_const)
  have hvc : Continuous v := (continuous_fresnelPartial a).comp (continuous_id.add continuous_const)
  have hbv' : Integrable (fun t => b t * v' t) :=
    hbi.mul_bdd hv'c.aestronglyMeasurable (.of_forall fun t => (norm_chirp a _).le)
  have hb'v : Integrable (fun t => b' t * v t) :=
    hb'i.mul_bdd hvc.aestronglyMeasurable (.of_forall hvb)
  have hbv : Integrable (fun t => b t * v t) :=
    hbi.mul_bdd hvc.aestronglyMeasurable (.of_forall hvb)
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (u := b) (v := v)
    (u' := b')
    (v' := v') (fun t _ => hb t) (fun t _ => hv t) hbv' hb'v hbv
  have hrw : (fun t => b t * Complex.exp (Complex.I * ((a * t ^ 2 + β * t : ℝ) : ℂ))) =
      fun t => c * (b t * v' t) := by
    funext t; rw [hphase]; ring
  rw [hrw, MeasureTheory.integral_const_mul, norm_mul, hc, one_mul, hibp, norm_neg]
  calc ‖∫ t, b' t * v t‖ ≤ ∫ t, ‖b' t * v t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, 3 / Real.sqrt |a| * ‖b' t‖ := by
        refine integral_mono hb'v.norm (hb'i.norm.const_mul _) fun t => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hvb t) (norm_nonneg _)
    _ = 3 / Real.sqrt |a| * ∫ t, ‖b' t‖ := MeasureTheory.integral_const_mul _ _

end MathlibExt.Analysis.Scattering.ChirpVanDerCorput1D
