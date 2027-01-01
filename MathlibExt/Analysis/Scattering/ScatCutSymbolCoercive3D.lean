/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D

/-!
# ψ-Cut Frozen Scattering Symbol Coercivity (`P3-A2b`)

Proves elementary 1D Van der Corput `k = 2` (`vdc_quad_phase_le`), the exponentially small
symbol difference `scatCutDiff_op_le` (`O(F exp(-F ε² / (128 κ_max))) / ⟨ζ⟩`), Order `-1`
coercivity of `M_cut + a_G` (`cutFullOpSym_lower_bound`), and the Order `-1` upper bound
`cutNormalOpSym_upper_bound`.

No mathematical novelty is claimed; this implements the ψ-cut frozen symbol ellipticity for
Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatCutSymbolCoercive3D

open Real MeasureTheory Set Filter FourierTransform
open scoped Topology ENNReal
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.ScatSymbolPolyCoercive3D
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D

/-! ## Section 3: Elementary 1D Van der Corput `k = 2` Bound -/

private lemma vdc_right_tail {a M₀ : ℝ} {f : ℝ → ℝ} (ha : a ≠ 0) (hM₀ : 0 ≤ M₀)
    (hf_diff : ContDiff ℝ 1 f) (hf_bd : ∀ t, |f t| ≤ M₀)
    (hf_int : Integrable f) (hf'_int : Integrable (deriv f)) :
    ‖∫ t in Ioi (1 / Real.sqrt |a|),
        (f t : ℂ) * Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ))‖ ≤
      (M₀ + (1 / 2) * ∫ t in Ioi (1 / Real.sqrt |a|), |deriv f t|) / Real.sqrt |a| := by
  set δ : ℝ := 1 / Real.sqrt |a|
  have ha_pos : 0 < |a| := abs_pos.2 ha
  have hδ : 0 < δ := by positivity
  set g : ℝ → ℂ := fun t => (f t : ℂ) * Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ))
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp hf_diff.continuous).mul
      (Complex.continuous_exp.comp (by fun_prop))
  have hg_int : Integrable g :=
    hf_int.norm.mono' hg_cont.aestronglyMeasurable (.of_forall fun t => by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one])
  have hlim : Tendsto (fun T : ℝ => ∫ t in δ..T, g t) atTop (𝓝 (∫ t in Ioi δ, g t)) :=
    intervalIntegral_tendsto_integral_Ioi δ hg_int.integrableOn tendsto_id
  have hbound_T : ∀ T : ℝ, δ ≤ T →
      ‖∫ t in δ..T, g t‖ ≤
        M₀ / (2 * |a| * T) +
        (M₀ + (1 / 2) * ∫ t in Ioi δ, |deriv f t|) / Real.sqrt |a| := by
    intro T hT
    have hT0 : 0 < T := lt_of_lt_of_le hδ hT
    set F : ℝ → ℂ := fun t =>
      (f t : ℂ) / (2 * Complex.I * (a : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ))
    set R1 : ℝ → ℂ := fun t =>
      ((deriv f t : ℝ) : ℂ) / (2 * Complex.I * (a : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ))
    set R2 : ℝ → ℂ := fun t =>
      (f t : ℂ) / (2 * Complex.I * (a : ℂ) * (t : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ))
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    have h2ia : (2 : ℂ) * Complex.I * (a : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) haC
    have hF_deriv : ∀ t ∈ uIcc δ T, HasDerivAt F (g t + R1 t - R2 t) t := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      have hfd : HasDerivAt (fun s : ℝ => (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
        (hf_diff.differentiable one_ne_zero t).hasDerivAt.ofReal_comp
      have htd : HasDerivAt (fun s : ℝ => (2 : ℂ) * Complex.I * (a : ℂ) * (s : ℂ))
          ((2 : ℂ) * Complex.I * (a : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Complex.I * (a : ℂ))
      have hq : HasDerivAt (fun s : ℝ => (f s : ℂ) / (2 * Complex.I * (a : ℂ) * (s : ℂ)))
          ((((deriv f t : ℝ) : ℂ) * (2 * Complex.I * (a : ℂ) * (t : ℂ)) -
            (f t : ℂ) * (2 * Complex.I * (a : ℂ))) / (2 * Complex.I * (a : ℂ) * (t : ℂ)) ^ 2) t :=
        hfd.div htd (mul_ne_zero h2ia htc)
      have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((a * s ^ 2 : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ)) *
            (Complex.I * (2 * (a : ℂ) * (t : ℂ)))) t := by
        have hp : HasDerivAt (fun s : ℝ => Complex.I * ((a * s ^ 2 : ℝ) : ℂ))
            (Complex.I * (2 * (a : ℂ) * (t : ℂ))) t := by
          have hsq : HasDerivAt (fun s : ℝ => a * s ^ 2) (2 * a * t) t := by
            have := ((hasDerivAt_pow 2 t).const_mul a)
            convert this using 1; ring
          simpa [Complex.ofReal_mul] using hsq.ofReal_comp.const_mul Complex.I
        exact hp.cexp
      have hmul := hq.mul he
      refine hmul.congr_deriv ?_
      dsimp only [g, R1, R2]
      field_simp [h2ia, haC, Complex.I_ne_zero, htc]
      ring
    have hR1_cont : ContinuousOn R1 (uIcc δ T) := by
      rw [Set.uIcc_of_le hT]
      have hne : ∀ t ∈ Icc δ T, (2 : ℂ) * Complex.I * (a : ℂ) * (t : ℂ) ≠ 0 := fun t ht =>
        mul_ne_zero h2ia (Complex.ofReal_ne_zero.2 (lt_of_lt_of_le hδ ht.1).ne')
      exact ((Complex.continuous_ofReal.comp
        (hf_diff.continuous_deriv le_rfl)).continuousOn.div
        (by fun_prop) hne).mul (Complex.continuous_exp.comp (by fun_prop)).continuousOn
    have hR2_cont : ContinuousOn R2 (uIcc δ T) := by
      rw [Set.uIcc_of_le hT]
      have hne : ∀ t ∈ Icc δ T, (2 : ℂ) * Complex.I * (a : ℂ) * (t : ℂ) ^ 2 ≠ 0 := fun t ht =>
        mul_ne_zero h2ia (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (lt_of_lt_of_le hδ ht.1).ne'))
      exact ((Complex.continuous_ofReal.comp hf_diff.continuous).continuousOn.div
        (by fun_prop) hne).mul (Complex.continuous_exp.comp (by fun_prop)).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hg_cont.continuousOn.add hR1_cont).sub hR2_cont |>.intervalIntegrable)
    have hftc1 := intervalIntegral.integral_sub (μ := volume) (f := fun t => g t + R1 t) (g := R2)
      (hg_cont.continuousOn.add hR1_cont |>.intervalIntegrable) (hR2_cont.intervalIntegrable)
    have hftc2 := intervalIntegral.integral_add (μ := volume) (f := g) (g := R1)
      (hg_cont.intervalIntegrable _ _) (hR1_cont.intervalIntegrable)
    rw [hftc1, hftc2] at hftc
    have hsolve : ∫ t in δ..T, g t =
        (F T - F δ) - (∫ t in δ..T, R1 t) + (∫ t in δ..T, R2 t) := by
      linear_combination hftc
    rw [hsolve]
    have hphase : ∀ t : ℝ, ‖Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ))‖ = 1 := fun t => by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hFT : ‖F T‖ ≤ M₀ / (2 * |a| * T) := by
      dsimp only [F]
      rw [norm_mul, hphase, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
        norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      exact div_le_div_of_nonneg_right (hf_bd T) (by positivity)
    have hFδ : ‖F δ‖ ≤ M₀ / (2 * Real.sqrt |a|) := by
      dsimp only [F]
      rw [norm_mul, hphase, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
        norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have hden : 2 * |a| * δ = 2 * Real.sqrt |a| := by
        dsimp only [δ]
        have hs : Real.sqrt |a| ^ 2 = |a| := Real.sq_sqrt ha_pos.le
        field_simp [(Real.sqrt_pos.2 ha_pos).ne']
        nlinarith [hs]
      rw [hden]
      exact div_le_div_of_nonneg_right (hf_bd δ) (by positivity)
    have hR1_bd : ‖∫ t in δ..T, R1 t‖ ≤
        (1 / (2 * Real.sqrt |a|)) * ∫ t in Ioi δ, |deriv f t| := by
      have h1 : ‖∫ t in δ..T, R1 t‖ ≤ ∫ t in δ..T, ‖R1 t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT
      have h2 : ∫ t in δ..T, ‖R1 t‖ ≤
          ∫ t in δ..T, (1 / (2 * Real.sqrt |a|)) * |deriv f t| := by
        refine intervalIntegral.integral_mono_on hT (hR1_cont.norm.intervalIntegrable)
          (((hf_diff.continuous_deriv le_rfl).abs.const_mul _).intervalIntegrable _ _)
          fun t ht => ?_
        have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
        dsimp only [R1]
        rw [norm_mul, hphase, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        have hden : 2 * Real.sqrt |a| ≤ 2 * |a| * t := by
          have : 2 * Real.sqrt |a| = 2 * |a| * δ := by
            dsimp only [δ]
            have hs : Real.sqrt |a| ^ 2 = |a| := Real.sq_sqrt ha_pos.le
            field_simp [(Real.sqrt_pos.2 ha_pos).ne']; nlinarith [hs]
          rw [this]; nlinarith [ht.1]
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
        intervalIntegral.integral_of_le hT] at h2
      rw [intervalIntegral.integral_of_le hT (f := fun t => ‖R1 t‖)] at h1
      have h3 : ∫ t in Ioc δ T, |deriv f t| ≤ ∫ t in Ioi δ, |deriv f t| :=
        setIntegral_mono_set hf'_int.abs.integrableOn (.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun t ht => ht.1)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have hR2_bd : ‖∫ t in δ..T, R2 t‖ ≤ M₀ / (2 * Real.sqrt |a|) := by
      have h1 : ‖∫ t in δ..T, R2 t‖ ≤ ∫ t in δ..T, ‖R2 t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT
      have h2 : ∫ t in δ..T, ‖R2 t‖ ≤
          ∫ t in δ..T, (M₀ / (2 * |a|)) * (t ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on hT (hR2_cont.norm.intervalIntegrable)
          ((continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => by
            rw [Set.uIcc_of_le hT] at ht
            exact pow_ne_zero 2 (lt_of_lt_of_le hδ ht.1).ne')).intervalIntegrable)
          fun t ht => ?_
        have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
        dsimp only [R2]
        rw [norm_mul, hphase, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht0.le]
        have hrew : M₀ / (2 * |a|) * (t ^ 2)⁻¹ = M₀ / (2 * |a| * t ^ 2) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (hf_bd t) (by positivity)
      rw [intervalIntegral.integral_const_mul] at h2
      have hinv_int : ∫ t in δ..T, (t ^ 2)⁻¹ = 1 / δ - 1 / T := by
        have hder : ∀ t ∈ uIcc δ T, HasDerivAt (fun s : ℝ => -(1 / s)) ((t ^ 2)⁻¹) t := by
          intro t ht
          rw [Set.uIcc_of_le hT] at ht
          have ht0 : t ≠ 0 := (lt_of_lt_of_le hδ ht.1).ne'
          have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) (-(-(t ^ 2)⁻¹)) t := (hasDerivAt_inv ht0).neg
          have hfun : (fun s : ℝ => -s⁻¹) = fun s : ℝ => -(1 / s) := by ext s; simp [one_div]
          rw [hfun, neg_neg] at h1
          exact h1
        have hc : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (uIcc δ T) :=
          (continuousOn_pow 2).inv₀ fun t ht => by
            rw [Set.uIcc_of_le hT] at ht; exact pow_ne_zero 2 (lt_of_lt_of_le hδ ht.1).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable]
        ring
      rw [hinv_int] at h2
      have hstep : M₀ / (2 * |a|) * (1 / δ - 1 / T) ≤ M₀ / (2 * |a|) * (1 / δ) :=
        mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) < 1 / T by positivity]) (by positivity)
      have hsimp : M₀ / (2 * |a|) * (1 / δ) = M₀ / (2 * Real.sqrt |a|) := by
        dsimp only [δ]
        have hs : Real.sqrt |a| ^ 2 = |a| := Real.sq_sqrt ha_pos.le
        field_simp [(Real.sqrt_pos.2 ha_pos).ne']; nlinarith [hs]
      exact h1.trans (h2.trans (hstep.trans_eq hsimp))
    have htri : ‖(F T - F δ) - (∫ t in δ..T, R1 t) + (∫ t in δ..T, R2 t)‖ ≤
        ‖F T‖ + ‖F δ‖ + ‖∫ t in δ..T, R1 t‖ + ‖∫ t in δ..T, R2 t‖ := by
      have h1 := norm_add_le ((F T - F δ) - (∫ t in δ..T, R1 t)) (∫ t in δ..T, R2 t)
      have h2 := norm_sub_le (F T - F δ) (∫ t in δ..T, R1 t)
      have h3 := norm_sub_le (F T) (F δ)
      linarith
    have halg : M₀ / (2 * Real.sqrt |a|) +
        (1 / (2 * Real.sqrt |a|)) * (∫ t in Ioi δ, |deriv f t|) +
        M₀ / (2 * Real.sqrt |a|) =
        (M₀ + (1 / 2) * ∫ t in Ioi δ, |deriv f t|) / Real.sqrt |a| := by ring
    linarith
  have hlim_rhs : Tendsto (fun T : ℝ =>
      M₀ / (2 * |a| * T) + (M₀ + (1 / 2) * ∫ t in Ioi δ, |deriv f t|) / Real.sqrt |a|)
      atTop (𝓝 (0 + (M₀ + (1 / 2) * ∫ t in Ioi δ, |deriv f t|) / Real.sqrt |a|)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have hrew : (fun T : ℝ => M₀ / (2 * |a| * T)) = fun T => (M₀ / (2 * |a|)) * T⁻¹ := by
      ext T; ring
    rw [hrew]
    simpa using tendsto_inv_atTop_zero.const_mul (M₀ / (2 * |a|))
  rw [zero_add] at hlim_rhs
  exact le_of_tendsto_of_tendsto hlim.norm hlim_rhs
    (eventually_atTop.2 ⟨δ, fun T hT => hbound_T T hT⟩)

/-- **Elementary 1D Van der Corput `k = 2` bound**: for any `a ≠ 0`, `b ∈ ℝ`, and `C¹` real
amplitude `g` with `|g| ≤ M₀`, `g ∈ L¹`, `g' ∈ L¹`,
`‖∫_ℝ g(μ) exp(i(a μ² + b μ)) dμ‖ ≤ (4 M₀ + ∫ |g'|) / √|a|`. -/
theorem vdc_quad_phase_le {a b M₀ : ℝ} {g : ℝ → ℝ} (ha : a ≠ 0) (hM₀ : 0 ≤ M₀)
    (hg_diff : ContDiff ℝ 1 g) (hg_bd : ∀ μ, |g μ| ≤ M₀)
    (hg_int : Integrable g) (hg'_int : Integrable (deriv g)) :
    ‖∫ μ : ℝ, (g μ : ℂ) * Complex.exp (Complex.I * ((a * μ ^ 2 + b * μ : ℝ) : ℂ))‖ ≤
      (4 * M₀ + ∫ μ : ℝ, |deriv g μ|) / Real.sqrt |a| := by
  set μ₀ : ℝ := -b / (2 * a)
  set c₀ : ℝ := -b ^ 2 / (4 * a)
  set f : ℝ → ℝ := fun t => g (μ₀ + t)
  have hf_diff : ContDiff ℝ 1 f := hg_diff.comp (contDiff_const.add contDiff_id)
  have hf_bd : ∀ t, |f t| ≤ M₀ := fun t => hg_bd (μ₀ + t)
  have hf_int : Integrable f := hg_int.comp_add_left μ₀
  have hderiv_f : deriv f = fun t => deriv g (μ₀ + t) := by
    ext t
    have h1 : HasDerivAt f (deriv g (μ₀ + t) * 1) t :=
      (hg_diff.differentiable one_ne_zero (μ₀ + t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_add μ₀)
    simpa using h1.deriv
  have hf'_int : Integrable (deriv f) := by
    rw [hderiv_f]; exact hg'_int.comp_add_left μ₀
  have hshift : ∫ μ : ℝ, (g μ : ℂ) * Complex.exp (Complex.I * ((a * μ ^ 2 + b * μ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (c₀ : ℂ)) *
        ∫ t : ℝ, (f t : ℂ) * Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ)) := by
    rw [← integral_add_left_eq_self _ μ₀, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [f]
    have hquad : a * (μ₀ + t) ^ 2 + b * (μ₀ + t) = c₀ + a * t ^ 2 := by
      dsimp only [μ₀, c₀]; field_simp [ha]; ring
    rw [hquad]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  rw [hshift, norm_mul, show ‖Complex.exp (Complex.I * (c₀ : ℂ))‖ = 1 by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I], one_mul]
  set δ : ℝ := 1 / Real.sqrt |a|
  have ha_pos : 0 < |a| := abs_pos.2 ha
  have hδ : 0 < δ := by positivity
  set H : ℝ → ℂ := fun t => (f t : ℂ) * Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ))
  have hH_int : Integrable H :=
    hf_int.norm.mono' (((Complex.continuous_ofReal.comp hf_diff.continuous).mul
      (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable) (.of_forall fun t => by
      dsimp only [H]
      rw [norm_mul, Complex.norm_real, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one])
  -- Split `ℝ` into `(-∞, -δ) ∪ [-δ, δ] ∪ (δ, ∞)`
  have hsplit : ∫ t : ℝ, H t =
      (∫ t in Iio (-δ), H t) + (∫ t in Icc (-δ) δ, H t) + (∫ t in Ioi δ, H t) := by
    have h1 := setIntegral_union (s := Iio (-δ)) (t := Icc (-δ) δ)
      (disjoint_left.2 fun t ht1 ht2 => not_lt.2 ht2.1 ht1)
      measurableSet_Icc hH_int.integrableOn hH_int.integrableOn
    have h2 := setIntegral_union (s := Iio (-δ) ∪ Icc (-δ) δ) (t := Ioi δ)
      (disjoint_left.2 fun t ht1 ht2 => by
        rcases ht1 with hlt | hcc
        · linarith [Set.mem_Iio.1 hlt, Set.mem_Ioi.1 ht2]
        · linarith [hcc.2, Set.mem_Ioi.1 ht2]) measurableSet_Ioi
      (hH_int.integrableOn.union hH_int.integrableOn) hH_int.integrableOn
    have huniv : Iio (-δ) ∪ Icc (-δ) δ ∪ Ioi δ = univ := by
      ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
      rcases lt_or_ge t (-δ) with hlt | hge
      · exact Or.inl (Or.inl hlt)
      · rcases le_or_gt t δ with hle | hgt
        · exact Or.inl (Or.inr ⟨hge, hle⟩)
        · exact Or.inr hgt
    rw [← h1, ← h2, huniv, Measure.restrict_univ]
  rw [hsplit]
  have hmid : ‖∫ t in Icc (-δ) δ, H t‖ ≤ 2 * M₀ / Real.sqrt |a| := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    have h1 : ‖∫ t in (-δ)..δ, H t‖ ≤ ∫ t in (-δ)..δ, M₀ := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      refine intervalIntegral.integral_mono_on (by linarith)
        (((Complex.continuous_ofReal.comp hf_diff.continuous).mul
          (Complex.continuous_exp.comp (by fun_prop))).norm.intervalIntegrable _ _)
        intervalIntegrable_const fun t _ => ?_
      dsimp only [H]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, mul_one]
      exact hf_bd t
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    calc ‖∫ t in (-δ)..δ, H t‖ ≤ (δ - -δ) * M₀ := h1
      _ = 2 * M₀ / Real.sqrt |a| := by dsimp only [δ]; ring
  have hright : ‖∫ t in Ioi δ, H t‖ ≤
      (M₀ + (1 / 2) * ∫ t in Ioi δ, |deriv f t|) / Real.sqrt |a| :=
    vdc_right_tail ha hM₀ hf_diff hf_bd hf_int hf'_int
  have hleft : ‖∫ t in Iio (-δ), H t‖ ≤
      (M₀ + (1 / 2) * ∫ t in Iio (-δ), |deriv f t|) / Real.sqrt |a| := by
    set fneg : ℝ → ℝ := fun t => f (-t)
    have hfn_diff : ContDiff ℝ 1 fneg := hf_diff.comp contDiff_neg
    have hfn_bd : ∀ t, |fneg t| ≤ M₀ := fun t => hf_bd (-t)
    have hfn_int : Integrable fneg := hf_int.comp_neg
    have hfn_deriv : deriv fneg = fun t => -deriv f (-t) := by
      ext t
      have h1 : HasDerivAt fneg (deriv f (-t) * (-1)) t :=
        (hf_diff.differentiable one_ne_zero (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
      simpa using h1.deriv
    have hfn'_int : Integrable (deriv fneg) := by
      rw [hfn_deriv]; exact hf'_int.comp_neg.neg
    have hneg_eq : ∫ t in Iio (-δ), H t =
        ∫ t in Ioi δ, (fneg t : ℂ) * Complex.exp (Complex.I * ((a * t ^ 2 : ℝ) : ℂ)) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self (Set.indicator (Iio (-δ)) H)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      by_cases ht : δ < t
      · have hnt : -t ∈ Iio (-δ) := Set.mem_Iio.2 (by linarith)
        simp [Set.indicator_of_mem (Set.mem_Ioi.2 ht), Set.indicator_of_mem hnt, H, fneg]
      · have hnot : -t ∉ Iio (-δ) := fun h => ht (by linarith [Set.mem_Iio.1 h])
        have hnot' : t ∉ Ioi δ := fun h => ht (Set.mem_Ioi.1 h)
        simp [Set.indicator_of_notMem hnot', Set.indicator_of_notMem hnot]
    have hneg_d : ∫ t in Ioi δ, |deriv fneg t| = ∫ t in Iio (-δ), |deriv f t| := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_neg_eq_self (Set.indicator (Iio (-δ)) (fun t => |deriv f t|))]
      refine integral_congr_ae (.of_forall fun t => ?_)
      by_cases ht : δ < t
      · have hnt : -t ∈ Iio (-δ) := Set.mem_Iio.2 (by linarith)
        simp [Set.indicator_of_mem (Set.mem_Ioi.2 ht), Set.indicator_of_mem hnt,
          hfn_deriv, abs_neg]
      · have hnot : -t ∉ Iio (-δ) := fun h => ht (by linarith [Set.mem_Iio.1 h])
        have hnot' : t ∉ Ioi δ := fun h => ht (Set.mem_Ioi.1 h)
        simp [Set.indicator_of_notMem hnot', Set.indicator_of_notMem hnot]
    rw [hneg_eq, ← hneg_d]
    exact vdc_right_tail ha hM₀ hfn_diff hfn_bd hfn_int hfn'_int
  have hsum_d : (∫ t in Iio (-δ), |deriv f t|) + (∫ t in Ioi δ, |deriv f t|) ≤
      ∫ μ : ℝ, |deriv g μ| := by
    have h1 : (∫ t in Iio (-δ), |deriv f t|) + (∫ t in Ioi δ, |deriv f t|) =
        ∫ t in Iio (-δ) ∪ Ioi δ, |deriv f t| :=
      (setIntegral_union (disjoint_left.2 fun t ht1 ht2 => by linarith [ht1.out, ht2.out])
        measurableSet_Ioi hf'_int.abs.integrableOn hf'_int.abs.integrableOn).symm
    have h2 : ∫ t in Iio (-δ) ∪ Ioi δ, |deriv f t| ≤ ∫ t : ℝ, |deriv f t| := by
      have h2' : ∫ t in Iio (-δ) ∪ Ioi δ, |deriv f t| ≤ ∫ t in (univ : Set ℝ), |deriv f t| :=
        setIntegral_mono_set hf'_int.abs.integrableOn (.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ _ => Set.mem_univ _)
      rwa [setIntegral_univ] at h2'
    have h3 : ∫ t : ℝ, |deriv f t| = ∫ μ : ℝ, |deriv g μ| := by
      rw [hderiv_f]; exact integral_add_left_eq_self (fun μ => |deriv g μ|) μ₀
    linarith
  have htri : ‖(∫ t in Iio (-δ), H t) + (∫ t in Icc (-δ) δ, H t) + (∫ t in Ioi δ, H t)‖ ≤
      ‖∫ t in Iio (-δ), H t‖ + ‖∫ t in Icc (-δ) δ, H t‖ + ‖∫ t in Ioi δ, H t‖ := by
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hdn : 0 ≤ (1 / 2) * ∫ μ : ℝ, |deriv g μ| := by
    have : 0 ≤ ∫ μ : ℝ, |deriv g μ| := integral_nonneg fun _ => abs_nonneg _
    linarith
  have hnum : (M₀ + (1 / 2) * ∫ t in Iio (-δ), |deriv f t|) + 2 * M₀ +
      (M₀ + (1 / 2) * ∫ t in Ioi δ, |deriv f t|) ≤ 4 * M₀ + ∫ μ : ℝ, |deriv g μ| := by
    linarith
  calc ‖(∫ t in Iio (-δ), H t) + (∫ t in Icc (-δ) δ, H t) + (∫ t in Ioi δ, H t)‖
      ≤ (M₀ + (1 / 2) * ∫ t in Iio (-δ), |deriv f t|) / Real.sqrt |a| +
          2 * M₀ / Real.sqrt |a| +
          (M₀ + (1 / 2) * ∫ t in Ioi δ, |deriv f t|) / Real.sqrt |a| := by linarith
    _ = ((M₀ + (1 / 2) * ∫ t in Iio (-δ), |deriv f t|) + 2 * M₀ +
          (M₀ + (1 / 2) * ∫ t in Ioi δ, |deriv f t|)) / Real.sqrt |a| := by ring
    _ ≤ (4 * M₀ + ∫ μ : ℝ, |deriv g μ|) / Real.sqrt |a| :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)

/-! ## Section 4: Exponentially Small Difference & Order `-1` Coercivity of `M_cut + a_G` -/

private lemma integral_exp_neg_sin_sq_le_local {b : ℝ} (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) ≤
      2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by
  have hcont : Continuous (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) := by fun_prop
  have hper : Function.Periodic (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) Real.pi := by
    intro θ; simp [Real.sin_add_pi]
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(b * Real.sin θ ^ 2)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))
    have h2 : ∫ θ in Real.pi..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(b * Real.sin θ ^ 2)) := by
      have := hper.intervalIntegral_add_eq 0 Real.pi
      rw [zero_add] at this
      have h3 : Real.pi + Real.pi = 2 * Real.pi := by ring
      rw [h3] at this
      exact this.symm
    linarith
  have hsym : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(b * Real.sin θ ^ 2)) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
    have h2 : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (-(b * Real.sin θ ^ 2)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) := by
      have hs := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) Real.pi
        (a := 0) (b := Real.pi / 2)
      simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
        Real.sin_pi_sub] at hs
      exact hs.symm
    linarith
  have hjordan : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      Real.exp (-(b * Real.sin θ ^ 2)) ≤ Real.exp (-(4 * b / Real.pi ^ 2) * θ ^ 2) := by
    intro θ hθ
    apply Real.exp_le_exp.2
    have hsin : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ.1 hθ.2
    have hsq : ((2 / Real.pi) * θ) ^ 2 ≤ Real.sin θ ^ 2 :=
      pow_le_pow_left₀ (by positivity [hθ.1]) hsin 2
    have : (4 * b / Real.pi ^ 2) * θ ^ 2 = b * ((2 / Real.pi) * θ) ^ 2 := by ring
    nlinarith
  have hhalf : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) ≤
      Real.pi ^ (3 / 2 : ℝ) / (4 * Real.sqrt b) := by
    set c : ℝ := 4 * b / Real.pi ^ 2
    have hc : 0 < c := by positivity
    have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-c * θ ^ 2) :=
      intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ => Real.exp (-c * θ ^ 2)).intervalIntegrable _ _) hjordan
    have h2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-c * θ ^ 2) ≤
        ∫ θ in Ioi (0 : ℝ), Real.exp (-c * θ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
        (.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ h => h.1)
    have h3 : ∫ θ in Ioi (0 : ℝ), Real.exp (-c * θ ^ 2) = Real.sqrt (Real.pi / c) / 2 := by
      have heven : ∫ θ in Iio (0 : ℝ), Real.exp (-c * θ ^ 2) =
          ∫ θ in Ioi (0 : ℝ), Real.exp (-c * θ ^ 2) := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_neg_eq_self
            (Set.indicator (Iio 0) (fun θ => Real.exp (-c * θ ^ 2)))]
        refine integral_congr_ae (.of_forall fun θ => ?_)
        by_cases h : 0 < θ
        · have hnt : -θ ∈ Iio (0 : ℝ) := Set.mem_Iio.2 (by linarith)
          simp [Set.indicator_of_mem (Set.mem_Ioi.2 h), Set.indicator_of_mem hnt]
        · have hnot : -θ ∉ Iio (0 : ℝ) := fun hx => h (by linarith [Set.mem_Iio.1 hx])
          have hnot' : θ ∉ Ioi (0 : ℝ) := fun hx => h (Set.mem_Ioi.1 hx)
          simp [Set.indicator_of_notMem hnot', Set.indicator_of_notMem hnot]
      have htot : ∫ θ : ℝ, Real.exp (-c * θ ^ 2) =
          (∫ θ in Iio (0 : ℝ), Real.exp (-c * θ ^ 2)) +
            ∫ θ in Ioi (0 : ℝ), Real.exp (-c * θ ^ 2) := by
        have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
          disjoint_left.2 fun _ h1 h2 => lt_asymm h1 h2
        have hun := setIntegral_union hdisj measurableSet_Ioi
          (integrable_exp_neg_mul_sq hc).integrableOn
          (integrable_exp_neg_mul_sq hc).integrableOn
        have hae : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) =ᵐ[volume] univ := by
          refine MeasureTheory.ae_eq_set.2 ⟨by simp, ?_⟩
          refine measure_mono_null (fun x ⟨_, hx⟩ => ?_) (Real.volume_singleton (a := (0 : ℝ)))
          by_contra hx0
          rcases lt_or_gt_of_ne hx0 with hlt | hgt
          · exact hx (Or.inl hlt)
          · exact hx (Or.inr hgt)
        rw [← setIntegral_univ, ← setIntegral_congr_set hae, hun]
      rw [integral_gaussian c, heven] at htot
      linarith
    have h4 : Real.sqrt (Real.pi / c) / 2 = Real.pi ^ (3 / 2 : ℝ) / (4 * Real.sqrt b) := by
      dsimp only [c]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hrew : Real.pi / (4 * b / Real.pi ^ 2) = (Real.pi ^ 3) / (4 * b) := by
        field_simp [hpi.ne', hb.ne']
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        hs4, Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi 3, ← Real.rpow_mul hpi.le]
      norm_num
      ring
    linarith
  have h4x : 2 * (2 * (Real.pi ^ (3 / 2 : ℝ) / (4 * Real.sqrt b))) =
      Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by ring
  have h2x : 2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b =
      2 * (Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b) := by ring
  have hpos : 0 ≤ Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by positivity
  linarith

private lemma integral_theta_exp_neg_sq_local {a : ℝ} (ha : 0 < a) (F ξ e₁ e₂ : ℝ) (hF : 0 < F) :
    (1 / ‖zParam F ξ‖) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2) ≤
      (2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a)) /
        Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  set zN : ℝ := ‖zParam F ξ‖
  set e : ℝ := Real.sqrt (e₁ ^ 2 + e₂ ^ 2)
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  have hzN : 0 < zN := norm_zParam_pos hF ξ
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR_sq : R ^ 2 = zN ^ 2 + e ^ 2 := by
    dsimp only [R, zN, e]
    rw [Real.sq_sqrt (by positivity), norm_sq_zParam, Real.sq_sqrt (by positivity)]; ring
  by_cases he : e ≤ zN
  · have hR_le : R ≤ Real.sqrt 2 * zN := by
      have hsq : R ^ 2 ≤ (Real.sqrt 2 * zN) ^ 2 := by
        rw [hR_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [Real.sqrt_nonneg (e₁ ^ 2 + e₂ ^ 2)]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hR.le, Real.sqrt_sq (by positivity)] at hrt
    have hinv : 1 / zN ≤ Real.sqrt 2 / R := by rw [div_le_div_iff₀ hzN hR]; linarith
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2) ≤ 2 * Real.pi := by
      calc _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by positivity)
              ((by fun_prop : Continuous fun θ : ℝ =>
                Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)).intervalIntegrable
                _ _) intervalIntegrable_const fun θ _ =>
              Real.exp_le_one_iff.2
                (by nlinarith [sq_nonneg ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN)])
        _ = 2 * Real.pi := by simp
    calc (1 / zN) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)
        ≤ (Real.sqrt 2 / R) * (2 * Real.pi) :=
          mul_le_mul hinv hint
            (intervalIntegral.integral_nonneg (by positivity) fun _ _ => (Real.exp_pos _).le)
            (by positivity)
      _ = 2 * Real.sqrt 2 * Real.pi / R := by ring
      _ ≤ 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by
          refine div_le_div_of_nonneg_right ?_ hR.le
          have : 0 ≤ Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a := by positivity
          nlinarith [Real.sqrt_nonneg 2]
  · push Not at he
    have he_pos : 0 < e := lt_trans hzN he
    have hR_le : R ≤ Real.sqrt 2 * e := by
      have hsq : R ^ 2 ≤ (Real.sqrt 2 * e) ^ 2 := by
        rw [hR_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [hzN]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hR.le, Real.sqrt_sq (by positivity)] at hrt
    have hinv : 1 / e ≤ Real.sqrt 2 / R := by rw [div_le_div_iff₀ he_pos hR]; linarith
    set ζ : ℂ := ⟨e₁, e₂⟩
    have hζ : ‖ζ‖ = e := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ, e]; congr 1; ring
    set φ : ℝ := Complex.arg ζ
    have he1 : e₁ = e * Real.cos φ := by
      have h := Complex.cos_arg (show ζ ≠ 0 by intro h; rw [h, norm_zero] at hζ; linarith)
      rw [hζ] at h
      have hre : ζ.re = e₁ := rfl
      rw [hre] at h; linarith [(eq_div_iff he_pos.ne').1 h]
    have he2 : e₂ = e * Real.sin φ := by
      have h := Complex.sin_arg ζ
      rw [hζ] at h
      have him : ζ.im = e₂ := rfl
      rw [him] at h; linarith [(eq_div_iff he_pos.ne').1 h]
    set b : ℝ := a * (e / zN) ^ 2
    have hb : 0 < b := by positivity
    have hper : Function.Periodic (fun θ : ℝ =>
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)) (2 * Real.pi) :=
      fun θ => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) := by
      have h1 := hper.intervalIntegral_add_eq (φ + Real.pi / 2) 0
      rw [zero_add] at h1
      have h2 := intervalIntegral.integral_comp_add_right
        (fun θ : ℝ => Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2))
        (φ + Real.pi / 2) (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) (φ + Real.pi / 2)] at h2
      rw [← h1, ← h2]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hlin : e₁ * Real.cos (θ + (φ + Real.pi / 2)) +
          e₂ * Real.sin (θ + (φ + Real.pi / 2)) = -e * Real.sin θ := by
        rw [he1, he2]
        have hc : Real.cos (θ + (φ + Real.pi / 2)) =
            Real.cos (θ + Real.pi / 2) * Real.cos φ - Real.sin (θ + Real.pi / 2) * Real.sin φ := by
          rw [show θ + (φ + Real.pi / 2) = (θ + Real.pi / 2) + φ by ring, Real.cos_add]
        have hs : Real.sin (θ + (φ + Real.pi / 2)) =
            Real.sin (θ + Real.pi / 2) * Real.cos φ + Real.cos (θ + Real.pi / 2) * Real.sin φ := by
          rw [show θ + (φ + Real.pi / 2) = (θ + Real.pi / 2) + φ by ring, Real.sin_add]
        rw [hc, hs, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        linear_combination -e * Real.sin θ * Real.cos_sq_add_sin_sq φ
      rw [hlin]; congr 1; dsimp only [b]; ring
    rw [hshift]
    have hbd := integral_exp_neg_sin_sq_le_local hb
    have hsqrt_b : Real.sqrt b = Real.sqrt a * (e / zN) := by
      dsimp only [b]; rw [Real.sqrt_mul ha.le, Real.sqrt_sq (by positivity)]
    have hcancel : (1 / zN) * (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b) =
        (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (1 / e) := by
      rw [hsqrt_b]; field_simp [hzN.ne', he_pos.ne', (Real.sqrt_pos.2 ha).ne']
    calc (1 / zN) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2))
        ≤ (1 / zN) * (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (1 / e) := hcancel
      _ ≤ (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (Real.sqrt 2 / R) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * Real.sqrt 2 * (Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by ring
      _ ≤ 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by
          refine div_le_div_of_nonneg_right ?_ hR.le
          nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]

private lemma deriv_kernelTensorVec_le (w₁ w₂ : ℝ) (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1)
    (i : Fin 6) (μ : ℝ) :
    |deriv (fun t : ℝ => kernelTensorVec t w₁ w₂ i) μ| ≤ 4 * (1 + μ ^ 2) := by
  have hs2 : Real.sqrt 2 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hμ1 : |μ| ≤ 1 + μ ^ 2 := by nlinarith [sq_nonneg (|μ| - 1), sq_abs μ]
  fin_cases i <;> unfold kernelTensorVec <;> dsimp only
  · have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * μ) μ := by
      simpa using hasDerivAt_pow 2 μ
    rw [hd.deriv, abs_mul, abs_of_pos two_pos]; nlinarith [hμ1, sq_nonneg μ]
  · rw [deriv_const, abs_zero]; positivity
  · rw [deriv_const, abs_zero]; positivity
  · have hd : HasDerivAt (fun t : ℝ => Real.sqrt 2 * (t * w₁)) (Real.sqrt 2 * w₁) μ := by
      simpa [mul_one] using ((hasDerivAt_id μ).mul_const w₁).const_mul (Real.sqrt 2)
    rw [hd.deriv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    nlinarith [sq_nonneg μ, hs2, hw1, abs_nonneg w₁, Real.sqrt_nonneg 2]
  · have hd : HasDerivAt (fun t : ℝ => Real.sqrt 2 * (t * w₂)) (Real.sqrt 2 * w₂) μ := by
      simpa [mul_one] using ((hasDerivAt_id μ).mul_const w₂).const_mul (Real.sqrt 2)
    rw [hd.deriv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    nlinarith [sq_nonneg μ, hs2, hw2, abs_nonneg w₂, Real.sqrt_nonneg 2]
  · rw [deriv_const, abs_zero]; positivity

private lemma cutMuDiff_g_bounds {κ_min κ_max ε Mψ F κ θ : ℝ} (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) (hMψ0 : 0 ≤ Mψ)
    (hMψ : ∀ μ : ℝ, |deriv (psiDiff ε) μ| ≤ Mψ) (hF : 1 ≤ F)
    (hκ1 : κ_min ≤ κ) (hκ2 : κ ≤ κ_max) (i : Fin 6) :
    let a₀ : ℝ := 1 / (16 * κ_max)
    let I₀ : ℝ := Real.sqrt (Real.pi / a₀)
    let C₀ : ℝ := 2 * (1 + 1 / a₀)
    let C₁ : ℝ := (2 * Mψ + 4 + 2 / κ_min) * (1 + 1 / a₀ + (2 / a₀) ^ 2)
    let E_exp : ℝ := Real.exp (-(F * ε ^ 2) / (128 * κ_max))
    let g : ℝ → ℝ := fun μ =>
      Real.exp (-F * μ ^ 2 / (4 * κ)) * psiDiff ε μ *
        kernelTensorVec μ (Real.cos θ) (Real.sin θ) i
    ContDiff ℝ 1 g ∧ (∀ μ, |g μ| ≤ C₀ * E_exp) ∧ Integrable g ∧
      (∫ μ : ℝ, |g μ| ≤ C₀ * E_exp * I₀) ∧ Integrable (deriv g) ∧
      (∫ μ : ℝ, |deriv g μ| ≤ C₁ * F * E_exp * I₀) := by
  intro a₀ I₀ C₀ C₁ E_exp g
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have ha₀ : 0 < a₀ := by positivity
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκ1
  have hE_pos : 0 < E_exp := Real.exp_pos _
  have hexp_decay : ∀ μ : ℝ, ε / 4 < |μ| →
      Real.exp (-F * μ ^ 2 / (4 * κ)) ≤
        E_exp * (Real.exp (-a₀ * μ ^ 2) * Real.exp (-a₀ * μ ^ 2)) := by
    intro μ hμ
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hμ2 : ε ^ 2 / 16 ≤ μ ^ 2 := by
      have h1 : (ε / 4) ^ 2 ≤ |μ| ^ 2 := pow_le_pow_left₀ (by positivity) hμ.le 2
      rw [sq_abs] at h1; linarith
    have h1 : F * ε ^ 2 / (128 * κ_max) ≤ F * μ ^ 2 / (8 * κ) := by
      calc F * ε ^ 2 / (128 * κ_max) = (F * (ε ^ 2 / 16)) / (8 * κ_max) := by ring
        _ ≤ (F * μ ^ 2) / (8 * κ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hμ2 hF0.le)
              (by positivity) (by linarith [hκ2])
    have h2 : 2 * a₀ * μ ^ 2 ≤ F * μ ^ 2 / (8 * κ) := by
      dsimp only [a₀]
      have : 2 * (1 / (16 * κ_max)) * μ ^ 2 = μ ^ 2 / (8 * κ_max) := by ring
      rw [this]
      exact div_le_div₀ (by positivity) (by nlinarith [sq_nonneg μ])
        (by positivity) (by linarith [hκ2])
    have hsum : -F * μ ^ 2 / (4 * κ) = -(F * μ ^ 2 / (8 * κ)) + -(F * μ ^ 2 / (8 * κ)) := by
      ring
    have h1' : -(F * μ ^ 2 / (8 * κ)) ≤ -(F * ε ^ 2) / (128 * κ_max) := by
      rw [neg_div]; exact neg_le_neg h1
    have h2' : -(F * μ ^ 2 / (8 * κ)) ≤ -a₀ * μ ^ 2 + -a₀ * μ ^ 2 := by
      linarith only [h2]
    linarith only [hsum, h1', h2']
  have hpoly1 : ∀ μ : ℝ, (1 + μ ^ 2) * Real.exp (-a₀ * μ ^ 2) ≤ 1 + 1 / a₀ := fun μ => by
    have he1 : Real.exp (-a₀ * μ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg μ])
    have hp := pow_le_exp_mul_local 1 ha₀ (sq_nonneg μ)
    simp only [pow_one, Nat.cast_one] at hp
    have hinv : Real.exp (a₀ * μ ^ 2) * Real.exp (-a₀ * μ ^ 2) = 1 := by rw [← Real.exp_add]; simp
    have hu2 : μ ^ 2 * Real.exp (-a₀ * μ ^ 2) ≤ 1 / a₀ := by
      calc μ ^ 2 * Real.exp (-a₀ * μ ^ 2)
          ≤ (1 / a₀ * Real.exp (a₀ * μ ^ 2)) * Real.exp (-a₀ * μ ^ 2) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = 1 / a₀ := by rw [mul_assoc, hinv, mul_one]
    nlinarith
  have hpoly2 : ∀ μ : ℝ, (1 + μ ^ 2 + μ ^ 4) * Real.exp (-a₀ * μ ^ 2) ≤
      1 + 1 / a₀ + (2 / a₀) ^ 2 := fun μ => by
    have h1 := hpoly1 μ
    have hp := pow_le_exp_mul_local 2 ha₀ (sq_nonneg μ)
    have hinv : Real.exp (a₀ * μ ^ 2) * Real.exp (-a₀ * μ ^ 2) = 1 := by rw [← Real.exp_add]; simp
    have hu4 : μ ^ 4 * Real.exp (-a₀ * μ ^ 2) ≤ (2 / a₀) ^ 2 := by
      calc μ ^ 4 * Real.exp (-a₀ * μ ^ 2) = (μ ^ 2) ^ 2 * Real.exp (-a₀ * μ ^ 2) := by ring
        _ ≤ ((2 / a₀) ^ 2 * Real.exp (a₀ * μ ^ 2)) * Real.exp (-a₀ * μ ^ 2) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = (2 / a₀) ^ 2 := by rw [mul_assoc, hinv, mul_one]
    linarith
  have hg_diff : ContDiff ℝ 1 g := by
    have hv : ContDiff ℝ 1 (fun μ : ℝ => kernelTensorVec μ (Real.cos θ) (Real.sin θ) i) := by
      fin_cases i <;> unfold kernelTensorVec <;> dsimp only <;> fun_prop
    exact ((Real.contDiff_exp.comp (by fun_prop)).mul
      ((contDiff_psiDiff hε).of_le (by simp))).mul hv
  have hg_pt : ∀ μ : ℝ, |g μ| ≤ C₀ * E_exp * Real.exp (-a₀ * μ ^ 2) := by
    intro μ
    by_cases hμ : |μ| ≤ ε / 4
    · simp only [g, psiDiff_eq_zero hε hμ, mul_zero, zero_mul, abs_zero]
      positivity
    · push Not at hμ
      dsimp only [g]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (psiDiff_nonneg _ _)]
      have hv := abs_kernelTensorVec_le_local (v := μ) (Real.abs_cos_le_one θ)
        (Real.abs_sin_le_one θ) i
      have hψ1 := psiDiff_le_one ε μ
      have hexp := hexp_decay μ hμ
      have hstep : Real.exp (-F * μ ^ 2 / (4 * κ)) * psiDiff ε μ *
          |kernelTensorVec μ (Real.cos θ) (Real.sin θ) i| ≤
          (E_exp * (Real.exp (-a₀ * μ ^ 2) * Real.exp (-a₀ * μ ^ 2))) * 1 * (2 * (1 + μ ^ 2)) :=
        mul_le_mul (mul_le_mul hexp hψ1 (psiDiff_nonneg _ _) (by positivity)) hv
          (abs_nonneg _) (by positivity)
      calc _ ≤ 2 * E_exp * ((1 + μ ^ 2) * Real.exp (-a₀ * μ ^ 2)) * Real.exp (-a₀ * μ ^ 2) := by
            linarith
        _ ≤ 2 * E_exp * (1 + 1 / a₀) * Real.exp (-a₀ * μ ^ 2) := by
            have := hpoly1 μ; gcongr
        _ = C₀ * E_exp * Real.exp (-a₀ * μ ^ 2) := by dsimp only [C₀]; ring
  have hg_bd : ∀ μ : ℝ, |g μ| ≤ C₀ * E_exp := fun μ => by
    have he1 : Real.exp (-a₀ * μ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg μ])
    exact (hg_pt μ).trans (mul_le_of_le_one_right (by positivity) he1)
  have hg_int : Integrable g :=
    ((integrable_exp_neg_mul_sq ha₀).const_mul (C₀ * E_exp)).mono'
      hg_diff.continuous.aestronglyMeasurable (.of_forall fun μ => by
        rw [Real.norm_eq_abs]; exact hg_pt μ)
  have hg_L1 : ∫ μ : ℝ, |g μ| ≤ C₀ * E_exp * I₀ := by
    calc ∫ μ : ℝ, |g μ| ≤ ∫ μ : ℝ, C₀ * E_exp * Real.exp (-a₀ * μ ^ 2) :=
          integral_mono hg_int.abs ((integrable_exp_neg_mul_sq ha₀).const_mul _) hg_pt
      _ = C₀ * E_exp * I₀ := by rw [integral_const_mul, integral_gaussian a₀]
  have hg'_pt : ∀ μ : ℝ, |deriv g μ| ≤ C₁ * F * E_exp * Real.exp (-a₀ * μ ^ 2) := by
    intro μ
    set p : ℝ → ℝ := fun t => kernelTensorVec t (Real.cos θ) (Real.sin θ) i
    set ex : ℝ → ℝ := fun t => Real.exp (-F * t ^ 2 / (4 * κ))
    have hex_d : HasDerivAt ex (-(F * μ / (2 * κ)) * ex μ) μ := by
      have h1 : HasDerivAt (fun t : ℝ => -F * t ^ 2 / (4 * κ)) (-(F * μ / (2 * κ))) μ := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * μ) μ := by simpa using hasDerivAt_pow 2 μ
        convert ((hsq.const_mul (-F)).div_const (4 * κ)) using 1; field_simp [hκp.ne']; ring
      exact (h1.exp).congr_deriv (by ring)
    have hψ_d : HasDerivAt (psiDiff ε) (deriv (psiDiff ε) μ) μ :=
      ((contDiff_psiDiff hε).differentiable (by simp) μ).hasDerivAt
    have hp_d : HasDerivAt p (deriv p μ) μ := by
      have hp_c : ContDiff ℝ 1 p := by
        fin_cases i <;> unfold p kernelTensorVec <;> dsimp only <;> fun_prop
      exact (hp_c.differentiable one_ne_zero μ).hasDerivAt
    have hgd : HasDerivAt g
        (((-(F * μ / (2 * κ)) * ex μ) * psiDiff ε μ + ex μ * deriv (psiDiff ε) μ) * p μ +
          (ex μ * psiDiff ε μ) * deriv p μ) μ :=
      (hex_d.mul hψ_d).mul hp_d
    rw [hgd.deriv]
    by_cases hμ : |μ| ≤ ε / 4
    · simp only [psiDiff_eq_zero hε hμ, deriv_psiDiff_eq_zero_of_le hε hμ, mul_zero, add_zero,
        zero_mul, abs_zero]
      positivity
    · push Not at hμ
      have hexp := hexp_decay μ hμ
      have hv := abs_kernelTensorVec_le_local (v := μ) (Real.abs_cos_le_one θ)
        (Real.abs_sin_le_one θ) i
      have hvd := deriv_kernelTensorVec_le (Real.cos θ) (Real.sin θ) (Real.abs_cos_le_one θ)
        (Real.abs_sin_le_one θ) i μ
      have hψ1 := psiDiff_le_one ε μ
      have hψ0 := psiDiff_nonneg ε μ
      have htri : |(((-(F * μ / (2 * κ)) * ex μ) * psiDiff ε μ +
            ex μ * deriv (psiDiff ε) μ) * p μ + (ex μ * psiDiff ε μ) * deriv p μ)| ≤
          ex μ * ((F * |μ| / (2 * κ_min)) * (2 * (1 + μ ^ 2)) +
            Mψ * (2 * (1 + μ ^ 2)) + 4 * (1 + μ ^ 2)) := by
        have h1 : |-(F * μ / (2 * κ))| ≤ F * |μ| / (2 * κ_min) := by
          rw [abs_neg, abs_div, abs_mul, abs_of_pos hF0, abs_of_pos (mul_pos two_pos hκp)]
          exact div_le_div_of_nonneg_left
            (by positivity) (by positivity) (by linarith [hκ1])
        have ha1 : |(-(F * μ / (2 * κ)) * ex μ) * psiDiff ε μ * p μ| ≤
            ex μ * ((F * |μ| / (2 * κ_min)) * (2 * (1 + μ ^ 2))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hψ0]
          have hex0 : 0 < ex μ := Real.exp_pos _
          have h12 := mul_le_mul (mul_le_mul_of_nonneg_right h1 hex0.le) hψ1 hψ0
            (by positivity)
          have h123 := mul_le_mul h12 hv (abs_nonneg _) (by positivity)
          linarith
        have ha2 : |ex μ * deriv (psiDiff ε) μ * p μ| ≤ ex μ * (Mψ * (2 * (1 + μ ^ 2))) := by
          have hex0 : 0 < ex μ := Real.exp_pos _
          rw [abs_mul, abs_mul, abs_of_pos hex0]
          have h12 := mul_le_mul (hMψ μ) hv (abs_nonneg _) hMψ0
          have := mul_le_mul_of_nonneg_left h12 hex0.le
          linarith only [this]
        have ha3 : |ex μ * psiDiff ε μ * deriv p μ| ≤ ex μ * (4 * (1 + μ ^ 2)) := by
          have hex0 : 0 < ex μ := Real.exp_pos _
          rw [abs_mul, abs_mul, abs_of_pos hex0, abs_of_nonneg hψ0]
          have h12 := mul_le_mul hψ1 hvd (abs_nonneg _) zero_le_one
          have := mul_le_mul_of_nonneg_left h12 hex0.le
          linarith only [this]
        have heq : (((-(F * μ / (2 * κ)) * ex μ) * psiDiff ε μ +
            ex μ * deriv (psiDiff ε) μ) * p μ + (ex μ * psiDiff ε μ) * deriv p μ) =
            ((-(F * μ / (2 * κ)) * ex μ) * psiDiff ε μ * p μ +
              ex μ * deriv (psiDiff ε) μ * p μ) + ex μ * psiDiff ε μ * deriv p μ := by ring
        rw [heq]
        have htr : |((-(F * μ / (2 * κ)) * ex μ) * psiDiff ε μ * p μ +
              ex μ * deriv (psiDiff ε) μ * p μ) + ex μ * psiDiff ε μ * deriv p μ| ≤
            |(-(F * μ / (2 * κ)) * ex μ) * psiDiff ε μ * p μ| +
              |ex μ * deriv (psiDiff ε) μ * p μ| + |ex μ * psiDiff ε μ * deriv p μ| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith only [htr, ha1, ha2, ha3]
      have hμ3 : |μ| * (1 + μ ^ 2) ≤ 2 * (1 + μ ^ 2 + μ ^ 4) := by
        have h1 : |μ| ≤ 1 + μ ^ 2 := by nlinarith [sq_nonneg (|μ| - 1), sq_abs μ]
        have h3 : |μ| * μ ^ 2 ≤ μ ^ 2 + μ ^ 4 := by
          have := mul_le_mul_of_nonneg_right h1 (sq_nonneg μ); linarith
        nlinarith [sq_nonneg μ]
      have hbr : (F * |μ| / (2 * κ_min)) * (2 * (1 + μ ^ 2)) +
          Mψ * (2 * (1 + μ ^ 2)) + 4 * (1 + μ ^ 2) ≤
          F * (2 * Mψ + 4 + 2 / κ_min) * (1 + μ ^ 2 + μ ^ 4) := by
        have h1 : (F * |μ| / (2 * κ_min)) * (2 * (1 + μ ^ 2)) =
            (F / κ_min) * (|μ| * (1 + μ ^ 2)) := by field_simp [hκmin.ne']
        have h1' : (F / κ_min) * (|μ| * (1 + μ ^ 2)) ≤ (F * (2 / κ_min)) * (1 + μ ^ 2 + μ ^ 4) := by
          have := mul_le_mul_of_nonneg_left hμ3 (show 0 ≤ F / κ_min by positivity)
          linarith [show (F / κ_min) * (2 * (1 + μ ^ 2 + μ ^ 4)) =
            (F * (2 / κ_min)) * (1 + μ ^ 2 + μ ^ 4) by ring]
        have h2 : (2 * Mψ + 4) * (1 + μ ^ 2) ≤ F * (2 * Mψ + 4) * (1 + μ ^ 2 + μ ^ 4) := by
          have ha : 1 + μ ^ 2 ≤ 1 + μ ^ 2 + μ ^ 4 := by linarith [pow_nonneg (sq_nonneg μ) 2]
          have hb : (2 * Mψ + 4) * (1 + μ ^ 2) ≤ (2 * Mψ + 4) * (1 + μ ^ 2 + μ ^ 4) :=
            mul_le_mul_of_nonneg_left ha (by positivity)
          have hc : (2 * Mψ + 4) * (1 + μ ^ 2 + μ ^ 4) ≤ F * ((2 * Mψ + 4) * (1 + μ ^ 2 + μ ^ 4)) :=
            le_mul_of_one_le_left (by positivity) hF
          linarith
        linarith
      have htot := htri.trans (mul_le_mul hexp hbr (by positivity) (by positivity))
      calc |(((-(F * μ / (2 * κ)) * ex μ) * psiDiff ε μ +
              ex μ * deriv (psiDiff ε) μ) * p μ + (ex μ * psiDiff ε μ) * deriv p μ)|
          ≤ E_exp * F * (2 * Mψ + 4 + 2 / κ_min) *
              ((1 + μ ^ 2 + μ ^ 4) * Real.exp (-a₀ * μ ^ 2)) * Real.exp (-a₀ * μ ^ 2) := by
            linarith
        _ ≤ E_exp * F * (2 * Mψ + 4 + 2 / κ_min) *
              (1 + 1 / a₀ + (2 / a₀) ^ 2) * Real.exp (-a₀ * μ ^ 2) := by
            have := hpoly2 μ; gcongr
        _ = C₁ * F * E_exp * Real.exp (-a₀ * μ ^ 2) := by dsimp only [C₁]; ring
  have hg'_int : Integrable (deriv g) :=
    ((integrable_exp_neg_mul_sq ha₀).const_mul (C₁ * F * E_exp)).mono'
      (hg_diff.continuous_deriv le_rfl).aestronglyMeasurable
      (.of_forall fun μ => by rw [Real.norm_eq_abs]; exact hg'_pt μ)
  have hg'_L1 : ∫ μ : ℝ, |deriv g μ| ≤ C₁ * F * E_exp * I₀ := by
    calc ∫ μ : ℝ, |deriv g μ| ≤ ∫ μ : ℝ, C₁ * F * E_exp * Real.exp (-a₀ * μ ^ 2) :=
          integral_mono hg'_int.abs ((integrable_exp_neg_mul_sq ha₀).const_mul _) hg'_pt
      _ = C₁ * F * E_exp * I₀ := by rw [integral_const_mul, integral_gaussian a₀]
  exact ⟨hg_diff, hg_bd, hg_int, hg_L1, hg'_int, hg'_L1⟩

/-- **Uniform exponentially small `μ`-integral bound on `psiDiff ε = 1 - psiCut ε ^ 2`**:
combines the `L¹` bound for `|ξ| ≤ F` with `vdc_quad_phase_le` for `|ξ| > F`. -/
theorem norm_cutMuIntegral_diff_le {κ_min κ_max ε : ℝ} (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max)
    (hε : 0 < ε) :
    ∃ C_mu > 0, ∀ (F a₁ a₂ b ξ e₁ e₂ : ℝ), 1 ≤ F →
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ (i : Fin 6) (θ : ℝ),
        ‖cutMuIntegral F a₁ a₂ b ξ e₁ e₂ (psiDiff ε) i θ‖ ≤
          C_mu * (F / ‖zParam F ξ‖) * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (4 * κ_max * ‖zParam F ξ‖ ^ 2)) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_deriv_psiDiff_bound hε
  set a₀ : ℝ := 1 / (16 * κ_max)
  have ha₀ : 0 < a₀ := by positivity
  set I₀ : ℝ := Real.sqrt (Real.pi / a₀)
  have hI₀ : 0 < I₀ := by positivity
  set C₀ : ℝ := 2 * (1 + 1 / a₀)
  set C₁ : ℝ := (2 * Mψ + 4 + 2 / κ_min) * (1 + 1 / a₀ + (2 / a₀) ^ 2)
  set C_mu : ℝ := Real.sqrt (Real.pi / κ_min) *
      max (Real.sqrt 2 * C₀ * I₀) (Real.sqrt (4 * Real.sqrt 2 * κ_max) * (4 * C₀ + C₁ * I₀))
  have hCmu : 0 < C_mu := by
    have h1 : 0 < Real.sqrt 2 * C₀ * I₀ := by positivity
    exact mul_pos (by positivity) (lt_max_of_lt_left h1)
  refine ⟨C_mu, hCmu, fun F a₁ a₂ b ξ e₁ e₂ hF hbend i θ => ?_⟩
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  set z := zParam F ξ
  have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
  have hz : z ≠ 0 := zParam_ne_zero hF0 ξ
  have hz_pos : 0 < ‖z‖ := norm_zParam_pos hF0 ξ
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκp.ne'
  -- Factor `cutMuIntegral` into prefactor × oscillatory integral `∫ g(μ) e^{i(a μ² + b μ)}`
  set pref : ℂ := ((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) *
      Complex.exp (-((q : ℂ) ^ 2) / (4 * z * (κ : ℂ)))
  set g : ℝ → ℝ := fun μ =>
    Real.exp (-F * μ ^ 2 / (4 * κ)) * psiDiff ε μ *
      kernelTensorVec μ (Real.cos θ) (Real.sin θ) i
  set a_ph : ℝ := -(ξ / (4 * κ))
  set b_ph : ℝ := -(q / (2 * κ))
  have hsplit : cutMuIntegral F a₁ a₂ b ξ e₁ e₂ (psiDiff ε) i θ =
      pref * ∫ μ : ℝ, (g μ : ℂ) *
        Complex.exp (Complex.I * ((a_ph * μ ^ 2 + b_ph * μ : ℝ) : ℂ)) := by
    unfold cutMuIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    unfold parabolicGaussFactor
    have hexp_eq : ((Real.exp (-F * μ ^ 2 / (2 * κ)) : ℝ) : ℂ) *
        Complex.exp ((Complex.I * (q : ℂ) - z * (μ : ℂ)) ^ 2 / (4 * z * (κ : ℂ))) =
        Complex.exp (-((q : ℂ) ^ 2) / (4 * z * (κ : ℂ))) *
          ((Real.exp (-F * μ ^ 2 / (4 * κ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((-(ξ / (4 * κ)) * μ ^ 2 + -(q / (2 * κ)) * μ : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1
      have h4zκ : (4 : ℂ) * z * (κ : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hz) hκc
      have h2κ : (2 : ℂ) * (κ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hκc
      have h4κ : (4 : ℂ) * (κ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hκc
      have hz_eq : z = (F : ℂ) - (ξ : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [z, zParam]
      push_cast
      field_simp [h4zκ, h2κ, h4κ, hz, hκc]
      rw [hz_eq]
      ring_nf
      simp only [Complex.I_sq]
      ring
    change ((Real.exp (-F * μ ^ 2 / (2 * κ)) * psiDiff ε μ *
        kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
      (((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp ((Complex.I * (q : ℂ) - z * (μ : ℂ)) ^ 2 / (4 * z * (κ : ℂ)))) =
      (((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (-((q : ℂ) ^ 2) / (4 * z * (κ : ℂ)))) *
      (((Real.exp (-F * μ ^ 2 / (4 * κ)) * psiDiff ε μ *
          kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(ξ / (4 * κ)) * μ ^ 2 + -(q / (2 * κ)) * μ : ℝ) : ℂ)))
    calc ((Real.exp (-F * μ ^ 2 / (2 * κ)) * psiDiff ε μ *
            kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
          (((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) *
            Complex.exp ((Complex.I * (q : ℂ) - z * (μ : ℂ)) ^ 2 / (4 * z * (κ : ℂ))))
        = (((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) *
            ((psiDiff ε μ * kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ)) *
          (((Real.exp (-F * μ ^ 2 / (2 * κ)) : ℝ) : ℂ) *
            Complex.exp ((Complex.I * (q : ℂ) - z * (μ : ℂ)) ^ 2 / (4 * z * (κ : ℂ)))) := by
          push_cast; ring
      _ = _ := by rw [hexp_eq]; push_cast; ring
  have hpref_norm : ‖pref‖ ≤ Real.sqrt (Real.pi / (κ_min * ‖z‖)) *
      Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2)) := by
    have h0 := norm_exp_mul_parabolicGaussFactor hF0 hκp ξ q 0
    have h0' : pref = ((Real.exp (-F * 0 ^ 2 / (2 * κ)) : ℝ) : ℂ) *
        parabolicGaussFactor F κ ξ q 0 := by
      unfold parabolicGaussFactor
      simp only [pref, zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero,
        Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero, mul_pow, Complex.I_sq]
      congr 2; ring
    rw [h0', h0]
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, mul_one]
    refine mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le
      (by positivity) (mul_le_mul_of_nonneg_right (hbend θ).1 hz_pos.le)))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.sqrt_nonneg _)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [(hbend θ).2, sq_pos_of_pos hz_pos])
  -- Bounds on `g` and `deriv g` via `cutMuDiff_g_bounds`
  set E_exp : ℝ := Real.exp (-(F * ε ^ 2) / (128 * κ_max))
  have hE_pos : 0 < E_exp := Real.exp_pos _
  have ⟨hg_diff, hg_bd, hg_int, hg_L1, hg'_int, hg'_L1⟩ :
      ContDiff ℝ 1 g ∧ (∀ μ, |g μ| ≤ C₀ * E_exp) ∧ Integrable g ∧
        (∫ μ : ℝ, |g μ| ≤ C₀ * E_exp * I₀) ∧ Integrable (deriv g) ∧
        (∫ μ : ℝ, |deriv g μ| ≤ C₁ * F * E_exp * I₀) :=
    cutMuDiff_g_bounds hκmin hκle hε hMψ0 hMψ hF (hbend θ).1 (hbend θ).2 i
  rw [hsplit, norm_mul]
  have hsqrt_split : Real.sqrt (Real.pi / (κ_min * ‖z‖)) =
      Real.sqrt (Real.pi / κ_min) * (1 / Real.sqrt ‖z‖) := by
    rw [show Real.pi / (κ_min * ‖z‖) = (Real.pi / κ_min) * (1 / ‖z‖) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
  by_cases hξ : |ξ| ≤ F
  · -- Case 1: `|ξ| ≤ F` => `‖z‖ ≤ √2 F`, direct `L¹` bound
    have hz_le : ‖z‖ ≤ Real.sqrt 2 * F := by
      have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * F) ^ 2 := by
        rw [norm_sq_zParam, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hξ2 : ξ ^ 2 ≤ F ^ 2 := by
          rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
        linarith only [hξ2]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hz_pos.le, Real.sqrt_sq (by positivity)] at hrt
    have hsqrt_z : 1 / Real.sqrt ‖z‖ ≤ Real.sqrt 2 * F / ‖z‖ := by
      have hz1 : 1 ≤ Real.sqrt ‖z‖ := Real.one_le_sqrt.2 (hF.trans (le_norm_zParam hF0 ξ))
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hz_pos) hz_pos, one_mul]
      calc ‖z‖ ≤ Real.sqrt 2 * F := hz_le
        _ = Real.sqrt 2 * F * 1 := (mul_one _).symm
        _ ≤ Real.sqrt 2 * F * Real.sqrt ‖z‖ := mul_le_mul_of_nonneg_left hz1 (by positivity)
    have hint_bd : ‖∫ μ : ℝ, (g μ : ℂ) *
        Complex.exp (Complex.I * ((a_ph * μ ^ 2 + b_ph * μ : ℝ) : ℂ))‖ ≤ C₀ * E_exp * I₀ := by
      calc _ ≤ ∫ μ : ℝ, ‖(g μ : ℂ) *
              Complex.exp (Complex.I * ((a_ph * μ ^ 2 + b_ph * μ : ℝ) : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ μ : ℝ, |g μ| := integral_congr_ae (.of_forall fun μ => by
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
              Complex.norm_exp_ofReal_mul_I, mul_one])
        _ ≤ C₀ * E_exp * I₀ := hg_L1
    calc ‖pref‖ * ‖∫ μ : ℝ, (g μ : ℂ) *
            Complex.exp (Complex.I * ((a_ph * μ ^ 2 + b_ph * μ : ℝ) : ℂ))‖
        ≤ (Real.sqrt (Real.pi / κ_min) * (1 / Real.sqrt ‖z‖) *
            Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2))) * (C₀ * E_exp * I₀) := by
          rw [← hsqrt_split]; exact mul_le_mul hpref_norm hint_bd (norm_nonneg _) (by positivity)
      _ ≤ (Real.sqrt (Real.pi / κ_min) * (Real.sqrt 2 * F / ‖z‖) *
            Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2))) * (C₀ * E_exp * I₀) := by gcongr
      _ = (Real.sqrt (Real.pi / κ_min) * (Real.sqrt 2 * C₀ * I₀)) * (F / ‖z‖) * E_exp *
            Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2)) := by ring
      _ ≤ C_mu * (F / ‖z‖) * E_exp * Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2)) := by
          have : Real.sqrt (Real.pi / κ_min) * (Real.sqrt 2 * C₀ * I₀) ≤ C_mu :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
          gcongr
  · -- Case 2: `|ξ| > F` => `|a_ph| ≥ ‖z‖ / (4 √2 κ_max)`, Van der Corput `k = 2`!
    push Not at hξ
    have hξ0 : ξ ≠ 0 := by intro h; rw [h, abs_zero] at hξ; linarith only [hF0, hξ]
    have ha_ne : a_ph ≠ 0 := by
      dsimp only [a_ph]; exact neg_ne_zero.2 (div_ne_zero hξ0 (by positivity))
    have hz_le : ‖z‖ ≤ Real.sqrt 2 * |ξ| := by
      have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * |ξ|) ^ 2 := by
        rw [norm_sq_zParam, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
        have hFξ : F ^ 2 ≤ ξ ^ 2 := by rw [← sq_abs ξ]; exact pow_le_pow_left₀ hF0.le hξ.le 2
        linarith only [hFξ]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hz_pos.le, Real.sqrt_sq (by positivity)] at hrt
    have ha_ge : ‖z‖ / (4 * Real.sqrt 2 * κ_max) ≤ |a_ph| := by
      dsimp only [a_ph]
      rw [abs_neg, abs_div, abs_of_pos (mul_pos (by norm_num) hκp)]
      calc ‖z‖ / (4 * Real.sqrt 2 * κ_max)
          ≤ (Real.sqrt 2 * |ξ|) / (4 * Real.sqrt 2 * κ_max) :=
            div_le_div_of_nonneg_right hz_le (by positivity)
        _ = |ξ| / (4 * κ_max) := by field_simp [(Real.sqrt_pos.2 two_pos).ne']
        _ ≤ |ξ| / (4 * κ) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (by linarith only [(hbend θ).2])
    have hvdc := vdc_quad_phase_le (b := b_ph) ha_ne (by positivity : 0 ≤ C₀ * E_exp)
      hg_diff hg_bd hg_int hg'_int
    have hinv_a : 1 / Real.sqrt |a_ph| ≤ Real.sqrt (4 * Real.sqrt 2 * κ_max) / Real.sqrt ‖z‖ := by
      have hs : Real.sqrt (‖z‖ / (4 * Real.sqrt 2 * κ_max)) ≤ Real.sqrt |a_ph| :=
        Real.sqrt_le_sqrt ha_ge
      rw [Real.sqrt_div hz_pos.le] at hs
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 (abs_pos.2 ha_ne)) (Real.sqrt_pos.2 hz_pos), one_mul]
      have h2 : Real.sqrt ‖z‖ / Real.sqrt (4 * Real.sqrt 2 * κ_max) *
          Real.sqrt (4 * Real.sqrt 2 * κ_max) = Real.sqrt ‖z‖ :=
        div_mul_cancel₀ _ (Real.sqrt_pos.2 (by positivity)).ne'
      have hmul := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (4 * Real.sqrt 2 * κ_max))
      rw [h2, mul_comm (Real.sqrt |a_ph|)] at hmul
      exact hmul
    have hnum_le : 4 * (C₀ * E_exp) + ∫ μ : ℝ, |deriv g μ| ≤ (4 * C₀ + C₁ * I₀) * F * E_exp := by
      have h4 : 4 * (C₀ * E_exp) ≤ 4 * C₀ * F * E_exp := by
        have hle : 4 * C₀ * E_exp ≤ F * (4 * C₀ * E_exp) := le_mul_of_one_le_left (by positivity) hF
        linarith only [hle]
      linarith only [h4, hg'_L1]
    have hint_bd : ‖∫ μ : ℝ, (g μ : ℂ) *
        Complex.exp (Complex.I * ((a_ph * μ ^ 2 + b_ph * μ : ℝ) : ℂ))‖ ≤
        Real.sqrt (4 * Real.sqrt 2 * κ_max) * (4 * C₀ + C₁ * I₀) * F * E_exp / Real.sqrt ‖z‖ := by
      calc _ ≤ (4 * (C₀ * E_exp) + ∫ μ : ℝ, |deriv g μ|) / Real.sqrt |a_ph| := hvdc
        _ ≤ ((4 * C₀ + C₁ * I₀) * F * E_exp) * (1 / Real.sqrt |a_ph|) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
        _ ≤ ((4 * C₀ + C₁ * I₀) * F * E_exp) *
              (Real.sqrt (4 * Real.sqrt 2 * κ_max) / Real.sqrt ‖z‖) :=
            mul_le_mul_of_nonneg_left hinv_a (by positivity)
        _ = _ := by ring
    have hsqz : (1 / Real.sqrt ‖z‖) * (1 / Real.sqrt ‖z‖) = 1 / ‖z‖ := by
      rw [← mul_div_mul_comm, one_mul, Real.mul_self_sqrt hz_pos.le]
    calc ‖pref‖ * ‖∫ μ : ℝ, (g μ : ℂ) *
            Complex.exp (Complex.I * ((a_ph * μ ^ 2 + b_ph * μ : ℝ) : ℂ))‖
        ≤ (Real.sqrt (Real.pi / κ_min) * (1 / Real.sqrt ‖z‖) *
            Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2))) *
          (Real.sqrt (4 * Real.sqrt 2 * κ_max) * (4 * C₀ + C₁ * I₀) * F * E_exp /
            Real.sqrt ‖z‖) := by
          rw [← hsqrt_split]; exact mul_le_mul hpref_norm hint_bd (norm_nonneg _) (by positivity)
      _ = (Real.sqrt (Real.pi / κ_min) *
            (Real.sqrt (4 * Real.sqrt 2 * κ_max) * (4 * C₀ + C₁ * I₀))) *
          ((1 / Real.sqrt ‖z‖) * (1 / Real.sqrt ‖z‖)) * F * E_exp *
          Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2)) := by ring
      _ = (Real.sqrt (Real.pi / κ_min) *
            (Real.sqrt (4 * Real.sqrt 2 * κ_max) * (4 * C₀ + C₁ * I₀))) *
          (F / ‖z‖) * E_exp * Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2)) := by
          rw [hsqz]; ring
      _ ≤ C_mu * (F / ‖z‖) * E_exp * Real.exp (-(F * q ^ 2) / (4 * κ_max * ‖z‖ ^ 2)) := by
          have : Real.sqrt (Real.pi / κ_min) *
              (Real.sqrt (4 * Real.sqrt 2 * κ_max) * (4 * C₀ + C₁ * I₀)) ≤ C_mu :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)
          gcongr

private lemma norm_rayVec_le_local {F κ_max a₁ a₂ b ξ e₁ e₂ θ : ℝ} (hF : 1 ≤ F)
    (hκmax : 0 < κ_max)
    (hκ : 0 ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (j : Fin 6) :
    ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ j‖ ≤
      (2 + 2 * κ_max) * (1 + ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2) := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  set t : ℝ := (e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖
  set κ : ℝ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have hz_pos : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF0 ξ
  have hzF : 1 ≤ ‖zParam F ξ‖ := hF.trans (le_norm_zParam hF0 ξ)
  have hq : ‖(((e₁ * Real.cos θ + e₂ * Real.sin θ : ℝ) : ℂ)) / zParam F ξ‖ = |t| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz_pos]
  have hs2 : Real.sqrt 2 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  have ht1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  fin_cases j <;> unfold rayVec <;> dsimp only
  · calc ‖-(((((e₁ * Real.cos θ + e₂ * Real.sin θ : ℝ) : ℂ)) / zParam F ξ) ^ 2) +
            2 * (κ : ℂ) / zParam F ξ‖
        ≤ ‖-(((((e₁ * Real.cos θ + e₂ * Real.sin θ : ℝ) : ℂ)) / zParam F ξ) ^ 2)‖ +
            ‖2 * (κ : ℂ) / zParam F ξ‖ := norm_add_le _ _
      _ = t ^ 2 + 2 * κ / ‖zParam F ξ‖ := by
          rw [norm_neg, norm_pow, hq, sq_abs, norm_div, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg hκ.1]
      _ ≤ t ^ 2 + 2 * κ_max := by
          have : κ / ‖zParam F ξ‖ ≤ κ_max :=
            (div_le_self hκ.1 hzF).trans hκ.2
          rw [mul_div_assoc]; linarith
      _ ≤ (2 + 2 * κ_max) * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
  · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
    nlinarith [sq_nonneg t]
  · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hs2' : Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
    nlinarith [sq_nonneg t]
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, norm_mul, Complex.norm_I, one_mul, hq]
    have hc := Real.abs_cos_le_one θ
    have : Real.sqrt 2 * |Real.cos θ| * |t| ≤ 2 * |t| := by
      have h1 : Real.sqrt 2 * |Real.cos θ| ≤ 2 := by
        nlinarith [Real.sqrt_nonneg 2, abs_nonneg (Real.cos θ)]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
    nlinarith [sq_nonneg t]
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, norm_mul, Complex.norm_I, one_mul, hq]
    have hs := Real.abs_sin_le_one θ
    have : Real.sqrt 2 * |Real.sin θ| * |t| ≤ 2 * |t| := by
      have h1 : Real.sqrt 2 * |Real.sin θ| ≤ 2 := by
        nlinarith [Real.sqrt_nonneg 2, abs_nonneg (Real.sin θ)]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
    nlinarith [sq_nonneg t]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hc := Real.abs_cos_le_one θ; have hs := Real.abs_sin_le_one θ
    have h1 : |Real.cos θ| * |Real.sin θ| ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
    nlinarith [sq_nonneg t, Real.sqrt_nonneg 2]

/-- **Exponentially small matrix difference `M_froz - M_cut` (`F`-uniform prefactor)**:
for every `F ≥ 1` and admissible bend,
`‖M_{1 - ψ²}(ξ, e)_{ij}‖ ≤ C_diff F exp(-F ε² / (128 κ_max)) / √(F² + ξ² + e₁² + e₂²)`. -/
theorem scatCutDiff_mat_le {κ_min κ_max ε : ℝ} (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max)
    (hε : 0 < ε) :
    ∃ C_diff > 0, ∀ (F a₁ a₂ b ξ e₁ e₂ : ℝ), 1 ≤ F →
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ i j : Fin 6,
        ‖scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (psiDiff ε) ξ e₁ e₂ i j‖ ≤
          C_diff * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) /
            Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  obtain ⟨C_mu, hCmu, hmu⟩ := norm_cutMuIntegral_diff_le hκmin hκle hε
  set a_th : ℝ := 1 / (8 * κ_max)
  have ha_th : 0 < a_th := by positivity
  set C_χ : ℝ := Real.exp (1 / (2 * κ_min)) / κ_min
  set C_v : ℝ := (2 + 2 * κ_max) * (1 + 1 / a_th)
  set C_int : ℝ := 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a_th)
  set C_diff : ℝ := C_χ * C_mu * C_v * C_int
  refine ⟨C_diff, by positivity, fun F a₁ a₂ b ξ e₁ e₂ hF hbend i j => ?_⟩
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  unfold scatCutMatSym
  have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ‖((chiMoment F (chiScaleRadius F) (chiScale F)
            (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
          cutMuIntegral F a₁ a₂ b ξ e₁ e₂ (psiDiff ε) i θ *
          rayVec F a₁ a₂ b ξ e₁ e₂ θ j‖ ≤
        (C_χ * C_mu * C_v * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max))) *
          ((1 / ‖zParam F ξ‖) *
            Real.exp (-a_th * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2)) := by
    intro θ _
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    set t := (e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖
    have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
    obtain ⟨hchi_lo, hchi_hi⟩ := chiMoment_chiScale_bounds hF0 hκmin (hbend θ).1
    have hchi_div : |chiMoment F (chiScaleRadius F) (chiScale F) κ / (2 * κ)| ≤ C_χ := by
      rw [abs_of_nonneg (by positivity)]
      calc chiMoment F (chiScaleRadius F) (chiScale F) κ / (2 * κ)
          ≤ (2 * Real.exp (1 / (2 * κ_min))) / (2 * κ_min) :=
            div_le_div₀ (by positivity) hchi_hi (by positivity) (by linarith [(hbend θ).1])
        _ = C_χ := by dsimp only [C_χ]; field_simp [hκmin.ne']
    have hmu_bd := hmu F a₁ a₂ b ξ e₁ e₂ hF hbend i θ
    have hrv_bd := norm_rayVec_le_local (ξ := ξ) (e₁ := e₁) (e₂ := e₂)
      hF hκmax ⟨hκp.le, (hbend θ).2⟩ j
    have hexp_le : Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (4 * κ_max * ‖zParam F ξ‖ ^ 2)) ≤
        Real.exp (-a_th * t ^ 2) * Real.exp (-a_th * t ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hrew : -(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (4 * κ_max * ‖zParam F ξ‖ ^ 2) = -(F / (4 * κ_max)) * t ^ 2 := by
        dsimp only [t]; field_simp [(norm_zParam_pos hF0 ξ).ne', hκmax.ne']
      rw [hrew]
      have h2a : 2 * a_th ≤ F / (4 * κ_max) := by
        dsimp only [a_th]
        have : 2 * (1 / (8 * κ_max)) = 1 / (4 * κ_max) := by ring
        rw [this]; exact div_le_div_of_nonneg_right hF (by positivity)
      nlinarith [sq_nonneg t]
    have hpoly : (1 + t ^ 2) * Real.exp (-a_th * t ^ 2) ≤ 1 + 1 / a_th := by
      have he1 : Real.exp (-a_th * t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
      have hp := pow_le_exp_mul_local 1 ha_th (sq_nonneg t)
      simp only [pow_one, Nat.cast_one] at hp
      have hinv : Real.exp (a_th * t ^ 2) * Real.exp (-a_th * t ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      have ht2 : t ^ 2 * Real.exp (-a_th * t ^ 2) ≤ 1 / a_th := by
        calc t ^ 2 * Real.exp (-a_th * t ^ 2)
            ≤ (1 / a_th * Real.exp (a_th * t ^ 2)) * Real.exp (-a_th * t ^ 2) :=
              mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
          _ = 1 / a_th := by rw [mul_assoc, hinv, mul_one]
      nlinarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h12 := mul_le_mul hchi_div hmu_bd (norm_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 hrv_bd (norm_nonneg _) (by positivity)
    have hstep : C_χ * (C_mu * (F / ‖zParam F ξ‖) * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (4 * κ_max * ‖zParam F ξ‖ ^ 2))) *
        ((2 + 2 * κ_max) * (1 + t ^ 2)) ≤
        C_χ * (C_mu * (F / ‖zParam F ξ‖) * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) *
          (Real.exp (-a_th * t ^ 2) * Real.exp (-a_th * t ^ 2))) *
        ((2 + 2 * κ_max) * (1 + t ^ 2)) := by gcongr
    calc _ ≤ C_χ * C_mu * (2 + 2 * κ_max) * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) *
            ((1 + t ^ 2) * Real.exp (-a_th * t ^ 2)) *
            ((1 / ‖zParam F ξ‖) * Real.exp (-a_th * t ^ 2)) :=
            (h123.trans hstep).trans_eq (by ring)
      _ ≤ C_χ * C_mu * (2 + 2 * κ_max) * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) *
            (1 + 1 / a_th) * ((1 / ‖zParam F ξ‖) * Real.exp (-a_th * t ^ 2)) := by gcongr
      _ = _ := by dsimp only [C_v]; ring
  have hnorm_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((chiMoment F (chiScaleRadius F) (chiScale F)
            (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
        cutMuIntegral F a₁ a₂ b ξ e₁ e₂ (psiDiff ε) i θ *
        rayVec F a₁ a₂ b ξ e₁ e₂ θ j‖ ≤
      (C_χ * C_mu * C_v * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max))) *
        ((1 / ‖zParam F ξ‖) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-a_th * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity), ← integral_const_mul, ← integral_const_mul]
    have hdom_int : IntegrableOn (fun θ : ℝ =>
        (C_χ * C_mu * C_v * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max))) *
          ((1 / ‖zParam F ξ‖) *
            Real.exp (-a_th * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2)))
        (Ioc 0 (2 * Real.pi)) volume :=
      (by fun_prop : Continuous fun θ : ℝ => _).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    refine (norm_integral_le_integral_norm _).trans ?_
    by_cases hint : IntegrableOn (fun θ : ℝ =>
        ‖((chiMoment F (chiScaleRadius F) (chiScale F)
              (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
          cutMuIntegral F a₁ a₂ b ξ e₁ e₂ (psiDiff ε) i θ *
          rayVec F a₁ a₂ b ξ e₁ e₂ θ j‖) (Ioc 0 (2 * Real.pi)) volume
    · exact setIntegral_mono_on hint hdom_int measurableSet_Ioc hpt
    · rw [integral_undef hint]
      exact setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
  have hth := integral_theta_exp_neg_sq_local ha_th F ξ e₁ e₂ hF0
  calc _ ≤ (C_χ * C_mu * C_v * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max))) *
          (C_int / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left hth (by positivity))
    _ = C_diff * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) /
          Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by dsimp only [C_diff]; ring

/-- Operator norm bound on the difference `M_froz - M_cut` in `normSq6`. -/
theorem scatCutDiff_op_le {κ_min κ_max ε : ℝ} (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max)
    (hε : 0 < ε) :
    ∃ C_op > 0, ∀ (F a₁ a₂ b ξ e₁ e₂ : ℝ), 1 ≤ F →
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        Real.sqrt (normSq6 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (psiDiff ε)
            ξ e₁ e₂ u)) ≤
          (C_op * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) /
            Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) * Real.sqrt (normSq6 u) := by
  obtain ⟨C_diff, hCd, hmat⟩ := scatCutDiff_mat_le hκmin hκle hε
  refine ⟨6 * C_diff, by positivity, fun F a₁ a₂ b ξ e₁ e₂ hF hbend u => ?_⟩
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  set B : ℝ := C_diff * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) / R
  have hB0 : 0 ≤ B := by positivity
  have hcomp : ∀ i : Fin 6,
      ‖scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (psiDiff ε) ξ e₁ e₂ u i‖ ≤
        Real.sqrt 6 * B * Real.sqrt (normSq6 u) := by
    intro i
    unfold scatCutOpSym
    have hcs : ‖∑ j : Fin 6, scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (psiDiff ε)
        ξ e₁ e₂ i j * u j‖ ≤
        Real.sqrt (normSq6 (fun j => starRingEnd ℂ (scatCutMatSym F a₁ a₂ b (chiScaleRadius F)
          (chiScale F) (psiDiff ε) ξ e₁ e₂ i j))) * Real.sqrt (normSq6 u) := by
      have heq : (∑ j : Fin 6, scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (psiDiff ε)
          ξ e₁ e₂ i j * u j) =
          inner6 (fun j => starRingEnd ℂ (scatCutMatSym F a₁ a₂ b (chiScaleRadius F)
            (chiScale F) (psiDiff ε) ξ e₁ e₂ i j)) u := by
        unfold inner6; simp
      rw [heq]; exact norm_inner6_le _ u
    have hrow : Real.sqrt (normSq6 (fun j => starRingEnd ℂ (scatCutMatSym F a₁ a₂ b
        (chiScaleRadius F) (chiScale F) (psiDiff ε) ξ e₁ e₂ i j))) ≤ Real.sqrt 6 * B := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      unfold normSq6
      simp only [Complex.norm_conj]
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (hmat F a₁ a₂ b ξ e₁ e₂ hF hbend i 0) 2
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hmat F a₁ a₂ b ξ e₁ e₂ hF hbend i 1) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hmat F a₁ a₂ b ξ e₁ e₂ hF hbend i 2) 2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (hmat F a₁ a₂ b ξ e₁ e₂ hF hbend i 3) 2
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (hmat F a₁ a₂ b ξ e₁ e₂ hF hbend i 4) 2
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (hmat F a₁ a₂ b ξ e₁ e₂ hF hbend i 5) 2
      linarith
    exact hcs.trans (mul_le_mul_of_nonneg_right hrow (Real.sqrt_nonneg _))
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (normSq6_nonneg u)]
  unfold normSq6
  have hsq : ∀ i : Fin 6,
      ‖scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (psiDiff ε) ξ e₁ e₂ u i‖ ^ 2 ≤
        6 * B ^ 2 * normSq6 u := fun i => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (normSq6_nonneg u)] at h1
    exact h1
  have htot := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (hsq 0) (hsq 1)) (hsq 2)) (hsq 3)) (hsq 4)) (hsq 5)
  have hB6 : (6 * C_diff * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) / R) ^ 2 =
      36 * B ^ 2 := by dsimp only [B]; ring
  rw [hB6]
  unfold normSq6 at htot
  linarith only [htot]

/-- Full ψ-cut elliptic symbol operator `M_{ψ²}(ζ) + a_G(ζ)` at `(chiScaleRadius F, chiScale F)`. -/
def scatCutFullOpSym (F a₁ a₂ b ε ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun i =>
    scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2) ξ e₁ e₂ u i +
      scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ u i

/-- **Order `-1` Coercivity of the ψ-Cut Full Symbol `M_{ψ²} + a_G`** for `F ≥ F₀(κ_min, κ_max, ε)`:
combines `ScatSymbolPolyCoercive3D` (`c₀ / F^24`) with `scatCutDiff_op_le` via reverse triangle. -/
theorem cutFullOpSym_lower_bound {κ_min κ_max ε : ℝ} (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max)
    (hε : 0 < ε) :
    ∃ F₀ : ℝ, max 1 (12 * κ_max) ≤ F₀ ∧
      ∃ c_cut > 0, ∀ (F : ℝ), F₀ ≤ F →
        ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
          (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
          ∀ u : Fin 6 → ℂ,
            ((c_cut / F ^ 24) / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u ≤
              normSq6 (scatCutFullOpSym F a₁ a₂ b ε ξ e₁ e₂ u) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  obtain ⟨c₀, hc₀, hpoly⟩ := scattering_tensor_symbol_poly_coercive hκmin hκle
  obtain ⟨C_op, hCop, hdiff⟩ := scatCutDiff_op_le hκmin hκle hε
  set w_lo : ℝ := min (2 * Real.pi / κ_max) 1
  have hwlo : 0 < w_lo := lt_min (by positivity) one_pos
  set c₁ : ℝ := w_lo * c₀
  have hc₁ : 0 < c₁ := by positivity
  set α : ℝ := ε ^ 2 / (256 * κ_max)
  have hα : 0 < α := by positivity
  set P₂₅ : ℝ := ((25 : ℝ) / α) ^ 25
  set F₀ : ℝ := max (max 1 (12 * κ_max)) ((2 * C_op * P₂₅ / c₁ + 1) / α)
  refine ⟨F₀, le_max_left _ _, c₁ / 2, by positivity, fun F hF a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  have hF1 : 1 ≤ F := ((le_max_left 1 (12 * κ_max)).trans (le_max_left _ _)).trans hF
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF1
  have hS0 : 0 < chiScaleRadius F := chiScaleRadius_pos hF0
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  -- Step 1: Uncut Hermitian symbol lower bound `(c₁ / F^24 / R) * √(normSq6 u) ≤ √(normSq6 …)`
  have hw_cont : Continuous (fun θ : ℝ => scatChiWeight F (chiScaleRadius F) (chiScale F)
      (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
    have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
      unfold bendForm; fun_prop
    have h2ne : ∀ p : ℝ × ℝ, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) ≠ 0 :=
      fun p => mul_ne_zero two_ne_zero (lt_of_lt_of_le hκmin (hbend p.1).1).ne'
    have hjoint : Continuous (Function.uncurry fun θ s : ℝ =>
        (chiScale F s) ^ 2 *
          Real.exp (F * s ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))) :=
      (((continuous_chiScale F).comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_snd.pow 2)).div
          (continuous_const.mul (hbc.comp continuous_fst)) h2ne))
    have hchi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hjoint (-chiScaleRadius F) (chiScaleRadius F)
    have hrew : (fun θ : ℝ => scatChiWeight F (chiScaleRadius F) (chiScale F)
        (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) =
        fun θ : ℝ => (Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
          chiMoment F (chiScaleRadius F) (chiScale F)
            (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
      ext θ; exact scatChiWeight_eq_chiMoment _ _ _ _
    rw [hrew]
    exact (continuous_const.div hbc fun θ => (lt_of_lt_of_le hκmin (hbend θ).1).ne').mul hchi
  have hquad_lo : (c₁ / F ^ 24) / R * normSq6 u ≤
      scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F (chiScaleRadius F) (chiScale F)) u +
        gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
    have hbase := hpoly hF1 a₁ a₂ b ξ e₁ e₂ hbend u
    have hW := scatNormalQuadWeighted_bounds (F := F) (a₁ := a₁) (a₂ := a₂) (b := b)
      (ξ := ξ) (e₁ := e₁) (e₂ := e₂)
      (w_min := 2 * Real.pi / κ_max) (w_max := (2 * Real.pi / κ_min) * Real.exp (1 / (2 * κ_min)))
      hF0 hκmin hbend hw_cont
      (fun κ hκ1 hκ2 => scatChiWeight_chiScale_bounds hF0 hκmin hκ1 hκ2) u
    have hQ_nn : 0 ≤ scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u := by
      unfold scatNormalQuad
      exact intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
    have hG_nn : 0 ≤ gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
      unfold gaugePenalty normSq3; positivity
    have h1 : w_lo * (scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u + gaugePenalty F a₁ a₂ b ξ e₁ e₂ u) ≤
        scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂
          (scatChiWeight F (chiScaleRadius F) (chiScale F)) u +
          gaugePenalty F a₁ a₂ b ξ e₁ e₂ u := by
      have hw1 : w_lo ≤ 2 * Real.pi / κ_max := min_le_left _ _
      have hw2 : w_lo ≤ 1 := min_le_right _ _
      nlinarith [hW.1]
    have h2 := mul_le_mul_of_nonneg_left hbase hwlo.le
    calc (c₁ / F ^ 24) / R * normSq6 u
        = w_lo * ((c₀ / F ^ 24) / R * normSq6 u) := by dsimp only [c₁]; ring
      _ ≤ _ := h2.trans h1
  have hfull_lo : ((c₁ / F ^ 24) / R) * Real.sqrt (normSq6 u) ≤
      Real.sqrt (normSq6 (scatFullOpSym F a₁ a₂ b ξ e₁ e₂
        (scatChiWeight F (chiScaleRadius F) (chiScale F)) u)) := by
    by_cases hu0 : normSq6 u = 0
    · rw [hu0, Real.sqrt_zero, mul_zero]; exact Real.sqrt_nonneg _
    · have hup : 0 < normSq6 u := lt_of_le_of_ne (normSq6_nonneg u) (Ne.symm hu0)
      have hself := inner6_scatFullOpSym_self (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF0 hκmin
        (fun θ => (hbend θ).1) hw_cont u
      have hcs := norm_inner6_le u (scatFullOpSym F a₁ a₂ b ξ e₁ e₂
        (scatChiWeight F (chiScaleRadius F) (chiScale F)) u)
      rw [hself, Complex.norm_real, Real.norm_of_nonneg (le_trans (by positivity) hquad_lo)] at hcs
      have hmul : ((c₁ / F ^ 24) / R * Real.sqrt (normSq6 u)) * Real.sqrt (normSq6 u) ≤
          Real.sqrt (normSq6 (scatFullOpSym F a₁ a₂ b ξ e₁ e₂
            (scatChiWeight F (chiScaleRadius F) (chiScale F)) u)) * Real.sqrt (normSq6 u) := by
        calc ((c₁ / F ^ 24) / R * Real.sqrt (normSq6 u)) * Real.sqrt (normSq6 u)
            = (c₁ / F ^ 24) / R * normSq6 u := by rw [mul_assoc, Real.mul_self_sqrt hup.le]
          _ ≤ _ := hquad_lo.trans (by linarith)
      exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.2 hup)
  -- Step 2: Exponentially small difference beats `(c₁ / 2) / F^24` for `F ≥ F₀`
  have hdiff_small : C_op * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) ≤ (c₁ / 2) / F ^ 24 := by
    have hF25 := pow_le_exp_mul_local 25 hα hF0.le
    have hexp_split : Real.exp (-(F * ε ^ 2) / (128 * κ_max)) =
        Real.exp (-(α * F)) * Real.exp (-(α * F)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
    have hinv : Real.exp (α * F) * Real.exp (-(α * F)) = 1 := by rw [← Real.exp_add]; simp
    have h1 : F ^ 25 * Real.exp (-(α * F)) ≤ P₂₅ := by
      calc F ^ 25 * Real.exp (-(α * F))
          ≤ (P₂₅ * Real.exp (α * F)) * Real.exp (-(α * F)) :=
            mul_le_mul_of_nonneg_right hF25 (Real.exp_pos _).le
        _ = P₂₅ := by rw [mul_assoc, hinv, mul_one]
    have h2 : Real.exp (-(α * F)) ≤ 1 / (α * F) := by
      have ha1 : α * F ≤ Real.exp (α * F) := by linarith [Real.add_one_le_exp (α * F)]
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp (-(α * F)) * (α * F) ≤ Real.exp (-(α * F)) * Real.exp (α * F) :=
            mul_le_mul_of_nonneg_left ha1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hF_ge : (2 * C_op * P₂₅ / c₁ + 1) / α ≤ F := (le_max_right _ _).trans hF
    have hαF : 2 * C_op * P₂₅ / c₁ ≤ α * F := by
      have := (div_le_iff₀ hα).1 hF_ge; linarith
    have hprod : C_op * F ^ 25 * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) ≤ c₁ / 2 := by
      rw [hexp_split]
      calc C_op * F ^ 25 * (Real.exp (-(α * F)) * Real.exp (-(α * F)))
          = C_op * (F ^ 25 * Real.exp (-(α * F))) * Real.exp (-(α * F)) := by ring
        _ ≤ C_op * P₂₅ * (1 / (α * F)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCop.le) h2 (Real.exp_pos _).le (by positivity)
        _ ≤ C_op * P₂₅ * (1 / (2 * C_op * P₂₅ / c₁)) := by
            refine mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (by positivity) hαF) (by positivity)
        _ = c₁ / 2 := by field_simp [hCop.ne', (show 0 < P₂₅ by positivity).ne', hc₁.ne']
    rw [le_div_iff₀ (by positivity)]
    calc C_op * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) * F ^ 24
        = C_op * F ^ 25 * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) := by ring
      _ ≤ c₁ / 2 := hprod
  -- Step 3: Reverse triangle inequality on `EuclideanSpace ℂ (Fin 6)`
  set vFull : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 (scatFullOpSym F a₁ a₂ b ξ e₁ e₂
    (scatChiWeight F (chiScaleRadius F) (chiScale F)) u)
  set vCut : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 (scatCutFullOpSym F a₁ a₂ b ε ξ e₁ e₂ u)
  set vDiff : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 (scatCutOpSym F a₁ a₂ b
    (chiScaleRadius F) (chiScale F) (psiDiff ε) ξ e₁ e₂ u)
  have hv_eq : vFull - vCut = vDiff := by
    ext i
    simp only [vFull, vCut, vDiff, PiLp.sub_apply, scatFullOpSym, scatCutFullOpSym,
      scatNormalOpSym, scatCutOpSym]
    have hsub : (∑ j : Fin 6, scatNormalMatSym F a₁ a₂ b ξ e₁ e₂
          (scatChiWeight F (chiScaleRadius F) (chiScale F)) i j * u j) -
        (∑ j : Fin 6, scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) ξ e₁ e₂ i j * u j) =
        ∑ j : Fin 6, scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
          (psiDiff ε) ξ e₁ e₂ i j * u j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_mul, scatNormalMatSym_sub_cut hF0 hκmin hS0 hε hbend (continuous_chiScale F)]
    linear_combination hsub
  have hnorm_S6 : ∀ w : Fin 6 → ℂ,
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 6))‖ = Real.sqrt (normSq6 w) := fun w => by
    have h1 : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 6))‖ ^ 2 = normSq6 w := by
      rw [EuclideanSpace.norm_sq_eq]; unfold normSq6; simp [Fin.sum_univ_six]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hrev : ‖vFull‖ - ‖vDiff‖ ≤ ‖vCut‖ := by
    have htri := norm_add_le vCut vDiff
    have hadd : vCut + vDiff = vFull := by rw [← hv_eq]; abel
    rw [hadd] at htri; linarith
  have hdiff_bd := hdiff F a₁ a₂ b ξ e₁ e₂ hF1 hbend u
  rw [hnorm_S6, hnorm_S6, hnorm_S6] at hrev
  have hcut_lo : ((c₁ / 2 / F ^ 24) / R) * Real.sqrt (normSq6 u) ≤
      Real.sqrt (normSq6 (scatCutFullOpSym F a₁ a₂ b ε ξ e₁ e₂ u)) := by
    have h1 : C_op * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) / R ≤
        ((c₁ / 2) / F ^ 24) / R := div_le_div_of_nonneg_right hdiff_small hR.le
    have h2 : Real.sqrt (normSq6 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (psiDiff ε) ξ e₁ e₂ u)) ≤ (((c₁ / 2) / F ^ 24) / R) * Real.sqrt (normSq6 u) :=
      hdiff_bd.trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
    have halg : (c₁ / F ^ 24) / R * Real.sqrt (normSq6 u) -
        ((c₁ / 2) / F ^ 24) / R * Real.sqrt (normSq6 u) =
        ((c₁ / 2) / F ^ 24) / R * Real.sqrt (normSq6 u) := by ring
    linarith only [hfull_lo, hrev, h2, halg]
  have hsq := pow_le_pow_left₀ (by positivity) hcut_lo 2
  rw [mul_pow, Real.sq_sqrt (normSq6_nonneg _), Real.sq_sqrt (normSq6_nonneg _)] at hsq
  exact hsq

/-- **Order `-1` Upper Bound for the ψ-Cut Normal Symbol `M_{ψ²}`** (uniform over bends). -/
theorem cutNormalOpSym_upper_bound {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        normSq6 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) ξ e₁ e₂ u) ≤
          (C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hS0 : 0 < chiScaleRadius F := chiScaleRadius_pos hF0
  obtain ⟨C_N, hCN, hN⟩ := scatNormalOpSym_upper_bound hF0 hκmin hκle hS0 (continuous_chiScale F)
  obtain ⟨C_op, hCop, hdiff⟩ := scatCutDiff_op_le hκmin hκle hε
  set C : ℝ := C_N + C_op * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max))
  refine ⟨C, by positivity, fun a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  set vN : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂
    (scatChiWeight F (chiScaleRadius F) (chiScale F)) u)
  set vC : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F)
    (chiScale F) (fun μ => psiCut ε μ ^ 2) ξ e₁ e₂ u)
  set vD : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F)
    (chiScale F) (psiDiff ε) ξ e₁ e₂ u)
  have hnorm_S6 : ∀ w : Fin 6 → ℂ,
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 6))‖ = Real.sqrt (normSq6 w) := fun w => by
    have h1 : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 6))‖ ^ 2 = normSq6 w := by
      rw [EuclideanSpace.norm_sq_eq]; unfold normSq6; simp [Fin.sum_univ_six]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hv_eq : vC = vN - vD := by
    ext i
    simp only [vC, vN, vD, PiLp.sub_apply, scatNormalOpSym, scatCutOpSym]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub := scatNormalMatSym_sub_cut hF0 hκmin hS0 hε hbend (continuous_chiScale F) ξ e₁ e₂ i j
    linear_combination -(u j) * hsub
  have htri : ‖vC‖ ≤ ‖vN‖ + ‖vD‖ := by rw [hv_eq]; exact norm_sub_le vN vD
  rw [hnorm_S6, hnorm_S6, hnorm_S6] at htri
  have h1 : Real.sqrt (normSq6 (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂
      (scatChiWeight F (chiScaleRadius F) (chiScale F)) u)) ≤
      (C_N / R) * Real.sqrt (normSq6 u) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (normSq6_nonneg u)]
    exact hN a₁ a₂ b ξ e₁ e₂ hbend u
  have h2 : Real.sqrt (normSq6 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
      (psiDiff ε) ξ e₁ e₂ u)) ≤
      C_op * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) / R * Real.sqrt (normSq6 u) :=
    hdiff F a₁ a₂ b ξ e₁ e₂ hF hbend u
  have h3 : Real.sqrt (normSq6 (scatCutOpSym F a₁ a₂ b (chiScaleRadius F) (chiScale F)
      (fun μ => psiCut ε μ ^ 2) ξ e₁ e₂ u)) ≤ (C / R) * Real.sqrt (normSq6 u) := by
    have halg : C_N / R * Real.sqrt (normSq6 u) +
        C_op * F * Real.exp (-(F * ε ^ 2) / (128 * κ_max)) / R * Real.sqrt (normSq6 u) =
        (C / R) * Real.sqrt (normSq6 u) := by dsimp only [C]; ring
    linarith only [htri, h1, h2, halg]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [Real.sq_sqrt (normSq6_nonneg _), mul_pow, Real.sq_sqrt (normSq6_nonneg u)] at hsq


end MathlibExt.Analysis.Scattering.ScatCutSymbolCoercive3D
