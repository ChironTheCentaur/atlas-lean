/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.PDE.FractionalCalderonGSU
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeMoment3D

/-!
# The Fourier moment bound for `W^{s,3}` with bounded support (MS8 rung G5b)

Rung G5b of MS8 (`haberman-mag-stab-3d/ms8/HANDOFF_MS8.md`): the bound
`∫ |k|^{2s'} |f̂(k)|² dk ≤ C ‖f‖²_{W^{s,3}}` that MS7's `habCurlRate` takes as `B`. Wording:
Theorem A is **possibly new**; this file proves a standard embedding step, not the theorem.

* `lintegral_symbol_fourier_eq` (Gagliardo–Fourier identity, `f ∈ L¹ ∩ L²(ℝ³)`, `0 < σ < 1`):
  `∫ (2π|k|)^{2σ} |f̂|² = (c_{3,σ}/2) ∫ |z|^{-(3+2σ)} ∫ |f(x − z) − f(x)|² dx dz`, from the symbol
  identity `fractional_laplacian_symbol_eq_gagliardo` and `l2_translate_diff_plancherel` of
  `FractionalCalderonGSU` (Tonelli in `ℝ≥0∞`, so no integrability side conditions on the double
  integral).
* `exists_lintegral_moment_le`: with G5a (`exists_lintegral_trD2_le`), for `0 < s' < s`,
  `s' < 1`, `R`: one `C < ∞` with `∫ |k|^{2s'} |f̂|² ≤ C ‖f‖²_{W^{s,3}}` for every measurable
  integrable `f` vanishing off `closedBall 0 R` (`f ∈ L²` follows from `‖f‖_{W^{s,3}} < ∞`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Metric Real
open scoped ENNReal FourierTransform InnerProductSpace
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.PDE.FractionalCalderonGSU

/-- The Gagliardo symbol kernel. -/
def gsym (σ : ℝ) (k z : R3) : ℝ :=
  ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪k, z⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 / ‖z‖ ^ ((3 : ℝ) + 2 * σ)

theorem gsym_nonneg (σ : ℝ) (k z : R3) : 0 ≤ gsym σ k z := by
  unfold gsym; positivity

theorem symbol_eq (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (k : R3) :
    (2 * π * ‖k‖) ^ (2 * σ) = (fractionalLaplacianConst 3 σ / 2) * ∫ z, gsym σ k z := by
  have h := (fractional_laplacian_symbol_eq_gagliardo 3 (by norm_num) hσ0 hσ1 k).2
  simpa [gsym] using h

theorem integrable_gsym (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (k : R3) :
    Integrable (gsym σ k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have : gsym σ 0 = 0 := by funext z; simp [gsym]
    rw [this]; exact integrable_zero _ _ _
  · by_contra hn
    have h := symbol_eq σ hσ0 hσ1 k
    rw [integral_undef hn, mul_zero] at h
    have : 0 < (2 * π * ‖k‖) ^ (2 * σ) :=
      Real.rpow_pos_of_pos (by have := norm_pos_iff.mpr hk; positivity) _
    linarith

theorem enorm_rpow_two (a : ℂ) : ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem norm_one_sub_exp_le (r : ℝ) : ‖(1 : ℂ) - Complex.exp ((r : ℂ) * Complex.I)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num

theorem ofReal_symbol (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (k : R3) :
    ENNReal.ofReal ((2 * π * ‖k‖) ^ (2 * σ)) =
      ENNReal.ofReal (fractionalLaplacianConst 3 σ / 2) * ∫⁻ z, ENNReal.ofReal (gsym σ k z) := by
  rw [symbol_eq σ hσ0 hσ1 k, ENNReal.ofReal_mul
      (by have := fractionalLaplacianConst_pos 3 hσ0 hσ1; positivity),
    ofReal_integral_eq_lintegral_ofReal (integrable_gsym σ hσ0 hσ1 k)
      (ae_of_all _ (gsym_nonneg σ k))]

theorem measurable_gsym (σ : ℝ) : Measurable (Function.uncurry (gsym σ)) := by
  have h1 : Continuous fun p : R3 × R3 =>
      ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    fun_prop
  exact h1.measurable.div (measurable_snd.norm.pow_const _)

/-- Translation-difference Plancherel, in `ℝ≥0∞` form, for `f ∈ L¹ ∩ L²`. -/
theorem lintegral_transl_eq {f : R3 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) (z : R3) :
    ∫⁻ k, ENNReal.ofReal (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪k, z⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) *
        ‖𝓕 f k‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖f (x + z) - f x‖ₑ ^ (2 : ℝ) := by
  have hF2 := MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.memLp_two_fourier hf1 hf2
  have hP := l2_translate_diff_plancherel 3 (hf2.toLp f) z
  rw [fourier_L2_eq_of_integrable 3 hf1 hf2 hF2] at hP
  have hmp : MeasurePreserving (fun x : R3 => x + z) volume volume :=
    measurePreserving_add_right volume z
  have hc := hf2.coeFn_toLp
  have hc' : (fun x => (hf2.toLp f : R3 → ℂ) (x + z)) =ᵐ[volume] fun x => f (x + z) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hc
  have hL : ∫ x : R3, ‖(hf2.toLp f : R3 → ℂ) (x + z) - (hf2.toLp f : R3 → ℂ) x‖ ^ 2 =
      ∫ x : R3, ‖f (x + z) - f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hc, hc'] with x hx hx'
    rw [hx, hx']
  have hR : ∫ ξ : R3, ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 *
        ‖(hF2.toLp (𝓕 f) : R3 → ℂ) ξ‖ ^ 2 =
      ∫ ξ : R3, ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 *
        ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hF2.coeFn_toLp] with x hx
    rw [hx]
  have hD : MemLp (fun x => f (x + z) - f x) 2 volume :=
    (hf2.comp_measurePreserving hmp).sub hf2
  have iL : Integrable (fun x => ‖f (x + z) - f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1 hD
  have iF : Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF2.aestronglyMeasurable).1 hF2
  have hcont : Continuous fun ξ : R3 =>
      ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by fun_prop
  have iR : Integrable (fun ξ : R3 =>
      ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 *
        ‖𝓕 f ξ‖ ^ 2) volume :=
    iF.bdd_mul hcont.aestronglyMeasurable (c := 4) (Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := norm_one_sub_exp_le (2 * π * ⟪ξ, z⟫_ℝ)
      nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I))])
  rw [hL, hR] at hP
  have e1 : ∀ k : R3, ENNReal.ofReal
      (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪k, z⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) *
        ‖𝓕 f k‖ₑ ^ (2 : ℝ) = ENNReal.ofReal
      (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪k, z⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 * ‖𝓕 f k‖ ^ 2) := by
    intro k; rw [enorm_rpow_two, ← ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr e1, lintegral_congr fun x => enorm_rpow_two (f (x + z) - f x),
    ← ofReal_integral_eq_lintegral_ofReal iR (ae_of_all _ fun _ => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal iL (ae_of_all _ fun _ => by positivity), hP]

theorem continuous_fourier' {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hf

/-- **Gagliardo–Fourier identity** for `f ∈ L¹ ∩ L²(ℝ³)`, `0 < σ < 1`, in `ℝ≥0∞`. -/
theorem lintegral_symbol_fourier_eq {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : R3 → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ k, ENNReal.ofReal ((2 * π * ‖k‖) ^ (2 * σ)) * ‖𝓕 f k‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (fractionalLaplacianConst 3 σ / 2) *
        ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * σ))) * ∫⁻ x, ‖f (x - z) - f x‖ₑ ^ (2 : ℝ) := by
  set c := ENNReal.ofReal (fractionalLaplacianConst 3 σ / 2)
  set E : R3 → ℝ≥0∞ := fun k => ‖𝓕 f k‖ₑ ^ (2 : ℝ)
  have hE : Measurable E := ((continuous_fourier' hf1).measurable.eNorm.pow_const _)
  have hg : ∀ k, Measurable fun z => ENNReal.ofReal (gsym σ k z) := fun k =>
    ((measurable_gsym σ).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have step1 : ∫⁻ k, ENNReal.ofReal ((2 * π * ‖k‖) ^ (2 * σ)) * E k =
      c * ∫⁻ k, ∫⁻ z, ENNReal.ofReal (gsym σ k z) * E k := by
    simp_rw [ofReal_symbol σ hσ0 hσ1, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun k => ?_
    rw [lintegral_mul_const _ (hg k)]
  have step2 : ∫⁻ k, ∫⁻ z, ENNReal.ofReal (gsym σ k z) * E k =
      ∫⁻ z, ∫⁻ k, ENNReal.ofReal (gsym σ k z) * E k :=
    lintegral_lintegral_swap (((measurable_gsym σ).ennreal_ofReal.mul
      (hE.comp measurable_fst)).aemeasurable)
  have step3 : ∀ z, ∫⁻ k, ENNReal.ofReal (gsym σ k z) * E k =
      ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * σ))) * ∫⁻ x, ‖f (x + z) - f x‖ₑ ^ (2 : ℝ) := by
    intro z
    rw [← lintegral_transl_eq hf1 hf2 z, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun k => ?_
    simp only [gsym, E]
    rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
    ring
  rw [step1, step2]
  simp_rw [step3]
  congr 1
  rw [← lintegral_neg_eq_self]
  simp [sub_eq_add_neg]

/-- `‖f‖_{W^{s,3}} < ∞` and bounded support give `f ∈ L²`. -/
theorem memLp_two_of_slobNorm_ne_top {s R : ℝ} {f : R3 → ℂ}
    (hs : ∀ x, R < ‖x‖ → f x = 0) (h : slobNorm s f ≠ ⊤) : MemLp f 2 volume := by
  have h3 : eLpNorm f 3 volume < ⊤ := by
    rw [slobNorm_eq] at h
    exact lt_of_le_of_lt le_self_add (lt_top_iff_ne_top.2 h)
  have hm3 : MemLp f 3 volume := h3
  refine (MemLp.mono_exponent_of_measure_support_ne_top hm3
    (s := closedBall (0 : R3) R) (fun x hx => hs x ?_) measure_closedBall_lt_top.ne
    (by norm_num))
  rwa [mem_closedBall, dist_zero_right, not_le] at hx

/-- **G5 (the moment bound MS7 takes as `B`).** For `0 < s' < s`, `s' < 1` and `R`: one `C < ∞`
with `∫ |k|^{2s'} |f̂(k)|² ≤ C ‖f‖²_{W^{s,3}}` for every measurable integrable `f` vanishing off
`closedBall 0 R`. -/
theorem exists_lintegral_moment_le {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (hs'1 : s' < 1)
    (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f → Integrable f →
      (∀ x, R < ‖x‖ → f x = 0) →
        ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 f k‖ₑ ^ (2 : ℝ) ≤
          C * slobNorm s f ^ (2 : ℝ) := by
  obtain ⟨C0, hC0, h0⟩ := exists_lintegral_trD2_le hs' hss R
  set a := ENNReal.ofReal ((2 * π) ^ (-(2 * s')))
  set c := ENNReal.ofReal (fractionalLaplacianConst 3 s' / 2)
  refine ⟨a * c * C0 + 1, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hC0, ENNReal.one_ne_top⟩,
    fun f hf hf1 hs => ?_⟩
  by_cases hN : slobNorm s f = ⊤
  · rw [hN, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by simp)]
    exact le_top
  have hf2 := memLp_two_of_slobNorm_ne_top hs hN
  have hk : ∀ k : R3, ENNReal.ofReal (‖k‖ ^ (2 * s')) =
      a * ENNReal.ofReal ((2 * π * ‖k‖) ^ (2 * s')) := by
    intro k
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _),
      ← mul_assoc, ← Real.rpow_add (by positivity)]
    simp
  calc ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 f k‖ₑ ^ (2 : ℝ)
      = a * ∫⁻ k, ENNReal.ofReal ((2 * π * ‖k‖) ^ (2 * s')) * ‖𝓕 f k‖ₑ ^ (2 : ℝ) := by
        simp_rw [hk, mul_assoc]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = a * (c * ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * s'))) * trD2 f z) := by
        rw [lintegral_symbol_fourier_eq hs' hs'1 hf1 hf2]; rfl
    _ ≤ a * (c * (C0 * slobNorm s f ^ (2 : ℝ))) := by gcongr; exact h0 f hf hs
    _ ≤ (a * c * C0 + 1) * slobNorm s f ^ (2 : ℝ) := by
        rw [← mul_assoc, ← mul_assoc]; gcongr; exact le_self_add

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
