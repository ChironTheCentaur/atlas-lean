/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma41Bilinear3D

/-!
# `L^p` tools for Haberman's Lemma 4.2 on `ℝ³` (AH81, rung 4b-1)

Fifth layer of B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded
gradient*, Forum Math. Sigma **3** (2015) e2 (arXiv:1410.2201), on top of
`HabermanLemma41Bilinear3D` (rung 4a, same namespace).

Lemma 4.2 inserts smooth Littlewood–Paley cutoffs `P_λ` and directional cutoffs `P^ω_{≤ν}` and needs
them bounded on `L³` and `L⁶`. Mathlib has neither Young's inequality on `ℝⁿ` nor Minkowski's
integral inequality, so this file proves the one estimate both rest on:

* `lintegral_mul_rpow_le`: `(∫ w φ)^r ≤ (∫ w)^{r-1} ∫ w φ^r` for `r ≥ 1` (Hölder–Jensen);
* `eLpNorm_integral_translate_le` (Minkowski for translates): for any measure `ν` on any `T`,
  `‖x ↦ ∫ h(t) f(x - y(t)) dν(t)‖_p ≤ (∫ |h| dν) ‖f‖_p`, `1 ≤ p < ∞`;
* `eLpNorm_convolution_le` (Young, `L¹ * L^p → L^p`), the case `T = ℝ³`, `y = id`;
* `eLpNorm_lineAverage_le`, the case `T = ℝ`, `y t = t • ω`: averages along a direction, which is
  how the directional cutoff `P^ω_{≤ν}` is built;
* `fourier_lineAverage`: the line average is the Fourier multiplier `ĥ(⟨ω, ξ⟩)`;
* `convolution_fourierInv`: `K * 𝓕⁻ G = 𝓕⁻ (𝓕 K · G)` for integrable `K, G` (no regularity of `G`,
  so it applies to the sharp shells `1_{E_l} û`);
* `eLpNorm_fourierInv_mul_le`: `‖𝓕⁻ (𝓕 K · G)‖_p ≤ ‖K‖₁ ‖𝓕⁻ G‖_p`, the form used both for the
  reproducing step (`𝓕 K = 1` on the support of `G`) and for Bernstein (`𝓕 K = 2πi ξ_j ψ`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Hölder–Jensen.** `(∫ w φ)^r ≤ (∫ w)^{r-1} ∫ w φ^r` for `r ≥ 1`. -/
theorem lintegral_mul_rpow_le {T : Type*} [MeasurableSpace T] (ν : Measure T) {r : ℝ} (hr : 1 ≤ r)
    {w φ : T → ℝ≥0∞} (hw : AEMeasurable w ν) (hφ : AEMeasurable φ ν) :
    (∫⁻ t, w t * φ t ∂ν) ^ r ≤ (∫⁻ t, w t ∂ν) ^ (r - 1) * ∫⁻ t, w t * φ t ^ r ∂ν := by
  rcases hr.eq_or_lt with rfl | hr1
  · simp
  set q := Real.conjExponent r
  have hpq : r.HolderConjugate q := .conjExponent hr1
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  -- `w φ = w^{1/q} · (w^{1/r} φ)`
  have hsplit : ∀ t, w t * φ t = w t ^ (1 / q) * (w t ^ (1 / r) * φ t) := by
    intro t
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      add_comm, hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm
    (f := fun t => w t ^ (1 / q)) (g := fun t => w t ^ (1 / r) * φ t)
    (hw.pow_const _) ((hw.pow_const _).mul (hφ))
  simp only [Pi.mul_apply] at hH
  have e1 : ∀ t, (w t ^ (1 / q)) ^ q = w t := fun t => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have e2 : ∀ t, (w t ^ (1 / r) * φ t) ^ r = w t * φ t ^ r := fun t => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one]
  simp only [e1, e2, ← hsplit] at hH
  calc (∫⁻ t, w t * φ t ∂ν) ^ r
      ≤ ((∫⁻ t, w t ∂ν) ^ (1 / q) * (∫⁻ t, w t * φ t ^ r ∂ν) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow hH hr0.le
    _ = (∫⁻ t, w t ∂ν) ^ (r - 1) * ∫⁻ t, w t * φ t ^ r ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr0.ne']
        have hq' : 1 / q = 1 - 1 / r := by
          have h := hpq.one_div_add_one_div; rw [div_one] at h; linarith
        rw [hq', ENNReal.rpow_one]
        congr 2
        field_simp

/-- **Minkowski's integral inequality for translates.** For any measure `ν` on `T`, measurable
`h : T → ℂ`, `y : T → ℝ³` and `f : ℝ³ → ℂ`, and `1 ≤ p < ∞`,
`‖x ↦ ∫ h(t) f(x - y t) dν(t)‖_p ≤ (∫ |h| dν) ‖f‖_p`. -/
theorem eLpNorm_integral_translate_le {T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {h : T → ℂ} (hh : Measurable h) {y : T → R3}
    (hy : Measurable y) {f : R3 → ℂ} (hf : Measurable f) :
    eLpNorm (fun x => ∫ t, h t * f (x - y t) ∂ν) p volume ≤
      (∫⁻ t, ‖h t‖ₑ ∂ν) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  set r := p.toReal
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hp hp1; simpa using this
  have hr0 : 0 < r := by linarith
  set W := ∫⁻ t, ‖h t‖ₑ ∂ν
  set X := ∫⁻ x, ‖f x‖ₑ ^ r
  have hmeas : Measurable (fun z : R3 × T => ‖f (z.1 - y z.2)‖ₑ) :=
    (hf.comp (measurable_fst.sub (hy.comp measurable_snd))).eNorm
  have hgm : AEStronglyMeasurable (fun x => ∫ t, h t * f (x - y t) ∂ν) volume := by
    have : StronglyMeasurable (Function.uncurry fun (x : R3) (t : T) => h t * f (x - y t)) :=
      ((hh.comp measurable_snd).mul (hf.comp (measurable_fst.sub (hy.comp measurable_snd))))
        |>.stronglyMeasurable
    exact this.integral_prod_right'.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hgm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable]
  have key : ∫⁻ x, ‖∫ t, h t * f (x - y t) ∂ν‖ₑ ^ r ≤ W ^ r * X := by
    calc ∫⁻ x, ‖∫ t, h t * f (x - y t) ∂ν‖ₑ ^ r
        ≤ ∫⁻ x, ((∫⁻ t, ‖h t‖ₑ * ‖f (x - y t)‖ₑ ∂ν) ^ r) := by
          refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hr0.le
          refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
          simp [eNorm_mul]
      _ ≤ ∫⁻ x, W ^ (r - 1) * (∫⁻ t, ‖h t‖ₑ * ‖f (x - y t)‖ₑ ^ r ∂ν) :=
          lintegral_mono fun x => lintegral_mul_rpow_le ν hr1 hh.eNorm.aemeasurable
            (hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ = W ^ (r - 1) * ∫⁻ t, ‖h t‖ₑ * (∫⁻ x, ‖f (x - y t)‖ₑ ^ r) ∂ν := by
          have hG : Measurable (fun z : R3 × T => ‖h z.2‖ₑ * ‖f (z.1 - y z.2)‖ₑ ^ r) :=
            (hh.comp measurable_snd).eNorm.mul (hmeas.pow_const r)
          rw [lintegral_const_mul _ hG.lintegral_prod_right']
          congr 1
          rw [lintegral_lintegral_swap (f := fun x t => ‖h t‖ₑ * ‖f (x - y t)‖ₑ ^ r)
            hG.aemeasurable]
          congr 1; ext t
          rw [lintegral_const_mul' _ _ eNorm_ne_top]
      _ = W ^ (r - 1) * (W * X) := by
          congr 1
          rw [← lintegral_mul_const _ hh.eNorm]
          congr 1; ext t
          congr 1
          exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ r) (y t)
      _ = W ^ r * X := by
          rw [← mul_assoc]
          congr 1
          conv_lhs => rhs; rw [← ENNReal.rpow_one W]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
          ring_nf
  calc (∫⁻ x, ‖∫ t, h t * f (x - y t) ∂ν‖ₑ ^ r) ^ (1 / r)
      ≤ (W ^ r * X) ^ (1 / r) := ENNReal.rpow_le_rpow key (by positivity)
    _ = W * X ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- **Young's inequality** `L¹ * L^p → L^p` on `ℝ³`, `1 ≤ p < ∞`,
for `(K * f)(x) = ∫ K(t) f(x - t)`. -/
theorem eLpNorm_convolution_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {K f : R3 → ℂ}
    (hK : Measurable K) (hf : Measurable f) :
    eLpNorm (fun x => ∫ t, K t * f (x - t)) p volume ≤ eLpNorm K 1 volume * eLpNorm f p volume := by
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · exact eLpNorm_integral_translate_le hp1 hp hK measurable_id hf
  · exact hK.aestronglyMeasurable

/-- **Averages along a direction** are `L^p` contractions up to `∫|h|`:
`‖x ↦ ∫ h(t) f(x - t ω) dt‖_p ≤ ‖h‖₁ ‖f‖_p`. -/
theorem eLpNorm_lineAverage_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (ω : R3) {h : ℝ → ℂ}
    (hh : Measurable h) {f : R3 → ℂ} (hf : Measurable f) :
    eLpNorm (fun x => ∫ t, h t * f (x - t • ω)) p volume ≤
      eLpNorm h 1 volume * eLpNorm f p volume := by
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · exact eLpNorm_integral_translate_le hp1 hp hh (measurable_id.smul_const ω) hf
  · exact hh.aestronglyMeasurable

open FourierTransform in
/-- The line average `x ↦ ∫ h(t) f(x - t ω) dt` is the Fourier multiplier `ĥ(⟨ω, ξ⟩)`. -/
theorem fourier_lineAverage {h : ℝ → ℂ} (hh : Integrable h) (hhc : Continuous h) {f : R3 → ℂ}
    (hf : Integrable f) (hfc : Continuous f) (ω ξ : R3) :
    𝓕 (fun x => ∫ t, h t * f (x - t • ω)) ξ = 𝓕 h (inner ℝ ω ξ) * 𝓕 f ξ := by
  have hint : Integrable (fun p : R3 × ℝ => h p.2 * f (p.1 - p.2 • ω)) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : R3 × ℝ => h p.2 * f (p.1 - p.2 • ω))
        (volume.prod volume) := by
      have : Continuous (fun p : R3 × ℝ => h p.2 * f (p.1 - p.2 • ω)) := by fun_prop
      exact this.aestronglyMeasurable
    refine (integrable_prod_iff' hm).2 ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · exact (hf.comp_sub_right (t • ω)).const_mul (h t)
    · simp_rw [norm_mul]
      have : ∀ t : ℝ, ∫ x, ‖h t‖ * ‖f (x - t • ω)‖ = ‖h t‖ * ∫ x, ‖f x‖ := fun t => by
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖)]
      simp_rw [this]
      exact hh.norm.mul_const _
  have hint' : Integrable (fun p : R3 × ℝ => (𝐞 (-inner ℝ p.1 ξ) : ℂ) • (h p.2 * f (p.1 - p.2 • ω)))
      (volume.prod volume) := by
    refine hint.mono ?_ (Filter.Eventually.of_forall fun p => by simp)
    have : Continuous (fun p : R3 × ℝ =>
        (𝐞 (-inner ℝ p.1 ξ) : ℂ) • (h p.2 * f (p.1 - p.2 • ω))) := by
      have := Real.continuous_fourierChar; fun_prop
    exact this.aestronglyMeasurable
  calc 𝓕 (fun x => ∫ t, h t * f (x - t • ω)) ξ
      = ∫ x, ∫ t, (𝐞 (-inner ℝ x ξ) : ℂ) • (h t * f (x - t • ω)) := by
        rw [Real.fourier_eq]
        congr 1; ext x
        simp_rw [Circle.smul_def, integral_smul]
    _ = ∫ t, ∫ x, (𝐞 (-inner ℝ x ξ) : ℂ) • (h t * f (x - t • ω)) :=
        integral_integral_swap
          (f := fun x t => (𝐞 (-inner ℝ x ξ) : ℂ) • (h t * f (x - t • ω))) hint'
    _ = ∫ t, (𝐞 (-(t * inner ℝ ω ξ)) : ℂ) • h t * 𝓕 f ξ := by
        congr 1; ext t
        have := integral_add_right_eq_self
          (fun x => (𝐞 (-inner ℝ x ξ) : ℂ) • (h t * f (x - t • ω))) (t • ω) (μ := volume)
        rw [← this, Real.fourier_eq, smul_mul_assoc, ← integral_const_mul, ← integral_smul]
        congr 1; ext x
        simp only [add_sub_cancel_right, inner_add_left, inner_smul_left, neg_add,
          AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul,
          RCLike.conj_to_real]
        ring
    _ = 𝓕 h (inner ℝ ω ξ) * 𝓕 f ξ := by
        rw [integral_mul_const, Real.fourier_real_eq]
        simp_rw [Circle.smul_def]

open FourierTransform in
/-- **Multipliers on Fourier integrals.** For integrable `K` and `G`,
`K * 𝓕⁻ G = 𝓕⁻ (𝓕 K · G)` pointwise. No regularity of `G` is needed. -/
theorem convolution_fourierInv {K G : R3 → ℂ} (hK : Integrable K) (hG : Integrable G) (x : R3) :
    ∫ t, K t * 𝓕⁻ G (x - t) = 𝓕⁻ (fun ξ => 𝓕 K ξ * G ξ) x := by
  have hint : Integrable (fun p : R3 × R3 =>
      (𝐞 (inner ℝ p.2 x) : ℂ) * ((𝐞 (-inner ℝ p.1 p.2) : ℂ) * (K p.1 * G p.2)))
      (volume.prod volume) := by
    refine (hK.mul_prod hG).mono ?_ (Filter.Eventually.of_forall fun p => by simp)
    have h1 : Continuous (fun p : R3 × R3 =>
        (𝐞 (inner ℝ p.2 x) : ℂ) * (𝐞 (-inner ℝ p.1 p.2) : ℂ)) := by
      have := Real.continuous_fourierChar; fun_prop
    have h2 := (hK.mul_prod hG).aestronglyMeasurable
    have := h1.aestronglyMeasurable.mul h2
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]; ring
  calc ∫ t, K t * 𝓕⁻ G (x - t)
      = ∫ t, ∫ ξ, (𝐞 (inner ℝ ξ x) : ℂ) * ((𝐞 (-inner ℝ t ξ) : ℂ) * (K t * G ξ)) := by
        congr 1; ext t
        rw [Real.fourierInv_eq, ← integral_const_mul]
        congr 1; ext ξ
        rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, real_inner_comm t ξ,
          Circle.smul_def, smul_eq_mul, Circle.coe_mul]
        ring
    _ = ∫ ξ, ∫ t, (𝐞 (inner ℝ ξ x) : ℂ) * ((𝐞 (-inner ℝ t ξ) : ℂ) * (K t * G ξ)) :=
        integral_integral_swap (f := fun t ξ =>
          (𝐞 (inner ℝ ξ x) : ℂ) * ((𝐞 (-inner ℝ t ξ) : ℂ) * (K t * G ξ))) hint
    _ = 𝓕⁻ (fun ξ => 𝓕 K ξ * G ξ) x := by
        rw [Real.fourierInv_eq]
        congr 1; ext ξ
        rw [Real.fourier_eq, Circle.smul_def, smul_eq_mul, integral_const_mul, ← integral_mul_const]
        congr 1; congr 1; ext t
        rw [Circle.smul_def, smul_eq_mul]; ring

open FourierTransform in
/-- **`L^p` bound for multipliers with integrable kernel.** For integrable `K, G` and `1 ≤ p < ∞`,
`‖𝓕⁻ (𝓕 K · G)‖_p ≤ ‖K‖₁ ‖𝓕⁻ G‖_p`. With `𝓕 K = 1` on the support of `G` this is the reproducing
step of Littlewood–Paley theory, and with `𝓕 K = 2πi ξ_j ψ` it is Bernstein's inequality. -/
theorem eLpNorm_fourierInv_mul_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {K G : R3 → ℂ}
    (hK : Integrable K) (hKm : Measurable K) (hG : Integrable G) :
    eLpNorm (𝓕⁻ (fun ξ => 𝓕 K ξ * G ξ)) p volume ≤
      eLpNorm K 1 volume * eLpNorm (𝓕⁻ G) p volume := by
  have h := eLpNorm_convolution_le hp1 hp hKm (continuous_fourierInv_of_integrable hG).measurable
  have e : (fun x => ∫ t, K t * 𝓕⁻ G (x - t)) = 𝓕⁻ (fun ξ => 𝓕 K ξ * G ξ) :=
    funext fun x => convolution_fourierInv hK hG x
  rwa [e] at h

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
