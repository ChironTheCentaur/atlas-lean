/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1Full3D
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Averaged `L³` gain for a family of Fourier multipliers (MS4 kill test K0)

For a measurable family `m ω` of multipliers (`|m| ≤ 1`, supported in a fixed ball) over a
finite measure space `(Ω, σ)`, with kernel bound `‖𝓕⁻ (m ω)‖₁ ≤ b` and averaged `L²` bound
`∫ |m ω ξ|² dσ(ω) ≤ a` for every `ξ`, the operators `T_ω f = 𝓕⁻ (m ω · 𝓕 f)` satisfy

`∫_Ω ∫ |T_ω f|³ ≤ 24 · a · b · ∫ |f|³`   (`lintegral_avgOp_three_le`).

Route (no complex interpolation): layer cake for `|T f|³` on `Ω × ℝ³`; at level `t`, cut `f` at
height `t/(2b)`, so the bounded part contributes `≤ t/2` pointwise and the rest is controlled by
Chebyshev and the averaged `L²` bound (Marcinkiewicz-type truncation).
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `T_ω f = 𝓕⁻ (m ω · 𝓕 f)`. -/
def avgOp (m : Ω → R3 → ℂ) (ω : Ω) (f : R3 → ℂ) : R3 → ℂ :=
  𝓕⁻ (fun ξ => m ω ξ * 𝓕 f ξ)

/-- Hypotheses on the multiplier family. -/
structure AvgMult (σ : Measure Ω) (m : Ω → R3 → ℂ) (R a b : ℝ) : Prop where
  meas : Measurable (Function.uncurry m)
  bdd : ∀ ω ξ, ‖m ω ξ‖ ≤ 1
  supp : ∀ ω ξ, R < ‖ξ‖ → m ω ξ = 0
  ker : ∀ ω, ∫⁻ y, ‖𝓕⁻ (m ω) y‖ₑ ≤ ENNReal.ofReal b
  slab : ∀ ξ, ∫⁻ ω, ‖m ω ξ‖ₑ ^ 2 ∂σ ≤ ENNReal.ofReal a

variable {σ : Measure Ω} {m : Ω → R3 → ℂ} {R a b : ℝ}

theorem AvgMult.measurable_slice (h : AvgMult σ m R a b) (ω : Ω) : Measurable (m ω) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

theorem AvgMult.integrable (h : AvgMult σ m R a b) (ω : Ω) : Integrable (m ω) := by
  have hg : Integrable ((Metric.closedBall (0 : R3) R).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const (measure_closedBall_lt_top (x := (0 : R3)) (r := R)).ne)
      |>.integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  refine hg.mono' (h.measurable_slice ω).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ Metric.closedBall (0 : R3) R
  · rw [indicator_of_mem hξ]; exact h.bdd ω ξ
  · rw [indicator_of_notMem hξ, h.supp ω ξ (by simpa using hξ), norm_zero]

theorem continuous_fourier_of_integrable {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hf

theorem AvgMult.integrable_mul (h : AvgMult σ m R a b) (ω : Ω) {f : R3 → ℂ} (hf : Integrable f) :
    Integrable (fun ξ => m ω ξ * 𝓕 f ξ) :=
  (h.integrable ω).mul_bdd (c := ∫ v, ‖f v‖)
    (continuous_fourier_of_integrable hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => Real.norm_fourier_le_integral_norm f ξ)

theorem fourier_add_of_integrable {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (fun x => f x + g x) = fun ξ => 𝓕 f ξ + 𝓕 g ξ := by
  funext ξ
  simp only [fourier_eq_phase, mul_add]
  refine integral_add ?_ ?_
  · exact hf.bdd_mul (c := 1) ((continuous_phase.comp (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => (norm_phase _).le)
  · exact hg.bdd_mul (c := 1) ((continuous_phase.comp (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => (norm_phase _).le)

theorem integrable_phase_mul {G : R3 → ℂ} (hG : Integrable G) (x : R3) :
    Integrable (fun v => phase (inner ℝ v x) * G v) :=
  hG.bdd_mul (c := 1) ((continuous_phase.comp (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => (norm_phase _).le)

theorem AvgMult.avgOp_add (h : AvgMult σ m R a b) (ω : Ω) {f g : R3 → ℂ} (hf : Integrable f)
    (hg : Integrable g) (x : R3) :
    avgOp m ω (fun y => f y + g y) x = avgOp m ω f x + avgOp m ω g x := by
  simp only [avgOp, fourier_add_of_integrable hf hg, fourierInv_eq_phase, mul_add]
  exact integral_add (integrable_phase_mul (h.integrable_mul ω hf) x)
    (integrable_phase_mul (h.integrable_mul ω hg) x)

/-- Kernel form: `T_ω h = 𝓕⁻(m ω) ∗ h`. -/
theorem AvgMult.avgOp_eq_conv (h : AvgMult σ m R a b) (ω : Ω) {f : R3 → ℂ} (hf : Integrable f)
    (x : R3) : avgOp m ω f x = ∫ y, 𝓕⁻ (m ω) y * f (x - y) := by
  have := fourierInv_mul_fourier_eq_conv one_pos (h.integrable ω) hf x
  simp only [inv_one, one_smul, kerDil, one_pow, Complex.ofReal_one, one_mul] at this
  exact this

/-- Sup bound: `|h| ≤ c` everywhere gives `|T_ω h| ≤ b c`. -/
theorem AvgMult.enorm_avgOp_le (h : AvgMult σ m R a b) (ω : Ω) {f : R3 → ℂ} (hf : Integrable f)
    {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) (x : R3) :
    ‖avgOp m ω f x‖ₑ ≤ ENNReal.ofReal b * ENNReal.ofReal c := by
  rw [h.avgOp_eq_conv ω hf]
  calc ‖∫ y, 𝓕⁻ (m ω) y * f (x - y)‖ₑ ≤ ∫⁻ y, ‖𝓕⁻ (m ω) y * f (x - y)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, ‖𝓕⁻ (m ω) y‖ₑ * ENNReal.ofReal c := by
        refine lintegral_mono fun y => ?_
        rw [eNorm_mul]
        gcongr
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hc _)
    _ = (∫⁻ y, ‖𝓕⁻ (m ω) y‖ₑ) * ENNReal.ofReal c := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr; exact h.ker ω

theorem continuous_fourierInv_of_integrable {G : R3 → ℂ} (hG : Integrable G) :
    Continuous (𝓕⁻ G) := by
  have : 𝓕⁻ G = fun x => 𝓕 G (-x) := funext fun x => Real.fourierInv_eq_fourier_neg _ x
  rw [this]; exact (continuous_fourier_of_integrable hG).comp continuous_neg

theorem AvgMult.memLp_mul (h : AvgMult σ m R a b) (ω : Ω) {f : R3 → ℂ} (hf : Integrable f) :
    MemLp (fun ξ => m ω ξ * 𝓕 f ξ) 2 := by
  have hG := h.integrable_mul ω hf
  refine (memLp_two_iff_integrable_sq_norm hG.1).2 ?_
  refine (hG.norm.const_mul (∫ v, ‖f v‖)).mono' (hG.1.norm.pow 2) (Filter.Eventually.of_forall
    fun ξ => ?_)
  have h1 : ‖m ω ξ * 𝓕 f ξ‖ ≤ ∫ v, ‖f v‖ := by
    rw [norm_mul]
    calc ‖m ω ξ‖ * ‖𝓕 f ξ‖ ≤ 1 * ∫ v, ‖f v‖ :=
          mul_le_mul (h.bdd ω ξ) (Real.norm_fourier_le_integral_norm f ξ) (norm_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

theorem AvgMult.lintegral_avgOp_sq (h : AvgMult σ m R a b) (ω : Ω) {f : R3 → ℂ}
    (hf : Integrable f) :
    ∫⁻ x, ‖avgOp m ω f x‖ₑ ^ 2 = ∫⁻ ξ, ‖m ω ξ‖ₑ ^ 2 * ‖𝓕 f ξ‖ₑ ^ 2 := by
  have hG := h.integrable_mul ω hf
  rw [avgOp, ← eLpNorm_two_pow (continuous_fourierInv_of_integrable hG).aestronglyMeasurable,
    eLpNorm_fourierInv_two_sq hG (h.memLp_mul ω hf)]
  simp only [eNorm_mul, mul_pow]

/-- **Averaged `L²` bound**: `∫_Ω ∫ |T_ω f|² ≤ a ∫ |f|²`. -/
theorem AvgMult.lintegral_avgOp_two_le (h : AvgMult σ m R a b) [SFinite σ] {f : R3 → ℂ}
    (hf : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ ω, (∫⁻ x, ‖avgOp m ω f x‖ₑ ^ 2) ∂σ ≤ ENNReal.ofReal a * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hc := continuous_fourier_of_integrable hf
  simp only [h.lintegral_avgOp_sq _ hf]
  rw [lintegral_lintegral_swap (((h.meas.eNorm.pow_const 2).mul
    ((hc.measurable.comp measurable_snd).eNorm.pow_const 2)).aemeasurable)]
  calc ∫⁻ ξ, ∫⁻ ω, ‖m ω ξ‖ₑ ^ 2 * ‖𝓕 f ξ‖ₑ ^ 2 ∂σ
      = ∫⁻ ξ, (∫⁻ ω, ‖m ω ξ‖ₑ ^ 2 ∂σ) * ‖𝓕 f ξ‖ₑ ^ 2 := by
        refine lintegral_congr fun ξ => ?_
        exact lintegral_mul_const _
          ((h.meas.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const 2)
    _ ≤ ∫⁻ ξ, ENNReal.ofReal a * ‖𝓕 f ξ‖ₑ ^ 2 :=
        lintegral_mono fun ξ => mul_le_mul' (h.slab ξ) le_rfl
    _ = ENNReal.ofReal a * ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [← eLpNorm_two_pow hc.aestronglyMeasurable, eLpNorm_fourier_two_eq hf hf2,
          eLpNorm_two_pow hf.1]

/-- `(ω, x) ↦ T_ω f x` is strongly measurable. -/
theorem AvgMult.stronglyMeasurable_avgOp (h : AvgMult σ m R a b) {f : R3 → ℂ}
    (hf : Integrable f) : StronglyMeasurable (fun p : Ω × R3 => avgOp m p.1 f p.2) := by
  simp only [avgOp, fourierInv_eq_phase]
  refine StronglyMeasurable.integral_prod_right'
    (f := fun q : (Ω × R3) × R3 => phase (inner ℝ q.2 q.1.2) * (m q.1.1 q.2 * 𝓕 f q.2)) ?_
  refine Measurable.stronglyMeasurable ?_
  refine (continuous_phase.measurable.comp ?_).mul ((h.meas.comp
    (measurable_fst.fst.prodMk measurable_snd)).mul
    ((continuous_fourier_of_integrable hf).measurable.comp measurable_snd))
  exact Measurable.inner measurable_snd measurable_fst.snd

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
