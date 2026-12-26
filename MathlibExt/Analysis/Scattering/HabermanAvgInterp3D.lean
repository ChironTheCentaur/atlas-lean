/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1Full3D
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Averaged `L³` gain for a family of Fourier multipliers (MS4 kill test K0)

For a measurable family `m ω` of multipliers (`|m| ≤ 1`, supported in a fixed ball) over a
s-finite measure space `(Ω, σ)`, with `L^∞` bound `‖T_ω h‖_∞ ≤ b ‖h‖_∞` and averaged `L²` bound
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
  /-- `L^∞ → L^∞` bound with constant `b` (e.g. from an `L¹` kernel bound, `enorm_avgOp_le_of_ker`,
  or from a factorisation into two convolutions). -/
  sup : ∀ ω (f : R3 → ℂ), Integrable f → ∀ c : ℝ, (∀ x, ‖f x‖ ≤ c) →
    ∀ x, ‖avgOp m ω f x‖ₑ ≤ ENNReal.ofReal b * ENNReal.ofReal c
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

omit [MeasurableSpace Ω] in
/-- Kernel form: `T_ω h = 𝓕⁻(m ω) ∗ h`. -/
theorem avgOp_eq_conv {m : Ω → R3 → ℂ} (ω : Ω) (hm : Integrable (m ω)) {f : R3 → ℂ}
    (hf : Integrable f) (x : R3) : avgOp m ω f x = ∫ y, 𝓕⁻ (m ω) y * f (x - y) := by
  have := fourierInv_mul_fourier_eq_conv one_pos hm hf x
  simp only [inv_one, one_smul, kerDil, one_pow, Complex.ofReal_one, one_mul] at this
  exact this

omit [MeasurableSpace Ω] in
/-- Sup bound from an `L¹` kernel bound: `|h| ≤ c` everywhere gives `|T_ω h| ≤ b c`. -/
theorem enorm_avgOp_le_of_ker {m : Ω → R3 → ℂ} (ω : Ω) (hm : Integrable (m ω))
    (hker : ∫⁻ y, ‖𝓕⁻ (m ω) y‖ₑ ≤ ENNReal.ofReal b) {f : R3 → ℂ} (hf : Integrable f)
    {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) (x : R3) :
    ‖avgOp m ω f x‖ₑ ≤ ENNReal.ofReal b * ENNReal.ofReal c := by
  rw [avgOp_eq_conv ω hm hf]
  calc ‖∫ y, 𝓕⁻ (m ω) y * f (x - y)‖ₑ ≤ ∫⁻ y, ‖𝓕⁻ (m ω) y * f (x - y)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, ‖𝓕⁻ (m ω) y‖ₑ * ENNReal.ofReal c := by
        refine lintegral_mono fun y => ?_
        rw [eNorm_mul]
        gcongr
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hc _)
    _ = (∫⁻ y, ‖𝓕⁻ (m ω) y‖ₑ) * ENNReal.ofReal c := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr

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

theorem measurableSet_hi {f : R3 → ℂ} (hfm : Measurable f) (c : ℝ) :
    MeasurableSet {x | c < ‖f x‖} :=
  measurableSet_lt measurable_const hfm.norm

/-- Level-set inclusion: with `c = t/(2b)` the low part of `f` contributes at most `t/2`. -/
theorem AvgMult.level_subset (h : AvgMult σ m R a b) (hb : 0 < b) {f : R3 → ℂ}
    (hfm : Measurable f) (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    {p : Ω × R3 | t < ‖avgOp m p.1 f p.2‖} ⊆
      {p | ENNReal.ofReal (t / 2) ^ 2 ≤
        ‖avgOp m p.1 ({x | t / (2 * b) < ‖f x‖}.indicator f) p.2‖ₑ ^ 2} := by
  intro p hp
  simp only [mem_ofPred_eq] at hp ⊢
  set s := {x | t / (2 * b) < ‖f x‖} with hs_def
  have hs : MeasurableSet s := measurableSet_hi hfm _
  have h2 : Integrable (s.indicator f) := hf.indicator hs
  have h1 : Integrable (sᶜ.indicator f) := hf.indicator hs.compl
  have hfe : f = fun y => sᶜ.indicator f y + s.indicator f y :=
    funext fun y => by rw [add_comm, indicator_self_add_compl_apply]
  have hsplit : avgOp m p.1 f p.2 =
      avgOp m p.1 (sᶜ.indicator f) p.2 + avgOp m p.1 (s.indicator f) p.2 := by
    rw [← h.avgOp_add p.1 h1 h2, ← hfe]
  have hc : ∀ x, ‖sᶜ.indicator f x‖ ≤ t / (2 * b) := fun x => by
    by_cases hx : x ∈ s
    · rw [indicator_of_notMem (show x ∉ sᶜ from fun h' => h' hx), norm_zero]; positivity
    · rw [indicator_of_mem (show x ∈ sᶜ from hx)]
      simpa [hs_def] using hx
  have hlow : ‖avgOp m p.1 (sᶜ.indicator f) p.2‖ ≤ t / 2 := by
    have := h.sup p.1 _ h1 _ hc p.2
    rw [← ENNReal.ofReal_mul hb.le, show b * (t / (2 * b)) = t / 2 by field_simp,
      ← ofReal_norm] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hhi : t / 2 < ‖avgOp m p.1 (s.indicator f) p.2‖ := by
    have := norm_add_le (avgOp m p.1 (sᶜ.indicator f) p.2) (avgOp m p.1 (s.indicator f) p.2)
    rw [← hsplit] at this
    linarith
  rw [← ofReal_norm]
  gcongr

/-- Chebyshev at level `t`. -/
theorem AvgMult.meas_level_le (h : AvgMult σ m R a b) [SFinite σ] (hb : 0 < b) {f : R3 → ℂ}
    (hfm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2) {t : ℝ} (ht : 0 < t) :
    (σ.prod volume) {p : Ω × R3 | t < ‖avgOp m p.1 f p.2‖} * ENNReal.ofReal (t ^ 2) ≤
      4 * ENNReal.ofReal a * ∫⁻ x, ‖{x | t / (2 * b) < ‖f x‖}.indicator f x‖ₑ ^ 2 := by
  set s := {x | t / (2 * b) < ‖f x‖} with hs_def
  have hs : MeasurableSet s := measurableSet_hi hfm _
  have h2 : Integrable (s.indicator f) := hf.indicator hs
  have h22 : MemLp (s.indicator f) 2 := hf2.indicator hs.nullMeasurableSet
  have hY0 : ENNReal.ofReal (t / 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hYt : ENNReal.ofReal (t / 2) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hm : AEMeasurable (fun p : Ω × R3 => ‖avgOp m p.1 (s.indicator f) p.2‖ₑ ^ 2)
      (σ.prod volume) :=
    ((h.stronglyMeasurable_avgOp h2).measurable.eNorm.pow_const 2).aemeasurable
  have hZ : ENNReal.ofReal (t ^ 2) = 4 * ENNReal.ofReal (t / 2) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ t / 2),
      show t ^ 2 = 4 * (t / 2) ^ 2 by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  calc (σ.prod volume) {p : Ω × R3 | t < ‖avgOp m p.1 f p.2‖} * ENNReal.ofReal (t ^ 2)
      ≤ (σ.prod volume) {p | ENNReal.ofReal (t / 2) ^ 2 ≤
          ‖avgOp m p.1 (s.indicator f) p.2‖ₑ ^ 2} * ENNReal.ofReal (t ^ 2) := by
        gcongr; exact fun hp => h.level_subset hb hfm hf ht hp
    _ ≤ (∫⁻ p, ‖avgOp m p.1 (s.indicator f) p.2‖ₑ ^ 2 ∂(σ.prod volume)) /
          ENNReal.ofReal (t / 2) ^ 2 * ENNReal.ofReal (t ^ 2) := by
        gcongr; exact meas_ge_le_lintegral_div hm hY0 hYt
    _ = 4 * ∫⁻ p, ‖avgOp m p.1 (s.indicator f) p.2‖ₑ ^ 2 ∂(σ.prod volume) := by
        rw [hZ, mul_comm 4, ← mul_assoc, ENNReal.div_mul_cancel hY0 hYt, mul_comm]
    _ ≤ 4 * (ENNReal.ofReal a * ∫⁻ x, ‖s.indicator f x‖ₑ ^ 2) := by
        gcongr
        rw [lintegral_prod _ hm]
        exact h.lintegral_avgOp_two_le h2 h22
    _ = _ := (mul_assoc _ _ _).symm

/-- `∫_{t>0} ∫ |f 1_{|f|>t/(2b)}|² = 2b ∫ |f|³`. -/
theorem lintegral_Ioi_hi_sq {f : R3 → ℂ} (hfm : Measurable f) (hb : 0 < b) :
    ∫⁻ t in Ioi 0, ∫⁻ x, ‖{x | t / (2 * b) < ‖f x‖}.indicator f x‖ₑ ^ 2 =
      ENNReal.ofReal (2 * b) * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
  have hG : ∀ (t : ℝ) (x : R3), ‖{x | t / (2 * b) < ‖f x‖}.indicator f x‖ₑ ^ 2 =
      (Iio (2 * b * ‖f x‖)).indicator (fun _ => ‖f x‖ₑ ^ 2) t := by
    intro t x
    by_cases hx : t / (2 * b) < ‖f x‖
    · rw [indicator_of_mem (show x ∈ {x | t / (2 * b) < ‖f x‖} from hx),
        indicator_of_mem (show t ∈ Iio (2 * b * ‖f x‖) from ?_)]
      rw [div_lt_iff₀ (by positivity)] at hx
      exact lt_of_lt_of_eq hx (by ring)
    · rw [indicator_of_notMem (show x ∉ {x | t / (2 * b) < ‖f x‖} from hx),
        indicator_of_notMem (show t ∉ Iio (2 * b * ‖f x‖) from ?_), eNorm_zero,
        zero_pow two_ne_zero]
      rw [div_lt_iff₀ (by positivity), not_lt] at hx
      rw [mem_Iio, not_lt]
      exact (by ring : 2 * b * ‖f x‖ = ‖f x‖ * (2 * b)).trans_le hx
  simp_rw [hG]
  have hmeas : AEMeasurable (Function.uncurry fun (t : ℝ) (x : R3) =>
      (Iio (2 * b * ‖f x‖)).indicator (fun _ => ‖f x‖ₑ ^ 2) t)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    change AEMeasurable (fun q : ℝ × R3 =>
      {q : ℝ × R3 | q.1 < 2 * b * ‖f q.2‖}.indicator (fun q => ‖f q.2‖ₑ ^ 2) q) _
    exact (((hfm.comp measurable_snd).eNorm.pow_const 2).indicator
      (measurableSet_lt measurable_fst
        (measurable_const.mul (hfm.comp measurable_snd).norm))).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  have hin : ∀ x, ∫⁻ t in Ioi 0, (Iio (2 * b * ‖f x‖)).indicator (fun _ => ‖f x‖ₑ ^ 2) t =
      ENNReal.ofReal (2 * b) * ‖f x‖ₑ ^ (3 : ℝ) := by
    intro x
    rw [lintegral_indicator measurableSet_Iio, setLIntegral_const,
      Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_mul (by positivity), ofReal_norm,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    ring
  simp_rw [hin]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **K0 (kill test)**: averaged `L³` bound by truncation, no complex interpolation. -/
theorem AvgMult.lintegral_avgOp_three_le (h : AvgMult σ m R a b) [SFinite σ] (hb : 0 < b)
    {f : R3 → ℂ} (hfm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ p, ‖avgOp m p.1 f p.2‖ₑ ^ (3 : ℝ) ∂(σ.prod volume) ≤
      24 * ENNReal.ofReal a * ENNReal.ofReal b * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
  have hF : Measurable (fun p : Ω × R3 => ‖avgOp m p.1 f p.2‖) :=
    (h.stronglyMeasurable_avgOp hf).measurable.norm
  have e1 : ∫⁻ p, ‖avgOp m p.1 f p.2‖ₑ ^ (3 : ℝ) ∂(σ.prod volume) =
      ∫⁻ p, ENNReal.ofReal (‖avgOp m p.1 f p.2‖ ^ (3 : ℝ)) ∂(σ.prod volume) := by
    refine lintegral_congr fun p => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have e2 : ∀ t : ℝ, t ^ ((3 : ℝ) - 1) = t ^ 2 := fun t => by
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e1, lintegral_rpow_eq_lintegral_meas_lt_mul _
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hF.aemeasurable
    (by norm_num : (0 : ℝ) < 3)]
  calc ENNReal.ofReal 3 * ∫⁻ t in Ioi 0, (σ.prod volume) {p : Ω × R3 | t < ‖avgOp m p.1 f p.2‖}
          * ENNReal.ofReal (t ^ ((3 : ℝ) - 1))
      ≤ ENNReal.ofReal 3 * ∫⁻ t in Ioi 0, 4 * ENNReal.ofReal a *
          ∫⁻ x, ‖{x | t / (2 * b) < ‖f x‖}.indicator f x‖ₑ ^ 2 := by
        gcongr ENNReal.ofReal 3 * ?_
        refine setLIntegral_mono' (measurableSet_Ioi (a := (0 : ℝ))) fun t ht => ?_
        rw [e2]
        exact h.meas_level_le hb hfm hf hf2 ht
    _ = ENNReal.ofReal 3 * (4 * ENNReal.ofReal a *
          ∫⁻ t in Ioi 0, ∫⁻ x, ‖{x | t / (2 * b) < ‖f x‖}.indicator f x‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    _ = _ := by
        rw [lintegral_Ioi_hi_sq hfm hb, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_ofNat]
        ring

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
