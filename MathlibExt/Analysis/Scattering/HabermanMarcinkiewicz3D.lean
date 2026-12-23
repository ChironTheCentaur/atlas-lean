/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Marcinkiewicz interpolation `L² ∩ L^∞ → L³` (AH81, parallel piece P1)

For Haberman's Lemma 5.1 (arXiv:1410.2201), the `L^p(O(n))` bound on `A_{λ,ν}` is interpolated
between a strong `(2,2)` bound and an `(∞,∞)` bound. This file proves the `p = 3` case for an
arbitrary (not necessarily linear) operator that is subadditive on `L² + L^∞` splittings:

* `eLpNorm_three_le_of_two_top`: if `‖T f‖₂ ≤ M₂ ‖f‖₂` on `L²`, `‖T g‖_∞ ≤ Minf ‖g‖_∞` on `L^∞`,
  and `‖T (f + g)‖ ≤ ‖T f‖ + ‖T g‖` a.e. for `f ∈ L²`, `g ∈ L^∞`, then for every `f ∈ L³`,
  `‖T f‖₃ ≤ 3 M₂^{2/3} Minf^{1/3} ‖f‖₃`.

Route: for `t > 0` split `f = f 1_{|f| > c t} + f 1_{|f| ≤ c t}` with `Minf c ≤ 1/2`, so
`ν {|T f| > t} ≤ ν {|T f₁| ≥ t/2} ≤ 4 t⁻² M₂² ∫_{|f| > ct} |f|²`, then layer cake and Tonelli give
`∫ |T f|³ ≤ (12 / c) M₂² ∫ |f|³`; `c = 1/(2 Minf)` gives the constant `24 ≤ 3³`.

The hypotheses `M₂ ≠ ∞`, `Minf ≠ ∞` are needed: with `M₂ = 0`, `Minf = ∞` the right side is `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set
open scoped ENNReal NNReal

section Marcinkiewicz

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- The split `f = f 1_{c t < |f|} + f 1_{|f| ≤ c t}` used at height `t`. -/
def habBigPart (f : α → ℂ) (s : ℝ) : α → ℂ := {x | s < ‖f x‖}.indicator f

/-- The bounded part of the split. -/
def habSmallPart (f : α → ℂ) (s : ℝ) : α → ℂ := {x | s < ‖f x‖}ᶜ.indicator f

theorem habBigPart_add_habSmallPart (f : α → ℂ) (s : ℝ) :
    habBigPart f s + habSmallPart f s = f :=
  Set.indicator_self_add_compl _ f

theorem nullMeasurableSet_habBig {f : α → ℂ} (hf : AEStronglyMeasurable f μ) (s : ℝ) :
    NullMeasurableSet {x | s < ‖f x‖} μ :=
  nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable

theorem memLp_habBigPart_three {f : α → ℂ} (hf : MemLp f 3 μ) (s : ℝ) :
    MemLp (habBigPart f s) 3 μ :=
  hf.mono (hf.aestronglyMeasurable.indicator₀ (nullMeasurableSet_habBig hf.aestronglyMeasurable s))
    (Filter.Eventually.of_forall fun x => by
      unfold habBigPart; by_cases hx : x ∈ {x | s < ‖f x‖} <;> simp [hx])

theorem memLp_habSmallPart_three {f : α → ℂ} (hf : MemLp f 3 μ) (s : ℝ) :
    MemLp (habSmallPart f s) 3 μ :=
  hf.mono (hf.aestronglyMeasurable.indicator₀
      (nullMeasurableSet_habBig hf.aestronglyMeasurable s).compl)
    (Filter.Eventually.of_forall fun x => by
      unfold habSmallPart; by_cases hx : x ∈ {x | s < ‖f x‖}ᶜ <;> simp [hx])

theorem norm_habSmallPart_le (f : α → ℂ) {s : ℝ} (hs : 0 ≤ s) (x : α) :
    ‖habSmallPart f s x‖ ≤ s := by
  unfold habSmallPart
  by_cases hx : x ∈ {x | s < ‖f x‖}ᶜ
  · rw [indicator_of_mem hx]; simpa using hx
  · rw [indicator_of_notMem hx]; simpa using hs

theorem memLp_habSmallPart_top {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {s : ℝ}
    (hs : 0 ≤ s) : MemLp (habSmallPart f s) ⊤ μ :=
  memLp_top_of_bound (hf.indicator₀ (nullMeasurableSet_habBig hf s).compl) s
    (Filter.Eventually.of_forall (norm_habSmallPart_le f hs))

theorem eLpNorm_habSmallPart_top_le {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {s : ℝ}
    (hs : 0 ≤ s) : eLpNorm (habSmallPart f s) ⊤ μ ≤ ENNReal.ofReal s := by
  unfold habSmallPart
  rw [eLpNorm_exponent_top (hf.indicator₀ (nullMeasurableSet_habBig hf s).compl)]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (norm_habSmallPart_le f hs))

/-- Pointwise: `|f 1_{s<|f|}|² · s ≤ |f|³`. -/
theorem enorm_habBigPart_sq_mul_le (f : α → ℂ) (s : ℝ) (x : α) :
    ‖habBigPart f s x‖ₑ ^ 2 * ENNReal.ofReal s ≤ ‖f x‖ₑ ^ 3 := by
  unfold habBigPart
  by_cases hx : x ∈ {x | s < ‖f x‖}
  · rw [indicator_of_mem hx]
    have hx' : s < ‖f x‖ := hx
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := norm_nonneg (f x)
    nlinarith [sq_nonneg ‖f x‖]
  · rw [indicator_of_notMem hx]; simp

theorem lintegral_enorm_three_ne_top {f : α → ℂ} (hf : MemLp f 3 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ ≠ ⊤ := by
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    at h
  have h' := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ) < 1 / (3 : ℝ≥0∞).toReal)).1 h
  have e : ((3 : ℝ≥0∞).toReal) = ((3 : ℕ) : ℝ) := by norm_num
  simp_rw [e, ENNReal.rpow_natCast] at h'
  exact h'.ne

theorem lintegral_habBigPart_sq_ne_top {f : α → ℂ} (hf : MemLp f 3 μ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ‖habBigPart f s x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
  have h3 : ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ ≠ ⊤ := lintegral_enorm_three_ne_top hf
  have hle : ∫⁻ x, ‖habBigPart f s x‖ₑ ^ 2 ∂μ ≤
      (ENNReal.ofReal s)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hs).ne')]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hs).ne') (Or.inl ENNReal.ofReal_ne_top)]
    exact enorm_habBigPart_sq_mul_le f s x
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hs).ne') h3) hle

theorem memLp_habBigPart_two {f : α → ℂ} (hf : MemLp f 3 μ) {s : ℝ} (hs : 0 < s) :
    MemLp (habBigPart f s) 2 μ := by
  rw [memLp_iff]
  unfold habBigPart
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (hf.aestronglyMeasurable.indicator₀ (nullMeasurableSet_habBig hf.aestronglyMeasurable s))]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  simpa [habBigPart] using lintegral_habBigPart_sq_ne_top hf hs


/-- `‖g‖₂² = ∫ ‖g‖²` for an a.e.-strongly-measurable `g`. -/
theorem eLpNorm_two_sq_eq {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} {g : γ → ℂ}
    (hg : AEStronglyMeasurable g ρ) : eLpNorm g 2 ρ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ρ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Distribution bound at height `t`: `ν {t < |T f|} t² ≤ 4 M₂² ∫ |f 1_{ct<|f|}|²`. -/
theorem meas_lt_norm_mul_sq_le (T : (α → ℂ) → β → ℂ)
    (hadd : ∀ f g, MemLp f 2 μ → MemLp g ⊤ μ → ∀ᵐ y ∂ν, ‖T (f + g) y‖ ≤ ‖T f y‖ + ‖T g y‖)
    (hmeas : ∀ f, MemLp f 3 μ → AEStronglyMeasurable (T f) ν)
    {M₂ Minf : ℝ≥0∞}
    (h2 : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 ν ≤ M₂ * eLpNorm f 2 μ)
    (hinf : ∀ f, MemLp f ⊤ μ → eLpNorm (T f) ⊤ ν ≤ Minf * eLpNorm f ⊤ μ)
    {c : ℝ} (hc : 0 < c) (hcM : Minf * ENNReal.ofReal c ≤ 2⁻¹)
    {f : α → ℂ} (hf : MemLp f 3 μ) {t : ℝ} (ht : 0 < t) :
    ν {y | t < ‖T f y‖} * ENNReal.ofReal (t ^ 2) ≤
      4 * M₂ ^ 2 * ∫⁻ x, ‖habBigPart f (c * t) x‖ₑ ^ 2 ∂μ := by
  have hs : 0 < c * t := mul_pos hc ht
  set f₁ := habBigPart f (c * t)
  set f₂ := habSmallPart f (c * t)
  have hf₁ : MemLp f₁ 2 μ := memLp_habBigPart_two hf hs
  have hf₂ : MemLp f₂ ⊤ μ := memLp_habSmallPart_top hf.aestronglyMeasurable hs.le
  have hT : T f = T (f₁ + f₂) := by rw [habBigPart_add_habSmallPart]
  -- the bounded part stays below `t/2`
  have hsmall : ∀ᵐ y ∂ν, ‖T f₂ y‖ ≤ t / 2 := by
    have hb : eLpNorm (T f₂) ⊤ ν ≤ ENNReal.ofReal (t / 2) := by
      calc eLpNorm (T f₂) ⊤ ν ≤ Minf * eLpNorm f₂ ⊤ μ := hinf f₂ hf₂
        _ ≤ Minf * ENNReal.ofReal (c * t) := by
          gcongr; exact eLpNorm_habSmallPart_top_le hf.aestronglyMeasurable hs.le
        _ = Minf * ENNReal.ofReal c * ENNReal.ofReal t := by
          rw [ENNReal.ofReal_mul hc.le, mul_assoc]
        _ ≤ 2⁻¹ * ENNReal.ofReal t := by gcongr
        _ = ENNReal.ofReal (t / 2) := by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos
            (by norm_num)]
          norm_num
    filter_upwards [(ae_le_eLpNormEssSup (μ := ν) (f := T f₂))] with y hy
    have := (hy.trans eLpNormEssSup_le_eLpNorm_top).trans hb
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  have hsub : ∀ᵐ y ∂ν, y ∈ {y | t < ‖T f y‖} →
      y ∈ {y | ENNReal.ofReal (t / 2) ≤ ‖T f₁ y‖ₑ} := by
    filter_upwards [hadd f₁ f₂ hf₁ hf₂, hsmall] with y hy hy2 hyt
    change t < ‖T f y‖ at hyt
    rw [hT] at hyt
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcheb := mul_meas_ge_le_pow_eLpNorm' ν (p := 2) (by norm_num) (by norm_num)
    (f := T f₁) (ENNReal.ofReal (t / 2))
  have e2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [e2, ENNReal.rpow_natCast] at hcheb
  have hm₁ : AEStronglyMeasurable (T f₁) ν := hmeas f₁ (memLp_habBigPart_three hf _)
  have ht2 : ENNReal.ofReal (t ^ 2) = 4 * ENNReal.ofReal (t / 2) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc ν {y | t < ‖T f y‖} * ENNReal.ofReal (t ^ 2)
      ≤ ν {y | ENNReal.ofReal (t / 2) ≤ ‖T f₁ y‖ₑ} * ENNReal.ofReal (t ^ 2) := by
        exact mul_le_mul_left (measure_mono_ae hsub) _
    _ = 4 * (ENNReal.ofReal (t / 2) ^ 2 * ν {y | ENNReal.ofReal (t / 2) ≤ ‖T f₁ y‖ₑ}) := by
        rw [ht2]; ring
    _ ≤ 4 * eLpNorm (T f₁) 2 ν ^ 2 := by gcongr
    _ ≤ 4 * (M₂ * eLpNorm f₁ 2 μ) ^ 2 := by gcongr; exact h2 f₁ hf₁
    _ = 4 * M₂ ^ 2 * ∫⁻ x, ‖f₁ x‖ₑ ^ 2 ∂μ := by
        rw [mul_pow, eLpNorm_two_sq_eq hf₁.aestronglyMeasurable, mul_assoc]

/-- Tonelli: `∫_{t>0} ∫ |f 1_{ct<|f|}|² dμ dt = c⁻¹ ∫ |f|³`. -/
theorem lintegral_Ioi_lintegral_habBigPart [SFinite μ] {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ‖habBigPart f (c * t) x‖ₑ ^ 2 ∂μ =
      (ENNReal.ofReal c)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ := by
  set f' := hf.mk f
  have hfe : f =ᵐ[μ] f' := hf.ae_eq_mk
  have hf'm : Measurable f' := hf.stronglyMeasurable_mk.measurable
  have hstep : ∀ t : ℝ, ∫⁻ x, ‖habBigPart f (c * t) x‖ₑ ^ 2 ∂μ =
      ∫⁻ x, {p : ℝ × α | c * p.1 < ‖f' p.2‖}.indicator (fun p => ‖f' p.2‖ₑ ^ 2) (t, x) ∂μ := by
    intro t
    refine lintegral_congr_ae ?_
    filter_upwards [hfe] with x hx
    unfold habBigPart
    by_cases h : c * t < ‖f x‖
    · rw [indicator_of_mem (show x ∈ {x | c * t < ‖f x‖} from h),
        indicator_of_mem (show (t, x) ∈ {p : ℝ × α | c * p.1 < ‖f' p.2‖} by
          simpa [← hx] using h), hx]
    · rw [indicator_of_notMem (show x ∉ {x | c * t < ‖f x‖} from h),
        indicator_of_notMem (show (t, x) ∉ {p : ℝ × α | c * p.1 < ‖f' p.2‖} by
          simpa [← hx] using h)]
      simp
  simp_rw [hstep]
  have hmeasS : MeasurableSet {p : ℝ × α | c * p.1 < ‖f' p.2‖} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hmeasF : Measurable fun p : ℝ × α =>
      {p : ℝ × α | c * p.1 < ‖f' p.2‖}.indicator (fun p => ‖f' p.2‖ₑ ^ 2) p :=
    (by fun_prop : Measurable fun p : ℝ × α => ‖f' p.2‖ₑ ^ 2).indicator hmeasS
  rw [lintegral_lintegral_swap (f := fun (t : ℝ) (x : α) =>
    {p : ℝ × α | c * p.1 < ‖f' p.2‖}.indicator (fun p => ‖f' p.2‖ₑ ^ 2) (t, x))
    hmeasF.aemeasurable]
  have hinner : ∀ x : α, ∫⁻ t in Ioi (0 : ℝ),
      {p : ℝ × α | c * p.1 < ‖f' p.2‖}.indicator (fun p => ‖f' p.2‖ₑ ^ 2) (t, x) =
      (ENNReal.ofReal c)⁻¹ * ‖f' x‖ₑ ^ 3 := by
    intro x
    have heq : (fun t : ℝ =>
        {p : ℝ × α | c * p.1 < ‖f' p.2‖}.indicator (fun p => ‖f' p.2‖ₑ ^ 2) (t, x)) =
        (Iio (‖f' x‖ / c)).indicator (fun _ => ‖f' x‖ₑ ^ 2) := by
      funext t
      by_cases h : c * t < ‖f' x‖
      · have h' : t < ‖f' x‖ / c := by rw [lt_div_iff₀ hc]; linarith
        rw [indicator_of_mem (show (t, x) ∈ {p : ℝ × α | c * p.1 < ‖f' p.2‖} from h),
          indicator_of_mem (show t ∈ Iio (‖f' x‖ / c) from h')]
      · have h' : ¬ t < ‖f' x‖ / c := by rw [lt_div_iff₀ hc]; linarith
        rw [indicator_of_notMem (show (t, x) ∉ {p : ℝ × α | c * p.1 < ‖f' p.2‖} from h),
          indicator_of_notMem (show t ∉ Iio (‖f' x‖ / c) from h')]
    rw [heq, lintegral_indicator_const measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_div_of_pos hc, ofReal_norm]
    rw [div_eq_mul_inv]
    ring
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hfe] with x hx
  rw [hx]

/-- The `L³` integral bound for one admissible splitting constant `c`. -/
theorem lintegral_enorm_three_le_of_two_top (T : (α → ℂ) → β → ℂ)
    [SFinite μ]
    (hadd : ∀ f g, MemLp f 2 μ → MemLp g ⊤ μ → ∀ᵐ y ∂ν, ‖T (f + g) y‖ ≤ ‖T f y‖ + ‖T g y‖)
    (hmeas : ∀ f, MemLp f 3 μ → AEStronglyMeasurable (T f) ν)
    {M₂ Minf : ℝ≥0∞} (hM₂ : M₂ ≠ ⊤)
    (h2 : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 ν ≤ M₂ * eLpNorm f 2 μ)
    (hinf : ∀ f, MemLp f ⊤ μ → eLpNorm (T f) ⊤ ν ≤ Minf * eLpNorm f ⊤ μ)
    {c : ℝ} (hc : 0 < c) (hcM : Minf * ENNReal.ofReal c ≤ 2⁻¹)
    {f : α → ℂ} (hf : MemLp f 3 μ) :
    ∫⁻ y, ‖T f y‖ₑ ^ 3 ∂ν ≤
      12 * M₂ ^ 2 * (ENNReal.ofReal c)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ := by
  have hm : AEStronglyMeasurable (T f) ν := hmeas f hf
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul ν (f := fun y => ‖T f y‖)
    (Filter.Eventually.of_forall fun y => norm_nonneg _) hm.norm.aemeasurable
    (p := 3) (by norm_num)
  have hlhs : ∫⁻ y, ‖T f y‖ₑ ^ 3 ∂ν = ∫⁻ y, ENNReal.ofReal (‖T f y‖ ^ (3 : ℝ)) ∂ν := by
    refine lintegral_congr fun y => ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlhs, hlc]
  have hM4 : 4 * M₂ ^ 2 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hM₂)
  calc ENNReal.ofReal 3 * ∫⁻ t in Ioi 0, ν {a | t < ‖T f a‖} * ENNReal.ofReal (t ^ (3 - 1 : ℝ))
      ≤ ENNReal.ofReal 3 * ∫⁻ t in Ioi (0 : ℝ),
          4 * M₂ ^ 2 * ∫⁻ x, ‖habBigPart f (c * t) x‖ₑ ^ 2 ∂μ := by
        refine mul_le_mul_right ?_ _
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [show (3 - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact meas_lt_norm_mul_sq_le T hadd hmeas h2 hinf hc hcM hf ht
    _ = 12 * M₂ ^ 2 * (ENNReal.ofReal c)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ := by
        rw [lintegral_const_mul' _ _ hM4,
          lintegral_Ioi_lintegral_habBigPart hf.aestronglyMeasurable hc,
          show ENNReal.ofReal 3 = 3 by norm_num]
        ring_nf

/-- `(∫ |g|³)^{1/3} = ‖g‖₃`. -/
theorem eLpNorm_three_eq {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} {g : γ → ℂ}
    (hg : AEStronglyMeasurable g ρ) :
    eLpNorm g 3 ρ = (∫⁻ x, ‖g x‖ₑ ^ 3 ∂ρ) ^ (1 / 3 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  have e : ((3 : ℝ≥0∞).toReal) = ((3 : ℕ) : ℝ) := by norm_num
  simp_rw [e, ENNReal.rpow_natCast]
  norm_num

/-- **Marcinkiewicz-type interpolation `(2,2) + (∞,∞) ⇒ (3,3)`** for a subadditive operator
(Haberman Lemma 5.1's interpolation step, `p = 3`). The constant is `3 ≥ 24^{1/3}`. -/
theorem eLpNorm_three_le_of_two_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (T : (α → ℂ) → β → ℂ)
    (hadd : ∀ f g, MemLp f 2 μ → MemLp g ⊤ μ → ∀ᵐ y ∂ν, ‖T (f + g) y‖ ≤ ‖T f y‖ + ‖T g y‖)
    (hmeas : ∀ f, MemLp f 3 μ → AEStronglyMeasurable (T f) ν)
    {M₂ Minf : ℝ≥0∞} (hM₂ : M₂ ≠ ⊤) (hMinf : Minf ≠ ⊤)
    (h2 : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 ν ≤ M₂ * eLpNorm f 2 μ)
    (hinf : ∀ f, MemLp f ⊤ μ → eLpNorm (T f) ⊤ ν ≤ Minf * eLpNorm f ⊤ μ) :
    ∀ f, MemLp f 3 μ →
      eLpNorm (T f) 3 ν ≤ 3 * M₂ ^ (2 / 3 : ℝ) * Minf ^ (1 / 3 : ℝ) * eLpNorm f 3 μ := by
  intro f hf
  have hK : ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ ≠ ⊤ := lintegral_enorm_three_ne_top hf
  rw [eLpNorm_three_eq (hmeas f hf), eLpNorm_three_eq hf.aestronglyMeasurable]
  rcases eq_or_ne Minf 0 with h0 | h0
  · -- `Minf = 0`: every `c > 0` is admissible, so `∫ |T f|³ = 0`.
    have hzero : ∫⁻ y, ‖T f y‖ₑ ^ 3 ∂ν = 0 := by
      set K := 12 * M₂ ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ with hKdef
      have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.pow_ne_top hM₂)) hK
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      set c : ℝ := (K.toReal + 1) / ε with hc
      have hcpos : 0 < c := div_pos (by positivity) (by exact_mod_cast hε)
      have hb := lintegral_enorm_three_le_of_two_top T hadd hmeas hM₂ h2 hinf hcpos
        (by simp [h0]) hf
      calc ∫⁻ y, ‖T f y‖ₑ ^ 3 ∂ν ≤ 12 * M₂ ^ 2 * (ENNReal.ofReal c)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ := hb
        _ = ENNReal.ofReal (K.toReal * (ε / (K.toReal + 1))) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKt, hc,
            ← ENNReal.ofReal_inv_of_pos hcpos, inv_div, hKdef]
          ring
        _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have := ENNReal.toReal_nonneg (a := K)
          have hε' : (0 : ℝ) ≤ ε := hε.le
          nlinarith
        _ = 0 + (ε : ℝ≥0∞) := by rw [zero_add, ENNReal.ofReal_coe_nnreal]
    rw [hzero, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  · -- `c = 1 / (2 Minf)`.
    set m : ℝ := Minf.toReal with hm
    have hmpos : 0 < m := ENNReal.toReal_pos h0 hMinf
    have hMm : Minf = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMinf).symm
    have hcpos : 0 < 1 / (2 * m) := by positivity
    have hcM : Minf * ENNReal.ofReal (1 / (2 * m)) ≤ 2⁻¹ := by
      rw [hMm, ← ENNReal.ofReal_mul hmpos.le, show m * (1 / (2 * m)) = 2⁻¹ by field_simp,
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have hb := lintegral_enorm_three_le_of_two_top T hadd hmeas hM₂ h2 hinf hcpos hcM hf
    have hinv : (ENNReal.ofReal (1 / (2 * m)))⁻¹ = 2 * Minf := by
      rw [← ENNReal.ofReal_inv_of_pos hcpos, one_div, inv_inv, ENNReal.ofReal_mul (by norm_num),
        hMm]
      norm_num
    rw [hinv] at hb
    have hb' : ∫⁻ y, ‖T f y‖ₑ ^ 3 ∂ν ≤ 27 * (M₂ ^ 2 * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ) := by
      refine hb.trans ?_
      calc 12 * M₂ ^ 2 * (2 * Minf) * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ
          = 24 * (M₂ ^ 2 * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ) := by ring
        _ ≤ 27 * (M₂ ^ 2 * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ) := by gcongr; norm_num
    calc (∫⁻ y, ‖T f y‖ₑ ^ 3 ∂ν) ^ (1 / 3 : ℝ)
        ≤ (27 * (M₂ ^ 2 * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ)) ^ (1 / 3 : ℝ) := by gcongr
      _ = 3 * M₂ ^ (2 / 3 : ℝ) * Minf ^ (1 / 3 : ℝ) * (∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ) ^ (1 / 3 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        have h27 : (27 : ℝ≥0∞) ^ (1 / 3 : ℝ) = 3 := by
          rw [show (27 : ℝ≥0∞) = 3 ^ (3 : ℝ) by norm_num, ← ENNReal.rpow_mul]; norm_num
        have hM : (M₂ ^ 2) ^ (1 / 3 : ℝ) = M₂ ^ (2 / 3 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        rw [h27, hM]
        ring

end Marcinkiewicz

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
