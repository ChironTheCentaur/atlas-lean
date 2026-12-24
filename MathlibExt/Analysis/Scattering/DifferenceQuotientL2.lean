/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Difference quotients in `L²` (`AH79B` rung 3a)

First rung of the interior-regularity step of the AH79B interior route (see
`HANDOFF_R2D.md`): the difference-quotient toolkit used in Evans §6.3.1, on a finite-dimensional
real normed space `E` with any additive Haar measure `μ` (so in particular `ℝ³` with volume).

For a direction `e : E` and step `h : ℝ` the difference quotient is
`dq e h f x = h⁻¹ • (f (x + h • e) - f x)`.

## Main results

* `dq_mul` — discrete product rule.
* `integral_dq_mul` — discrete integration by parts
  `∫ (dq e h f) g = - ∫ f (dq e (-h) g)` (translation invariance of `μ`).
* `fderiv_dq` — for `f` differentiable, the derivative of `dq e h f` is `dq e h (fderiv f)`.
* `lintegral_set_dq_sq_le` — the local `L²` bound: if every point of `S`, moved by `t h e` for any
  `t ∈ [0,1]`, stays in `T`, then for `C¹` `f`
  `∫_S ‖dq e h f‖² ≤ ∫_T ‖∂_e f‖²`; `lintegral_dq_sq_le` is the global form.
* `lintegral_fderiv_sq_le_of_dq` — the converse used for regularity: a uniform bound
  `∫ ‖dq e (1/(n+1)) g‖² ≤ C` for a differentiable `g` gives `∫ ‖∂_e g‖² ≤ C` (Fatou, any measure).
  Applied to mollifications this replaces the weak-compactness step of Evans 6.3.1 Thm 3(ii).

Nothing here concerns elliptic equations: no statement about weak solutions, and in particular
nothing about `SolenoidalInjective` or `HasGaugeSolenoidalSplit` (both remain open).
-/

set_option autoImplicit false

public section

namespace MathlibExt.Analysis.Scattering.DifferenceQuotientL2

open MeasureTheory Filter Topology Set

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The difference quotient of `f` in direction `e` with step `h`. -/
@[expose] def dq (e : E) (h : ℝ) (f : E → F) (x : E) : F := h⁻¹ • (f (x + h • e) - f x)

theorem dq_apply (e : E) (h : ℝ) (f : E → F) (x : E) :
    dq e h f x = h⁻¹ • (f (x + h • e) - f x) := rfl

theorem dq_add (e : E) (h : ℝ) (f g : E → F) : dq e h (f + g) = dq e h f + dq e h g := by
  funext x; simp only [dq, Pi.add_apply]; rw [← smul_add]; congr 1; abel

theorem dq_smul (e : E) (h c : ℝ) (f : E → F) : dq e h (c • f) = c • dq e h f := by
  funext x; simp only [dq, Pi.smul_apply]; rw [← smul_sub, smul_comm]

/-- Discrete product rule. -/
theorem dq_mul (e : E) (h : ℝ) (f g : E → ℝ) (x : E) :
    dq e h (fun y => f y * g y) x = f (x + h • e) * dq e h g x + dq e h f x * g x := by
  simp only [dq, smul_eq_mul]; ring

/-- Discrete integration by parts against a translation-invariant measure. -/
theorem integral_dq_mul [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddRightInvariant] (e : E) (h : ℝ) (f g : E → ℝ)
    (h1 : Integrable (fun x => f (x + h • e) * g x) μ) (h2 : Integrable (fun x => f x * g x) μ) :
    ∫ x, dq e h f x * g x ∂μ = - ∫ x, f x * dq e (-h) g x ∂μ := by
  set G : E → ℝ := fun x => f x * g (x + (-h) • e) with hG
  have hshift : ∀ x, G (x + h • e) = f (x + h • e) * g x := by
    intro x; simp only [hG, neg_smul, add_neg_cancel_right]
  have hGint : Integrable G μ := by
    have : Integrable (fun x => G (x + h • e)) μ := by simpa only [hshift] using h1
    have h3 := this.comp_add_right (-(h • e))
    simpa only [neg_add_cancel_right] using h3
  have hGeq : ∫ x, f (x + h • e) * g x ∂μ = ∫ x, G x ∂μ := by
    simp_rw [← hshift]; exact integral_add_right_eq_self G (h • e)
  have lhs : ∫ x, dq e h f x * g x ∂μ
      = h⁻¹ * (∫ x, f (x + h • e) * g x ∂μ - ∫ x, f x * g x ∂μ) := by
    rw [← integral_sub h1 h2, ← integral_const_mul]; congr 1; funext x
    simp only [dq, smul_eq_mul]; ring
  have rhs : ∫ x, f x * dq e (-h) g x ∂μ = (-h)⁻¹ * (∫ x, G x ∂μ - ∫ x, f x * g x ∂μ) := by
    rw [← integral_sub hGint h2, ← integral_const_mul]; congr 1; funext x
    simp only [dq, smul_eq_mul, hG]; ring
  rw [lhs, rhs, hGeq, inv_neg]; ring

/-- The derivative of a difference quotient is the difference quotient of the derivative. -/
theorem hasFDerivAt_dq {f : E → F} (hf : Differentiable ℝ f) (e : E) (h : ℝ) (x : E) :
    HasFDerivAt (dq e h f) (dq e h (fderiv ℝ f) x) x := by
  have h1 : HasFDerivAt (fun y => f (y + h • e)) (fderiv ℝ f (x + h • e)) x := by
    change HasFDerivAt (f ∘ fun y => y + h • e) _ x
    exact (hf (x + h • e)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (h • e))
  have h2 := (h1.sub (hf x).hasFDerivAt).const_smul h⁻¹
  exact h2

theorem fderiv_dq {f : E → F} (hf : Differentiable ℝ f) (e : E) (h : ℝ) (x : E) :
    fderiv ℝ (dq e h f) x = dq e h (fderiv ℝ f) x :=
  (hasFDerivAt_dq hf e h x).fderiv

/-! ### The `L²` bound for `C¹` functions -/

/-- Fundamental theorem of calculus along the segment: for `h ≠ 0`,
`dq e h f x = ∫₀¹ ∂_e f (x + t h e) dt`. -/
theorem dq_eq_integral [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) (e : E) {h : ℝ}
    (hh : h ≠ 0) (x : E) :
    dq e h f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + (t * h) • e) e := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont : Continuous (fun t : ℝ => fderiv ℝ f (x + (t * h) • e) (h • e)) := by
    have := hf.continuous_fderiv one_ne_zero
    fun_prop
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (x + (s * h) • e))
      (fderiv ℝ f (x + (t * h) • e) (h • e)) t := by
    intro t _
    have hin : HasDerivAt (fun s : ℝ => x + (s * h) • e) (h • e) t := by
      have := (hasDerivAt_mul_const (x := t) h).smul_const e
      simpa using this.const_add x
    change HasDerivAt (f ∘ fun s : ℝ => x + (s * h) • e) _ t
    exact (hdiff (x + (t * h) • e)).hasFDerivAt.comp_hasDerivAt t hin
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, zero_smul, add_zero] at hFTC
  rw [dq, ← hFTC]
  simp_rw [map_smul]
  rw [intervalIntegral.integral_smul, smul_smul, inv_mul_cancel₀ hh, one_smul]

/-- `(∫₀¹ a)² ≤ ∫₀¹ a²` for continuous real `a` (expand `∫₀¹ (a - c)² ≥ 0`). -/
theorem sq_intervalIntegral_le {a : ℝ → ℝ} (ha : Continuous a) :
    (∫ t in (0 : ℝ)..1, a t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, a t ^ 2 := by
  set c := ∫ t in (0 : ℝ)..1, a t
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (a t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  have hexp : ∫ t in (0 : ℝ)..1, (a t - c) ^ 2
      = (∫ t in (0 : ℝ)..1, a t ^ 2) - 2 * c * c + c ^ 2 := by
    have e1 : ∀ t, (a t - c) ^ 2 = (a t ^ 2 - (2 * c) * a t) + c ^ 2 := fun t => by ring
    simp_rw [e1]
    have i1 : IntervalIntegrable (fun t => a t ^ 2) MeasureSpace.volume 0 1 :=
      (ha.pow 2).intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun t => (2 * c) * a t) MeasureSpace.volume 0 1 :=
      (continuous_const.mul ha).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rfl
  nlinarith [hnn, hexp]

/-- Pointwise bound `‖dq e h f x‖² ≤ ∫₀¹ ‖∂_e f (x + t h e)‖² dt`. -/
theorem norm_dq_sq_le [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) (e : E) {h : ℝ}
    (hh : h ≠ 0) (x : E) :
    ‖dq e h f x‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + (t * h) • e) e‖ ^ 2 := by
  have hcont : Continuous (fun t : ℝ => ‖fderiv ℝ f (x + (t * h) • e) e‖) := by
    have := hf.continuous_fderiv one_ne_zero
    fun_prop
  rw [dq_eq_integral hf e hh x]
  calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ f (x + (t * h) • e) e‖ ^ 2
      ≤ (∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + (t * h) • e) e‖) ^ 2 := by
        gcongr
        exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ _ := sq_intervalIntegral_le hcont

omit [NormedSpace ℝ E] in
/-- Shifting a set integral: if `S + v ⊆ T` then `∫_S g(x + v) ≤ ∫_T g`. -/
theorem setLIntegral_comp_add_le [MeasurableSpace E] (μ : Measure E) [μ.IsAddRightInvariant]
    [MeasurableAdd E] {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T) (v : E)
    (hST : ∀ x ∈ S, x + v ∈ T) (g : E → ENNReal) :
    ∫⁻ x in S, g (x + v) ∂μ ≤ ∫⁻ x in T, g x ∂μ := by
  calc ∫⁻ x in S, g (x + v) ∂μ = ∫⁻ x, S.indicator (fun y => g (y + v)) x ∂μ :=
        (lintegral_indicator hS _).symm
    _ ≤ ∫⁻ x, T.indicator g (x + v) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, indicator_of_mem (hST x hx)]
        · rw [indicator_of_notMem hx]; exact bot_le
    _ = ∫⁻ x, T.indicator g x ∂μ := lintegral_add_right_eq_self (T.indicator g) v
    _ = ∫⁻ x in T, g x ∂μ := lintegral_indicator hT g

/-- **Local `L²` bound for difference quotients.** If every point of `S` moved by `(t h) e`,
`t ∈ [0,1]`, lies in `T`, then `∫_S ‖dq e h f‖² ≤ ∫_T ‖∂_e f‖²` for `C¹` `f` (`h ≠ 0`). -/
theorem lintegral_set_dq_sq_le [CompleteSpace F] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddRightInvariant] [SFinite μ]
    {f : E → F} (hf : ContDiff ℝ 1 f) (e : E) {h : ℝ} (hh : h ≠ 0) {S T : Set E}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + (t * h) • e ∈ T) :
    ∫⁻ x in S, ENNReal.ofReal (‖dq e h f x‖ ^ 2) ∂μ
      ≤ ∫⁻ x in T, ENNReal.ofReal (‖fderiv ℝ f x e‖ ^ 2) ∂μ := by
  have hfd := hf.continuous_fderiv one_ne_zero
  set b : E → ℝ → ℝ := fun x t => ‖fderiv ℝ f (x + (t * h) • e) e‖ ^ 2 with hb
  have hbc : Continuous (Function.uncurry b) := by
    simp only [hb, Function.uncurry_def]; fun_prop
  have hbx : ∀ x, Continuous (b x) := fun x => hbc.comp (Continuous.prodMk_right x)
  set C := ∫⁻ x in T, ENNReal.ofReal (‖fderiv ℝ f x e‖ ^ 2) ∂μ
  -- step 1: pointwise bound by a lintegral over `t ∈ (0,1]`
  have step1 : ∀ x, ENNReal.ofReal (‖dq e h f x‖ ^ 2)
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (b x t) := by
    intro x
    have hint : IntegrableOn (b x) (Ioc (0 : ℝ) 1) :=
      ((hbx x).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t => sq_nonneg _), ← intervalIntegral.integral_of_le zero_le_one]
    exact ENNReal.ofReal_le_ofReal (norm_dq_sq_le hf e hh x)
  calc ∫⁻ x in S, ENNReal.ofReal (‖dq e h f x‖ ^ 2) ∂μ
      ≤ ∫⁻ x in S, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (b x t)) ∂μ :=
        lintegral_mono fun x => step1 x
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, (∫⁻ x in S, ENNReal.ofReal (b x t) ∂μ) := by
        refine lintegral_lintegral_swap ?_
        exact (ENNReal.continuous_ofReal.comp hbc).measurable.aemeasurable
    _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, C := by
        refine setLIntegral_mono measurable_const fun t ht => ?_
        exact setLIntegral_comp_add_le μ hS hT ((t * h) • e)
          (fun x hx => hST x hx t (Ioc_subset_Icc_self ht))
          (fun y => ENNReal.ofReal (‖fderiv ℝ f y e‖ ^ 2))
    _ = C := by simp [Real.volume_Ioc]

/-- Global form of `lintegral_set_dq_sq_le`: `‖dq e h f‖_{L²} ≤ ‖∂_e f‖_{L²}`. -/
theorem lintegral_dq_sq_le [CompleteSpace F] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddRightInvariant] [SFinite μ]
    {f : E → F} (hf : ContDiff ℝ 1 f) (e : E) {h : ℝ} (hh : h ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (‖dq e h f x‖ ^ 2) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x e‖ ^ 2) ∂μ := by
  have := lintegral_set_dq_sq_le μ hf e hh MeasurableSet.univ MeasurableSet.univ
    (fun _ _ _ _ => mem_univ _)
  simpa only [Measure.restrict_univ] using this

/-- Difference quotients converge to the directional derivative along `h = 1/(n+1)`. -/
theorem tendsto_dq {g : E → F} {x : E} (hg : DifferentiableAt ℝ g x) (e : E) :
    Tendsto (fun n : ℕ => dq e (1 / ((n : ℝ) + 1)) g x) atTop (𝓝 (fderiv ℝ g x e)) := by
  have hline : HasDerivAt (fun s : ℝ => g (x + s • e)) (fderiv ℝ g x e) 0 := by
    have hin : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have := (by simpa using hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e))
    change HasDerivAt (g ∘ fun s : ℝ => x + s • e) _ 0
    exact this.comp_hasDerivAt (0 : ℝ) hin
  have hslope := hline.tendsto_slope_zero
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => ?_)
    exact (Nat.one_div_pos_of_nat).ne'
  have := hslope.comp hseq
  refine this.congr fun n => ?_
  simp [dq, Function.comp]

/-- **Fatou converse.** A uniform `L²` bound on the difference quotients `dq e (1/(n+1)) g` of a
differentiable `g` bounds `∫ ‖∂_e g‖²` by the same constant, for any measure. -/
theorem lintegral_fderiv_sq_le_of_dq [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) {g : E → F} (hg : ContDiff ℝ 1 g) (e : E) {C : ENNReal}
    (hb : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (‖dq e (1 / ((n : ℝ) + 1)) g x‖ ^ 2) ∂ν ≤ C) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ g x e‖ ^ 2) ∂ν ≤ C := by
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hpt : ∀ x, Tendsto (fun n : ℕ => ENNReal.ofReal (‖dq e (1 / ((n : ℝ) + 1)) g x‖ ^ 2))
      atTop (𝓝 (ENNReal.ofReal (‖fderiv ℝ g x e‖ ^ 2))) := fun x =>
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((continuous_norm.tendsto _).comp (tendsto_dq (hdiff x) e)).pow 2)
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun x => ENNReal.ofReal (‖dq e (1 / ((n : ℝ) + 1)) g x‖ ^ 2)) ν := by
    intro n
    have hc : Continuous g := hdiff.continuous
    have : Continuous (fun x => ENNReal.ofReal (‖dq e (1 / ((n : ℝ) + 1)) g x‖ ^ 2)) := by
      simp only [dq]; exact ENNReal.continuous_ofReal.comp (by fun_prop)
    exact this.measurable.aemeasurable
  calc ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ g x e‖ ^ 2) ∂ν
      = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal (‖dq e (1 / ((n : ℝ) + 1)) g x‖ ^ 2))
          atTop ∂ν := lintegral_congr fun x => ((hpt x).liminf_eq).symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (‖dq e (1 / ((n : ℝ) + 1)) g x‖ ^ 2) ∂ν)
          atTop := lintegral_liminf_le' hmeas
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hb)

end

end MathlibExt.Analysis.Scattering.DifferenceQuotientL2
