/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Lotka characteristic equation: one real root, its sign, and dominance

Proves the four core theorems on the continuous-time Lotka characteristic equation
`charFun φ s = ∫ e^{-sa} φ(a) da` for a net maternity function `φ` (`IsNetMaternity φ`):

* `charFun_shape`: `charFun φ` is continuous, strictly decreasing, tends to `∞` at `-∞`, and
  tends to `0` at `+∞`.
* `existsUnique_charFun_eq_one`: `charFun φ r = 1` has a unique real root `r`.
* `sign_of_charFun_eq_one`: the sign of `r` agrees with the sign of `R₀ - 1`, where `R₀ = ∫ φ`.
* `re_lt_of_charFunComplex_eq_one`: every complex root `z ≠ r` of `∫ e^{-za} φ(a) da = 1` has
  `Re z < r`, because `{a | cos(Im(z) * a) = 1}` is countable and hence has Lebesgue measure zero.

Sources: F. R. Sharpe and A. J. Lotka, "A problem in age-distribution", Philos. Mag. (6) 21
(1911) 435–438; R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press
(1930), ch. II, pp. 26–27; J. H. Jones, "Population growth in continuous time", Stanford
Spring Workshop in Formal Demography, 5 May 2008, slides 12–14 and 17–20.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted

open MeasureTheory Filter Topology Real

/-- The **Lotka characteristic function** `f(s) = ∫ e^{-sa} φ(a) da` of a net maternity
function `φ`. -/
noncomputable def charFun (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ a, exp (-(s * a)) * φ a

/-- The characteristic function at a complex argument, `∫ e^{-za} φ(a) da`. -/
noncomputable def charFunComplex (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ a : ℝ, Complex.exp (-(z * a)) * φ a

/-- Standing hypotheses on a **net maternity function**: measurable, nonnegative, zero at
negative ages and beyond some last age of reproduction `β` (a bounded reproductive span, as in
Jones's notes), not almost everywhere zero, and with `a ↦ e^{-sa} φ(a)` integrable for every
real `s` (true, for example, when `φ` is bounded). -/
structure IsNetMaternity (φ : ℝ → ℝ) : Prop where
  measurable : Measurable φ
  nonneg : ∀ a, 0 ≤ φ a
  eq_zero_of_neg : ∀ a < 0, φ a = 0
  exists_eq_zero_of_gt : ∃ β : ℝ, ∀ a, β < a → φ a = 0
  not_ae_eq_zero : ¬ φ =ᵐ[volume] 0
  integrable_exp : ∀ s : ℝ, Integrable (fun a => exp (-(s * a)) * φ a)

section Helpers

private lemma IsNetMaternity.integrable {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) : Integrable φ := by
  simpa using hφ.integrable_exp 0

private lemma IsNetMaternity.exists_nonneg_upper {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ a, β < a → φ a = 0 := by
  obtain ⟨β, hβ⟩ := hφ.exists_eq_zero_of_gt
  exact ⟨max β 0, le_max_right _ _, fun a ha => hβ a (lt_of_le_of_lt (le_max_left _ _) ha)⟩

private lemma ae_ne_zero_volume : ∀ᵐ a : ℝ ∂volume, a ≠ 0 := by
  rw [ae_iff]
  simp

private lemma IsNetMaternity.exists_pos_setIntegral_Ioi {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < ∫ a in Set.Ioi δ, φ a := by
  by_contra hall
  push Not at hall
  have hzero : ∀ n : ℕ, ∀ᵐ a : ℝ ∂volume, 1 / ((n : ℝ) + 1) < a → φ a = 0 := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnn : 0 ≤ ∫ a in Set.Ioi (1 / ((n : ℝ) + 1)), φ a :=
      integral_nonneg hφ.nonneg
    have heq : ∫ a in Set.Ioi (1 / ((n : ℝ) + 1)), φ a = 0 :=
      le_antisymm (hall _ hδ) hnn
    have hae : φ =ᵐ[volume.restrict (Set.Ioi (1 / ((n : ℝ) + 1)))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hφ.nonneg)
        hφ.integrable.integrableOn).mp heq
    exact (ae_restrict_iff' measurableSet_Ioi).mp hae
  have hphi0 : φ =ᵐ[volume] 0 := by
    filter_upwards [ae_all_iff.mpr hzero, ae_ne_zero_volume] with a ha hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact hφ.eq_zero_of_neg a hneg
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ha n hn
  exact hφ.not_ae_eq_zero hphi0

end Helpers

/-- **Shape of the characteristic function** (Jones 2008). Assuming `IsNetMaternity φ`
(measurable, nonnegative, vanishing on negative ages and beyond some age `β`, not almost
everywhere zero, with `a ↦ e^{-sa} φ(a)` integrable for every `s : ℝ`), `charFun φ` is
continuous and strictly decreasing on `ℝ`, with `charFun φ s → ∞` as `s → -∞` and
`charFun φ s → 0` as `s → ∞`.

Source: Jones, "Population growth in continuous time" (2008), slides 12–14, eqs. (8)–(9). -/
public theorem charFun_shape {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    Continuous (charFun φ) ∧ StrictAnti (charFun φ) ∧
      Tendsto (charFun φ) atBot atTop ∧ Tendsto (charFun φ) atTop (𝓝 0) := by
  have hcont : Continuous (charFun φ) := by
    obtain ⟨β, hβ_nn, hβ⟩ := hφ.exists_nonneg_upper
    rw [continuous_iff_continuousAt]
    intro s₀
    refine continuousAt_of_dominated
      (bound := fun a => exp ((|s₀| + 1) * β) * φ a)
      (Eventually.of_forall fun s => (hφ.integrable_exp s).aestronglyMeasurable)
      ?_ (hφ.integrable.const_mul _) ?_
    · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
      have hs_abs : |s| ≤ |s₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have h1 := abs_sub_abs_le_abs_sub s s₀
        linarith
      refine Eventually.of_forall fun a => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hφ.nonneg a))]
      by_cases ha0 : a < 0
      · simp [hφ.eq_zero_of_neg a ha0]
      · push Not at ha0
        by_cases haβ : β < a
        · simp [hβ a haβ]
        · push Not at haβ
          refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hφ.nonneg a)
          have h1 : -(s * a) ≤ |s| * a := by
            have := neg_le_abs s
            nlinarith
          have h2 : |s| * a ≤ (|s₀| + 1) * β :=
            mul_le_mul hs_abs haβ ha0 (by positivity)
          linarith
    · refine Eventually.of_forall fun a => ?_
      exact ((continuous_exp.comp ((continuous_id.mul continuous_const).neg)).mul
        continuous_const).continuousAt
  have hanti : StrictAnti (charFun φ) := by
    intro s₁ s₂ hlt
    let g : ℝ → ℝ := fun a => exp (-(s₁ * a)) * φ a - exp (-(s₂ * a)) * φ a
    have hg_int : Integrable g := (hφ.integrable_exp s₁).sub (hφ.integrable_exp s₂)
    have hg_nn : ∀ a, 0 ≤ g a := by
      intro a
      dsimp only [g]
      by_cases ha : a < 0
      · simp [hφ.eq_zero_of_neg a ha]
      · push Not at ha
        have hexp : exp (-(s₂ * a)) ≤ exp (-(s₁ * a)) :=
          exp_le_exp.mpr (by nlinarith)
        nlinarith [hφ.nonneg a]
    have hg_pos : 0 < ∫ a, g a := by
      refine lt_of_le_of_ne (integral_nonneg hg_nn) (fun h0 => ?_)
      have hae : g =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mp h0.symm
      have hphi0 : φ =ᵐ[volume] 0 := by
        filter_upwards [hae, ae_ne_zero_volume] with a ha hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · exact hφ.eq_zero_of_neg a hneg
        · have hexp : exp (-(s₂ * a)) < exp (-(s₁ * a)) :=
            exp_lt_exp.mpr (by nlinarith)
          have hsub : (exp (-(s₁ * a)) - exp (-(s₂ * a))) * φ a = 0 := by
            have : g a = 0 := ha
            dsimp only [g] at this
            linarith
          exact (mul_eq_zero.mp hsub).resolve_left (sub_pos.mpr hexp).ne'
      exact hφ.not_ae_eq_zero hphi0
    have hsub_int : ∫ a, g a = charFun φ s₁ - charFun φ s₂ :=
      integral_sub (hφ.integrable_exp s₁) (hφ.integrable_exp s₂)
    linarith
  have hbot : Tendsto (charFun φ) atBot atTop := by
    obtain ⟨δ, hδ_pos, hc_pos⟩ := hφ.exists_pos_setIntegral_Ioi
    let c : ℝ := ∫ a in Set.Ioi δ, φ a
    have hlow : ∀ s ≤ 0, exp (-(s * δ)) * c ≤ charFun φ s := by
      intro s hs
      calc
        exp (-(s * δ)) * c = ∫ a in Set.Ioi δ, exp (-(s * δ)) * φ a := by
          dsimp only [c]; rw [integral_const_mul]
        _ ≤ ∫ a in Set.Ioi δ, exp (-(s * a)) * φ a := by
          refine setIntegral_mono_on (hφ.integrable.const_mul _).integrableOn
            (hφ.integrable_exp s).integrableOn measurableSet_Ioi fun a ha => ?_
          have hda : δ < a := ha
          exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (hφ.nonneg a)
        _ ≤ ∫ a, exp (-(s * a)) * φ a :=
          setIntegral_le_integral (hφ.integrable_exp s)
            (Eventually.of_forall fun a => mul_nonneg (exp_pos _).le (hφ.nonneg a))
    have hexp_top : Tendsto (fun s : ℝ => exp (-(s * δ)) * c) atBot atTop := by
      have hlin : Tendsto (fun s : ℝ => -(s * δ)) atBot atTop := by
        have h1 : Tendsto (fun s : ℝ => (-δ) * s) atBot atTop :=
          Tendsto.const_mul_atBot_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id
        exact h1.congr fun s => by ring
      exact (tendsto_exp_atTop.comp hlin).atTop_mul_const hc_pos
    exact tendsto_atTop_mono' atBot (eventually_atBot.mpr ⟨0, hlow⟩) hexp_top
  have htop : Tendsto (charFun φ) atTop (𝓝 0) := by
    have h0 : ∫ _ : ℝ, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence φ
      (Eventually.of_forall fun s => (hφ.integrable_exp s).aestronglyMeasurable)
      ?_ hφ.integrable ?_
    · refine eventually_atTop.mpr ⟨0, fun s hs => Eventually.of_forall fun a => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hφ.nonneg a))]
      by_cases ha : a < 0
      · simp [hφ.eq_zero_of_neg a ha]
      · push Not at ha
        have hexp : exp (-(s * a)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
        nlinarith [hφ.nonneg a]
    · filter_upwards [ae_ne_zero_volume] with a hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · simp [hφ.eq_zero_of_neg a hneg]
      · have hlin : Tendsto (fun s : ℝ => -(s * a)) atTop atBot := by
          have h1 : Tendsto (fun s : ℝ => (-a) * s) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos) tendsto_id
          exact h1.congr fun s => by ring
        simpa using (tendsto_exp_atBot.comp hlin).mul_const (φ a)
  exact ⟨hcont, hanti, hbot, htop⟩

/-- **Unique real root** (Sharpe–Lotka 1911; Fisher 1930, ch. II). Assuming `IsNetMaternity φ`
(so `φ` vanishes outside a bounded reproductive span), the characteristic equation
`∫ e^{-ra} φ(a) da = 1` has exactly one real solution `r`.

Source: Sharpe and Lotka (1911); Fisher (1930), ch. II; Jones, "Population growth in
continuous time" (2008), slides 12–14. -/
public theorem existsUnique_charFun_eq_one {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    ∃! r : ℝ, charFun φ r = 1 := by
  obtain ⟨hcont, hanti, hbot, htop⟩ := charFun_shape hφ
  obtain ⟨a, ha⟩ := (eventually_atBot.mp (hbot.eventually (eventually_ge_atTop (1 : ℝ))))
  obtain ⟨b₀, hb₀⟩ := (eventually_atTop.mp (htop.eventually (Iio_mem_nhds zero_lt_one)))
  let b : ℝ := max a b₀
  have hab : a ≤ b := le_max_left a b₀
  have h1a : 1 ≤ charFun φ a := ha a le_rfl
  have hb1 : charFun φ b ≤ 1 := (hb₀ b (le_max_right a b₀)).le
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨hb1, h1a⟩
  exact ⟨r, hr, fun r' hr' => hanti.injective (hr'.trans hr.symm)⟩

/-- **Sign of the intrinsic rate** (Fisher 1930, ch. II). Assuming `IsNetMaternity φ` (so `φ`
vanishes outside a bounded reproductive span), if `r` is the real root of `charFun φ r = 1`,
then `r > 0 ↔ R₀ > 1`, `r = 0 ↔ R₀ = 1` and `r < 0 ↔ R₀ < 1`, where `R₀ = ∫ φ = charFun φ 0`
is the net reproduction number.

Source: Fisher (1930), ch. II, pp. 26–27. -/
public theorem sign_of_charFun_eq_one {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) {r : ℝ}
    (hr : charFun φ r = 1) :
    (0 < r ↔ 1 < ∫ a, φ a) ∧ (r = 0 ↔ ∫ a, φ a = 1) ∧ (r < 0 ↔ ∫ a, φ a < 1) := by
  have hanti : StrictAnti (charFun φ) := (charFun_shape hφ).2.1
  have h0 : charFun φ 0 = ∫ a, φ a := by simp [charFun]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0, ← hr]; exact hanti.lt_iff_gt.symm
  · rw [← h0, ← hr, eq_comm]; exact hanti.injective.eq_iff.symm
  · rw [← h0, ← hr]; exact hanti.lt_iff_gt.symm

/-- **Dominance of the real root** (Lotka; Jones 2008). Assuming `IsNetMaternity φ` (so `φ`
vanishes outside a bounded reproductive span), if `r` is the real root of `charFun φ r = 1`,
then since `φ` is a density, every complex root `z ≠ r` of `∫ e^{-za} φ(a) da = 1` satisfies
`Re z < r`. (For a law on an arithmetic lattice of span `d` this fails: `r + 2πik/d` are roots.)

Source: Jones, "Population growth in continuous time" (2008), slides 12 and 17–20,
eqs. (10)–(12). -/
public theorem re_lt_of_charFunComplex_eq_one {φ : ℝ → ℝ} (hφ : IsNetMaternity φ)
    {r : ℝ} (hr : charFun φ r = 1) {z : ℂ} (hz : charFunComplex φ z = 1) (hzr : z ≠ r) :
    z.re < r := by
  have hanti : StrictAnti (charFun φ) := (charFun_shape hφ).2.1
  let F : ℝ → ℂ := fun a => Complex.exp (-(z * a)) * φ a
  have hF_meas : AEStronglyMeasurable F volume := by
    have h1 : Continuous fun a : ℝ => Complex.exp (-(z * (a : ℂ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    exact (h1.measurable.mul (Complex.continuous_ofReal.measurable.comp hφ.measurable))
      |>.aestronglyMeasurable
  have hF_norm : ∀ a : ℝ, ‖F a‖ = exp (-(z.re * a)) * φ a := by
    intro a
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hφ.nonneg a)]
    simp [Complex.mul_re]
  have hF_int : Integrable F :=
    (hφ.integrable_exp z.re).mono' hF_meas (Eventually.of_forall fun a => (hF_norm a).le)
  have hF_re : ∀ a : ℝ, (F a).re = exp (-(z.re * a)) * Real.cos (z.im * a) * φ a := by
    intro a
    dsimp only [F]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im, Real.cos_neg]
  have hre_int : ∫ a : ℝ, exp (-(z.re * a)) * Real.cos (z.im * a) * φ a = 1 := by
    have h1 := integral_re hF_int
    simp only [RCLike.re_to_complex, hF_re] at h1
    rw [h1]
    change (charFunComplex φ z).re = 1
    rw [hz]
    simp
  have hre_integrable :
      Integrable (fun a : ℝ => exp (-(z.re * a)) * Real.cos (z.im * a) * φ a) := by
    have h1 := hF_int.re
    simpa only [RCLike.re_to_complex, hF_re] using h1
  have hle_char : charFun φ r ≤ charFun φ z.re := by
    rw [hr, ← hre_int]
    refine integral_mono hre_integrable (hφ.integrable_exp z.re) fun a => ?_
    have hcos : Real.cos (z.im * a) ≤ 1 := Real.cos_le_one _
    have hnn : 0 ≤ exp (-(z.re * a)) * φ a := mul_nonneg (exp_pos _).le (hφ.nonneg a)
    nlinarith
  have hre_le : z.re ≤ r := by
    by_contra hlt
    push Not at hlt
    linarith [hanti hlt]
  refine lt_of_le_of_ne hre_le fun hEq => ?_
  have him_ne : z.im ≠ 0 := by
    intro him0
    apply hzr
    exact Complex.ext (by simpa using hEq) (by simpa using him0)
  let g : ℝ → ℝ := fun a => exp (-(r * a)) * (1 - Real.cos (z.im * a)) * φ a
  have hg_eq : ∀ a : ℝ, g a =
      exp (-(z.re * a)) * φ a - exp (-(z.re * a)) * Real.cos (z.im * a) * φ a := by
    intro a; dsimp only [g]; rw [hEq]; ring
  have hg_int : Integrable g := by
    have h := (hφ.integrable_exp z.re).sub hre_integrable
    exact h.congr (Eventually.of_forall fun a => (hg_eq a).symm)
  have hg_nn : ∀ a : ℝ, 0 ≤ g a := fun a =>
    mul_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))) (hφ.nonneg a)
  have hg_zero : ∫ a, g a = 0 := by
    calc
      ∫ a, g a = ∫ a, (exp (-(z.re * a)) * φ a -
          exp (-(z.re * a)) * Real.cos (z.im * a) * φ a) :=
        integral_congr_ae (Eventually.of_forall hg_eq)
      _ = charFun φ z.re - ∫ a, exp (-(z.re * a)) * Real.cos (z.im * a) * φ a :=
        integral_sub (hφ.integrable_exp z.re) hre_integrable
      _ = 0 := by rw [hre_int, hEq, hr, sub_self]
  have hg_ae : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mp hg_zero
  have hcos_null : volume {a : ℝ | Real.cos (z.im * a) = 1} = 0 := by
    have hsub : {a : ℝ | Real.cos (z.im * a) = 1} ⊆
        Set.range (fun n : ℤ => (n : ℝ) * (2 * Real.pi) / z.im) := by
      intro a ha
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (z.im * a)).mp ha
      refine ⟨n, ?_⟩
      field_simp [him_ne]
      linarith
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  have hae_cos : ∀ᵐ a : ℝ ∂volume, Real.cos (z.im * a) ≠ 1 := by
    rw [ae_iff]
    simpa using hcos_null
  have hphi0 : φ =ᵐ[volume] 0 := by
    filter_upwards [hg_ae, hae_cos] with a ha hcos
    have hpos : 0 < exp (-(r * a)) * (1 - Real.cos (z.im * a)) :=
      mul_pos (exp_pos _) (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hcos))
    have h0 : exp (-(r * a)) * (1 - Real.cos (z.im * a)) * φ a = 0 := ha
    exact (mul_eq_zero.mp h0).resolve_left hpos.ne'
  exact hφ.not_ae_eq_zero hphi0

end WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted
