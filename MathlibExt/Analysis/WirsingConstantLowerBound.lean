/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WirsingConstantUpperBound
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The Mayer–Roepstorff lower bound for the Wirsing constant

The Gauss–Kuzmin–Wirsing operator on functions holomorphic on the Mayer disk
`{z : ℂ | ‖z - 1‖ < 3 / 2}` is intertwined via the Laplace transform
`f(z) = ∫₀^∞ e^{-z t} ψ(t) dμ(t)` with a compact self-adjoint Hilbert–Schmidt integral
operator `T` on `L²((0, ∞), μ)`, where `dμ(t) = (t e^{-t} / (1 - e^{-t})) dt` and the symmetric
kernel is `K(s, t) = J₁(2 √(s t)) / √(s t) = (4 / π) ∫₀¹ √(1 - u²) cos(2 √(s t) u) du`.

For an explicit 7-point linear combination `v = ∑ cᵢ ψ_{aᵢ}` of Frullani test functions
`ψ_a(t) = ((1 - e^{-t}) / t) e^{-(a - 1) t}`, the inner products are exact rational logarithms
`⟪ψ_a, ψ_b⟫ = log ((a + b) / (a + b - 1))` and `⟪T ψ_a, ψ_b⟫ = log (1 + 1 / (a b))`, certifying
`⟪T v, v⟫ + (30366299 / 100000000) ‖v‖² < 0`. Weak-to-strong compactness of `T` yields an
eigenpair `T ψ = λ ψ` with `λ ≤ -0.30366299 < 0` (hence `λ ≠ 1`), whose Laplace transform is a
nonzero holomorphic eigenfunction on the Mayer disk.
-/

open scoped RealInnerProductSpace BigOperators Topology
open Set Filter Topology MeasureTheory

namespace MathlibExt.Analysis.WirsingConstantWanted

open MathlibExt.Analysis.WirsingConstant

/-! ### Rational witness parameters for the 7-point Rayleigh certificate -/

private def certPts : Fin 7 → ℚ
  | 0 => 1
  | 1 => 4 / 3
  | 2 => 5 / 3
  | 3 => 2
  | 4 => 5 / 2
  | 5 => 3
  | 6 => 5

private def certWeights : Fin 7 → ℚ
  | 0 => -17171
  | 1 => -6513
  | 2 => 73683
  | 3 => -61450
  | 4 => 20957
  | 5 => -4261
  | 6 => 31

noncomputable section

private lemma real_inner_mul (x y : ℝ) : ⟪x, y⟫ = x * y := by
  simp [mul_comm]

/-! ### Section 1: The finite weighted measure `μ` on `(0, ∞)` -/

/-- The Mayer–Roepstorff weight `t e^{-t} / (1 - e^{-t})` on `(0, ∞)`, zero elsewhere. -/
private def wirsingWeight (t : ℝ) : ℝ :=
  if 0 < t then t * Real.exp (-t) / (1 - Real.exp (-t)) else 0

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) := by
  have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  linarith

private lemma wirsingWeight_nonneg (t : ℝ) : 0 ≤ wirsingWeight t := by
  unfold wirsingWeight
  split_ifs with ht
  · have hpos := one_sub_exp_neg_pos ht
    positivity
  · rfl

private lemma wirsingWeight_eq_of_pos {t : ℝ} (ht : 0 < t) :
    wirsingWeight t = t * Real.exp (-t) / (1 - Real.exp (-t)) := by
  simp [wirsingWeight, ht]

private lemma wirsingWeight_le_one {t : ℝ} (ht : 0 < t) : wirsingWeight t ≤ 1 := by
  rw [wirsingWeight_eq_of_pos ht, div_le_one (one_sub_exp_neg_pos ht)]
  have h1 : t * Real.exp (-t) + Real.exp (-t) = (t + 1) * Real.exp (-t) := by ring
  have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h3 : (t + 1) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
    mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  linarith

private lemma wirsingWeight_le_three_mul_exp_neg {t : ℝ} (ht : 0 < t) :
    wirsingWeight t ≤ 3 * (1 + t) * Real.exp (-t) := by
  by_cases ht1 : t ≤ 1
  · have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have het : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
    have hmul : 1 ≤ 3 * Real.exp (-t) := by
      have h1 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : Real.exp t * Real.exp (-t) ≤ 3 * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (het.trans he3.le) (Real.exp_nonneg _)
      linarith
    calc wirsingWeight t ≤ 1 := wirsingWeight_le_one ht
      _ ≤ 3 * Real.exp (-t) := hmul
      _ ≤ 3 * (1 + t) * Real.exp (-t) := by
          have : 0 ≤ 3 * t * Real.exp (-t) := by positivity
          linarith
  · push Not at ht1
    rw [wirsingWeight_eq_of_pos ht]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2e
    have hexp_le : Real.exp (-t) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr (by linarith)).trans hinv
    have hden : (1 / 2 : ℝ) ≤ 1 - Real.exp (-t) := by linarith
    have hdiv : t * Real.exp (-t) / (1 - Real.exp (-t)) ≤ t * Real.exp (-t) / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    have hle2 : t * Real.exp (-t) / (1 / 2) = 2 * t * Real.exp (-t) := by ring
    rw [hle2] at hdiv
    have hdiff : 0 ≤ (3 + t) * Real.exp (-t) := by positivity
    linarith

private lemma measurable_wirsingWeight : Measurable wirsingWeight := by
  unfold wirsingWeight
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  fun_prop

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi 0) volume :=
  integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = 1 / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
  simp only [mul_zero, Real.exp_zero, neg_div] at h
  rw [h]
  field_simp

private lemma integrableOn_pow_mul_exp_neg_real {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-a * t)) (Ioi 0) volume := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hlim : Tendsto (fun t : ℝ => (a / 2 * t) ^ m * Real.exp (-(a / 2 * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.const_mul_atTop ha2)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hcont : Continuous fun t : ℝ => |(a / 2 * t) ^ m * Real.exp (-(a / 2 * t))| := by
    fun_prop
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_left (0 : ℝ) M)) hcont.continuousOn
  let C := max 1 |(a / 2 * x₀) ^ m * Real.exp (-(a / 2 * x₀))| / (a / 2) ^ m
  refine ((integrableOn_exp_neg_mul_Ioi ha2).const_mul C).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hbd : |(a / 2 * t) ^ m * Real.exp (-(a / 2 * t))| ≤
      max 1 |(a / 2 * x₀) ^ m * Real.exp (-(a / 2 * x₀))| := by
    by_cases htm : t ≤ max 0 M
    · exact le_trans (hx₀ ⟨ht.le, htm⟩) (le_max_right _ _)
    · have h1' := hM t (le_trans (le_max_right 0 M) (le_of_not_ge htm))
      rw [Real.dist_eq, sub_zero] at h1'
      exact le_trans h1'.le (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht.le m) (Real.exp_nonneg _))]
  have hsplit : t ^ m * Real.exp (-a * t) =
      ((a / 2 * t) ^ m * Real.exp (-(a / 2 * t))) / (a / 2) ^ m *
        Real.exp (-(a / 2) * t) := by
    have hpow_ne : (a / 2) ^ m ≠ 0 := pow_ne_zero m ha2.ne'
    have hexp : Real.exp (-(a / 2 * t)) * Real.exp (-(a / 2) * t) = Real.exp (-a * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_pow, mul_assoc ((a / 2) ^ m), mul_div_cancel_left₀ _ hpow_ne, mul_assoc, hexp]
  rw [hsplit]
  have hnn : 0 ≤ (a / 2 * t) ^ m * Real.exp (-(a / 2 * t)) :=
    mul_nonneg (pow_nonneg (mul_nonneg ha2.le ht.le) m) (Real.exp_nonneg _)
  rw [abs_of_nonneg hnn] at hbd
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hbd (pow_nonneg ha2.le m)) (Real.exp_nonneg _)

private lemma integrableOn_wirsingWeight : IntegrableOn wirsingWeight (Ioi 0) volume := by
  have hdom : IntegrableOn
      (fun t : ℝ => 3 * (t ^ 0 * Real.exp (-1 * t) + t ^ 1 * Real.exp (-1 * t)))
      (Ioi 0) volume :=
    ((integrableOn_pow_mul_exp_neg_real zero_lt_one 0).add
      (integrableOn_pow_mul_exp_neg_real zero_lt_one 1)).const_mul 3
  refine hdom.mono' measurable_wirsingWeight.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (wirsingWeight_nonneg t)]
  have h := wirsingWeight_le_three_mul_exp_neg ht
  convert h using 1
  simp only [pow_zero, one_mul, pow_one, neg_one_mul]
  ring

private def wirsingMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (wirsingWeight t))

private instance : IsFiniteMeasure wirsingMeasure := by
  refine ⟨?_⟩
  rw [wirsingMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact integrableOn_wirsingWeight.lintegral_lt_top

private lemma wirsingWeight_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => t * Real.exp (-((k + 1 : ℝ) * t))) (wirsingWeight t) := by
  rw [wirsingWeight_eq_of_pos ht]
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hgeom := hasSum_geometric_of_lt_one (Real.exp_nonneg (-t)) hlt
  have hmul := hgeom.mul_left (t * Real.exp (-t))
  convert hmul using 1
  · ext k
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · ring

private lemma wirsingMeasure_ae_pos : ∀ᵐ t ∂wirsingMeasure, 0 < t := by
  rw [ae_iff]
  have hsub : {t : ℝ | ¬ 0 < t} = Iic 0 := by ext t; simp
  rw [hsub, wirsingMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, Ioc_self,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma integral_wirsingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ t, g t ∂wirsingMeasure = ∫ t in Ioi (0 : ℝ), wirsingWeight t • g t := by
  rw [wirsingMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_wirsingWeight.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [ENNReal.toReal_ofReal (wirsingWeight_nonneg t)]

/-! ### Section 2: Power-exponential moments and Frullani integral -/

private lemma integral_pow_mul_exp_neg_complex {w : ℂ} (hw : 0 < w.re) :
    ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n) * Complex.exp (-w * (t : ℂ)) =
      (n.factorial : ℂ) / w ^ (n + 1) := by
  intro n
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have h_int : ∀ m : ℕ, IntegrableOn (fun t : ℝ => ((t : ℂ) ^ m) * Complex.exp (-w * (t : ℂ)))
      (Ioi 0) volume := by
    intro m
    refine (integrableOn_pow_mul_exp_neg_real hw m).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.le,
      Complex.norm_exp]
    have hre : (-w * (t : ℂ)).re = -w.re * t := by simp
    rw [hre]
  induction n with
  | zero =>
    have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -Complex.exp (-w * (x : ℂ)) / w)
        (Complex.exp (-w * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -w * (x : ℂ)) (-w) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-w)
      have h2 := h1.cexp.neg.div_const w
      convert h2 using 1
      field_simp [hw0]
    have hlim : Tendsto (fun x : ℝ => -Complex.exp (-w * (x : ℂ)) / w) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun x : ℝ => Real.exp (-w.re * x) / ‖w‖) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hw))).div_const ‖w‖)
      refine h1.congr fun x => ?_
      rw [norm_div, norm_neg, Complex.norm_exp]
      simp
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' hder (by simpa using h_int 0) hlim
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, neg_div, neg_neg,
      pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h0 ⊢
    exact h0
  | succ n ih =>
    let F : ℝ → ℂ := fun x => -((x : ℂ) ^ (n + 1)) * Complex.exp (-w * (x : ℂ)) / w
    have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F
        (((t : ℂ) ^ (n + 1)) * Complex.exp (-w * (t : ℂ)) -
          (((n + 1 : ℕ) : ℂ) / w) * (((t : ℂ) ^ n) * Complex.exp (-w * (t : ℂ)))) t := by
      intro t _
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt (x := t)
      have hpow0 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) t := by
        have := (hasDerivAt_pow (n + 1) (t : ℂ)).comp_ofReal
        simpa using this
      have hpow : HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (n + 1)))
          (-(((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n)) t := hpow0.neg
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-w * (x : ℂ)))
          (Complex.exp (-w * (t : ℂ)) * (-w)) t := by
        have h1 : HasDerivAt (fun x : ℝ => -w * (x : ℂ)) (-w) t := by
          simpa using hof.const_mul (-w)
        exact h1.cexp
      have hprod := (hpow.mul hexp).div_const w
      convert hprod using 1
      field_simp [hw0]
      ring
    have hlim : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun x : ℝ => x ^ (n + 1) * Real.exp (-w.re * x) / ‖w‖) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)
        have hcomp := h.comp (tendsto_id.const_mul_atTop hw)
        have hscale : Tendsto (fun x : ℝ => (1 / (w.re ^ (n + 1) * ‖w‖)) *
            ((w.re * x) ^ (n + 1) * Real.exp (-(w.re * x)))) atTop (𝓝 0) := by
          simpa using hcomp.const_mul (1 / (w.re ^ (n + 1) * ‖w‖))
        refine hscale.congr' (Eventually.of_forall fun x => ?_)
        have hwre0 : w.re ≠ 0 := ne_of_gt hw
        rw [mul_pow]
        field_simp [hwre0]
      refine h1.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx => ?_)
      simp only [F, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx, Complex.norm_exp]
      have hre : (-w * (x : ℂ)).re = -w.re * x := by simp
      rw [hre]
    have hsub := integral_Ioi_of_hasDerivAt_of_tendsto' hder
      ((h_int (n + 1)).sub ((h_int n).const_mul _)) hlim
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_sub (h_int (n + 1)) ((h_int n).const_mul _),
      integral_const_mul, ih] at hsub
    have heq := sub_eq_zero.mp hsub
    rw [heq]
    push_cast [Nat.factorial_succ]
    field_simp [hw0]
    ring

private lemma integral_pow_mul_exp_neg_real {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-a * t) = (n.factorial : ℝ) / a ^ (n + 1) := by
  have h := integral_pow_mul_exp_neg_complex (w := (a : ℂ)) (by simpa using ha) n
  have hre := congrArg Complex.re h
  have hEq : ∀ t : ℝ, ((t : ℂ) ^ n) * Complex.exp (-(a : ℂ) * (t : ℂ)) =
      ((t ^ n * Real.exp (-a * t) : ℝ) : ℂ) := by
    intro t; rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]; push_cast; rfl
  have hint : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ n) * Complex.exp (-(a : ℂ) * (t : ℂ)))
      (Ioi 0) volume := by
    simp_rw [hEq]
    exact (integrableOn_pow_mul_exp_neg_real ha n).ofReal
  have hlhs : (∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ n) * Complex.exp (-(a : ℂ) * (t : ℂ))).re =
      ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-a * t) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    change (((t : ℂ) ^ n) * Complex.exp (-(a : ℂ) * (t : ℂ))).re = t ^ n * Real.exp (-a * t)
    rw [hEq t, Complex.ofReal_re]
  rw [hlhs] at hre
  have hrhs : ((n.factorial : ℂ) / (a : ℂ) ^ (n + 1)).re = (n.factorial : ℝ) / a ^ (n + 1) := by
    norm_cast
  rw [hre, hrhs]

private lemma frullani_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-a * t) - Real.exp (-b * t)) / t = Real.log (b / a) := by
  wlog hab : a ≤ b generalizing a b
  · have hba : b ≤ a := le_of_not_ge hab
    have h := this hb ha hba
    have hneg : ∫ t in Ioi (0 : ℝ), (Real.exp (-a * t) - Real.exp (-b * t)) / t =
        -(∫ t in Ioi (0 : ℝ), (Real.exp (-b * t) - Real.exp (-a * t)) / t) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [hneg, h, ← Real.log_inv, inv_div]
  have hinner : ∀ t > (0 : ℝ),
      (Real.exp (-a * t) - Real.exp (-b * t)) / t = ∫ x in Ioc a b, Real.exp (-x * t) := by
    intro t ht
    rw [← intervalIntegral.integral_of_le hab]
    have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun u : ℝ => -Real.exp (-u * t) / t)
        (Real.exp (-x * t)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => -u * t) (-t) x := by
        simpa using ((hasDerivAt_id x).neg).mul_const t
      have h2 := h1.exp.neg.div_const t
      convert h2 using 1
      field_simp [ht.ne']
    have hint_iv : IntervalIntegrable (fun x : ℝ => Real.exp (-x * t)) volume a b :=
      (Continuous.intervalIntegrable (by fun_prop) a b)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_iv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hmeas_prod : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-p.2 * p.1)) :=
    (Continuous.stronglyMeasurable (by fun_prop))
  have hint_prod : Integrable (fun p : ℝ × ℝ => Real.exp (-p.2 * p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc a b))) := by
    rw [integrable_prod_iff hmeas_prod.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    · have hbd : ∀ t ∈ Ioi (0 : ℝ), ∫ x in Ioc a b, ‖Real.exp (-x * t)‖ ≤
          (b - a) * Real.exp (-a * t) := by
        intro t ht
        have ht0 : 0 < t := ht
        calc ∫ x in Ioc a b, ‖Real.exp (-x * t)‖
            = ∫ x in Ioc a b, Real.exp (-x * t) := by
                refine setIntegral_congr_fun measurableSet_Ioc fun x _ =>
                  Real.norm_of_nonneg (Real.exp_nonneg _)
          _ ≤ ∫ _ in Ioc a b, Real.exp (-a * t) := by
                refine setIntegral_mono_on
                  ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
                  (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
                exact Real.exp_le_exp.mpr (by nlinarith [hx.1])
          _ = (b - a) * Real.exp (-a * t) := by
                simp [hab]
      refine ((integrableOn_exp_neg_mul_Ioi ha).const_mul (b - a)).mono'
        (hmeas_prod.norm.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hbd t ht
  rw [integral_integral_swap hint_prod]
  have houter : ∀ x ∈ Ioc a b, ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) = x⁻¹ := by
    intro x hx
    rw [integral_exp_neg_mul_Ioi (lt_of_lt_of_le ha hx.1.le), one_div]
  rw [setIntegral_congr_fun measurableSet_Ioc houter, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha hb]

/-! ### Section 3: The symmetric Bessel kernel `K(s, t)` and Laplace identities -/

private lemma integral_sqrt_one_sub_sq :
    ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) = Real.pi / 4 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := Real.pi / 2)
    (f := Real.sin) (f' := Real.cos)
    (g := fun u => Real.sqrt (1 - u ^ 2))
    (fun x _ => Real.hasDerivAt_sin x)
    (Real.continuous_cos.continuousOn)
    (by fun_prop)
  simp only [Real.sin_zero, Real.sin_pi_div_two] at hsub
  rw [← hsub]
  have hcongr : EqOn (fun x => ((fun u => Real.sqrt (1 - u ^ 2)) ∘ Real.sin) x * Real.cos x)
      (fun x => Real.cos x ^ 2) (uIcc 0 (Real.pi / 2)) := by
    intro x hx
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hx
    have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
    simp only [Function.comp_apply]
    rw [← Real.cos_sq', Real.sqrt_sq hcos, sq]
  rw [intervalIntegral.integral_congr hcongr, integral_cos_sq]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma integral_sqrt_one_sub_sq_mul_pow :
    ∀ n : ℕ, ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * u ^ (2 * n) =
      (Real.pi / 4) * ((2 * n).factorial : ℝ) /
        ((4 : ℝ) ^ n * (n.factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
  intro n
  induction n with
  | zero =>
    simp [integral_sqrt_one_sub_sq]
  | succ n ih =>
    let F : ℝ → ℝ := fun u => u ^ (2 * n + 1) * (1 - u ^ 2) * Real.sqrt (1 - u ^ 2)
    let f' : ℝ → ℝ := fun u =>
      (2 * n + 1 : ℝ) * (Real.sqrt (1 - u ^ 2) * u ^ (2 * n)) -
        (2 * n + 4 : ℝ) * (Real.sqrt (1 - u ^ 2) * u ^ (2 * (n + 1)))
    have hcontF : ContinuousOn F (Icc 0 1) := by
      unfold F; fun_prop
    have hderF : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f' u) u := by
      intro u hu
      have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hsq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        convert (hasDerivAt_const u (1 : ℝ)).sub h1 using 1
        ring
      have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := hsq.sqrt hpos.ne'
      have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * n + 1))
          (((2 * n + 1 : ℕ) : ℝ) * u ^ (2 * n)) u := by
        simpa using hasDerivAt_pow (2 * n + 1) u
      have hprod := (hpow.mul hsq).mul hsqrt
      convert hprod using 1
      have hrt : Real.sqrt (1 - u ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      simp only [f']
      push_cast
      field_simp [hrt]
      rw [show Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 from Real.sq_sqrt hpos.le]
      dsimp only [Pi.mul_apply]
      ring
    have hint1 : IntervalIntegrable (fun u : ℝ => Real.sqrt (1 - u ^ 2) * u ^ (2 * n))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hint2 : IntervalIntegrable (fun u : ℝ => Real.sqrt (1 - u ^ 2) * u ^ (2 * (n + 1)))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one) hcontF hderF
      ((hint1.const_mul (2 * n + 1 : ℝ)).sub (hint2.const_mul (2 * n + 4 : ℝ)))
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = 0 := by simp [F]
    rw [hF0, hF1, sub_zero] at hftc
    have hsplit : ∫ u in (0 : ℝ)..1, f' u =
        (2 * n + 1 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * u ^ (2 * n)) -
        (2 * n + 4 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * u ^ (2 * (n + 1))) := by
      simp only [f']
      rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit] at hftc
    have hrec : ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * u ^ (2 * (n + 1)) =
        ((2 * n + 1 : ℝ) / (2 * n + 4 : ℝ)) *
          ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * u ^ (2 * n) := by
      have hden : (2 * n + 4 : ℝ) ≠ 0 := by positivity
      have h1 : (2 * n + 4 : ℝ) * ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * u ^ (2 * (n + 1)) =
          (2 * n + 1 : ℝ) * ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * u ^ (2 * n) := by
        linarith
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hden]
      linarith
    rw [hrec, ih]
    have hfac1 : ((2 * (n + 1)).factorial : ℝ) =
        (2 * n + 2 : ℝ) * (2 * n + 1 : ℝ) * ((2 * n).factorial : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac3 : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac3, hfac2, pow_succ]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnf1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
    have h2n4 : (2 * n + 4 : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring

/-- The symmetric Bessel-1 kernel `K(s, t) = J₁(2 √(s t)) / √(s t)`. -/
private def K (s t : ℝ) : ℝ :=
  (4 / Real.pi) * ∫ u in (0 : ℝ)..1,
    Real.sqrt (1 - u ^ 2) * Real.cos (2 * Real.sqrt (max 0 (s * t)) * u)

private lemma K_symm (s t : ℝ) : K s t = K t s := by
  simp only [K, mul_comm s t]

private lemma abs_K_le_one (s t : ℝ) : |K s t| ≤ 1 := by
  unfold K
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
  have h1 : |∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) *
      Real.cos (2 * Real.sqrt (max 0 (s * t)) * u)| ≤
      ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
    calc |∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) *
            Real.cos (2 * Real.sqrt (max 0 (s * t)) * u)|
        ≤ ∫ u in (0 : ℝ)..1, |Real.sqrt (1 - u ^ 2) *
            Real.cos (2 * Real.sqrt (max 0 (s * t)) * u)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (Continuous.intervalIntegrable (by fun_prop) 0 1)
            (Continuous.intervalIntegrable (by fun_prop) 0 1) fun u _ => ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  rw [integral_sqrt_one_sub_sq] at h1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc (4 / Real.pi) * |∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) *
          Real.cos (2 * Real.sqrt (max 0 (s * t)) * u)|
      ≤ (4 / Real.pi) * (Real.pi / 4) := by gcongr
    _ = 1 := by field_simp [hpi]

private lemma K_continuous_prod : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
  refine continuous_const.mul ?_
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      Real.sqrt (1 - p.2 ^ 2) * Real.cos (2 * Real.sqrt (max 0 (p.1.1 * p.1.2)) * p.2)) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

private lemma K_continuous_left (t : ℝ) : Continuous (fun s => K s t) := by
  refine continuous_const.mul ?_
  have hcont : Continuous (fun p : ℝ × ℝ =>
      Real.sqrt (1 - p.2 ^ 2) * Real.cos (2 * Real.sqrt (max 0 (p.1 * t)) * p.2)) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

private lemma K_continuous_right (s : ℝ) : Continuous (fun t => K s t) := by
  refine continuous_const.mul ?_
  have hcont : Continuous (fun p : ℝ × ℝ =>
      Real.sqrt (1 - p.2 ^ 2) * Real.cos (2 * Real.sqrt (max 0 (s * p.1)) * p.2)) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

private lemma K_hasSum {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (s * t) ^ n /
      ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) (K s t) := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  let r : ℝ := 2 * Real.sqrt (s * t)
  have hK : K s t =
      (4 / Real.pi) * ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * Real.cos (r * u) := by
    simp [K, r, max_eq_right hst]
  let F : ℕ → ℝ → ℝ := fun n u =>
    Real.sqrt (1 - u ^ 2) * ((-1 : ℝ) ^ n * (r * u) ^ (2 * n) / ((2 * n).factorial : ℝ))
  let bound : ℕ → ℝ → ℝ := fun n _ => |r| ^ (2 * n) / ((2 * n).factorial : ℝ)
  have hsum_bound : Summable fun n : ℕ => |r| ^ (2 * n) / ((2 * n).factorial : ℝ) :=
    (Real.summable_pow_div_factorial |r|).comp_injective
      (fun a b (h : 2 * a = 2 * b) => by omega)
  have hint_bound : IntervalIntegrable (fun u => ∑' n, bound n u) volume 0 1 := by
    simpa only [bound] using (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1)
      (c := ∑' n : ℕ, |r| ^ (2 * n) / ((2 * n).factorial : ℝ)))
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := F) (f := fun u => Real.sqrt (1 - u ^ 2) * Real.cos (r * u))
    bound
    (fun n => Continuous.aestronglyMeasurable (by unfold F; fun_prop))
    (fun n => ae_of_all _ fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      have hnorm : ‖F n u‖ =
          |Real.sqrt (1 - u ^ 2)| * (|r * u| ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
        simp [F, Real.norm_eq_abs, abs_mul]
      rw [hnorm]
      have hsq1 : |Real.sqrt (1 - u ^ 2)| ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.mpr (by nlinarith [hu.1, hu.2])
      have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg hu.1.le]; exact hu.2
      have hru : |r * u| ^ (2 * n) ≤ |r| ^ (2 * n) := by
        rw [abs_mul, mul_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hu1)
      calc |Real.sqrt (1 - u ^ 2)| * (|r * u| ^ (2 * n) / ((2 * n).factorial : ℝ))
          ≤ 1 * (|r| ^ (2 * n) / ((2 * n).factorial : ℝ)) := by gcongr
        _ = bound n u := by simp [bound])
    (ae_of_all _ fun _ _ => hsum_bound)
    hint_bound
    (ae_of_all _ fun u _ => by
      simpa only [F] using (Real.hasSum_cos (r * u)).mul_left (Real.sqrt (1 - u ^ 2)))
  have hmul := hswap.mul_left (4 / Real.pi)
  rw [← hK] at hmul
  refine hmul.congr_fun fun n => ?_
  have hterm : ∫ u in (0 : ℝ)..1, F n u =
      ((-1 : ℝ) ^ n * r ^ (2 * n) / ((2 * n).factorial : ℝ)) *
        ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) * u ^ (2 * n) := by
    have : (fun u => F n u) = fun u =>
        ((-1 : ℝ) ^ n * r ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          (Real.sqrt (1 - u ^ 2) * u ^ (2 * n)) := by
      ext u; simp only [F, mul_pow]; ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [hterm, integral_sqrt_one_sub_sq_mul_pow n]
  have hr2 : r ^ (2 * n) = (4 : ℝ) ^ n * (s * t) ^ n := by
    simp only [r, pow_mul, mul_pow, Real.sq_sqrt hst]
    norm_num
  rw [hr2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2nf : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpi, h2nf, h4n]

private lemma integral_K_exp {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), K s t * Real.exp (-a * s) = (1 - Real.exp (-t / a)) / t := by
  let F : ℕ → ℝ → ℝ := fun n s =>
    ((-1 : ℝ) ^ n * t ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
      (s ^ n * Real.exp (-a * s))
  have hintF : ∀ n : ℕ, IntegrableOn (F n) (Ioi 0) volume := fun n =>
    (integrableOn_pow_mul_exp_neg_real ha n).const_mul _
  have hnorm_int : ∀ n : ℕ, ∫ s in Ioi (0 : ℝ), ‖F n s‖ =
      (t / a) ^ (n + 1) / ((n + 1).factorial : ℝ) / t := by
    intro n
    have hcongr : EqOn (fun s => ‖F n s‖)
        (fun s => (t ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
          (s ^ n * Real.exp (-a * s))) (Ioi 0) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.out.le
      simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, Nat.abs_cast, abs_of_nonneg ht.le, abs_of_nonneg hs0,
        abs_of_nonneg (Real.exp_nonneg _)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_pow_mul_exp_neg_real ha n]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnf1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [div_pow, pow_succ]
    field_simp [hnf, hnf1, ht.ne', ha.ne']
    ring
  have hsum_norm : Summable fun n : ℕ => ∫ s in Ioi (0 : ℝ), ‖F n s‖ := by
    simp_rw [hnorm_int]
    have h := (Real.summable_pow_div_factorial (t / a)).comp_injective Nat.succ_injective
    exact h.div_const t
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hintF hsum_norm
  have hpoint : ∀ s ∈ Ioi (0 : ℝ), (∑' n : ℕ, F n s) = K s t * Real.exp (-a * s) := by
    intro s hs
    have h := (K_hasSum hs.out.le ht.le).mul_right (Real.exp (-a * s))
    rw [← h.tsum_eq]
    congr 1; ext n; simp only [F, mul_pow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint] at htsum
  rw [← htsum]
  have hval : ∀ n : ℕ, ∫ s in Ioi (0 : ℝ), F n s =
      -((-t / a) ^ (n + 1) / ((n + 1).factorial : ℝ)) / t := by
    intro n
    simp only [F, integral_const_mul, integral_pow_mul_exp_neg_real ha n]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnf1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [show (-t / a) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / a ^ (n + 1) by
      rw [neg_div, neg_eq_neg_one_mul, mul_pow, div_pow, mul_div_assoc]]
    rw [pow_succ (-1 : ℝ), pow_succ t]
    field_simp [hnf, hnf1, ht.ne', ha.ne']
  simp_rw [hval]
  have hexp : HasSum (fun n : ℕ => (-t / a) ^ n / (n.factorial : ℝ)) (Real.exp (-t / a)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-t / a)
  have hshift := (hasSum_nat_add_iff' 1).mpr hexp
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
  have hneg : HasSum (fun n : ℕ => -((-t / a) ^ (n + 1) / ((n + 1).factorial : ℝ)) / t)
      ((1 - Real.exp (-t / a)) / t) := by
    convert (hshift.neg).div_const t using 1
    ring
  exact hneg.tsum_eq

private lemma integral_K_complex_exp_term {w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), ((t : ℂ) * Complex.exp (-w * (t : ℂ))) * (K s t : ℂ) =
      (1 / w ^ 2) * Complex.exp (-(s : ℂ) / w) := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  let F : ℕ → ℝ → ℂ := fun n t =>
    ((-1 : ℂ) ^ n * (s : ℂ) ^ n / ((n.factorial : ℂ) * ((n + 1).factorial : ℂ))) *
      ((t : ℂ) ^ (n + 1) * Complex.exp (-w * (t : ℂ)))
  have hintF : ∀ n : ℕ, IntegrableOn (F n) (Ioi 0) volume := by
    intro n
    have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (n + 1) * Complex.exp (-w * (t : ℂ)))
        (Ioi 0) volume := by
      refine (integrableOn_pow_mul_exp_neg_real hw (n + 1)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.le,
        Complex.norm_exp]
      have hre : (-w * (t : ℂ)).re = -w.re * t := by simp
      rw [hre]
    exact h1.const_mul _
  have hnorm_int : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
      (s / w.re) ^ n / (n.factorial : ℝ) / w.re ^ 2 := by
    intro n
    have hcongr : EqOn (fun t => ‖F n t‖)
        (fun t => (s ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
          (t ^ (n + 1) * Real.exp (-w.re * t))) (Ioi 0) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.out.le
      simp only [F, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.le,
        abs_of_nonneg ht0, Complex.norm_exp]
      have hre : (-w * (t : ℂ)).re = -w.re * t := by simp
      rw [hre]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_pow_mul_exp_neg_real hw (n + 1)]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnf1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [div_pow, show n + 1 + 1 = n + 2 by omega, pow_add]
    field_simp [hnf, hnf1, hw.ne']
  have hsum_norm : Summable fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hnorm_int]
    exact (Real.summable_pow_div_factorial (s / w.re)).div_const (w.re ^ 2)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hintF hsum_norm
  have hpoint : ∀ t ∈ Ioi (0 : ℝ), (∑' n : ℕ, F n t) =
      ((t : ℂ) * Complex.exp (-w * (t : ℂ))) * (K s t : ℂ) := by
    intro t ht
    have hK := (Complex.ofRealCLM.hasSum (K_hasSum hs.le ht.out.le)).mul_left
      ((t : ℂ) * Complex.exp (-w * (t : ℂ)))
    have hKeq : ∑' n : ℕ, ((t : ℂ) * Complex.exp (-w * (t : ℂ))) *
        Complex.ofRealCLM ((-1 : ℝ) ^ n * (s * t) ^ n /
          ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) =
        ((t : ℂ) * Complex.exp (-w * (t : ℂ))) * (K s t : ℂ) := hK.tsum_eq
    rw [← hKeq]
    congr 1; ext n
    change F n t = ((t : ℂ) * Complex.exp (-w * (t : ℂ))) *
      ((((-1 : ℝ) ^ n * (s * t) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) : ℝ) : ℂ)
    simp only [F, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast, mul_pow, pow_succ]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint] at htsum
  rw [← htsum]
  have hval : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), F n t =
      (1 / w ^ 2) * ((-(s : ℂ) / w) ^ n / (n.factorial : ℂ)) := by
    intro n
    simp only [F, integral_const_mul, integral_pow_mul_exp_neg_complex hw (n + 1)]
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnf1 : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [show (-(s : ℂ) / w) ^ n = (-1 : ℂ) ^ n * (s : ℂ) ^ n / w ^ n by
      rw [neg_div, neg_eq_neg_one_mul, mul_pow, div_pow, mul_div_assoc]]
    rw [show n + 1 + 1 = n + 2 by omega, pow_add]
    field_simp [hnf, hnf1, hw0]
  simp_rw [hval]
  have hexp : HasSum (fun n : ℕ => (-(s : ℂ) / w) ^ n / (n.factorial : ℂ))
      (Complex.exp (-(s : ℂ) / w)) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-(s : ℂ) / w)
  exact (hexp.mul_left (1 / w ^ 2)).tsum_eq

private lemma integral_K_complex_exp {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) {s : ℝ} (hs : 0 < s) :
    ∫ t, Complex.exp (-z * (t : ℂ)) * (K s t : ℂ) ∂wirsingMeasure =
      ∑' k : ℕ, (1 / (z + (k + 1 : ℂ)) ^ 2) * Complex.exp (-(s : ℂ) / (z + (k + 1 : ℂ))) := by
  rw [integral_wirsingMeasure]
  let G : ℕ → ℝ → ℂ := fun k t =>
    ((t : ℂ) * Complex.exp (-(z + (k + 1 : ℂ)) * (t : ℂ))) * (K s t : ℂ)
  have hre_pos : ∀ k : ℕ, 0 < (z + (k + 1 : ℂ)).re := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith
  have hKc : Continuous (fun t : ℝ => (K s t : ℂ)) :=
    Complex.continuous_ofReal.comp (K_continuous_right s)
  have hintG : ∀ k : ℕ, IntegrableOn (G k) (Ioi 0) volume := by
    intro k
    have hcontG : Continuous (G k) :=
      ((Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul hKc)
    refine (integrableOn_pow_mul_exp_neg_real (hre_pos k) 1).mono' hcontG.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := ht.out.le
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
      Complex.norm_exp, pow_one]
    have hre : (-(z + (k + 1 : ℂ)) * (t : ℂ)).re = -(z + (k + 1 : ℂ)).re * t := by simp
    rw [hre]
    exact mul_le_of_le_one_right (mul_nonneg ht0 (Real.exp_nonneg _)) (abs_K_le_one s t)
  have hnorm_le : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), ‖G k t‖ ≤ 1 / (z.re + (k + 1 : ℝ)) ^ 2 := by
    intro k
    have hre_eq : (z + (k + 1 : ℂ)).re = z.re + (k + 1 : ℝ) := by simp
    calc ∫ t in Ioi (0 : ℝ), ‖G k t‖
        ≤ ∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-(z + (k + 1 : ℂ)).re * t) := by
          refine setIntegral_mono_on (hintG k).norm
            (integrableOn_pow_mul_exp_neg_real (hre_pos k) 1) measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 ≤ t := ht.out.le
          simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
            Complex.norm_exp, pow_one]
          have hre : (-(z + (k + 1 : ℂ)) * (t : ℂ)).re = -(z + (k + 1 : ℂ)).re * t := by simp
          rw [hre]
          exact mul_le_of_le_one_right (mul_nonneg ht0 (Real.exp_nonneg _)) (abs_K_le_one s t)
      _ = 1 / (z.re + (k + 1 : ℝ)) ^ 2 := by
          rw [integral_pow_mul_exp_neg_real (hre_pos k) 1, hre_eq]
          norm_num
  have hsum_norm : Summable fun k : ℕ => ∫ t in Ioi (0 : ℝ), ‖G k t‖ := by
    have hdom : Summable fun k : ℕ => (4 : ℝ) * (1 / ((k + 1 : ℝ) ^ 2)) := by
      have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      exact (by simpa [Nat.cast_add, Nat.cast_one] using h2 :
        Summable fun k : ℕ => 1 / ((k + 1 : ℝ) ^ 2)).mul_left 4
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => le_trans (hnorm_le k) ?_) hdom
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
    have hpos1 : (0 : ℝ) < (k + 1 : ℝ) / 2 := by linarith
    have hle : (k + 1 : ℝ) / 2 ≤ z.re + (k + 1 : ℝ) := by linarith
    have hsq : ((k + 1 : ℝ) / 2) ^ 2 ≤ (z.re + (k + 1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hpos1.le hle 2
    calc 1 / (z.re + (k + 1 : ℝ)) ^ 2
        ≤ 1 / ((k + 1 : ℝ) / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
      _ = 4 * (1 / (k + 1 : ℝ) ^ 2) := by
          have hk0 : (k + 1 : ℝ) ≠ 0 := by linarith
          field_simp [hk0]
          ring
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hintG hsum_norm
  have hpoint : ∀ t ∈ Ioi (0 : ℝ), (∑' k : ℕ, G k t) =
      wirsingWeight t • (Complex.exp (-z * (t : ℂ)) * (K s t : ℂ)) := by
    intro t ht
    have hw := (Complex.ofRealCLM.hasSum (wirsingWeight_hasSum ht)).mul_right
      (Complex.exp (-z * (t : ℂ)) * (K s t : ℂ))
    have hweq : ∑' k : ℕ, Complex.ofRealCLM (t * Real.exp (-((k + 1 : ℝ) * t))) *
        (Complex.exp (-z * (t : ℂ)) * (K s t : ℂ)) =
        (wirsingWeight t : ℂ) * (Complex.exp (-z * (t : ℂ)) * (K s t : ℂ)) := hw.tsum_eq
    rw [Complex.real_smul, ← hweq]
    congr 1; ext k
    change G k t = (((t * Real.exp (-((k + 1 : ℝ) * t)) : ℝ) : ℂ)) *
      (Complex.exp (-z * (t : ℂ)) * (K s t : ℂ))
    simp only [G, Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp_eq : -(z + ((k : ℂ) + 1)) * (t : ℂ) =
        -z * (t : ℂ) + ((-((k + 1 : ℝ) * t) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp_eq, Complex.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint] at htsum
  rw [← htsum]
  congr 1; ext k
  exact integral_K_complex_exp_term (hre_pos k) hs

/-! ### Section 4: The compact self-adjoint operator `T` on `L²(μ)` -/

private abbrev WirsingH := Lp ℝ 2 wirsingMeasure

private lemma integrable_of_memLp_two {f : ℝ → ℝ} (hf : MemLp f 2 wirsingMeasure) :
    Integrable f wirsingMeasure :=
  hf.integrable one_le_two

private def Traw (u : WirsingH) (t : ℝ) : ℝ :=
  ∫ s, K s t * u s ∂wirsingMeasure

private lemma integrable_K_mul (u : WirsingH) (t : ℝ) :
    Integrable (fun s => K s t * u s) wirsingMeasure := by
  have hu : Integrable (fun s => u s) wirsingMeasure := integrable_of_memLp_two (Lp.memLp u)
  refine hu.norm.mono' ((K_continuous_left t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_K_le_one s t)

private lemma abs_Traw_le (u : WirsingH) (t : ℝ) :
    |Traw u t| ≤ Real.sqrt (wirsingMeasure Set.univ).toReal * ‖u‖ := by
  unfold Traw
  have hu : Integrable (fun s => u s) wirsingMeasure := integrable_of_memLp_two (Lp.memLp u)
  have h1 : |∫ s, K s t * u s ∂wirsingMeasure| ≤ ∫ s, |u s| ∂wirsingMeasure := by
    calc |∫ s, K s t * u s ∂wirsingMeasure|
        ≤ ∫ s, |K s t * u s| ∂wirsingMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ s, |u s| ∂wirsingMeasure := by
          refine integral_mono (integrable_K_mul u t).abs hu.abs fun s => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_K_le_one s t)
  have hcs : ∫ s, |u s| ∂wirsingMeasure ≤ Real.sqrt (wirsingMeasure Set.univ).toReal * ‖u‖ := by
    let oneH : WirsingH := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    have habs_mem : MemLp (fun s => |u s|) 2 wirsingMeasure := (Lp.memLp u).norm
    let absU : WirsingH := habs_mem.toLp (fun s => |u s|)
    have h1_ae : (oneH : ℝ → ℝ) =ᵐ[wirsingMeasure] fun _ => (1 : ℝ) :=
      MemLp.coeFn_toLp (memLp_const (1 : ℝ))
    have h2_ae : (absU : ℝ → ℝ) =ᵐ[wirsingMeasure] fun s => |u s| :=
      MemLp.coeFn_toLp habs_mem
    have hinner : ⟪oneH, absU⟫ = ∫ s, |u s| ∂wirsingMeasure := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1_ae, h2_ae] with s h1s h2s
      rw [real_inner_mul, h1s, h2s, one_mul]
    have hnorm1 : ‖oneH‖ = Real.sqrt (wirsingMeasure Set.univ).toReal := by
      have hsq : ‖oneH‖ ^ 2 = (wirsingMeasure Set.univ).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : (fun s => ⟪oneH s, oneH s⟫) =ᵐ[wirsingMeasure] fun _ => (1 : ℝ) := by
          filter_upwards [h1_ae] with s hs
          rw [real_inner_mul, hs, one_mul]
        rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, mul_one]
        rfl
      rw [← Real.sqrt_sq (norm_nonneg oneH), hsq]
    have hnorm_abs : ‖absU‖ = ‖u‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      congr 1
      exact eLpNorm_congr_norm_ae habs_mem.aestronglyMeasurable (Lp.aestronglyMeasurable u)
        (ae_of_all _ fun s => by simp [Real.norm_eq_abs])
    calc ∫ s, |u s| ∂wirsingMeasure
        = ⟪oneH, absU⟫ := hinner.symm
      _ ≤ ‖oneH‖ * ‖absU‖ := real_inner_le_norm _ _
      _ = Real.sqrt (wirsingMeasure Set.univ).toReal * ‖u‖ := by rw [hnorm1, hnorm_abs]
  exact h1.trans hcs

private lemma continuous_Traw (u : WirsingH) : Continuous (Traw u) := by
  refine continuous_of_dominated (bound := fun s => ‖u s‖)
    (fun t => (K_continuous_left t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (fun t => ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_K_le_one s t))
    (integrable_of_memLp_two (Lp.memLp u)).norm
    (ae_of_all _ fun s => (K_continuous_right s).mul continuous_const)

private lemma memLp_Traw (u : WirsingH) : MemLp (Traw u) 2 wirsingMeasure :=
  MemLp.of_bound (continuous_Traw u).aestronglyMeasurable
    (Real.sqrt (wirsingMeasure Set.univ).toReal * ‖u‖)
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_Traw_le u t)

private def wirsingT_fun (u : WirsingH) : WirsingH :=
  (memLp_Traw u).toLp (Traw u)

private lemma coeFn_wirsingT_fun (u : WirsingH) :
    (wirsingT_fun u : ℝ → ℝ) =ᵐ[wirsingMeasure] Traw u :=
  MemLp.coeFn_toLp (memLp_Traw u)

private lemma wirsingT_fun_add (u v : WirsingH) :
    wirsingT_fun (u + v) = wirsingT_fun u + wirsingT_fun v := by
  apply Lp.ext
  filter_upwards [coeFn_wirsingT_fun (u + v),
    Lp.coeFn_add (wirsingT_fun u) (wirsingT_fun v),
    coeFn_wirsingT_fun u, coeFn_wirsingT_fun v] with t h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  simp only [Traw]
  rw [← integral_add (integrable_K_mul u t) (integrable_K_mul v t)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v] with s hs
  rw [hs, Pi.add_apply, mul_add]

private lemma wirsingT_fun_smul (c : ℝ) (u : WirsingH) :
    wirsingT_fun (c • u) = c • wirsingT_fun u := by
  apply Lp.ext
  filter_upwards [coeFn_wirsingT_fun (c • u),
    Lp.coeFn_smul c (wirsingT_fun u),
    coeFn_wirsingT_fun u] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  simp only [Traw]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c u] with s hs
  rw [hs, Pi.smul_apply, smul_eq_mul]
  ring

private lemma norm_wirsingT_fun_le (u : WirsingH) :
    ‖wirsingT_fun u‖ ≤ (wirsingMeasure Set.univ).toReal * ‖u‖ := by
  have hsq : ‖wirsingT_fun u‖ ^ 2 ≤ ((wirsingMeasure Set.univ).toReal * ‖u‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun t => ⟪wirsingT_fun u t, wirsingT_fun u t⟫) =ᵐ[wirsingMeasure]
        fun t => (Traw u t) ^ 2 := by
      filter_upwards [coeFn_wirsingT_fun u] with t ht
      rw [ht, real_inner_mul, sq]
    rw [integral_congr_ae hcongr]
    have hbound : ∀ t : ℝ, (Traw u t) ^ 2 ≤ (wirsingMeasure Set.univ).toReal * ‖u‖ ^ 2 := by
      intro t
      have h1 := abs_Traw_le u t
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at h2
      exact h2
    calc ∫ t, (Traw u t) ^ 2 ∂wirsingMeasure
        ≤ ∫ _, ((wirsingMeasure Set.univ).toReal * ‖u‖ ^ 2) ∂wirsingMeasure := by
          refine integral_mono (memLp_Traw u).integrable_sq (integrable_const _) hbound
      _ = ((wirsingMeasure Set.univ).toReal * ‖u‖) ^ 2 := by
          rw [integral_const, smul_eq_mul]
          change (wirsingMeasure Set.univ).toReal * _ = _; ring
  have hrhs : 0 ≤ (wirsingMeasure Set.univ).toReal * ‖u‖ := by positivity
  nlinarith [norm_nonneg (wirsingT_fun u)]

private def wirsingT : WirsingH →L[ℝ] WirsingH :=
  LinearMap.mkContinuous
    { toFun := wirsingT_fun
      map_add' := wirsingT_fun_add
      map_smul' := wirsingT_fun_smul }
    (wirsingMeasure Set.univ).toReal
    norm_wirsingT_fun_le

private lemma coeFn_wirsingT (u : WirsingH) :
    (wirsingT u : ℝ → ℝ) =ᵐ[wirsingMeasure] Traw u :=
  coeFn_wirsingT_fun u

private lemma wirsingT_inner_symm (u v : WirsingH) :
    ⟪wirsingT u, v⟫ = ⟪u, wirsingT v⟫ := by
  have hint_prod : Integrable (Function.uncurry fun t s : ℝ => K s t * u s * v t)
      (wirsingMeasure.prod wirsingMeasure) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.2 p.1 * u p.2 * v p.1)
        (wirsingMeasure.prod wirsingMeasure) := by
      have hK : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.2 p.1)
          (wirsingMeasure.prod wirsingMeasure) :=
        (K_continuous_prod.comp continuous_swap).aestronglyMeasurable
      have hu : AEStronglyMeasurable (fun p : ℝ × ℝ => u p.2)
          (wirsingMeasure.prod wirsingMeasure) :=
        (Lp.aestronglyMeasurable u).comp_snd
      have hv : AEStronglyMeasurable (fun p : ℝ × ℝ => v p.1)
          (wirsingMeasure.prod wirsingMeasure) :=
        (Lp.aestronglyMeasurable v).comp_fst
      exact (hK.mul hu).mul hv
    have hdom : Integrable (fun p : ℝ × ℝ => |v p.1| * |u p.2|)
        (wirsingMeasure.prod wirsingMeasure) :=
      (integrable_of_memLp_two (Lp.memLp v)).abs.mul_prod
        (integrable_of_memLp_two (Lp.memLp u)).abs
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |K p.2 p.1| * |u p.2| * |v p.1|
        ≤ 1 * |u p.2| * |v p.1| := by gcongr; exact abs_K_le_one p.2 p.1
      _ = |v p.1| * |u p.2| := by ring
  have hlhs : ⟪wirsingT u, v⟫ = ∫ t, (∫ s, K s t * u s * v t ∂wirsingMeasure) ∂wirsingMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_wirsingT u] with t ht
    rw [real_inner_mul, ht, Traw, ← integral_mul_const]
  have hrhs : ⟪u, wirsingT v⟫ = ∫ s, (∫ t, K s t * u s * v t ∂wirsingMeasure) ∂wirsingMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_wirsingT v] with s hs
    rw [real_inner_mul, hs, Traw, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [K_symm t s]; ring)
  rw [hlhs, hrhs, integral_integral_swap hint_prod]

private lemma wirsingT_weak_to_strong {u : ℕ → WirsingH} {u₀ : WirsingH}
    (hbdd : ∀ n, ‖u n‖ ≤ 1)
    (hweak : ∀ w : WirsingH, Tendsto (fun n => ⟪u n, w⟫) atTop (𝓝 ⟪u₀, w⟫)) :
    Tendsto (fun n => wirsingT (u n)) atTop (𝓝 (wirsingT u₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ‖wirsingT (u n) - wirsingT u₀‖ ^ 2) atTop (𝓝 0) := by
    have hrew : ∀ n, ‖wirsingT (u n) - wirsingT u₀‖ ^ 2 =
        ∫ t, (Traw (u n) t - Traw u₀ t) ^ 2 ∂wirsingMeasure := by
      intro n
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wirsingT (u n)) (wirsingT u₀),
        coeFn_wirsingT (u n), coeFn_wirsingT u₀] with t hsub h1 h2
      rw [real_inner_mul, hsub, Pi.sub_apply, h1, h2, sq]
    simp_rw [hrew]
    let B : ℝ := (Real.sqrt (wirsingMeasure Set.univ).toReal * (1 + ‖u₀‖)) ^ 2
    have hpt : ∀ t : ℝ, Tendsto (fun n => (Traw (u n) t - Traw u₀ t) ^ 2) atTop (𝓝 0) := by
      intro t
      have hkt_mem : MemLp (fun s => K s t) 2 wirsingMeasure :=
        MemLp.of_bound (K_continuous_left t).aestronglyMeasurable
          1 (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact abs_K_le_one s t)
      let kt : WirsingH := hkt_mem.toLp (fun s => K s t)
      have hTraw_eq : ∀ v : WirsingH, Traw v t = ⟪v, kt⟫ := by
        intro v
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hkt_mem] with s hs
        rw [real_inner_mul, hs, mul_comm]
      have hlim := (hweak kt).sub_const ⟪u₀, kt⟫
      simp only [sub_self, ← hTraw_eq] at hlim
      simpa using hlim.pow 2
    have hzero : ∫ _ : ℝ, (0 : ℝ) ∂wirsingMeasure = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => ((continuous_Traw (u n)).sub (continuous_Traw u₀)).pow 2 |>.aestronglyMeasurable)
      (integrable_const B)
      (fun n => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |Traw (u n) t - Traw u₀ t| ≤
            Real.sqrt (wirsingMeasure Set.univ).toReal * (1 + ‖u₀‖) := by
          have ha := abs_Traw_le (u n) t
          have hb := abs_Traw_le u₀ t
          have hc : |Traw (u n) t| ≤ Real.sqrt (wirsingMeasure Set.univ).toReal * 1 :=
            ha.trans (mul_le_mul_of_nonneg_left (hbdd n) (Real.sqrt_nonneg _))
          calc |Traw (u n) t - Traw u₀ t|
              ≤ |Traw (u n) t| + |Traw u₀ t| := abs_sub _ _
            _ ≤ Real.sqrt (wirsingMeasure Set.univ).toReal * 1 +
                Real.sqrt (wirsingMeasure Set.univ).toReal * ‖u₀‖ := add_le_add hc hb
            _ = Real.sqrt (wirsingMeasure Set.univ).toReal * (1 + ‖u₀‖) := by ring
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs, B] using h2)
      (ae_of_all _ hpt)
  have hsqrt := hsq.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)

private lemma exists_neg_eigenpair_of_rayleigh {v : WirsingH} {c : ℝ} (hc : 0 < c)
    (hv : ⟪wirsingT v, v⟫ + c * ‖v‖ ^ 2 < 0) :
    ∃ lam : ℝ, lam ≤ -c ∧ ∃ ψ : WirsingH, ψ ≠ 0 ∧ wirsingT ψ = lam • ψ := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let S : Set ℝ := { r : ℝ | ∃ u : WirsingH, ‖u‖ ≤ 1 ∧ r = ⟪wirsingT u, u⟫ }
  have hS_ne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-‖wirsingT‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 : |⟪wirsingT u, u⟫| ≤ ‖wirsingT‖ := by
      calc |⟪wirsingT u, u⟫|
          ≤ ‖wirsingT u‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖wirsingT‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (wirsingT.le_opNorm u) (norm_nonneg u)
        _ ≤ (‖wirsingT‖ * 1) * 1 := by
            have := mul_le_mul_of_nonneg_left hu (norm_nonneg wirsingT)
            nlinarith [norm_nonneg wirsingT, norm_nonneg u]
        _ = ‖wirsingT‖ := by ring
    exact neg_le_of_abs_le h1
  let lam : ℝ := sInf S
  have hlam_le : lam ≤ -c := by
    let v' : WirsingH := ‖v‖⁻¹ • v
    have hv'norm : ‖v'‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvnorm.le), inv_mul_cancel₀ hvnorm.ne']
    have hv'mem : ⟪wirsingT v', v'⟫ ∈ S := ⟨v', hv'norm, rfl⟩
    have hv'val : ⟪wirsingT v', v'⟫ < -c := by
      simp only [v', map_smul, real_inner_smul_left, real_inner_smul_right]
      have hsq : 0 < ‖v‖ ^ 2 := pow_pos hvnorm 2
      have hdiv : ⟪wirsingT v, v⟫ / ‖v‖ ^ 2 < -c := by
        rw [div_lt_iff₀ hsq]; linarith
      convert hdiv using 1; ring
    exact (csInf_le hS_bdd hv'mem).trans hv'val.le
  have hlam_neg : lam < 0 := lt_of_le_of_lt hlam_le (neg_lt_zero.mpr hc)
  have hex : ∀ n : ℕ, ∃ u : WirsingH, ‖u‖ ≤ 1 ∧ ⟪wirsingT u, u⟫ < lam + 1 / (n + 1 : ℝ) := by
    intro n
    have hlt : lam < lam + 1 / (n + 1 : ℝ) := lt_add_of_pos_right lam (by positivity)
    obtain ⟨r, ⟨u, hu, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨u, hu, hr⟩
  choose u hu_norm hu_val using hex
  have hu_tendsto : Tendsto (fun n => ⟪wirsingT (u n), u n⟫) atTop (𝓝 lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => csInf_le hS_bdd ⟨u n, hu_norm n, rfl⟩) (fun n => (hu_val n).le)
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology WirsingH := Lp.SecondCountableTopology
  let toW : WirsingH → WeakDual ℝ WirsingH := fun x =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ WirsingH x)
  have hu_ball : ∀ n,
      toW (u n) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ WirsingH) 1 := by
    intro n
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ WirsingH (u n)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact hu_norm n
  obtain ⟨ψW, hψW_mem, φ, hφ_mono, hφ_lim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ WirsingH (0 : StrongDual ℝ WirsingH) 1 hu_ball
  let ψ : WirsingH := (InnerProductSpace.toDual ℝ WirsingH).symm (WeakDual.toStrongDual ψW)
  have hψ_norm : ‖ψ‖ ≤ 1 := by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hψW_mem
    simpa [ψ, LinearIsometryEquiv.norm_map] using hψW_mem
  have hweak : ∀ w : WirsingH, Tendsto (fun n => ⟪u (φ n), w⟫) atTop (𝓝 ⟪ψ, w⟫) := by
    intro w
    have hev :=
      (WeakDual.eval_continuous (𝕜 := ℝ) (E := WirsingH) w).continuousAt.tendsto.comp hφ_lim
    have hlim_eq : ψW w = ⟪ψ, w⟫ := by
      have h1 : (InnerProductSpace.toDual ℝ WirsingH) ψ = WeakDual.toStrongDual ψW :=
        LinearIsometryEquiv.apply_symm_apply _ _
      have h2 := congrArg (fun f : StrongDual ℝ WirsingH => f w) h1
      simpa [InnerProductSpace.toDual_apply_apply] using h2.symm
    rw [hlim_eq] at hev
    refine hev.congr' (Eventually.of_forall fun n => ?_)
    change (InnerProductSpace.toDual ℝ WirsingH (u (φ n))) w = ⟪u (φ n), w⟫
    exact InnerProductSpace.toDual_apply_apply
  have hψ_inner_lim :
      Tendsto (fun n => ⟪wirsingT (u (φ n)), u (φ n)⟫) atTop (𝓝 ⟪wirsingT ψ, ψ⟫) := by
    have hTlim := wirsingT_weak_to_strong (fun n => hu_norm (φ n)) hweak
    have h1 : Tendsto (fun n => ⟪wirsingT (u (φ n)) - wirsingT ψ, u (φ n)⟫) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hTlim)
      calc ‖⟪wirsingT (u (φ n)) - wirsingT ψ, u (φ n)⟫‖
          ≤ ‖wirsingT (u (φ n)) - wirsingT ψ‖ * ‖u (φ n)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖wirsingT (u (φ n)) - wirsingT ψ‖ * 1 :=
            mul_le_mul_of_nonneg_left (hu_norm (φ n)) (norm_nonneg _)
        _ = ‖wirsingT (u (φ n)) - wirsingT ψ‖ := mul_one _
    have h2 : Tendsto (fun n => ⟪wirsingT ψ, u (φ n)⟫) atTop (𝓝 ⟪wirsingT ψ, ψ⟫) := by
      simpa only [real_inner_comm (wirsingT ψ)] using hweak (wirsingT ψ)
    have hsum := h1.add h2
    simp only [zero_add] at hsum
    refine hsum.congr fun n => ?_
    rw [inner_sub_left]; ring
  have hψ_val : ⟪wirsingT ψ, ψ⟫ = lam :=
    tendsto_nhds_unique hψ_inner_lim (hu_tendsto.comp hφ_mono.tendsto_atTop)
  have hψ_ne : ψ ≠ 0 := by
    intro h0; rw [h0] at hψ_val; simp at hψ_val; linarith
  have hψ_unit : ‖ψ‖ = 1 := by
    by_contra hne
    have hlt : ‖ψ‖ < 1 := lt_of_le_of_ne hψ_norm hne
    have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
    let ψ' : WirsingH := ‖ψ‖⁻¹ • ψ
    have hψ'norm : ‖ψ'‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle : lam ≤ ⟪wirsingT ψ', ψ'⟫ := csInf_le hS_bdd ⟨ψ', hψ'norm, rfl⟩
    have hval' : ⟪wirsingT ψ', ψ'⟫ = lam / ‖ψ‖ ^ 2 := by
      simp only [ψ', map_smul, real_inner_smul_left, real_inner_smul_right, hψ_val]
      ring
    rw [hval', le_div_iff₀ (pow_pos hpos 2)] at hle
    have hsq_lt : ‖ψ‖ ^ 2 < 1 := by nlinarith
    nlinarith
  have hge : ∀ x : WirsingH, lam * ‖x‖ ^ 2 ≤ ⟪wirsingT x, x⟫ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let x' : WirsingH := ‖x‖⁻¹ • x
      have hx'norm : ‖x'‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
      have hle : lam ≤ ⟪wirsingT x', x'⟫ := csInf_le hS_bdd ⟨x', hx'norm, rfl⟩
      have hval' : ⟪wirsingT x', x'⟫ = ⟪wirsingT x, x⟫ / ‖x‖ ^ 2 := by
        simp only [x', map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hval', le_div_iff₀ (pow_pos hxpos 2)] at hle
      exact hle
  have heig : wirsingT ψ = lam • ψ := by
    apply ext_inner_right ℝ
    intro h
    have hquad : ∀ ε : ℝ, 0 ≤ 2 * ε * ⟪wirsingT ψ - lam • ψ, h⟫ +
        ε ^ 2 * (⟪wirsingT h, h⟫ - lam * ‖h‖ ^ 2) := by
      intro ε
      have h1 := hge (ψ + ε • h)
      have hlhs : ⟪wirsingT (ψ + ε • h), ψ + ε • h⟫ =
          lam + 2 * ε * ⟪wirsingT ψ, h⟫ + ε ^ 2 * ⟪wirsingT h, h⟫ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          wirsingT_inner_symm h ψ, real_inner_comm h (wirsingT ψ), hψ_val]
        ring
      have hrhs : lam * ‖ψ + ε • h‖ ^ 2 =
          lam + 2 * ε * (lam * ⟪ψ, h⟫) + ε ^ 2 * (lam * ‖h‖ ^ 2) := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hψ_unit, one_pow,
          real_inner_smul_right]
        ring
      rw [hlhs, hrhs] at h1
      rw [inner_sub_left, real_inner_smul_left]
      linarith
    have hzero : ⟪wirsingT ψ - lam • ψ, h⟫ = 0 := by
      let A := ⟪wirsingT ψ - lam • ψ, h⟫
      let B := ⟪wirsingT h, h⟫ - lam * ‖h‖ ^ 2
      by_contra hA
      have hB : 0 ≤ B := sub_nonneg.mpr (hge h)
      let ε : ℝ := -A / (B + 1)
      have hq := hquad ε
      have hpos : 0 < B + 1 := by linarith
      have hcalc : 2 * ε * A + ε ^ 2 * B = -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 := by
        simp only [ε]; field_simp [hpos.ne']; ring
      rw [hcalc] at hq
      have hnum : 0 < A ^ 2 * (B + 2) := by positivity
      have hden : 0 < (B + 1) ^ 2 := by positivity
      have hneg : -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
      linarith
    exact sub_eq_zero.mp (by rwa [inner_sub_left] at hzero)
  exact ⟨lam, hlam_le, ψ, hψ_ne, heig⟩

/-! ### Section 5: Laplace transform maps `T`-eigenpairs to holomorphic GKW eigenfunctions -/

private lemma memLp_pow_mul_exp_neg_wirsingMeasure {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (m : ℕ) :
    MemLp (fun t : ℝ => t ^ m * Real.exp (-α * t)) 2 wirsingMeasure := by
  have hc : 0 < 2 * α + 1 := by linarith
  have hsq_int : Integrable (fun t : ℝ => (t ^ m * Real.exp (-α * t)) ^ 2) wirsingMeasure := by
    rw [wirsingMeasure, integrable_withDensity_iff measurable_wirsingWeight.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hdom : IntegrableOn (fun t : ℝ =>
        3 * (t ^ (2 * m) * Real.exp (-(2 * α + 1) * t) +
          t ^ (2 * m + 1) * Real.exp (-(2 * α + 1) * t))) (Ioi 0) volume :=
      ((integrableOn_pow_mul_exp_neg_real hc (2 * m)).add
        (integrableOn_pow_mul_exp_neg_real hc (2 * m + 1))).const_mul 3
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ => (x ^ m * Real.exp (-α * x)) ^ 2 * (ENNReal.ofReal (wirsingWeight x)).toReal)
        (volume.restrict (Ioi 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        measurable_wirsingWeight.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ENNReal.toReal_ofReal (wirsingWeight_nonneg t), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (wirsingWeight_nonneg t)]
    calc (t ^ m * Real.exp (-α * t)) ^ 2 * wirsingWeight t
        ≤ (t ^ m * Real.exp (-α * t)) ^ 2 * (3 * (1 + t) * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (wirsingWeight_le_three_mul_exp_neg ht) (sq_nonneg _)
      _ = 3 * (t ^ (2 * m) * Real.exp (-(2 * α + 1) * t) +
            t ^ (2 * m + 1) * Real.exp (-(2 * α + 1) * t)) := by
          have hexp : Real.exp (-α * t) ^ 2 * Real.exp (-t) = Real.exp (-(2 * α + 1) * t) := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [mul_pow, ← pow_mul, mul_comm m 2]
          have hrearr :
              t ^ (2 * m) * Real.exp (-α * t) ^ 2 * (3 * (1 + t) * Real.exp (-t)) =
              3 * (t ^ (2 * m) + t ^ (2 * m) * t) * (Real.exp (-α * t) ^ 2 * Real.exp (-t)) := by
            ring
          rw [hrearr, hexp, ← pow_succ]
          ring
  have haesm : AEStronglyMeasurable (fun t : ℝ => t ^ m * Real.exp (-α * t)) wirsingMeasure :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  exact (memLp_two_iff_integrable_sq haesm).mpr hsq_int

private lemma integrable_cexp_mul_psi {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) (ψ : WirsingH) :
    Integrable (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ)) wirsingMeasure := by
  have h1 : MemLp (fun t : ℝ => Real.exp (-z.re * t)) 2 wirsingMeasure := by
    simpa using memLp_pow_mul_exp_neg_wirsingMeasure hz 0
  have hprod : Integrable (fun t : ℝ => Real.exp (-z.re * t) * |ψ t|) wirsingMeasure :=
    h1.integrable_mul (Lp.memLp ψ).norm
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ))
      wirsingMeasure :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ))
  refine hprod.mono' hmeas (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
  rw [hre]

private def laplaceTransform (ψ : WirsingH) (z : ℂ) : ℂ :=
  ∫ t, Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ) ∂wirsingMeasure

private lemma differentiableOn_laplaceTransform (ψ : WirsingH) :
    DifferentiableOn ℂ (laplaceTransform ψ) {z : ℂ | -(1 / 2 : ℝ) < z.re} := by
  intro z₀ hz₀
  have hδ : 0 < (z₀.re + 1 / 2) / 2 := by linarith [hz₀.out]
  let δ := (z₀.re + 1 / 2) / 2
  let α := z₀.re - δ
  have hα : -(1 / 2 : ℝ) < α := by simp only [α, δ]; linarith [hz₀.out]
  let bound : ℝ → ℝ := fun t => t * Real.exp (-α * t) * |ψ t|
  have hbound_int : Integrable bound wirsingMeasure := by
    have h1 : MemLp (fun t : ℝ => t * Real.exp (-α * t)) 2 wirsingMeasure := by
      simpa using memLp_pow_mul_exp_neg_wirsingMeasure hα 1
    exact h1.integrable_mul (Lp.memLp ψ).norm
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
      (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ)) wirsingMeasure :=
    Eventually.of_forall fun z =>
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ))
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => -(t : ℂ) * Complex.exp (-z₀ * (t : ℂ)) * (ψ t : ℂ)) wirsingMeasure :=
    (((Complex.continuous_ofReal.neg).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)))
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (t : ℝ) => Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ))
    (F' := fun (z : ℂ) (t : ℝ) => -(t : ℂ) * Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ))
    (s := Metric.ball z₀ δ) (Metric.ball_mem_nhds z₀ hδ)
    hF_meas (integrable_cexp_mul_psi hz₀ ψ) hF'_meas
    (by
      filter_upwards [wirsingMeasure_ae_pos] with t ht z hz
      have hre_ge : α ≤ z.re := by
        have hdist : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
        have hball : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have := (abs_lt.mp (lt_of_le_of_lt hdist hball)).1
        linarith
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.le,
        Complex.norm_exp, bound]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
      have hexp : Real.exp (-z.re * t) ≤ Real.exp (-α * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp ht.le) (abs_nonneg _))
    hbound_int
    (ae_of_all _ fun (t : ℝ) (z : ℂ) _ => by
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
      have h2 := h1.cexp.mul_const (ψ t : ℂ)
      convert h2 using 1; ring)
  exact hderiv.2.differentiableAt.differentiableWithinAt

private lemma laplaceTransform_wirsingT (ψ : WirsingH) {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) :
    laplaceTransform (wirsingT ψ) z = gkwOperatorHol (laplaceTransform ψ) z := by
  unfold laplaceTransform gkwOperatorHol gkwTermHol
  have hstep1 : ∫ t, Complex.exp (-z * (t : ℂ)) * ((wirsingT ψ) t : ℂ) ∂wirsingMeasure =
      ∫ t, (∫ s, Complex.exp (-z * (t : ℂ)) * (K s t : ℂ) * (ψ s : ℂ) ∂wirsingMeasure)
        ∂wirsingMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_wirsingT ψ] with t ht
    rw [ht, Traw]
    have hint_s : Integrable (fun s => K s t * ψ s) wirsingMeasure := integrable_K_mul ψ t
    change Complex.exp (-z * (t : ℂ)) * Complex.ofRealCLM (∫ s, K s t * ψ s ∂wirsingMeasure) = _
    rw [← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_s, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change Complex.exp (-z * (t : ℂ)) * ((K s t * ψ s : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul]; ring
  have hint_prod : Integrable (Function.uncurry fun t s : ℝ =>
      Complex.exp (-z * (t : ℂ)) * (K s t : ℂ) * (ψ s : ℂ))
      (wirsingMeasure.prod wirsingMeasure) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        Complex.exp (-z * (p.1 : ℂ)) * (K p.2 p.1 : ℂ) * (ψ p.2 : ℂ))
        (wirsingMeasure.prod wirsingMeasure) := by
      have he : AEStronglyMeasurable (fun p : ℝ × ℝ => Complex.exp (-z * (p.1 : ℂ)))
          (wirsingMeasure.prod wirsingMeasure) :=
        (Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable
      have hK : AEStronglyMeasurable (fun p : ℝ × ℝ => (K p.2 p.1 : ℂ))
          (wirsingMeasure.prod wirsingMeasure) :=
        (Complex.continuous_ofReal.comp
          (K_continuous_prod.comp continuous_swap)).aestronglyMeasurable
      have hψ : AEStronglyMeasurable (fun p : ℝ × ℝ => (ψ p.2 : ℂ))
          (wirsingMeasure.prod wirsingMeasure) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)).comp_snd
      exact (he.mul hK).mul hψ
    have h1 : Integrable (fun t : ℝ => Real.exp (-z.re * t)) wirsingMeasure :=
      integrable_of_memLp_two (by simpa using memLp_pow_mul_exp_neg_wirsingMeasure hz 0)
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-z.re * p.1) * |ψ p.2|)
        (wirsingMeasure.prod wirsingMeasure) :=
      h1.mul_prod (integrable_of_memLp_two (Lp.memLp ψ)).abs
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hre : (-z * (p.1 : ℂ)).re = -z.re * p.1 := by simp
    rw [hre]
    calc Real.exp (-z.re * p.1) * |K p.2 p.1| * |ψ p.2|
        ≤ Real.exp (-z.re * p.1) * 1 * |ψ p.2| := by gcongr; exact abs_K_le_one p.2 p.1
      _ = Real.exp (-z.re * p.1) * |ψ p.2| := by ring
  rw [hstep1, integral_integral_swap hint_prod]
  have hstep2 : ∫ s, (∫ t, Complex.exp (-z * (t : ℂ)) * (K s t : ℂ) * (ψ s : ℂ) ∂wirsingMeasure)
      ∂wirsingMeasure =
      ∫ s, (∑' k : ℕ, (1 / (z + (k + 1 : ℂ)) ^ 2) *
        (Complex.exp (-(1 / (z + (k + 1 : ℂ))) * (s : ℂ)) * (ψ s : ℂ))) ∂wirsingMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [wirsingMeasure_ae_pos] with s hs
    rw [integral_mul_const, integral_K_complex_exp hz hs, ← tsum_mul_right]
    congr 1; ext k
    rw [show -(1 / (z + (k + 1 : ℂ))) * (s : ℂ) = -(s : ℂ) / (z + (k + 1 : ℂ)) by ring]
    ring
  rw [hstep2]
  let H : ℕ → ℝ → ℂ := fun k s =>
    (1 / (z + (k + 1 : ℂ)) ^ 2) *
      (Complex.exp (-(1 / (z + (k + 1 : ℂ))) * (s : ℂ)) * (ψ s : ℂ))
  have hre_pos : ∀ k : ℕ, 0 < (z + (k + 1 : ℂ)).re := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; linarith
  have hinv_re_pos : ∀ k : ℕ, 0 < (1 / (z + (k + 1 : ℂ))).re := by
    intro k
    rw [one_div, Complex.inv_re]
    exact div_pos (hre_pos k) (Complex.normSq_pos.mpr (by
      intro h; have := hre_pos k; rw [h] at this; simp at this))
  have hintH : ∀ k : ℕ, Integrable (H k) wirsingMeasure := fun k =>
    (integrable_cexp_mul_psi (by linarith [hinv_re_pos k]) ψ).const_mul _
  have hnormH : ∀ k : ℕ, ∫ s, ‖H k s‖ ∂wirsingMeasure ≤
      (1 / (z.re + (k + 1 : ℝ)) ^ 2) * ∫ s, |ψ s| ∂wirsingMeasure := by
    intro k
    have hψ_int : Integrable (fun s => |ψ s|) wirsingMeasure :=
      (integrable_of_memLp_two (Lp.memLp ψ)).abs
    calc ∫ s, ‖H k s‖ ∂wirsingMeasure
        ≤ ∫ s, (1 / (z.re + (k + 1 : ℝ)) ^ 2) * |ψ s| ∂wirsingMeasure := by
          refine integral_mono_ae (hintH k).norm (hψ_int.const_mul _) ?_
          filter_upwards [wirsingMeasure_ae_pos] with s hs
          simp only [H, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_exp,
            Complex.norm_real, Real.norm_eq_abs]
          have hre_le : (-(1 / (z + (k + 1 : ℂ))) * (s : ℂ)).re ≤ 0 := by
            have h1 : (-(1 / (z + (k + 1 : ℂ))) * (s : ℂ)).re =
                -(1 / (z + (k + 1 : ℂ))).re * s := by simp
            rw [h1]
            nlinarith [hinv_re_pos k]
          have hexp1 : Real.exp (-(1 / (z + (k + 1 : ℂ))) * (s : ℂ)).re ≤ 1 :=
            Real.exp_le_one_iff.mpr hre_le
          have hnorm_ge : z.re + (k + 1 : ℝ) ≤ ‖z + (k + 1 : ℂ)‖ := by
            have h1 := Complex.re_le_norm (z + (k + 1 : ℂ))
            simpa using h1
          have hsq_le : 1 / ‖z + (k + 1 : ℂ)‖ ^ 2 ≤ 1 / (z.re + (k + 1 : ℝ)) ^ 2 :=
            one_div_le_one_div_of_le (pow_pos (by simpa using hre_pos k) 2)
              (pow_le_pow_left₀ (by simpa using (hre_pos k).le) hnorm_ge 2)
          calc 1 / ‖z + (k + 1 : ℂ)‖ ^ 2 *
                (Real.exp (-(1 / (z + (k + 1 : ℂ))) * (s : ℂ)).re * |ψ s|)
              ≤ 1 / (z.re + (k + 1 : ℝ)) ^ 2 * (1 * |ψ s|) := by gcongr
            _ = 1 / (z.re + (k + 1 : ℝ)) ^ 2 * |ψ s| := by ring
      _ = (1 / (z.re + (k + 1 : ℝ)) ^ 2) * ∫ s, |ψ s| ∂wirsingMeasure := integral_const_mul _ _
  have hsum_normH : Summable fun k : ℕ => ∫ s, ‖H k s‖ ∂wirsingMeasure := by
    have hdom : Summable fun k : ℕ =>
        (4 * ∫ s, |ψ s| ∂wirsingMeasure) * (1 / ((k + 1 : ℝ) ^ 2)) := by
      have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      exact (by simpa [Nat.cast_add, Nat.cast_one] using h2 :
        Summable fun k : ℕ => 1 / ((k + 1 : ℝ) ^ 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => le_trans (hnormH k) ?_) hdom
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
    have hle : (k + 1 : ℝ) / 2 ≤ z.re + (k + 1 : ℝ) := by linarith
    have hsq : ((k + 1 : ℝ) / 2) ^ 2 ≤ (z.re + (k + 1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hle 2
    have h1 : 1 / (z.re + (k + 1 : ℝ)) ^ 2 ≤ 4 * (1 / (k + 1 : ℝ) ^ 2) := by
      calc 1 / (z.re + (k + 1 : ℝ)) ^ 2
          ≤ 1 / ((k + 1 : ℝ) / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
        _ = 4 * (1 / (k + 1 : ℝ) ^ 2) := by
            have hk0 : (k + 1 : ℝ) ≠ 0 := by linarith
            field_simp [hk0]
            ring
    have hint_nn : 0 ≤ ∫ s, |ψ s| ∂wirsingMeasure := integral_nonneg fun _ => abs_nonneg _
    nlinarith
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hintH hsum_normH]
  congr 1; ext k
  simp only [H, integral_const_mul]

private lemma mem_halfPlane_of_mem_mayerDisk {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) (3 / 2 : ℝ)) :
    -(1 / 2 : ℝ) < z.re := by
  have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - 1)
  have h2 : ‖z - 1‖ < 3 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]

private lemma laplaceTransform_ne_zero {ψ : WirsingH} (hψ : ψ ≠ 0) :
    ∃ z ∈ Metric.ball (1 : ℂ) (3 / 2 : ℝ), laplaceTransform ψ z ≠ 0 := by
  by_contra hzero
  push Not at hzero
  let U : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      change -(1 / 2 : ℝ) < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx' : -(1 / 2 : ℝ) < x.re := hx
      have hy' : -(1 / 2 : ℝ) < y.re := hy
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; simpa using hy'
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hax : a * (-(1 / 2 : ℝ)) < a * x.re := mul_lt_mul_of_pos_left hx' hap
        have hby : b * (-(1 / 2 : ℝ)) ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
        nlinarith
    exact hconv.isPreconnected
  have hAna : AnalyticOnNhd ℂ (laplaceTransform ψ) U :=
    (differentiableOn_laplaceTransform ψ).analyticOnNhd hU_open
  have hev : laplaceTransform ψ =ᶠ[𝓝 (1 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 3 / 2)] with z hz
    exact hzero z hz
  have hall : ∀ z ∈ U, laplaceTransform ψ z = 0 :=
    hAna.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn
      (by change -(1 / 2 : ℝ) < (1 : ℂ).re; norm_num) hev
  have hpow_zero : ∀ n : ℕ, ∫ t, (Real.exp (-t)) ^ n * ψ t ∂wirsingMeasure = 0 := by
    intro n
    have hnU : (n : ℂ) ∈ U := by
      change -(1 / 2 : ℝ) < ((n : ℂ)).re
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp; linarith
    have hfn := hall (n : ℂ) hnU
    have hre := congrArg Complex.re hfn
    simp only [laplaceTransform, Complex.zero_re] at hre
    have hEq : ∀ t : ℝ, Complex.exp (-(n : ℂ) * (t : ℂ)) * (ψ t : ℂ) =
        (((Real.exp (-t)) ^ n * ψ t : ℝ) : ℂ) := by
      intro t
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have hint := integrable_cexp_mul_psi hnU ψ
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint] at hre
    rw [← hre]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change (Real.exp (-t)) ^ n * ψ t = (Complex.exp (-(n : ℂ) * (t : ℂ)) * (ψ t : ℂ)).re
    rw [hEq t, Complex.ofReal_re]
  have hpoly_zero : ∀ p : Polynomial ℝ,
      ∫ t, p.eval (Real.exp (-t)) * ψ t ∂wirsingMeasure = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hint_p : Integrable (fun t => p.eval (Real.exp (-t)) * ψ t) wirsingMeasure := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
        have hmem : MemLp (fun t => p.eval (Real.exp (-t))) 2 wirsingMeasure := by
          refine MemLp.of_bound
            (p.continuous.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable M ?_
          filter_upwards [wirsingMeasure_ae_pos] with t ht
          exact hM _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
        exact hmem.integrable_mul (Lp.memLp ψ)
      have hint_q : Integrable (fun t => q.eval (Real.exp (-t)) * ψ t) wirsingMeasure := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (q.continuous.continuousOn (s := Icc (0 : ℝ) 1))
        have hmem : MemLp (fun t => q.eval (Real.exp (-t))) 2 wirsingMeasure := by
          refine MemLp.of_bound
            (q.continuous.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable M ?_
          filter_upwards [wirsingMeasure_ae_pos] with t ht
          exact hM _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
        exact hmem.integrable_mul (Lp.memLp ψ)
      simp_rw [Polynomial.eval_add, add_mul]
      rw [integral_add hint_p hint_q, hp, hq, add_zero]
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial, mul_assoc]
      rw [integral_const_mul, hpow_zero n, mul_zero]
  have hcont_zero : ∀ g : ℝ → ℝ, Continuous g →
      ∫ t, g (Real.exp (-t)) * ψ t ∂wirsingMeasure = 0 := by
    intro g hg
    have hψ1 : Integrable (fun t => |ψ t|) wirsingMeasure :=
      (integrable_of_memLp_two (Lp.memLp ψ)).abs
    have hgm : AEStronglyMeasurable (fun t => g (Real.exp (-t))) wirsingMeasure :=
      (hg.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
    have habs_le : ∀ ε > (0 : ℝ), |∫ t, g (Real.exp (-t)) * ψ t ∂wirsingMeasure| ≤
        ε * ∫ t, |ψ t| ∂wirsingMeasure := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn ε hε
      have hpm : AEStronglyMeasurable (fun t => p.eval (Real.exp (-t))) wirsingMeasure :=
        (p.continuous.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      have hsub : ∫ t, g (Real.exp (-t)) * ψ t ∂wirsingMeasure =
          ∫ t, (g (Real.exp (-t)) - p.eval (Real.exp (-t))) * ψ t ∂wirsingMeasure := by
        have hint_g : Integrable (fun t => g (Real.exp (-t)) * ψ t) wirsingMeasure := by
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hg.continuousOn (s := Icc (0 : ℝ) 1))
          have hmem : MemLp (fun t => g (Real.exp (-t))) 2 wirsingMeasure := by
            refine MemLp.of_bound hgm M ?_
            filter_upwards [wirsingMeasure_ae_pos] with t ht
            exact hM _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
          exact hmem.integrable_mul (Lp.memLp ψ)
        have hint_p : Integrable (fun t => p.eval (Real.exp (-t)) * ψ t) wirsingMeasure := by
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
          have hmem : MemLp (fun t => p.eval (Real.exp (-t))) 2 wirsingMeasure := by
            refine MemLp.of_bound hpm M ?_
            filter_upwards [wirsingMeasure_ae_pos] with t ht
            exact hM _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
          exact hmem.integrable_mul (Lp.memLp ψ)
        have := integral_sub hint_g hint_p
        rw [hpoly_zero p, sub_zero] at this
        simpa [sub_mul] using this.symm
      rw [hsub]
      calc |∫ t, (g (Real.exp (-t)) - p.eval (Real.exp (-t))) * ψ t ∂wirsingMeasure|
          ≤ ∫ t, |(g (Real.exp (-t)) - p.eval (Real.exp (-t))) * ψ t| ∂wirsingMeasure :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t, ε * |ψ t| ∂wirsingMeasure := by
            refine integral_mono_ae ?_ (hψ1.const_mul ε) ?_
            · exact (hψ1.const_mul ε).mono'
                (((hgm.sub hpm).mul (Lp.aestronglyMeasurable ψ)).norm)
                (by
                  filter_upwards [wirsingMeasure_ae_pos] with t ht
                  rw [Real.norm_eq_abs, abs_abs, abs_mul]
                  have hmem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
                    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
                  have hlt := hp _ hmem
                  rw [abs_sub_comm] at hlt
                  exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _))
            · filter_upwards [wirsingMeasure_ae_pos] with t ht
              rw [abs_mul]
              have hmem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
                ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
              have hlt := hp _ hmem
              rw [abs_sub_comm] at hlt
              exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
        _ = ε * ∫ t, |ψ t| ∂wirsingMeasure := integral_const_mul _ _
    by_contra hne
    have hpos : 0 < |∫ t, g (Real.exp (-t)) * ψ t ∂wirsingMeasure| := abs_pos.mpr hne
    have hI : 0 ≤ ∫ t, |ψ t| ∂wirsingMeasure := integral_nonneg fun _ => abs_nonneg _
    have hle := habs_le (|∫ t, g (Real.exp (-t)) * ψ t ∂wirsingMeasure| /
      (2 * (∫ t, |ψ t| ∂wirsingMeasure + 1))) (by positivity)
    have hden : (0 : ℝ) < 2 * (∫ t, |ψ t| ∂wirsingMeasure + 1) := by linarith
    have hstrict : |∫ t, g (Real.exp (-t)) * ψ t ∂wirsingMeasure| /
        (2 * (∫ t, |ψ t| ∂wirsingMeasure + 1)) * ∫ t, |ψ t| ∂wirsingMeasure <
        |∫ t, g (Real.exp (-t)) * ψ t ∂wirsingMeasure| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    linarith
  have hcomp_zero : ∀ s : Set ℝ, IsCompact s → ∫ t in s, ψ t ∂wirsingMeasure = 0 := by
    intro s hs
    have hpos_comp : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 →
        ∫ t in K, ψ t ∂wirsingMeasure = 0 := by
      intro K hK _
      by_cases hKne : K.Nonempty
      · let S : Set ℝ := (fun t => Real.exp (-t)) '' K
        have hScomp : IsCompact S := hK.image (Real.continuous_exp.comp continuous_neg)
        have hSne : S.Nonempty := hKne.image _
        let g : ℕ → ℝ → ℝ := fun n u => max 0 (1 - (n + 1 : ℝ) * Metric.infDist u S)
        have hg_cont : ∀ n, Continuous (g n) := fun n =>
          continuous_const.max (continuous_const.sub
            (continuous_const.mul (Metric.continuous_infDist_pt S)))
        have hg_zero : ∀ n, ∫ t, g n (Real.exp (-t)) * ψ t ∂wirsingMeasure = 0 := fun n =>
          hcont_zero (g n) (hg_cont n)
        have hlim : Tendsto (fun n => ∫ t, g n (Real.exp (-t)) * ψ t ∂wirsingMeasure)
            atTop (𝓝 (∫ t, K.indicator (fun t => ψ t) t ∂wirsingMeasure)) := by
          refine tendsto_integral_of_dominated_convergence (fun t => |ψ t|)
            (fun n => ((hg_cont n).comp
              (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable ψ))
            (integrable_of_memLp_two (Lp.memLp ψ)).abs
            (fun n => ae_of_all _ fun t => by
              rw [Real.norm_eq_abs, abs_mul]
              have hnn : 0 ≤ g n (Real.exp (-t)) := le_max_left _ _
              have hle1 : g n (Real.exp (-t)) ≤ 1 := by
                refine max_le zero_le_one ?_
                have : 0 ≤ (n + 1 : ℝ) * Metric.infDist (Real.exp (-t)) S :=
                  mul_nonneg (by positivity) Metric.infDist_nonneg
                linarith
              rw [abs_of_nonneg hnn]
              exact mul_le_of_le_one_left (abs_nonneg _) hle1)
            (ae_of_all _ fun t => by
              by_cases htK : t ∈ K
              · rw [Set.indicator_of_mem htK]
                have hmemS : Real.exp (-t) ∈ S := ⟨t, htK, rfl⟩
                have hd0 : Metric.infDist (Real.exp (-t)) S = 0 :=
                  Metric.infDist_zero_of_mem hmemS
                simp only [g, hd0, mul_zero, sub_zero, max_eq_right zero_le_one, one_mul]
                exact tendsto_const_nhds
              · rw [Set.indicator_of_notMem htK]
                have hnotS : Real.exp (-t) ∉ S := by
                  rintro ⟨t', ht', heq⟩
                  have hneg : -t' = -t := Real.exp_injective heq
                  have htt : t' = t := by linarith
                  exact htK (htt ▸ ht')
                have hdpos : 0 < Metric.infDist (Real.exp (-t)) S :=
                  (hScomp.isClosed.notMem_iff_infDist_pos hSne).mp hnotS
                have hev0 : ∀ᶠ n : ℕ in atTop, g n (Real.exp (-t)) * ψ t = 0 := by
                  obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist (Real.exp (-t)) S)
                  filter_upwards [eventually_ge_atTop N] with n hn
                  have hge1 : 1 ≤ (n + 1 : ℝ) * Metric.infDist (Real.exp (-t)) S := by
                    have h1 : 1 / Metric.infDist (Real.exp (-t)) S < (n : ℝ) + 1 := by
                      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                      linarith
                    have := (div_lt_iff₀ hdpos).mp h1
                    linarith
                  simp [g, max_eq_left
                    (by linarith : 1 - (n + 1 : ℝ) * Metric.infDist (Real.exp (-t)) S ≤ 0)]
                exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
        simp_rw [hg_zero] at hlim
        rw [← integral_indicator hK.measurableSet]
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; simp
    let sn : ℕ → Set ℝ := fun n => s ∩ Ici (1 / (n + 1 : ℝ))
    have hsn_comp : ∀ n, IsCompact (sn n) := fun n => hs.inter_right isClosed_Ici
    have hsn_pos : ∀ n, sn n ⊆ Ioi 0 := fun n x hx =>
      lt_of_lt_of_le (by positivity) hx.2
    have hsn_zero : ∀ n, ∫ t in sn n, ψ t ∂wirsingMeasure = 0 := fun n =>
      hpos_comp (sn n) (hsn_comp n) (hsn_pos n)
    have hunion : s ∩ Ioi (0 : ℝ) = ⋃ n : ℕ, sn n := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_iUnion, sn, Set.mem_Ici]
      constructor
      · rintro ⟨hts, ht0⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
        exact ⟨n, hts, hn.le⟩
      · rintro ⟨n, hts, hn⟩
        exact ⟨hts, lt_of_lt_of_le (by positivity) hn⟩
    have htend : Tendsto (fun n => ∫ t in sn n, ψ t ∂wirsingMeasure) atTop
        (𝓝 (∫ t in s ∩ Ioi (0 : ℝ), ψ t ∂wirsingMeasure)) := by
      rw [hunion]
      refine tendsto_setIntegral_of_monotone (fun n => (hsn_comp n).measurableSet)
        (fun m n hmn => Set.inter_subset_inter_right s (Set.Ici_subset_Ici.mpr (by gcongr)))
        (integrable_of_memLp_two (Lp.memLp ψ)).integrableOn
    simp_rw [hsn_zero] at htend
    have h_inter : ∫ t in s ∩ Ioi (0 : ℝ), ψ t ∂wirsingMeasure = 0 :=
      tendsto_nhds_unique htend tendsto_const_nhds
    have h_eq : ∫ t in s, ψ t ∂wirsingMeasure = ∫ t in s ∩ Ioi (0 : ℝ), ψ t ∂wirsingMeasure := by
      rw [← integral_indicator hs.measurableSet,
        ← integral_indicator (hs.measurableSet.inter measurableSet_Ioi)]
      refine integral_congr_ae ?_
      filter_upwards [wirsingMeasure_ae_pos] with t ht
      by_cases hts : t ∈ s
      · simp [Set.indicator_of_mem hts, Set.indicator_of_mem (show t ∈ s ∩ Ioi 0 from ⟨hts, ht⟩)]
      · simp [Set.indicator_of_notMem hts,
          Set.indicator_of_notMem (show t ∉ s ∩ Ioi 0 from fun h => hts h.1)]
    rw [h_eq, h_inter]
  have hae : (ψ : ℝ → ℝ) =ᵐ[wirsingMeasure] 0 :=
    ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero
      (integrable_of_memLp_two (Lp.memLp ψ)) hcomp_zero
  exact hψ (Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 wirsingMeasure).symm))

private lemma isHolomorphicEigenvalue_of_wirsingT_eigenpair {lam : ℝ} {ψ : WirsingH}
    (hψ : ψ ≠ 0) (heig : wirsingT ψ = lam • ψ) :
    IsHolomorphicEigenvalue (lam : ℂ) := by
  refine ⟨laplaceTransform ψ, ?_, laplaceTransform_ne_zero hψ, ?_⟩
  · exact (differentiableOn_laplaceTransform ψ).mono fun _ hz => mem_halfPlane_of_mem_mayerDisk hz
  · intro z hz
    rw [← laplaceTransform_wirsingT ψ (mem_halfPlane_of_mem_mayerDisk hz), heig]
    unfold laplaceTransform
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul lam ψ] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

/-! ### Section 6: The 7-point Frullani Rayleigh certificate and main lower bound -/

private def atomFun (a : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then ((1 - Real.exp (-t)) / t) * Real.exp (-(a - 1) * t) else 0

private lemma atomFun_eq_of_pos {a t : ℝ} (ht : 0 < t) :
    atomFun a t = ((1 - Real.exp (-t)) / t) * Real.exp (-(a - 1) * t) := by
  simp [atomFun, ht]

private lemma abs_atomFun_le_one {a : ℝ} (ha : 1 ≤ a) (t : ℝ) : |atomFun a t| ≤ 1 := by
  unfold atomFun
  split_ifs with ht
  · have h1 : 0 ≤ 1 - Real.exp (-t) := (one_sub_exp_neg_pos ht).le
    have h2 : 1 - Real.exp (-t) ≤ t := by
      have := Real.add_one_le_exp (-t)
      linarith
    have h3 : (1 - Real.exp (-t)) / t ≤ 1 := (div_le_one ht).mpr h2
    have h4 : Real.exp (-(a - 1) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (by linarith)
  · norm_num

private lemma memLp_atomFun {a : ℝ} (ha : 1 ≤ a) : MemLp (atomFun a) 2 wirsingMeasure := by
  have hmeas : Measurable (atomFun a) := by
    unfold atomFun
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    fun_prop
  exact MemLp.of_bound hmeas.aestronglyMeasurable 1
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_atomFun_le_one ha t)

private def atomLp (a : ℝ) (ha : 1 ≤ a) : WirsingH :=
  (memLp_atomFun ha).toLp (atomFun a)

private lemma coeFn_atomLp (a : ℝ) (ha : 1 ≤ a) :
    (atomLp a ha : ℝ → ℝ) =ᵐ[wirsingMeasure] atomFun a :=
  MemLp.coeFn_toLp (memLp_atomFun ha)

private lemma atomFun_mul_wirsingWeight {a t : ℝ} (ht : 0 < t) :
    atomFun a t * wirsingWeight t = Real.exp (-a * t) := by
  rw [atomFun_eq_of_pos ht, wirsingWeight_eq_of_pos ht]
  have hpos := one_sub_exp_neg_pos ht
  have hexp : Real.exp (-(a - 1) * t) * Real.exp (-t) = Real.exp (-a * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (1 - Real.exp (-t)) / t * Real.exp (-(a - 1) * t) *
      (t * Real.exp (-t) / (1 - Real.exp (-t))) =
      Real.exp (-(a - 1) * t) * Real.exp (-t) := by
    field_simp [ht.ne', hpos.ne']
  rw [h1, hexp]

private lemma inner_atomLp {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⟪atomLp a ha, atomLp b hb⟫ = Real.log ((a + b) / (a + b - 1)) := by
  rw [L2.inner_def]
  have hcongr : (fun t => ⟪(atomLp a ha) t, (atomLp b hb) t⟫) =ᵐ[wirsingMeasure]
      fun t => atomFun a t * atomFun b t := by
    filter_upwards [coeFn_atomLp a ha, coeFn_atomLp b hb] with t h1 h2
    rw [real_inner_mul, h1, h2]
  rw [integral_congr_ae hcongr, integral_wirsingMeasure]
  have hfun : EqOn (fun t => wirsingWeight t • (atomFun a t * atomFun b t))
      (fun t => (Real.exp (-(a + b - 1) * t) - Real.exp (-(a + b) * t)) / t) (Ioi 0) := by
    intro t ht
    simp only [smul_eq_mul]
    have h1 : wirsingWeight t * (atomFun a t * atomFun b t) =
        (atomFun a t * wirsingWeight t) * atomFun b t := by ring
    rw [h1, atomFun_mul_wirsingWeight ht, atomFun_eq_of_pos ht]
    have hexp1 : Real.exp (-a * t) * Real.exp (-(b - 1) * t) = Real.exp (-(a + b - 1) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-a * t) * Real.exp (-t) * Real.exp (-(b - 1) * t) =
        Real.exp (-(a + b) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-a * t) * ((1 - Real.exp (-t)) / t * Real.exp (-(b - 1) * t)) =
        (Real.exp (-a * t) * Real.exp (-(b - 1) * t) -
          Real.exp (-a * t) * Real.exp (-t) * Real.exp (-(b - 1) * t)) / t := by
      field_simp [ht.ne']
    rw [h2, hexp1, hexp2]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  exact frullani_exp (by linarith) (by linarith)

private lemma inner_T_atomLp {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⟪wirsingT (atomLp a ha), atomLp b hb⟫ = Real.log (1 + 1 / (a * b)) := by
  rw [L2.inner_def]
  have hTraw : ∀ t > (0 : ℝ), Traw (atomLp a ha) t = (1 - Real.exp (-t / a)) / t := by
    intro t ht
    unfold Traw
    have hcongr : (fun s => K s t * (atomLp a ha) s) =ᵐ[wirsingMeasure]
        fun s => K s t * atomFun a s := by
      filter_upwards [coeFn_atomLp a ha] with s hs
      rw [hs]
    rw [integral_congr_ae hcongr, integral_wirsingMeasure]
    have hfun : EqOn (fun s => wirsingWeight s • (K s t * atomFun a s))
        (fun s => K s t * Real.exp (-a * s)) (Ioi 0) := by
      intro s hs
      simp only [smul_eq_mul]
      rw [show wirsingWeight s * (K s t * atomFun a s) =
        K s t * (atomFun a s * wirsingWeight s) by ring, atomFun_mul_wirsingWeight hs]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun]
    exact integral_K_exp (by linarith) ht
  have hcongr : (fun t => ⟪(wirsingT (atomLp a ha)) t, (atomLp b hb) t⟫) =ᵐ[wirsingMeasure]
      fun t => Traw (atomLp a ha) t * atomFun b t := by
    filter_upwards [coeFn_wirsingT (atomLp a ha), coeFn_atomLp b hb] with t h1 h2
    rw [real_inner_mul, h1, h2]
  rw [integral_congr_ae hcongr, integral_wirsingMeasure]
  have hfun : EqOn (fun t => wirsingWeight t • (Traw (atomLp a ha) t * atomFun b t))
      (fun t => (Real.exp (-b * t) - Real.exp (-(b + 1 / a) * t)) / t) (Ioi 0) := by
    intro t ht
    simp only [smul_eq_mul]
    rw [show wirsingWeight t * (Traw (atomLp a ha) t * atomFun b t) =
      Traw (atomLp a ha) t * (atomFun b t * wirsingWeight t) by ring,
      hTraw t ht, atomFun_mul_wirsingWeight ht]
    have hexp : Real.exp (-t / a) * Real.exp (-b * t) = Real.exp (-(b + 1 / a) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [div_mul_eq_mul_div, sub_mul, one_mul, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun,
    frullani_exp (by linarith) (by positivity)]
  congr 1
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  field_simp [ha0, hb0]

private lemma artanh_log_bounds {r : ℝ} (hr : 1 < r) (K : ℕ) :
    let u := (r - 1) / (r + 1)
    2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤ Real.log r ∧
    Real.log r ≤ 2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * k + 1 : ℝ)) +
      2 * u ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - u ^ 2)) := by
  intro u
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog : Real.log r = Real.log (1 + u) - Real.log (1 - u) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    simp only [u]
    have hden : r + 1 ≠ 0 := by linarith
    field_simp [hden]
    ring
  rw [hlog]
  let S : ℝ → ℝ := fun x => 2 * ∑ k ∈ Finset.range K, x ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  let R : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - S x
  have hS_deriv : ∀ x : ℝ, HasDerivAt S (2 * ∑ k ∈ Finset.range K, x ^ (2 * k)) x := by
    intro x
    have hterm : ∀ k ∈ Finset.range K, HasDerivAt (fun y : ℝ => y ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        (x ^ (2 * k)) x := by
      intro k _
      have hp : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1))
          (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
        simpa using hasDerivAt_pow (2 * k + 1) x
      have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
      convert hp.div_const (2 * k + 1 : ℝ) using 1
      push_cast; field_simp [hne]
    have hsum := HasDerivAt.fun_sum hterm
    exact hsum.const_mul 2
  have hR_deriv : ∀ x ∈ Icc (0 : ℝ) u, HasDerivAt R (2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hu1
    have h1p : 1 + x ≠ 0 := by linarith [hx.1]
    have h1m : 1 - x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      simpa using hlin.log h1p
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      simpa using hlin.log h1m
    have hd := (hd1.sub hd2).sub (hS_deriv x)
    convert hd using 1
    have hgeom : (1 - x ^ 2) * ∑ k ∈ Finset.range K, x ^ (2 * k) = 1 - x ^ (2 * K) := by
      have h := geom_sum_mul (x ^ 2) K
      have hpow : ∀ k, (x ^ 2) ^ k = x ^ (2 * k) := fun k => by rw [← pow_mul]
      simp_rw [hpow] at h
      linarith
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1]
    field_simp [h1p, h1m, h1x2]
    nlinarith [hgeom]
  have hR0 : R 0 = 0 := by
    simp only [R, S, add_zero, sub_zero, Real.log_one, sub_self, zero_pow (Nat.succ_ne_zero _),
      zero_div, Finset.sum_const_zero, mul_zero]
  constructor
  · have hmono : MonotoneOn R (Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x hx => (hR_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hR_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hR_deriv x hxm).deriv]
        have hpos : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2, hu1]
        exact div_nonneg (mul_nonneg zero_le_two (pow_nonneg hxm.1 _)) hpos.le
    have h0le := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
    rw [hR0] at h0le
    linarith
  · let Q : ℝ → ℝ := fun x => 2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - u ^ 2)) - R x
    have hQ_deriv : ∀ x ∈ Icc (0 : ℝ) u, HasDerivAt Q
        (2 * x ^ (2 * K) / (1 - u ^ 2) - 2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
      intro x hx
      have hp : HasDerivAt (fun y : ℝ => y ^ (2 * K + 1))
          (((2 * K + 1 : ℕ) : ℝ) * x ^ (2 * K)) x := by
        simpa using hasDerivAt_pow (2 * K + 1) x
      have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith
      have hK : (2 * K + 1 : ℝ) ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun y : ℝ => 2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - u ^ 2)))
          (2 * x ^ (2 * K) / (1 - u ^ 2)) x := by
        convert (hp.const_mul 2).div_const ((2 * K + 1 : ℝ) * (1 - u ^ 2)) using 1
        push_cast; field_simp [hK, h1u]
      exact hd1.sub (hR_deriv x hx)
    have hmono : MonotoneOn Q (Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x hx => (hQ_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hQ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hQ_deriv x hxm).deriv]
        have h1u : 0 < 1 - u ^ 2 := by nlinarith
        have h1x : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2, hu1]
        have hle : 1 - u ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2]
        have hdiv : 2 * x ^ (2 * K) / (1 - x ^ 2) ≤ 2 * x ^ (2 * K) / (1 - u ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg zero_le_two (pow_nonneg hxm.1 _)) h1u hle
        linarith
    have h0le := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
    have hQ0 : Q 0 = 0 := by
      simp [Q, hR0, zero_pow (Nat.succ_ne_zero _)]
    rw [hQ0] at h0le
    simp only [Q, R, S] at h0le
    linarith

private def artanhSum (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => artanhSum u k + u ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private lemma artanhSum_eq_sum (u : ℝ) (K : ℕ) :
    artanhSum u K = ∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * k + 1 : ℝ) := by
  induction K with
  | zero => simp [artanhSum]
  | succ k ih => rw [artanhSum, Finset.sum_range_succ, ih]

private lemma le_log_of_artanh {r lo : ℝ} {K : ℕ} (hr : 1 < r)
    (hlo : lo ≤ 2 * artanhSum ((r - 1) / (r + 1)) K) :
    lo ≤ Real.log r := by
  have h := (artanh_log_bounds hr K).1
  rw [← artanhSum_eq_sum] at h
  exact hlo.trans h

private lemma log_le_of_artanh {r hi : ℝ} {K : ℕ} (hr : 1 < r)
    (hhi : 2 * artanhSum ((r - 1) / (r + 1)) K +
      2 * ((r - 1) / (r + 1)) ^ (2 * K + 1) /
        ((2 * K + 1 : ℝ) * (1 - ((r - 1) / (r + 1)) ^ 2)) ≤ hi) :
    Real.log r ≤ hi := by
  have h := (artanh_log_bounds hr K).2
  rw [← artanhSum_eq_sum] at h
  exact h.trans hhi

private lemma certPts_ge_one (i : Fin 7) : (1 : ℝ) ≤ (certPts i : ℝ) := by
  fin_cases i <;> norm_num [certPts]

private lemma exists_cert_rayleigh :
    ∃ v : WirsingH, ⟪wirsingT v, v⟫ + (30366299 / 100000000 : ℝ) * ‖v‖ ^ 2 < 0 := by
  let v : WirsingH :=
    ∑ i : Fin 7, (certWeights i : ℝ) • atomLp (certPts i : ℝ) (certPts_ge_one i)
  refine ⟨v, ?_⟩
  have hTv : wirsingT v =
      ∑ i : Fin 7, (certWeights i : ℝ) •
        wirsingT (atomLp (certPts i : ℝ) (certPts_ge_one i)) := by
    simp only [v, map_sum, map_smul]
  have hinnerT : ⟪wirsingT v, v⟫ =
      ∑ i : Fin 7, ∑ j : Fin 7,
        ((certWeights i * certWeights j : ℚ) : ℝ) *
          Real.log ((1 + 1 / (certPts i * certPts j) : ℚ) : ℝ) := by
    rw [hTv, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_T_atomLp (certPts_ge_one i) (certPts_ge_one j)]
    push_cast; ring
  have hnormsq : ‖v‖ ^ 2 =
      ∑ i : Fin 7, ∑ j : Fin 7,
        ((certWeights i * certWeights j : ℚ) : ℝ) *
          Real.log (((certPts i + certPts j) / (certPts i + certPts j - 1) : ℚ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    have hv_def : v = ∑ i : Fin 7,
        (certWeights i : ℝ) • atomLp (certPts i : ℝ) (certPts_ge_one i) := rfl
    conv_lhs => rw [hv_def]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_atomLp (certPts_ge_one i) (certPts_ge_one j)]
    push_cast; ring
  have hcomb : ⟪wirsingT v, v⟫ + (30366299 / 100000000 : ℝ) * ‖v‖ ^ 2 =
      ∑ i : Fin 7, ∑ j : Fin 7,
        ((certWeights i * certWeights j : ℚ) : ℝ) *
          (Real.log ((1 + 1 / (certPts i * certPts j) : ℚ) : ℝ) +
            (30366299 / 100000000 : ℝ) *
              Real.log (((certPts i + certPts j) / (certPts i + certPts j - 1) : ℚ) : ℝ)) := by
    rw [hinnerT, hnormsq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcomb]
  have h0 : Real.log (26 / 25 : ℝ) ≤ 39220713154 / 1000000000000 :=
    log_le_of_artanh (K := 4) (by norm_num) (by norm_num [artanhSum])
  have h1 : (64538521137 / 1000000000000 : ℝ) ≤ Real.log (16 / 15 : ℝ) :=
    le_log_of_artanh (K := 4) (by norm_num) (by norm_num [artanhSum])
  have h2 : Real.log (27 / 25 : ℝ) ≤ 76961041137 / 1000000000000 :=
    log_le_of_artanh (K := 4) (by norm_num) (by norm_num [artanhSum])
  have h3 : (95310179804 / 1000000000000 : ℝ) ≤ Real.log (11 / 10 : ℝ) :=
    le_log_of_artanh (K := 5) (by norm_num) (by norm_num [artanhSum])
  have h4 : Real.log (10 / 9 : ℝ) ≤ 105360515658 / 1000000000000 :=
    log_le_of_artanh (K := 5) (by norm_num) (by norm_num [artanhSum])
  have h5 : Real.log (28 / 25 : ℝ) ≤ 113328685308 / 1000000000000 :=
    log_le_of_artanh (K := 5) (by norm_num) (by norm_num [artanhSum])
  have h6 : (125163142953 / 1000000000000 : ℝ) ≤ Real.log (17 / 15 : ℝ) :=
    le_log_of_artanh (K := 5) (by norm_num) (by norm_num [artanhSum])
  have h7 : (133531392624 / 1000000000000 : ℝ) ≤ Real.log (8 / 7 : ℝ) :=
    le_log_of_artanh (K := 5) (by norm_num) (by norm_num [artanhSum])
  have h8 : (139761942375 / 1000000000000 : ℝ) ≤ Real.log (23 / 20 : ℝ) :=
    le_log_of_artanh (K := 5) (by norm_num) (by norm_num [artanhSum])
  have h9 : Real.log (15 / 13 : ℝ) ≤ 143100843641 / 1000000000000 :=
    log_le_of_artanh (K := 5) (by norm_num) (by norm_num [artanhSum])
  have h10 : Real.log (29 / 25 : ℝ) ≤ 148420005119 / 1000000000000 :=
    log_le_of_artanh (K := 5) (by norm_num) (by norm_num [artanhSum])
  have h11 : Real.log (7 / 6 : ℝ) ≤ 154150679828 / 1000000000000 :=
    log_le_of_artanh (K := 6) (by norm_num) (by norm_num [artanhSum])
  have h12 : Real.log (20 / 17 : ℝ) ≤ 162518929498 / 1000000000000 :=
    log_le_of_artanh (K := 6) (by norm_num) (by norm_num [artanhSum])
  have h13 : (171850256926 / 1000000000000 : ℝ) ≤ Real.log (19 / 16 : ℝ) :=
    le_log_of_artanh (K := 6) (by norm_num) (by norm_num [artanhSum])
  have h14 : (182321556793 / 1000000000000 : ℝ) ≤ Real.log (6 / 5 : ℝ) :=
    le_log_of_artanh (K := 6) (by norm_num) (by norm_num [artanhSum])
  have h15 : (200670695462 / 1000000000000 : ℝ) ≤ Real.log (11 / 9 : ℝ) :=
    le_log_of_artanh (K := 6) (by norm_num) (by norm_num [artanhSum])
  have h16 : Real.log (31 / 25 : ℝ) ≤ 215111379617 / 1000000000000 :=
    log_le_of_artanh (K := 6) (by norm_num) (by norm_num [artanhSum])
  have h17 : Real.log (5 / 4 : ℝ) ≤ 223143551315 / 1000000000000 :=
    log_le_of_artanh (K := 6) (by norm_num) (by norm_num [artanhSum])
  have h18 : (241162056816 / 1000000000000 : ℝ) ≤ Real.log (14 / 11 : ℝ) :=
    le_log_of_artanh (K := 7) (by norm_num) (by norm_num [artanhSum])
  have h19 : (251314428280 / 1000000000000 : ℝ) ≤ Real.log (9 / 7 : ℝ) :=
    le_log_of_artanh (K := 7) (by norm_num) (by norm_num [artanhSum])
  have h20 : (262364264467 / 1000000000000 : ℝ) ≤ Real.log (13 / 10 : ℝ) :=
    le_log_of_artanh (K := 7) (by norm_num) (by norm_num [artanhSum])
  have h21 : Real.log (25 / 19 : ℝ) ≤ 274436845702 / 1000000000000 :=
    log_le_of_artanh (K := 7) (by norm_num) (by norm_num [artanhSum])
  have h22 : Real.log (4 / 3 : ℝ) ≤ 287682072452 / 1000000000000 :=
    log_le_of_artanh (K := 7) (by norm_num) (by norm_num [artanhSum])
  have h23 : (302280871872 / 1000000000000 : ℝ) ≤ Real.log (23 / 17 : ℝ) :=
    le_log_of_artanh (K := 7) (by norm_num) (by norm_num [artanhSum])
  have h24 : Real.log (34 / 25 : ℝ) ≤ 307484699748 / 1000000000000 :=
    log_le_of_artanh (K := 7) (by norm_num) (by norm_num [artanhSum])
  have h25 : (318453731118 / 1000000000000 : ℝ) ≤ Real.log (11 / 8 : ℝ) :=
    le_log_of_artanh (K := 8) (by norm_num) (by norm_num [artanhSum])
  have h26 : (336472236621 / 1000000000000 : ℝ) ≤ Real.log (7 / 5 : ℝ) :=
    le_log_of_artanh (K := 8) (by norm_num) (by norm_num [artanhSum])
  have h27 : Real.log (10 / 7 : ℝ) ≤ 356674943939 / 1000000000000 :=
    log_le_of_artanh (K := 8) (by norm_num) (by norm_num [artanhSum])
  have h28 : (371563556432 / 1000000000000 : ℝ) ≤ Real.log (29 / 20 : ℝ) :=
    le_log_of_artanh (K := 8) (by norm_num) (by norm_num [artanhSum])
  have h29 : Real.log (3 / 2 : ℝ) ≤ 405465108109 / 1000000000000 :=
    log_le_of_artanh (K := 9) (by norm_num) (by norm_num [artanhSum])
  have h30 : Real.log (25 / 16 : ℝ) ≤ 446287102629 / 1000000000000 :=
    log_le_of_artanh (K := 9) (by norm_num) (by norm_num [artanhSum])
  have h31 : (470003629245 / 1000000000000 : ℝ) ≤ Real.log (8 / 5 : ℝ) :=
    le_log_of_artanh (K := 9) (by norm_num) (by norm_num [artanhSum])
  have h32 : Real.log (7 / 4 : ℝ) ≤ 559615787936 / 1000000000000 :=
    log_le_of_artanh (K := 11) (by norm_num) (by norm_num [artanhSum])
  have h33 : Real.log (2 : ℝ) ≤ 693147180560 / 1000000000000 :=
    log_le_of_artanh (K := 13) (by norm_num) (by norm_num [artanhSum])
  have hgroup : (∑ i : Fin 7, ∑ j : Fin 7,
      ((certWeights i * certWeights j : ℚ) : ℝ) *
        (Real.log ((1 + 1 / (certPts i * certPts j) : ℚ) : ℝ) +
          (30366299 / 100000000 : ℝ) *
            Real.log (((certPts i + certPts j) / (certPts i + certPts j - 1) : ℚ) : ℝ))) =
      (961 : ℝ) * Real.log (26 / 25 : ℝ)
      + (-264182 : ℝ) * Real.log (16 / 15 : ℝ)
      + (1299334 : ℝ) * Real.log (27 / 25 : ℝ)
      + (-3809900 : ℝ) * Real.log (11 / 10 : ℝ)
      + (1815641282013339 / 100000000 : ℝ) * Real.log (10 / 9 : ℝ)
      + (4568346 : ℝ) * Real.log (28 / 25 : ℝ)
      + (-178595554 : ℝ) * Real.log (17 / 15 : ℝ)
      + (-4011114801209 / 50000000 : ℝ) * Real.log (8 / 7 : ℝ)
      + (-403806 : ℝ) * Real.log (23 / 20 : ℝ)
      + (19727982372433 / 50000000 : ℝ) * Real.log (15 / 13 : ℝ)
      + (439195849 : ℝ) * Real.log (29 / 25 : ℝ)
      + (522519974374399 / 1000000 : ℝ) * Real.log (7 / 6 : ℝ)
      + (69361880285727 / 50000000 : ℝ) * Real.log (20 / 17 : ℝ)
      + (-6131046866997 / 50000000 : ℝ) * Real.log (19 / 16 : ℝ)
      + (-319941636623681819 / 100000000 : ℝ) * Real.log (6 / 5 : ℝ)
      + (-2711642996417323 / 50000000 : ℝ) * Real.log (11 / 9 : ℝ)
      + (3088349262 : ℝ) * Real.log (31 / 25 : ℝ)
      + (412399510395085951 / 100000000 : ℝ) * Real.log (5 / 4 : ℝ)
      + (-9533902319273637 / 50000000 : ℝ) * Real.log (14 / 11 : ℝ)
      + (-782119043087747 / 1000000 : ℝ) * Real.log (9 / 7 : ℝ)
      + (-465588606819345993 / 50000000 : ℝ) * Real.log (13 / 10 : ℝ)
      + (46890868553160669 / 50000000 : ℝ) * Real.log (25 / 19 : ℝ)
      + (66871461312293419 / 50000000 : ℝ) * Real.log (4 / 3 : ℝ)
      + (-4144785457795359 / 50000000 : ℝ) * Real.log (23 / 17 : ℝ)
      + (5429184489 : ℝ) * Real.log (34 / 25 : ℝ)
      + (-1949415231327693 / 1000000 : ℝ) * Real.log (11 / 8 : ℝ)
      + (-46912657774743453 / 50000000 : ℝ) * Real.log (7 / 5 : ℝ)
      + (189170873711198511 / 100000000 : ℝ) * Real.log (10 / 7 : ℝ)
      + (-959794758 : ℝ) * Real.log (29 / 20 : ℝ)
      + (122984329501896729 / 50000000 : ℝ) * Real.log (3 / 2 : ℝ)
      + (42419169 : ℝ) * Real.log (25 / 16 : ℝ)
      + (-328593583907344683 / 100000000 : ℝ) * Real.log (8 / 5 : ℝ)
      + (14579478937200177 / 50000000 : ℝ) * Real.log (7 / 4 : ℝ)
      + (38437622114335059 / 100000000 : ℝ) * Real.log (2 : ℝ)
      := by
    simp only [Fin.sum_univ_seven, certPts, certWeights]
    norm_num
    ring
  rw [hgroup]
  have hnum : (
      (961 : ℝ) * (39220713154 / 1000000000000)
      + (-264182 : ℝ) * (64538521137 / 1000000000000)
      + (1299334 : ℝ) * (76961041137 / 1000000000000)
      + (-3809900 : ℝ) * (95310179804 / 1000000000000)
      + (1815641282013339 / 100000000 : ℝ) * (105360515658 / 1000000000000)
      + (4568346 : ℝ) * (113328685308 / 1000000000000)
      + (-178595554 : ℝ) * (125163142953 / 1000000000000)
      + (-4011114801209 / 50000000 : ℝ) * (133531392624 / 1000000000000)
      + (-403806 : ℝ) * (139761942375 / 1000000000000)
      + (19727982372433 / 50000000 : ℝ) * (143100843641 / 1000000000000)
      + (439195849 : ℝ) * (148420005119 / 1000000000000)
      + (522519974374399 / 1000000 : ℝ) * (154150679828 / 1000000000000)
      + (69361880285727 / 50000000 : ℝ) * (162518929498 / 1000000000000)
      + (-6131046866997 / 50000000 : ℝ) * (171850256926 / 1000000000000)
      + (-319941636623681819 / 100000000 : ℝ) * (182321556793 / 1000000000000)
      + (-2711642996417323 / 50000000 : ℝ) * (200670695462 / 1000000000000)
      + (3088349262 : ℝ) * (215111379617 / 1000000000000)
      + (412399510395085951 / 100000000 : ℝ) * (223143551315 / 1000000000000)
      + (-9533902319273637 / 50000000 : ℝ) * (241162056816 / 1000000000000)
      + (-782119043087747 / 1000000 : ℝ) * (251314428280 / 1000000000000)
      + (-465588606819345993 / 50000000 : ℝ) * (262364264467 / 1000000000000)
      + (46890868553160669 / 50000000 : ℝ) * (274436845702 / 1000000000000)
      + (66871461312293419 / 50000000 : ℝ) * (287682072452 / 1000000000000)
      + (-4144785457795359 / 50000000 : ℝ) * (302280871872 / 1000000000000)
      + (5429184489 : ℝ) * (307484699748 / 1000000000000)
      + (-1949415231327693 / 1000000 : ℝ) * (318453731118 / 1000000000000)
      + (-46912657774743453 / 50000000 : ℝ) * (336472236621 / 1000000000000)
      + (189170873711198511 / 100000000 : ℝ) * (356674943939 / 1000000000000)
      + (-959794758 : ℝ) * (371563556432 / 1000000000000)
      + (122984329501896729 / 50000000 : ℝ) * (405465108109 / 1000000000000)
      + (42419169 : ℝ) * (446287102629 / 1000000000000)
      + (-328593583907344683 / 100000000 : ℝ) * (470003629245 / 1000000000000)
      + (14579478937200177 / 50000000 : ℝ) * (559615787936 / 1000000000000)
      + (38437622114335059 / 100000000 : ℝ) * (693147180560 / 1000000000000)
    ) < 0 := by norm_num
  linarith only [
    hnum, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33]
end

/-- **Mayer–Roepstorff lower bound for the Wirsing constant.** The
Wirsing constant is at least $0.30366299$.

Source: Mayer and Roepstorff (1987), eq. (5.20), catalogue lower
bound `0.30366299`, certified via generalized Temple inequalities. -/
public theorem mayerRoepstorffLowerBound_wanted :
    (30366299 / 100000000 : ℝ) ≤ wirsingConstant := by
  obtain ⟨v, hv⟩ := exists_cert_rayleigh
  obtain ⟨lam, hlam_le, ψ, hψ_ne, heig⟩ :=
    exists_neg_eigenpair_of_rayleigh (by norm_num : (0 : ℝ) < 30366299 / 100000000) hv
  have hhol : IsHolomorphicEigenvalue (lam : ℂ) :=
    isHolomorphicEigenvalue_of_wirsingT_eigenpair hψ_ne heig
  have hne1 : (lam : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hmem : ‖(lam : ℂ)‖ ∈
      {r : ℝ | ∃ l : ℂ, IsHolomorphicEigenvalue l ∧ l ≠ 1 ∧ r = ‖l‖} :=
    ⟨(lam : ℂ), hhol, hne1, rfl⟩
  have hnorm : (30366299 / 100000000 : ℝ) ≤ ‖(lam : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  exact hnorm.trans (le_csSup bddAbove_norm_isHolomorphicEigenvalue hmem)

end MathlibExt.Analysis.WirsingConstantWanted
