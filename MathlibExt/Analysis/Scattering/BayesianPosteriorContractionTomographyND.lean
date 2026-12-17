/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance

/-!
# Bayesian Posterior Contraction for Tomography in Sequence Space (`∀ d`)

Track N, rung N1. A Gaussian (Sobolev-type) prior on the Fourier/sequence coefficients of the
unknown, a diagonal forward operator `f ↦ (κ_i f_i)` with Gaussian noise of variance `1/n`, and an
explicit conditional logarithmic stability hypothesis for the forward map.

## Main results

* `bayesPosterior_gaussian`: Gaussian conjugacy as a measure identity: the normalized Bayes
  posterior `P(L ·)/P(L)` of `N(0, λ)` under `y = κ f + N(0, s)` is `N(postMean, postVar)`;
  `postMeasure_eq_pi_bayes` assembles the coordinatewise posteriors.
* `map_eq_tikhonov`: the maximizers of the unnormalized posterior density are exactly the
  minimizers of the Tikhonov functional, and the unique one is the posterior mean
  (`isMinOn_tikhonov_iff`). MAP = Tikhonov = posterior mean.
* `integral_wSqDist_gaussPi`, `gaussPi_le_ofReal`: exact posterior second moments and the
  Chebyshev contraction bound; `integral_postRisk_noisy`: exact frequentist risk over the noise;
  `freqRisk_forward_le`: data-space risk `≤ s² A + 2 s |ι|` with `A = ∑ f₀²/(κ²λ²)`.
* `posterior_contraction_log_rate`: if `f ↦ κ f` is log-stable on `S` (`LogStableOn`, an explicit
  hypothesis, modulus `C (log(1/t))^{-θ}`), the expected posterior mass of
  `S ∩ {‖f − f₀‖ > C γ^{-θ} (log n)^{-θ}}` is at most `contractionBound`, which tends to `0`
  for `γ < 1/2` (`tendsto_contractionBound`).
* `bayesian_posterior_contraction_tomography_ND`: capstone on the frequency box
  `Fin d → Fin (2N+1)` with the Sobolev prior `λ_k = (1 + |k|²)^{-(α + d/2)}` and
  `θ = α/(2α + d)`, for every `d` (in particular every `d ≥ 3`): conjugacy, MAP = Tikhonov,
  the explicit bound and contraction `→ 0` at rate `(log n)^{-α/(2α+d)}`.

## Scope (honest)

The model is finite-dimensional (a fixed frequency box) and diagonal. The logarithmic rate comes
from the `LogStableOn` hypothesis, not from a proof of stability for any physical tomography
problem; `θ = α/(2α+d)` is the exponent supplied to that hypothesis. Infinite-dimensional Gaussian
measures, the growing-truncation bias-variance balance, and minimax optimality are not attacked.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

section Scalar

/-- Posterior variance `λσ²/(κ²λ+σ²)` of the scalar conjugate model `y = κ f + σ ε`,
    `f ~ N(0, λ)`. -/
noncomputable def postVar (κ lam s : ℝ) : ℝ := lam * s / (κ ^ 2 * lam + s)
/-- Posterior mean `λκy/(κ²λ+σ²)` of the scalar conjugate model. -/
noncomputable def postMean (κ lam s y : ℝ) : ℝ := lam * κ * y / (κ ^ 2 * lam + s)

/-- Completing the square: prior + likelihood exponents = evidence + posterior exponents. -/
theorem exponent_identity (κ lam s y f : ℝ) (hl : 0 < lam) (hs : 0 < s) :
    -(f - 0) ^ 2 / (2 * lam) + -(y - κ * f) ^ 2 / (2 * s) =
      -(y - 0) ^ 2 / (2 * (κ ^ 2 * lam + s)) +
        -(f - postMean κ lam s y) ^ 2 / (2 * postVar κ lam s) := by
  have hE : 0 < κ ^ 2 * lam + s := by positivity
  unfold postMean postVar
  field_simp
  ring

/-- Pointwise Bayes identity: prior density × likelihood = evidence density × posterior density. -/
theorem gaussianPDFReal_mul_conj (κ y f : ℝ) {lam s : ℝ} (hl : 0 < lam) (hs : 0 < s) :
    gaussianPDFReal 0 lam.toNNReal f * gaussianPDFReal (κ * f) s.toNNReal y =
      gaussianPDFReal 0 (κ ^ 2 * lam + s).toNNReal y *
        gaussianPDFReal (postMean κ lam s y) (postVar κ lam s).toNNReal f := by
  have hE : 0 < κ ^ 2 * lam + s := by positivity
  have hv : 0 < postVar κ lam s := by unfold postVar; positivity
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hl.le, Real.coe_toNNReal _ hs.le,
    Real.coe_toNNReal _ hE.le, Real.coe_toNNReal _ hv.le]
  have key := exponent_identity κ lam s y f hl hs
  have hsq : √(2 * π * lam) * √(2 * π * s) = √(2 * π * (κ ^ 2 * lam + s)) * √(2 * π * postVar κ
      lam s) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; unfold postVar; field_simp
  have e1 : -(y - κ * f) ^ 2 / (2 * s) = -(κ * f - y) ^ 2 / (2 * s) := by ring
  calc (√(2 * π * lam))⁻¹ * rexp (-(f - 0) ^ 2 / (2 * lam)) *
        ((√(2 * π * s))⁻¹ * rexp (-(y - κ * f) ^ 2 / (2 * s)))
      = (√(2 * π * lam) * √(2 * π * s))⁻¹ *
          rexp (-(f - 0) ^ 2 / (2 * lam) + -(y - κ * f) ^ 2 / (2 * s)) := by
        rw [Real.exp_add, mul_inv]; ring
    _ = _ := by rw [hsq, key, Real.exp_add, mul_inv]; ring

/-- Normalized Bayes posterior `P(L ·)/P(L)` of a prior `P` and a likelihood `L`. -/
noncomputable def bayesPosterior (P : Measure ℝ) (L : ℝ → ℝ≥0∞) : Measure ℝ :=
  (P.withDensity L Set.univ)⁻¹ • P.withDensity L

/-- Gaussian likelihood `f ↦ N(κ f, s)(y)` of the datum `y`. -/
noncomputable def gaussLik (κ s y : ℝ) (f : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal (κ * f) s.toNNReal y)

/-- The Gaussian likelihood is measurable. -/
theorem measurable_gaussLik (κ s y : ℝ) : Measurable (gaussLik κ s y) := by
  unfold gaussLik gaussianPDFReal; fun_prop

/-- Prior reweighted by the likelihood = evidence × Gaussian posterior (as measures). -/
theorem withDensity_gaussLik (κ y : ℝ) {lam s : ℝ} (hl : 0 < lam) (hs : 0 < s) :
    (gaussianReal 0 lam.toNNReal).withDensity (gaussLik κ s y) =
      ENNReal.ofReal (gaussianPDFReal 0 (κ ^ 2 * lam + s).toNNReal y) •
        gaussianReal (postMean κ lam s y) (postVar κ lam s).toNNReal := by
  have hv : 0 < postVar κ lam s := by unfold postVar; positivity
  rw [gaussianReal_of_var_ne_zero _ (by simpa using hl), gaussianReal_of_var_ne_zero _ (by simpa
      using hv),
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_gaussLik κ s y),
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  congr 1
  funext f
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF, gaussLik]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul
      (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal_mul_conj κ y f hl hs]

/-- Gaussian conjugacy: the Bayes posterior of `N(0, λ)` under `y = κ f + N(0, s)` is
    `N(postMean, postVar)`. -/
theorem bayesPosterior_gaussian (κ y : ℝ) {lam s : ℝ} (hl : 0 < lam) (hs : 0 < s) :
    bayesPosterior (gaussianReal 0 lam.toNNReal) (gaussLik κ s y) =
      gaussianReal (postMean κ lam s y) (postVar κ lam s).toNNReal := by
  have hE : 0 < κ ^ 2 * lam + s := by positivity
  have hc : 0 < gaussianPDFReal 0 (κ ^ 2 * lam + s).toNNReal y :=
    gaussianPDFReal_pos _ _ _ (by simpa using hE)
  unfold bayesPosterior
  rw [withDensity_gaussLik κ y hl hs, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (by simpa using hc) ENNReal.ofReal_ne_top, one_smul]


end Scalar

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- Tikhonov functional `‖κ f − y‖²/s + ∑ f_i²/λ_i` (data misfit + Sobolev/prior penalty). -/
noncomputable def tikhonov (κ lam : ι → ℝ) (s : ℝ) (y f : ι → ℝ) : ℝ :=
  ∑ i, (κ i * f i - y i) ^ 2 / s + ∑ i, f i ^ 2 / lam i

/-- Coordinatewise posterior mean of the diagonal (sequence-space) model. -/
noncomputable def postMeanV (κ lam : ι → ℝ) (s : ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  postMean (κ i) (lam i) s (y i)

/-- Tikhonov functional = constant + posterior-precision-weighted distance to the posterior mean. -/
theorem tikhonov_eq (κ lam : ι → ℝ) {s : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < lam i) (y f : ι → ℝ) :
    tikhonov κ lam s y f = ∑ i, y i ^ 2 / (κ i ^ 2 * lam i + s) +
      ∑ i, (f i - postMeanV κ lam s y i) ^ 2 / postVar (κ i) (lam i) s := by
  unfold tikhonov
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := exponent_identity (κ i) (lam i) s (y i) (f i) (hl i) hs
  have hE : 0 < κ i ^ 2 * lam i + s := by have := hl i; positivity
  have hv : 0 < postVar (κ i) (lam i) s := by unfold postVar; have := hl i; positivity
  have hl' := hl i
  unfold postMeanV
  have e1 : (κ i * f i - y i) ^ 2 / s + f i ^ 2 / lam i =
      -2 * (-(f i - 0) ^ 2 / (2 * lam i) + -(y i - κ i * f i) ^ 2 / (2 * s)) := by
    field_simp; ring
  have e2 : y i ^ 2 / (κ i ^ 2 * lam i + s) + (f i - postMean (κ i) (lam i) s (y i)) ^ 2 /
      postVar (κ i) (lam i) s = -2 * (-(y i - 0) ^ 2 / (2 * (κ i ^ 2 * lam i + s)) +
        -(f i - postMean (κ i) (lam i) s (y i)) ^ 2 / (2 * postVar (κ i) (lam i) s)) := by
    field_simp; ring
  rw [e1, e2, h]

/-- Excess Tikhonov energy over the posterior mean. -/
theorem tikhonov_sub_eq (κ lam : ι → ℝ) {s : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < lam i) (y f : ι → ℝ) :
    tikhonov κ lam s y f - tikhonov κ lam s y (postMeanV κ lam s y) =
      ∑ i, (f i - postMeanV κ lam s y i) ^ 2 / postVar (κ i) (lam i) s := by
  rw [tikhonov_eq κ lam hs hl, tikhonov_eq κ lam hs hl]; simp

/-- The posterior mean is the unique global minimizer of the Tikhonov functional. -/
theorem isMinOn_tikhonov_iff (κ lam : ι → ℝ) {s : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < lam i)
    (y f : ι → ℝ) : IsMinOn (tikhonov κ lam s y) Set.univ f ↔ f = postMeanV κ lam s y := by
  have hv : ∀ i, 0 < postVar (κ i) (lam i) s := fun i => by unfold postVar; have := hl i; positivity
  have key := tikhonov_sub_eq κ lam hs hl y
  constructor
  · intro hmin
    have h1 := hmin (Set.mem_univ (postMeanV κ lam s y))
    have h2 : tikhonov κ lam s y f - tikhonov κ lam s y (postMeanV κ lam s y) ≤ 0 := by
      simp only [Set.mem_ofPred_eq] at h1; linarith
    rw [key] at h2
    have hz : ∑ i, (f i - postMeanV κ lam s y i) ^ 2 / postVar (κ i) (lam i) s = 0 :=
      le_antisymm h2 (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hv i).le)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hv i).le)] at hz
    funext i
    have := hz i (Finset.mem_univ i)
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · nlinarith [sq_nonneg (f i - postMeanV κ lam s y i), pow_eq_zero_iff (n := 2) two_ne_zero
        |>.mp h]
    · exact absurd h (hv i).ne'
  · rintro rfl g -
    have := key g
    have : 0 ≤ ∑ i, (g i - postMeanV κ lam s y i) ^ 2 / postVar (κ i) (lam i) s :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hv i).le
    simp only [Set.mem_ofPred_eq]; linarith [key g]

/-- Unnormalized posterior density (Bayes numerator) `∏ prior_i(f_i) · lik_i(f_i)`. -/
noncomputable def bayesNumerator (κ lam : ι → ℝ) (s : ℝ) (y f : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 (lam i).toNNReal (f i) * gaussianPDFReal (κ i * f i) s.toNNReal (y i)

/-- The Bayes numerator equals `C · exp(−J(f)/2)` with `J` the Tikhonov functional. -/
theorem bayesNumerator_eq (κ lam : ι → ℝ) {s : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < lam i) (y f : ι → ℝ) :
    bayesNumerator κ lam s y f =
      (∏ i, (√(2 * π * lam i) * √(2 * π * s))⁻¹) * rexp (-(tikhonov κ lam s y f) / 2) := by
  have hsum : -(tikhonov κ lam s y f) / 2 =
      ∑ i, -(((κ i * f i - y i) ^ 2 / s + f i ^ 2 / lam i) / 2) := by
    unfold tikhonov
    rw [neg_div, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_neg_distrib]
  unfold bayesNumerator
  rw [hsum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hl' := hl i
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hl'.le, Real.coe_toNNReal _ hs.le]
  have : -(((κ i * f i - y i) ^ 2 / s + f i ^ 2 / lam i) / 2) =
      -(f i - 0) ^ 2 / (2 * lam i) + -(y i - κ i * f i) ^ 2 / (2 * s) := by field_simp; ring
  rw [this, Real.exp_add, mul_inv]; ring

/-- MAP points are exactly the Tikhonov minimizers. -/
theorem isMaxOn_bayesNumerator_iff (κ lam : ι → ℝ) {s : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < lam i)
    (y f : ι → ℝ) :
    IsMaxOn (bayesNumerator κ lam s y) Set.univ f ↔ IsMinOn (tikhonov κ lam s y) Set.univ f := by
  have hC : 0 < ∏ i, (√(2 * π * lam i) * √(2 * π * s))⁻¹ :=
    Finset.prod_pos fun i _ => by have := hl i; positivity
  simp only [isMaxOn_iff, isMinOn_iff, bayesNumerator_eq κ lam hs hl, mul_le_mul_iff_right₀ hC,
    Real.exp_le_exp]
  constructor <;> intro h g hg <;> have := h g hg <;> linarith

/-- MAP = Tikhonov = posterior mean: the unique maximizer of the posterior density is the
    posterior mean. -/
theorem map_eq_tikhonov (κ lam : ι → ℝ) {s : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < lam i) (y f : ι → ℝ) :
    IsMaxOn (bayesNumerator κ lam s y) Set.univ f ↔ f = postMeanV κ lam s y := by
  rw [isMaxOn_bayesNumerator_iff κ lam hs hl, isMinOn_tikhonov_iff κ lam hs hl]


/-- `(x − g)²` is integrable under any real Gaussian. -/
theorem integrable_sq_sub_gaussianReal (m g : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => (x - g) ^ 2) (gaussianReal m v) := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_sq
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl
  have : (fun x : ℝ => (x - g) ^ 2) = fun x => x ^ 2 - (2 * g) * x + g ^ 2 := by funext x; ring
  rw [this]
  exact ((h2.sub (h1.const_mul _)).add (integrable_const _))

/-- Second moment about `g`: `∫ (x − g)² dN(m, v) = (m − g)² + v`. -/
theorem integral_sq_sub_gaussianReal (m g : ℝ) (v : ℝ≥0) :
    ∫ x, (x - g) ^ 2 ∂gaussianReal m v = (m - g) ^ 2 + v := by
  have h2 : Integrable (fun x : ℝ => (x - m) ^ 2) (gaussianReal m v) :=
    integrable_sq_sub_gaussianReal m m v
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl
  have hvar : ∫ x, (x - m) ^ 2 ∂gaussianReal m v = v := by
    have := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at this
    simpa using this
  have : (fun x : ℝ => (x - g) ^ 2) = fun x => (x - m) ^ 2 + ((2 * (m - g)) * x + ((m - g) ^ 2 -
      2 * (m - g) * m)) := by
    funext x; ring
  have h4 : Integrable (fun x : ℝ => 2 * (m - g) * x) (gaussianReal m v) := h1.const_mul _
  have h3 : Integrable (fun x : ℝ => 2 * (m - g) * x + ((m - g) ^ 2 - 2 * (m - g) * m))
      (gaussianReal m v) := h4.add (integrable_const _)
  rw [this, integral_add h2 h3, integral_add h4 (integrable_const _), integral_const_mul, hvar]
  simp [integral_id_gaussianReal]; ring


/-- Weighted squared distance `∑ w_i (x_i − g_i)²`. -/
noncomputable def wSqDist (w x g : ι → ℝ) : ℝ := ∑ i, w i * (x i - g i) ^ 2

/-- Product Gaussian measure `⊗ N(m_i, v_i)` on `ι → ℝ`. -/
noncomputable def gaussPi (m : ι → ℝ) (v : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal (m i) (v i)

/-- Product Gaussians are probability measures. -/
instance (m : ι → ℝ) (v : ι → ℝ≥0) : IsProbabilityMeasure (gaussPi m v) := by
  unfold gaussPi; infer_instance

/-- Weighted squared distance is integrable under a product Gaussian. -/
theorem integrable_wSqDist_gaussPi (w g m : ι → ℝ) (v : ι → ℝ≥0) :
    Integrable (fun x => wSqDist w x g) (gaussPi m v) := by
  unfold wSqDist gaussPi
  refine integrable_finsetSum _ fun i _ => ?_
  exact (integrable_comp_eval (μ := fun i => gaussianReal (m i) (v i)) (i := i)
    (f := fun t => (t - g i) ^ 2) (integrable_sq_sub_gaussianReal _ _ _)).const_mul _

/-- Mean weighted squared distance under a product Gaussian: bias² + variance. -/
theorem integral_wSqDist_gaussPi (w g m : ι → ℝ) (v : ι → ℝ≥0) :
    ∫ x, wSqDist w x g ∂gaussPi m v = ∑ i, w i * ((m i - g i) ^ 2 + v i) := by
  unfold wSqDist
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    unfold gaussPi
    rw [integral_comp_eval (μ := fun i => gaussianReal (m i) (v i)) (i := i)
      (f := fun t => (t - g i) ^ 2) (by fun_prop), integral_sq_sub_gaussianReal]
  · unfold gaussPi
    exact (integrable_comp_eval (μ := fun i => gaussianReal (m i) (v i)) (i := i)
      (f := fun t => (t - g i) ^ 2) (integrable_sq_sub_gaussianReal _ _ _)).const_mul _

/-- Chebyshev–Markov bound for a product Gaussian. -/
theorem gaussPi_real_le (w g m : ι → ℝ) (v : ι → ℝ≥0) (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : 0 < r) :
    (gaussPi m v).real {x | r ≤ wSqDist w x g} ≤ (∑ i, w i * ((m i - g i) ^ 2 + v i)) / r := by
  rw [le_div_iff₀ hr, mul_comm, ← integral_wSqDist_gaussPi]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (integrable_wSqDist_gaussPi _ _
        _ _) r

/-- Chebyshev–Markov bound for a product Gaussian, on any subset of the deviation event. -/
theorem gaussPi_le_ofReal (w g m : ι → ℝ) (v : ι → ℝ≥0) (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : 0 < r)
    (S : Set (ι → ℝ)) (hS : S ⊆ {x | r ≤ wSqDist w x g}) :
    gaussPi m v S ≤ ENNReal.ofReal ((∑ i, w i * ((m i - g i) ^ 2 + v i)) / r) := by
  calc gaussPi m v S ≤ gaussPi m v {x | r ≤ wSqDist w x g} := measure_mono hS
    _ = ENNReal.ofReal ((gaussPi m v).real {x | r ≤ wSqDist w x g}) := (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (gaussPi_real_le w g m v hw hr)


/-- `∫ (c x − a)² dN(0,1) = a² + c²`. -/
theorem integral_affine_sq_std (a c : ℝ) :
    ∫ x, (c * x - a) ^ 2 ∂gaussianReal 0 1 = a ^ 2 + c ^ 2 := by
  have h2 : ∫ x, (x - 0) ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [integral_sq_sub_gaussianReal]; simp
  have hi2 : Integrable (fun x : ℝ => (x - 0) ^ 2) (gaussianReal 0 1) :=
    integrable_sq_sub_gaussianReal 0 0 1
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have e : (fun x : ℝ => (c * x - a) ^ 2) = fun x => c ^ 2 * (x - 0) ^ 2 + ((-2 * a * c) * x + a
      ^ 2) := by
    funext x; ring
  have h4 : Integrable (fun x : ℝ => -2 * a * c * x) (gaussianReal 0 1) := h1.const_mul _
  have h3 : Integrable (fun x : ℝ => -2 * a * c * x + a ^ 2) (gaussianReal 0 1) :=
    h4.add (integrable_const _)
  have h5 : Integrable (fun x : ℝ => c ^ 2 * (x - 0) ^ 2) (gaussianReal 0 1) := hi2.const_mul _
  rw [e, integral_add h5 h3, integral_add h4 (integrable_const _),
    integral_const_mul, integral_const_mul, h2, integral_id_gaussianReal]
  simp; ring

/-- `(c x − a)²` is integrable under `N(0,1)`. -/
theorem integrable_affine_sq_std (a c : ℝ) :
    Integrable (fun x : ℝ => (c * x - a) ^ 2) (gaussianReal 0 1) := by
  have hi2 : Integrable (fun x : ℝ => (x - 0) ^ 2) (gaussianReal 0 1) :=
    integrable_sq_sub_gaussianReal 0 0 1
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have e : (fun x : ℝ => (c * x - a) ^ 2) = fun x => c ^ 2 * (x - 0) ^ 2 + ((-2 * a * c) * x + a
      ^ 2) := by
    funext x; ring
  rw [e]; exact (hi2.const_mul _).add ((h1.const_mul _).add (integrable_const _))

/-- Data generated by the truth `f₀`: `y_i = κ_i f₀_i + σ ξ_i`. -/
def noisyData (κ f₀ : ι → ℝ) (σ : ℝ) (ξ : ι → ℝ) : ι → ℝ := fun i => κ i * f₀ i + σ * ξ i

/-- Standard Gaussian noise law `⊗ N(0,1)`. -/
noncomputable def stdNoise : Measure (ι → ℝ) := gaussPi (fun _ => 0) (fun _ => 1)

/-- Posterior risk at data `y`: weighted `‖mean − f₀‖² + ∑ postVar`. -/
noncomputable def postRisk (w κ lam : ι → ℝ) (s : ℝ) (f₀ y : ι → ℝ) : ℝ :=
  ∑ i, w i * ((postMeanV κ lam s y i - f₀ i) ^ 2 + postVar (κ i) (lam i) s)

/-- Frequentist risk: weighted bias² + noise-propagation + posterior spread. -/
noncomputable def freqRisk (w κ lam : ι → ℝ) (σ : ℝ) (f₀ : ι → ℝ) : ℝ :=
  ∑ i, w i * ((σ ^ 2 / (κ i ^ 2 * lam i + σ ^ 2) * f₀ i) ^ 2 +
    (lam i * κ i * σ / (κ i ^ 2 * lam i + σ ^ 2)) ^ 2 + postVar (κ i) (lam i) (σ ^ 2))

/-- Posterior-mean error under noisy data: noise term minus shrinkage bias. -/
theorem postMean_noisy_sub (κ lam σ f₀ ξ : ℝ) (hl : 0 < lam) (hσ : 0 < σ) :
    postMean κ lam (σ ^ 2) (κ * f₀ + σ * ξ) - f₀ =
      (lam * κ * σ / (κ ^ 2 * lam + σ ^ 2)) * ξ - σ ^ 2 / (κ ^ 2 * lam + σ ^ 2) * f₀ := by
  have hE : 0 < κ ^ 2 * lam + σ ^ 2 := by positivity
  unfold postMean; field_simp; ring

/-- Expected posterior risk over the noise = frequentist risk (exact). -/
theorem integral_postRisk_noisy (w κ lam : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) (hl : ∀ i, 0 < lam i)
    (f₀ : ι → ℝ) :
    ∫ ξ, postRisk w κ lam (σ ^ 2) f₀ (noisyData κ f₀ σ ξ) ∂stdNoise = freqRisk w κ lam σ f₀ := by
  unfold postRisk freqRisk stdNoise gaussPi
  have hint : ∀ i, Integrable (fun ξ : ι → ℝ => w i * ((postMeanV κ lam (σ ^ 2) (noisyData κ f₀ σ
      ξ) i -
      f₀ i) ^ 2 + postVar (κ i) (lam i) (σ ^ 2))) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    intro i
    simp only [postMeanV, noisyData, postMean_noisy_sub _ _ _ _ _ (hl i) hσ]
    exact ((integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (integrable_affine_sq_std _ _)).add (integrable_const _)).const_mul _
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [postMeanV, noisyData, postMean_noisy_sub _ _ _ _ _ (hl i) hσ]
  rw [integral_const_mul, integral_add (integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1)
      (i := i)
      (integrable_affine_sq_std _ _)) (integrable_const _), integral_const,
    integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun x => (lam i * κ i * σ / (κ i ^ 2 * lam i + σ ^ 2) * x -
        σ ^ 2 / (κ i ^ 2 * lam i + σ ^ 2) * f₀ i) ^ 2) (by fun_prop), integral_affine_sq_std]
  simp

/-- Gaussian posterior of the diagonal model at data `y`. -/
noncomputable def postMeasure (κ lam : ι → ℝ) (s : ℝ) (y : ι → ℝ) : Measure (ι → ℝ) :=
  gaussPi (postMeanV κ lam s y) fun i => (postVar (κ i) (lam i) s).toNNReal

/-- The diagonal posterior is the product of the coordinatewise Bayes posteriors. -/
theorem postMeasure_eq_pi_bayes (κ lam : ι → ℝ) {s : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < lam i)
    (y : ι → ℝ) :
    postMeasure κ lam s y =
      Measure.pi fun i =>
        bayesPosterior (gaussianReal 0 (lam i).toNNReal) (gaussLik (κ i) s (y i)) := by
  unfold postMeasure gaussPi
  congr 1
  funext i
  rw [bayesPosterior_gaussian (κ i) (y i) (hl i) hs]
  rfl

/-- Posterior Chebyshev bound at fixed data. -/
theorem postMeasure_le_ofReal (w κ lam : ι → ℝ) {s : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < lam i)
    (hw : ∀ i, 0 ≤ w i) (f₀ y : ι → ℝ) {r : ℝ} (hr : 0 < r) (S : Set (ι → ℝ))
    (hS : S ⊆ {x | r ≤ wSqDist w x f₀}) :
    postMeasure κ lam s y S ≤ ENNReal.ofReal (postRisk w κ lam s f₀ y / r) := by
  have := gaussPi_le_ofReal w f₀ (postMeanV κ lam s y) (fun i => (postVar (κ i) (lam i) s).toNNReal)
    hw hr S hS
  have hv : ∀ i, 0 ≤ postVar (κ i) (lam i) s := fun i => by unfold postVar; have := hl i; positivity
  unfold postMeasure postRisk
  simpa [Real.coe_toNNReal _ (hv _)] using this

/-- Expected posterior mass of a deviation event is at most frequentist risk / radius. -/
theorem lintegral_postMeasure_le (w κ lam : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) (hl : ∀ i, 0 < lam i)
    (hw : ∀ i, 0 ≤ w i) (f₀ : ι → ℝ) {r : ℝ} (hr : 0 < r) (S : (ι → ℝ) → Set (ι → ℝ))
    (hS : ∀ y, S y ⊆ {x | r ≤ wSqDist w x f₀}) :
    ∫⁻ ξ, postMeasure κ lam (σ ^ 2) (noisyData κ f₀ σ ξ) (S (noisyData κ f₀ σ ξ)) ∂stdNoise ≤
      ENNReal.ofReal (freqRisk w κ lam σ f₀ / r) := by
  have hv : ∀ i, 0 ≤ postVar (κ i) (lam i) (σ ^ 2) := fun i => by
    unfold postVar; have := hl i; positivity
  have hint : Integrable (fun ξ => postRisk w κ lam (σ ^ 2) f₀ (noisyData κ f₀ σ ξ) / r) stdNoise
      := by
    refine Integrable.div_const ?_ r
    unfold postRisk stdNoise gaussPi
    refine integrable_finsetSum _ fun i _ => ?_
    simp only [postMeanV, noisyData, postMean_noisy_sub _ _ _ _ _ (hl i) hσ]
    exact ((integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (integrable_affine_sq_std _ _)).add (integrable_const _)).const_mul _
  have hnn : 0 ≤ᵐ[stdNoise] fun ξ => postRisk w κ lam (σ ^ 2) f₀ (noisyData κ f₀ σ ξ) / r :=
    Filter.Eventually.of_forall fun ξ => div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (hv i))) hr.le
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (postRisk w κ lam (σ ^ 2) f₀ (noisyData κ f₀ σ ξ) / r) ∂stdNoise :=
        lintegral_mono fun ξ => postMeasure_le_ofReal w κ lam (by positivity) hl hw f₀ _ hr _ (hS _)
    _ = ENNReal.ofReal (∫ ξ, postRisk w κ lam (σ ^ 2) f₀ (noisyData κ f₀ σ ξ) / r ∂stdNoise) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = _ := by rw [integral_div, integral_postRisk_noisy w κ lam hσ hl f₀]

/-- Noise-propagation term is at most the posterior variance. -/
theorem freqRisk_coord_le (κ lam σ f₀ : ℝ) (hl : 0 < lam) (hσ : 0 < σ) :
    (σ ^ 2 / (κ ^ 2 * lam + σ ^ 2) * f₀) ^ 2 + (lam * κ * σ / (κ ^ 2 * lam + σ ^ 2)) ^ 2 +
        postVar κ lam (σ ^ 2) ≤
      (σ ^ 2 / (κ ^ 2 * lam + σ ^ 2) * f₀) ^ 2 + 2 * postVar κ lam (σ ^ 2) := by
  have hE : 0 < κ ^ 2 * lam + σ ^ 2 := by positivity
  have : (lam * κ * σ / (κ ^ 2 * lam + σ ^ 2)) ^ 2 ≤ postVar κ lam (σ ^ 2) := by
    unfold postVar
    rw [div_pow, div_le_div_iff₀ (by positivity) hE]
    have : 0 ≤ lam * σ ^ 2 * (σ ^ 2) * (κ ^ 2 * lam + σ ^ 2) := by positivity
    nlinarith [sq_nonneg (lam * κ * σ), mul_pos hl (pow_pos hσ 2)]
  linarith

/-- Posterior variance is at most the prior variance. -/
theorem postVar_le_prior (κ lam s : ℝ) (hl : 0 < lam) (hs : 0 < s) : postVar κ lam s ≤ lam := by
  unfold postVar; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg κ, mul_nonneg (sq_nonneg
      κ) hl.le]

/-- Forward-projected posterior variance is at most the noise variance. -/
theorem sq_mul_postVar_le_noise (κ lam s : ℝ) (hl : 0 < lam) (hs : 0 < s) : κ ^ 2 * postVar κ lam
  s ≤ s := by
  unfold postVar; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg κ, mul_nonneg (sq_nonneg κ) hl.le]

/-- Forward-projected shrinkage bias is at most `s² f₀²/(κ²λ²)` (source condition). -/
theorem sq_mul_bias_le (κ lam σ f₀ : ℝ) (hl : 0 < lam) (hσ : 0 < σ) :
    κ ^ 2 * (σ ^ 2 / (κ ^ 2 * lam + σ ^ 2) * f₀) ^ 2 ≤ (σ ^ 2) ^ 2 * (f₀ ^ 2 / (κ ^ 2 * lam ^ 2))
        := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  have hE : 0 < κ ^ 2 * lam + σ ^ 2 := by positivity
  have hk : 0 < κ ^ 2 := by positivity
  have h1 : (κ ^ 2 * lam) ^ 2 ≤ (κ ^ 2 * lam + σ ^ 2) ^ 2 := by
    have : 0 ≤ κ ^ 2 * lam := by positivity
    nlinarith
  rw [show κ ^ 2 * (σ ^ 2 / (κ ^ 2 * lam + σ ^ 2) * f₀) ^ 2 =
      (σ ^ 2) ^ 2 * f₀ ^ 2 * (κ ^ 2 / (κ ^ 2 * lam + σ ^ 2) ^ 2) by field_simp,
    show (σ ^ 2) ^ 2 * (f₀ ^ 2 / (κ ^ 2 * lam ^ 2)) = (σ ^ 2) ^ 2 * f₀ ^ 2 * (1 / (κ ^ 2 * lam ^
        2)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Forward (data-space) risk `≤ s² A + 2 s |ι|`, `A = ∑ f₀²/(κ²λ²)`. -/
theorem freqRisk_forward_le (κ lam : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) (hl : ∀ i, 0 < lam i) (f₀ : ι →
  ℝ) :
    freqRisk (fun i => κ i ^ 2) κ lam σ f₀ ≤
      (σ ^ 2) ^ 2 * (∑ i, f₀ i ^ 2 / (κ i ^ 2 * lam i ^ 2)) + 2 * σ ^ 2 * Fintype.card ι := by
  unfold freqRisk
  calc _ ≤ ∑ i, ((σ ^ 2) ^ 2 * (f₀ i ^ 2 / (κ i ^ 2 * lam i ^ 2)) + 2 * σ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := freqRisk_coord_le (κ i) (lam i) σ (f₀ i) (hl i) hσ
        have h2 := sq_mul_bias_le (κ i) (lam i) σ (f₀ i) (hl i) hσ
        have h3 := sq_mul_postVar_le_noise (κ i) (lam i) (σ ^ 2) (hl i) (by positivity)
        have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (κ i))
        nlinarith
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
        ring

/-- Logarithmic stability modulus `ω(t) = C (log(1/t))^{-θ}`. -/
noncomputable def logModulus (C θ t : ℝ) : ℝ := C * Real.log (1 / t) ^ (-θ)

/-- Conditional log-stability of `f ↦ κ f` on `S` around `f₀` (an explicit hypothesis). -/
def LogStableOn (κ f₀ : ι → ℝ) (S : Set (ι → ℝ)) (C θ : ℝ) : Prop :=
  ∀ f ∈ S, ∀ t : ℝ, 0 < t → t < 1 → wSqDist (fun i => κ i ^ 2) f f₀ < t ^ 2 →
    wSqDist (fun _ => 1) f f₀ ≤ logModulus C θ t ^ 2

/-- Log-stability transfers a data-space deviation event to a parameter-space one. -/
theorem logStable_transfer {κ f₀ : ι → ℝ} {S : Set (ι → ℝ)} {C θ t : ℝ}
    (h : LogStableOn κ f₀ S C θ) (ht0 : 0 < t) (ht1 : t < 1) :
    S ∩ {f | logModulus C θ t ^ 2 < wSqDist (fun _ => 1) f f₀} ⊆
      {f | t ^ 2 ≤ wSqDist (fun i => κ i ^ 2) f f₀} := by
  rintro f ⟨hf, hlt⟩
  by_contra hc
  exact absurd (h f hf t ht0 ht1 (lt_of_not_ge hc)) (not_le.mpr hlt)

/-- `ω(n^{-γ}) = C γ^{-θ} (log n)^{-θ}`. -/
theorem logModulus_rpow_neg (C θ γ n : ℝ) (hγ : 0 < γ) (hn : 1 < n) :
    logModulus C θ (n ^ (-γ)) = C * γ ^ (-θ) * Real.log n ^ (-θ) := by
  have hn0 : 0 < n := by linarith
  unfold logModulus
  rw [Real.rpow_neg hn0.le, one_div, inv_inv, Real.log_rpow hn0,
    Real.mul_rpow hγ.le (Real.log_nonneg hn.le)]
  ring

/-- `n^{-γ} < 1` for `n > 1`, `γ > 0`. -/
theorem rpow_neg_lt_one {γ n : ℝ} (hγ : 0 < γ) (hn : 1 < n) : n ^ (-γ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)

/-- Explicit contraction bound `(n^{-2} A + 2 n^{-1} K)/n^{-2γ}`. -/
noncomputable def contractionBound (A K γ n : ℝ) : ℝ := ((n⁻¹) ^ 2 * A + 2 * n⁻¹ * K) / (n ^
  (-γ)) ^ 2

/-- Posterior contraction at the logarithmic rate `C γ^{-θ}(log n)^{-θ}` (noise `1/n`). -/
theorem posterior_contraction_log_rate (κ lam f₀ : ι → ℝ) (hl : ∀ i, 0 < lam i)
    {S : Set (ι → ℝ)} {C θ γ n : ℝ} (hstab : LogStableOn κ f₀ S C θ) (hγ : 0 < γ) (hn : 1 < n) :
    ∫⁻ ξ, postMeasure κ lam n⁻¹ (noisyData κ f₀ √(n⁻¹) ξ)
        (S ∩ {f | (C * γ ^ (-θ) * Real.log n ^ (-θ)) ^ 2 < wSqDist (fun _ => 1) f f₀}) ∂stdNoise ≤
      ENNReal.ofReal
        (contractionBound (∑ i, f₀ i ^ 2 / (κ i ^ 2 * lam i ^ 2)) (Fintype.card ι) γ n) := by
  have hn0 : 0 < n := by linarith
  have hσ : 0 < √(n⁻¹) := Real.sqrt_pos.mpr (inv_pos.mpr hn0)
  have hσ2 : √(n⁻¹) ^ 2 = n⁻¹ := Real.sq_sqrt (inv_pos.mpr hn0).le
  have ht0 : 0 < n ^ (-γ) := Real.rpow_pos_of_pos hn0 _
  have hr : 0 < (n ^ (-γ)) ^ 2 := by positivity
  have hsub := logStable_transfer hstab ht0 (rpow_neg_lt_one hγ hn)
  rw [logModulus_rpow_neg C θ γ n hγ hn] at hsub
  have key := lintegral_postMeasure_le (fun i => κ i ^ 2) κ lam hσ hl (fun i => sq_nonneg _) f₀ hr
    (fun _ => S ∩ {f | (C * γ ^ (-θ) * Real.log n ^ (-θ)) ^ 2 < wSqDist (fun _ => 1) f f₀})
    (fun _ => hsub)
  rw [hσ2] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold contractionBound
  refine div_le_div_of_nonneg_right ?_ hr.le
  have := freqRisk_forward_le κ lam hσ hl f₀
  rwa [hσ2] at this

/-- The explicit contraction bound tends to `0` for `γ < 1/2`. -/
theorem tendsto_contractionBound (A K : ℝ) {γ : ℝ} (hγ1 : γ < 1 / 2) :
    Filter.Tendsto (contractionBound A K γ) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℝ => n ^ (-(2 - 2 * γ))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h2 : Filter.Tendsto (fun n : ℝ => n ^ (-(1 - 2 * γ))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hsum := (h1.const_mul A).add (h2.const_mul (2 * K))
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  unfold contractionBound
  have e1 : (n ^ (-γ)) ^ 2 = n ^ (-(2 * γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num; ring_nf
  have e2 : n⁻¹ = n ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  rw [e1, e2, div_eq_mul_inv, ← Real.rpow_neg hn.le, neg_neg, ← Real.rpow_natCast, ←
      Real.rpow_mul hn.le]
  have r1 : n ^ (-(2 - 2 * γ)) = n ^ (-1 * ((2 : ℕ) : ℝ)) * n ^ (2 * γ) := by
    rw [← Real.rpow_add hn]; norm_num; ring_nf
  have r2 : n ^ (-(1 - 2 * γ)) = n ^ (-1 : ℝ) * n ^ (2 * γ) := by
    rw [← Real.rpow_add hn]; ring_nf
  rw [r1, r2]; ring

end Diagonal

section SobolevND

/-- Frequency box `{-N, …, N}^d`, indexed by `Fin d → Fin (2N+1)`. -/
abbrev FreqBox (d N : ℕ) : Type := Fin d → Fin (2 * N + 1)

/-- Integer frequency `k_j − N ∈ {-N, …, N}` as a real number. -/
def freqOf {d N : ℕ} (k : FreqBox d N) (j : Fin d) : ℝ := ((k j : ℕ) : ℝ) - N

/-- Sobolev prior variance `λ_k = (1 + |k|²)^{-(α + d/2)}` (prior draws `∈ H^β` for `β < α`). -/
noncomputable def sobolevVar (d N : ℕ) (α : ℝ) (k : FreqBox d N) : ℝ :=
  (1 + ∑ j, freqOf k j ^ 2) ^ (-(α + d / 2))

/-- The Sobolev prior variances are positive. -/
theorem sobolevVar_pos (d N : ℕ) (α : ℝ) (k : FreqBox d N) : 0 < sobolevVar d N α k :=
  Real.rpow_pos_of_pos (by positivity) _

/-- The frequency box has `(2N+1)^d` modes. -/
theorem card_freqBox (d N : ℕ) : Fintype.card (FreqBox d N) = (2 * N + 1) ^ d := by
  simp

/-- The logarithmic exponent `α/(2α + d)`. -/
noncomputable def sobolevLogExponent (α : ℝ) (d : ℕ) : ℝ := α / (2 * α + d)

/-- Expected posterior mass (noise variance `1/n`) outside the log-rate ball, inside `S`. -/
noncomputable def expectedOutsideMass {d N : ℕ} (α : ℝ) (κ f₀ : FreqBox d N → ℝ)
    (S : Set (FreqBox d N → ℝ)) (C γ n : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, postMeasure κ (sobolevVar d N α) n⁻¹ (noisyData κ f₀ √(n⁻¹) ξ)
    (S ∩ {f | (C * γ ^ (-sobolevLogExponent α d) * Real.log n ^ (-sobolevLogExponent α d)) ^ 2 <
      wSqDist (fun _ => 1) f f₀}) ∂stdNoise

/-- **Capstone (N1).** Sobolev prior on `{-N,…,N}^d`, diagonal forward map, noise `1/n`, and the
log-stability hypothesis with exponent `α/(2α+d)`: Gaussian conjugacy, MAP = Tikhonov = posterior
mean, the explicit contraction bound at rate `(log n)^{-α/(2α+d)}`, and contraction to `0`. -/
theorem bayesian_posterior_contraction_tomography_ND (d N : ℕ) {α C γ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ < 1 / 2) (κ f₀ : FreqBox d N → ℝ) {S : Set (FreqBox d N → ℝ)}
    (hstab : LogStableOn κ f₀ S C (sobolevLogExponent α d)) :
    (∀ n : ℝ, 0 < n → ∀ y, postMeasure κ (sobolevVar d N α) n⁻¹ y =
      Measure.pi fun k => bayesPosterior (gaussianReal 0 (sobolevVar d N α k).toNNReal)
        (gaussLik (κ k) n⁻¹ (y k))) ∧
    (∀ n : ℝ, 0 < n → ∀ y f, (IsMaxOn (bayesNumerator κ (sobolevVar d N α) n⁻¹ y) Set.univ f ↔
      f = postMeanV κ (sobolevVar d N α) n⁻¹ y) ∧
      (IsMinOn (tikhonov κ (sobolevVar d N α) n⁻¹ y) Set.univ f ↔
        f = postMeanV κ (sobolevVar d N α) n⁻¹ y)) ∧
    (∀ n : ℝ, 1 < n → expectedOutsideMass α κ f₀ S C γ n ≤
      ENNReal.ofReal (contractionBound (∑ k, f₀ k ^ 2 / (κ k ^ 2 * sobolevVar d N α k ^ 2))
        ((2 * N + 1) ^ d) γ n)) ∧
    Filter.Tendsto (expectedOutsideMass α κ f₀ S C γ) Filter.atTop (nhds 0) := by
  have hl := sobolevVar_pos d N α
  have hb : ∀ n : ℝ, 1 < n → expectedOutsideMass α κ f₀ S C γ n ≤
      ENNReal.ofReal (contractionBound (∑ k, f₀ k ^ 2 / (κ k ^ 2 * sobolevVar d N α k ^ 2))
        ((2 * N + 1) ^ d) γ n) := by
    intro n hn
    have := posterior_contraction_log_rate κ (sobolevVar d N α) f₀ hl hstab hγ hn
    rw [card_freqBox] at this
    simpa [expectedOutsideMass] using this
  refine ⟨fun n hn y => postMeasure_eq_pi_bayes κ _ (inv_pos.mpr hn) hl y,
    fun n hn y f => ⟨map_eq_tikhonov κ _ (inv_pos.mpr hn) hl y f,
      isMinOn_tikhonov_iff κ _ (inv_pos.mpr hn) hl y f⟩, hb, ?_⟩
  have ht := (ENNReal.tendsto_ofReal (tendsto_contractionBound
    (∑ k, f₀ k ^ 2 / (κ k ^ 2 * sobolevVar d N α k ^ 2)) ((2 * N + 1) ^ d) hγ1))
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with n hn using hb n hn

end SobolevND

end MathlibExt.Analysis.Scattering.BayesianPosteriorContractionTomographyND
