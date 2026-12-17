/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-!
# Stochastic random-medium tomography (3D)

Ensembles of random scattering contrasts `η : Ω → E` on a probability space, every realization
almost surely inside a common Neumann ("sub-Born") ball `‖η‖ ≤ B` with `‖G‖ · B < 1`.

## Main results (abstract Lippmann–Schwinger system `S`)

* `randomMedium_mean_bias`: `‖𝔼 Φ(η) - K₁ (𝔼 η)‖ ≤ c_B · 𝔼 ‖η‖²` with the explicit
  multiple-scattering constant `c_B = ‖M‖ ‖u₀‖ ‖G‖ / (1 - ‖G‖ B)`.
* `randomMedium_mean_recovery`: for any left inverse `L` of the first-Born operator `K₁`,
  `‖L (𝔼 Φ(η)) - 𝔼 η‖ ≤ ‖L‖ · c_B · 𝔼 ‖η‖²`.
* `randomMedium_covariance_bias`, `randomMedium_powerSpectrum_bias`: second moments of any two
  measurement channels `ℓ₁, ℓ₂` of the nonlinear data agree with those of the first-Born data up to
  `‖ℓ₁‖ ‖ℓ₂‖ (2 m c_B 𝔼‖η‖³ + c_B² 𝔼‖η‖⁴)`, `m = ‖M‖ ‖u₀‖`.
* `empirical_mean_concentration`, `empirical_mean_concentration_sqrt`: Chebyshev concentration of an
  `N`-sample empirical mean of pairwise independent, a.s. bounded samples, at rate `O(N^{-1/2})`.
* `randomMedium_empirical_powerSpectrum`: the empirical power spectrum of `N` pairwise independent,
  identically distributed sub-Born contrasts estimates the first-Born power spectrum within
  `bias + t` except on an event of probability `≤ C⁴ / (N t²)`.

## Concrete 3D Helmholtz instance

See the section `Helmholtz3D` below.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D

open MeasureTheory ProbabilityTheory Metric Set Filter
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem

section Abstract

variable {E U F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Radial retraction of `E` onto the closed ball `closedBall 0 B` (`B > 0`). -/
noncomputable def subBornClamp (B : ℝ) (η : E) : E :=
  (((B / max B ‖η‖ : ℝ)) : ℂ) • η

omit [CompleteSpace E] in
theorem continuous_subBornClamp {B : ℝ} (hB : 0 < B) :
    Continuous (subBornClamp (E := E) B) := by
  unfold subBornClamp
  refine Continuous.smul ?_ continuous_id
  refine Complex.continuous_ofReal.comp ?_
  exact continuous_const.div (continuous_const.max continuous_norm)
    fun η => (hB.trans_le (le_max_left _ _)).ne'

omit [CompleteSpace E] in
theorem norm_subBornClamp_le {B : ℝ} (hB : 0 < B) (η : E) : ‖subBornClamp B η‖ ≤ B := by
  have hmax : 0 < max B ‖η‖ := hB.trans_le (le_max_left _ _)
  rw [subBornClamp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hB.le hmax.le),
    div_mul_eq_mul_div, div_le_iff₀ hmax]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hB.le

omit [CompleteSpace E] in
theorem subBornClamp_of_norm_le {B : ℝ} (hB : 0 < B) {η : E} (h : ‖η‖ ≤ B) :
    subBornClamp B η = η := by
  rw [subBornClamp, max_eq_left h, div_self hB.ne', Complex.ofReal_one, one_smul]

/-- The explicit multiple-scattering (Born bias) constant on the sub-Born ball `‖η‖ ≤ B`:
`c_B = ‖M‖ ‖u₀‖ ‖G‖ / (1 - ‖G‖ B)`. -/
noncomputable def bornBiasConst (S : LippmannSchwingerSystem ℂ E U F) (B : ℝ) : ℝ :=
  ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ / (1 - ‖S.G‖ * B)

omit [CompleteSpace E] [CompleteSpace U] [CompleteSpace F] in
theorem bornBiasConst_nonneg (S : LippmannSchwingerSystem ℂ E U F) {B : ℝ}
    (hGB : ‖S.G‖ * B < 1) : 0 ≤ bornBiasConst S B :=
  div_nonneg (by positivity) (by linarith)

omit [CompleteSpace E] [CompleteSpace U] [CompleteSpace F] in
theorem norm_lt_one_of_subBorn (S : LippmannSchwingerSystem ℂ E U F) {B : ℝ}
    (hGB : ‖S.G‖ * B < 1) {η : E} (h : ‖η‖ ≤ B) : ‖S.G‖ * ‖η‖ < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (norm_nonneg S.G)) hGB

omit [CompleteSpace E] [CompleteSpace F] in
/-- Pointwise Born bias on the sub-Born ball. -/
theorem norm_forwardMap_sub_firstBorn_le_of_norm_le (S : LippmannSchwingerSystem ℂ E U F)
    {B : ℝ} (hGB : ‖S.G‖ * B < 1) {η : E} (h : ‖η‖ ≤ B) :
    ‖S.forwardMap η - S.firstBorn η‖ ≤ bornBiasConst S B * ‖η‖ ^ 2 := by
  have hη := (norm_lt_one_of_subBorn S) hGB h
  refine (S.norm_forwardMap_sub_firstBorn_le hη).trans ?_
  have h1 : 0 < 1 - ‖S.G‖ * B := by linarith
  have h2 : 1 - ‖S.G‖ * B ≤ 1 - ‖S.G‖ * ‖η‖ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left h (norm_nonneg S.G)) 1
  rw [bornBiasConst, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) h1 h2

omit [CompleteSpace E] [CompleteSpace U] [CompleteSpace F] in
theorem norm_firstBorn_le' (S : LippmannSchwingerSystem ℂ E U F) (η : E) :
    ‖S.firstBorn η‖ ≤ ‖S.M‖ * ‖S.u₀‖ * ‖η‖ := by
  rw [firstBorn_apply]
  calc ‖S.M η S.u₀‖ ≤ ‖S.M η‖ * ‖S.u₀‖ := (S.M η).le_opNorm _
    _ ≤ (‖S.M‖ * ‖η‖) * ‖S.u₀‖ := by gcongr; exact S.M.le_opNorm η
    _ = ‖S.M‖ * ‖S.u₀‖ * ‖η‖ := by ring

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_forwardMap_le_of_norm_le (S : LippmannSchwingerSystem ℂ E U F)
    {B : ℝ} (hGB : ‖S.G‖ * B < 1) {η : E} (h : ‖η‖ ≤ B) :
    ‖S.forwardMap η‖ ≤ ‖S.M‖ * ‖S.u₀‖ * B / (1 - ‖S.G‖ * B) := by
  have hη := (norm_lt_one_of_subBorn S) hGB h
  have h1 : 0 < 1 - ‖S.G‖ * B := by linarith
  have h2 : 1 - ‖S.G‖ * B ≤ 1 - ‖S.G‖ * ‖η‖ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left h (norm_nonneg S.G)) 1
  have htot := S.norm_totalField_le hη
  have htot' : ‖S.totalField η‖ ≤ ‖S.u₀‖ / (1 - ‖S.G‖ * B) :=
    htot.trans (div_le_div_of_nonneg_left (norm_nonneg _) h1 h2)
  rw [forwardMap]
  calc ‖S.M η (S.totalField η)‖ ≤ ‖S.M η‖ * ‖S.totalField η‖ := (S.M η).le_opNorm _
    _ ≤ (‖S.M‖ * B) * (‖S.u₀‖ / (1 - ‖S.G‖ * B)) := by
        have hB0 : 0 ≤ B := (norm_nonneg η).trans h
        exact mul_le_mul ((S.M.le_opNorm η).trans (mul_le_mul_of_nonneg_left h (norm_nonneg S.M)))
          htot' (norm_nonneg _) (by positivity)
    _ = ‖S.M‖ * ‖S.u₀‖ * B / (1 - ‖S.G‖ * B) := by ring

omit [CompleteSpace E] [CompleteSpace F] in
/-- The nonlinear forward map is continuous on every sub-Born ball. -/
theorem continuousOn_forwardMap (S : LippmannSchwingerSystem ℂ E U F) {B : ℝ} (hB : 0 ≤ B)
    (hGB : ‖S.G‖ * B < 1) : ContinuousOn S.forwardMap (closedBall 0 B) := by
  have hN := LipschitzOnWith.of_dist_le' (s := closedBall (0 : E) B) (f := S.nonlinearPart)
    fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm]
      exact S.norm_nonlinearPart_sub_le hB hGB (mem_closedBall_zero_iff.mp hx)
        (mem_closedBall_zero_iff.mp hy)
  refine (S.firstBorn.continuous.continuousOn.add hN.continuousOn).congr fun η hη => ?_
  exact S.forwardMap_eq_firstBorn_add_nonlinearPart
    ((norm_lt_one_of_subBorn S) hGB (mem_closedBall_zero_iff.mp hη))

omit [CompleteSpace E] [CompleteSpace F] in
/-- A globally continuous version of the forward map that agrees with it on the sub-Born ball. -/
theorem continuous_forwardMap_comp_clamp (S : LippmannSchwingerSystem ℂ E U F) {B : ℝ}
    (hB : 0 < B) (hGB : ‖S.G‖ * B < 1) :
    Continuous fun x => S.forwardMap (subBornClamp B x) :=
  ((continuousOn_forwardMap S) hB.le hGB).comp_continuous (continuous_subBornClamp hB)
    fun x => mem_closedBall_zero_iff.mpr (norm_subBornClamp_le hB x)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [CompleteSpace E] [CompleteSpace F] in
theorem aestronglyMeasurable_forwardMap_comp (S : LippmannSchwingerSystem ℂ E U F)
    {η : Ω → E} (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B) (hGB : ‖S.G‖ * B < 1)
    (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    AEStronglyMeasurable (fun ω => S.forwardMap (η ω)) P := by
  refine (((continuous_forwardMap_comp_clamp S) hB hGB).comp_aestronglyMeasurable hη).congr ?_
  filter_upwards [hbd] with ω h
  rw [subBornClamp_of_norm_le hB h]

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem integrable_norm_pow_of_bound [IsFiniteMeasure P] {η : Ω → E}
    (hη : AEStronglyMeasurable η P) {B : ℝ} (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) (n : ℕ) :
    Integrable (fun ω => ‖η ω‖ ^ n) P :=
  Integrable.of_bound (hη.norm.pow n) (B ^ n) (hbd.mono fun ω h => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) h n)

omit [CompleteSpace E] [CompleteSpace F] in
theorem integrable_forwardMap_comp [IsFiniteMeasure P] (S : LippmannSchwingerSystem ℂ E U F)
    {η : Ω → E} (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B) (hGB : ‖S.G‖ * B < 1)
    (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    Integrable (fun ω => S.forwardMap (η ω)) P :=
  Integrable.of_bound ((aestronglyMeasurable_forwardMap_comp S) hη hB hGB hbd) _
    (hbd.mono fun _ h => (norm_forwardMap_le_of_norm_le S) hGB h)

/-- **Mean recovery bias.** For a random sub-Born contrast (`‖η‖ ≤ B` a.s., `‖G‖ B < 1`), the mean
of the nonlinear data equals the first-Born image of the mean contrast up to an explicit
multiple-scattering bias of order `𝔼 ‖η‖²`. -/
theorem randomMedium_mean_bias [IsProbabilityMeasure P] (S : LippmannSchwingerSystem ℂ E U F)
    {η : Ω → E} (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B) (hGB : ‖S.G‖ * B < 1)
    (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    ‖(∫ ω, S.forwardMap (η ω) ∂P) - S.firstBorn (∫ ω, η ω ∂P)‖ ≤
      bornBiasConst S B * ∫ ω, ‖η ω‖ ^ 2 ∂P := by
  have hηi : Integrable η P := Integrable.of_bound hη B hbd
  have hΦi := (integrable_forwardMap_comp S) hη hB hGB hbd
  rw [← S.firstBorn.integral_comp_comm hηi, ← integral_sub hΦi (S.firstBorn.integrable_comp hηi),
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_norm_pow_of_bound hη hbd 2).const_mul _)
    (hbd.mono fun _ h => (norm_forwardMap_sub_firstBorn_le_of_norm_le S) hGB h)

/-- **Closed-form mean recovery.** For any left inverse `L` of the first-Born operator,
`L (𝔼 Φ(η))` recovers `𝔼 η` up to `‖L‖ c_B 𝔼‖η‖²`. -/
theorem randomMedium_mean_recovery [IsProbabilityMeasure P]
    (S : LippmannSchwingerSystem ℂ E U F) (L : F →L[ℂ] E) (hL : ∀ x, L (S.firstBorn x) = x)
    {η : Ω → E} (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B) (hGB : ‖S.G‖ * B < 1)
    (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    ‖L (∫ ω, S.forwardMap (η ω) ∂P) - ∫ ω, η ω ∂P‖ ≤
      ‖L‖ * (bornBiasConst S B * ∫ ω, ‖η ω‖ ^ 2 ∂P) := by
  have h := (randomMedium_mean_bias S) hη hB hGB hbd
  calc ‖L (∫ ω, S.forwardMap (η ω) ∂P) - ∫ ω, η ω ∂P‖
      = ‖L ((∫ ω, S.forwardMap (η ω) ∂P) - S.firstBorn (∫ ω, η ω ∂P))‖ := by
        rw [map_sub, hL]
    _ ≤ ‖L‖ * ‖(∫ ω, S.forwardMap (η ω) ∂P) - S.firstBorn (∫ ω, η ω ∂P)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (bornBiasConst S B * ∫ ω, ‖η ω‖ ^ 2 ∂P) := by gcongr

/-- Elementary: `| ‖a‖² - ‖b‖² | ≤ ‖a - b‖ (2 ‖b‖ + ‖a - b‖)`. -/
theorem abs_sq_norm_sub_sq_norm_le (a b : ℂ) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (2 * ‖b‖ + ‖a - b‖) := by
  have h1 := abs_norm_sub_norm_le a b
  have h2 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    calc ‖a‖ = ‖b + (a - b)‖ := by rw [add_sub_cancel]
      _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _
  rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  exact mul_le_mul h1 (by linarith) (by positivity) (norm_nonneg _)

/-- Elementary: `‖a₁ conj a₂ - b₁ conj b₂‖ ≤ ‖d₁‖ ‖b₂‖ + ‖b₁‖ ‖d₂‖ + ‖d₁‖ ‖d₂‖`, `dᵢ = aᵢ - bᵢ`. -/
theorem norm_mul_conj_sub_mul_conj_le (a₁ a₂ b₁ b₂ : ℂ) :
    ‖a₁ * (starRingEnd ℂ) a₂ - b₁ * (starRingEnd ℂ) b₂‖ ≤
      ‖a₁ - b₁‖ * ‖b₂‖ + ‖b₁‖ * ‖a₂ - b₂‖ + ‖a₁ - b₁‖ * ‖a₂ - b₂‖ := by
  have hid : a₁ * (starRingEnd ℂ) a₂ - b₁ * (starRingEnd ℂ) b₂ =
      (a₁ - b₁) * (starRingEnd ℂ) b₂ + b₁ * (starRingEnd ℂ) (a₂ - b₂) +
        (a₁ - b₁) * (starRingEnd ℂ) (a₂ - b₂) := by
    rw [map_sub]; ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
  · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  · rw [norm_mul, Complex.norm_conj]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Pointwise channel bounds on the sub-Born ball. -/
theorem channel_bounds (S : LippmannSchwingerSystem ℂ E U F) (ℓ : F →L[ℂ] ℂ) {B : ℝ}
    (hGB : ‖S.G‖ * B < 1) {η : E} (h : ‖η‖ ≤ B) :
    ‖ℓ (S.forwardMap η) - ℓ (S.firstBorn η)‖ ≤ ‖ℓ‖ * (bornBiasConst S B * ‖η‖ ^ 2) ∧
      ‖ℓ (S.firstBorn η)‖ ≤ ‖ℓ‖ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖) := by
  constructor
  · rw [← map_sub]
    exact (ℓ.le_opNorm _).trans (by
      gcongr; exact (norm_forwardMap_sub_firstBorn_le_of_norm_le S) hGB h)
  · exact (ℓ.le_opNorm _).trans (by gcongr; exact (norm_firstBorn_le' S) η)

omit [CompleteSpace E] [CompleteSpace F] in
theorem abs_powerSpectrum_sub_le (S : LippmannSchwingerSystem ℂ E U F) (ℓ : F →L[ℂ] ℂ)
    {B : ℝ} (hGB : ‖S.G‖ * B < 1) {η : E} (h : ‖η‖ ≤ B) :
    |‖ℓ (S.forwardMap η)‖ ^ 2 - ‖ℓ (S.firstBorn η)‖ ^ 2| ≤
      ‖ℓ‖ ^ 2 * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ‖η‖ ^ 3 +
        bornBiasConst S B ^ 2 * ‖η‖ ^ 4) := by
  obtain ⟨hd, hb⟩ := (channel_bounds S) ℓ hGB h
  have hc := (bornBiasConst_nonneg S) hGB
  refine (abs_sq_norm_sub_sq_norm_le _ _).trans ?_
  calc ‖ℓ (S.forwardMap η) - ℓ (S.firstBorn η)‖ *
        (2 * ‖ℓ (S.firstBorn η)‖ + ‖ℓ (S.forwardMap η) - ℓ (S.firstBorn η)‖)
      ≤ (‖ℓ‖ * (bornBiasConst S B * ‖η‖ ^ 2)) *
        (2 * (‖ℓ‖ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖)) + ‖ℓ‖ * (bornBiasConst S B * ‖η‖ ^ 2)) := by
        gcongr
    _ = _ := by ring

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_covariance_sub_le (S : LippmannSchwingerSystem ℂ E U F) (ℓ₁ ℓ₂ : F →L[ℂ] ℂ)
    {B : ℝ} (hGB : ‖S.G‖ * B < 1) {η : E} (h : ‖η‖ ≤ B) :
    ‖ℓ₁ (S.forwardMap η) * (starRingEnd ℂ) (ℓ₂ (S.forwardMap η)) -
        ℓ₁ (S.firstBorn η) * (starRingEnd ℂ) (ℓ₂ (S.firstBorn η))‖ ≤
      ‖ℓ₁‖ * ‖ℓ₂‖ * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ‖η‖ ^ 3 +
        bornBiasConst S B ^ 2 * ‖η‖ ^ 4) := by
  obtain ⟨hd₁, hb₁⟩ := (channel_bounds S) ℓ₁ hGB h
  obtain ⟨hd₂, hb₂⟩ := (channel_bounds S) ℓ₂ hGB h
  have hc := (bornBiasConst_nonneg S) hGB
  refine (norm_mul_conj_sub_mul_conj_le _ _ _ _).trans ?_
  calc _ ≤ (‖ℓ₁‖ * (bornBiasConst S B * ‖η‖ ^ 2)) * (‖ℓ₂‖ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖)) +
          (‖ℓ₁‖ * (‖S.M‖ * ‖S.u₀‖ * ‖η‖)) * (‖ℓ₂‖ * (bornBiasConst S B * ‖η‖ ^ 2)) +
          (‖ℓ₁‖ * (bornBiasConst S B * ‖η‖ ^ 2)) * (‖ℓ₂‖ * (bornBiasConst S B * ‖η‖ ^ 2)) := by
        gcongr
    _ = _ := by ring

omit [CompleteSpace E] [CompleteSpace F] in
theorem aestronglyMeasurable_channel (S : LippmannSchwingerSystem ℂ E U F) (ℓ : F →L[ℂ] ℂ)
    {η : Ω → E} (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B) (hGB : ‖S.G‖ * B < 1)
    (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    AEStronglyMeasurable (fun ω => ℓ (S.forwardMap (η ω))) P :=
  ℓ.continuous.comp_aestronglyMeasurable ((aestronglyMeasurable_forwardMap_comp S) hη hB hGB hbd)

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_channel_le (S : LippmannSchwingerSystem ℂ E U F) (ℓ : F →L[ℂ] ℂ) {B : ℝ}
    (hGB : ‖S.G‖ * B < 1) {η : E} (h : ‖η‖ ≤ B) :
    ‖ℓ (S.forwardMap η)‖ ≤ ‖ℓ‖ * (‖S.M‖ * ‖S.u₀‖ * B / (1 - ‖S.G‖ * B)) :=
  (ℓ.le_opNorm _).trans (by gcongr; exact (norm_forwardMap_le_of_norm_le S) hGB h)

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Power spectrum from intensity moments.** For a random sub-Born contrast and any measurement
channel `ℓ` (e.g. a far-field amplitude `A_∞(ω, θ)`), the second moment `𝔼 |ℓ Φ(η)|²` of the
nonlinear data equals the first-Born power spectrum `𝔼 |ℓ K₁ η|²` up to an explicit
`O(𝔼‖η‖³ + 𝔼‖η‖⁴)` multiple-scattering bias. -/
theorem randomMedium_powerSpectrum_bias [IsProbabilityMeasure P]
    (S : LippmannSchwingerSystem ℂ E U F) (ℓ : F →L[ℂ] ℂ) {η : Ω → E}
    (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B) (hGB : ‖S.G‖ * B < 1)
    (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    |(∫ ω, ‖ℓ (S.forwardMap (η ω))‖ ^ 2 ∂P) - ∫ ω, ‖ℓ (S.firstBorn (η ω))‖ ^ 2 ∂P| ≤
      ‖ℓ‖ ^ 2 * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ∫ ω, ‖η ω‖ ^ 3 ∂P +
        bornBiasConst S B ^ 2 * ∫ ω, ‖η ω‖ ^ 4 ∂P) := by
  have hm₁ := ((aestronglyMeasurable_channel S) ℓ hη hB hGB hbd).norm.pow 2
  have hm₂ := ((ℓ.comp S.firstBorn).continuous.comp_aestronglyMeasurable hη).norm.pow 2
  have hi₁ : Integrable (fun ω => ‖ℓ (S.forwardMap (η ω))‖ ^ 2) P :=
    Integrable.of_bound hm₁ ((‖ℓ‖ * (‖S.M‖ * ‖S.u₀‖ * B / (1 - ‖S.G‖ * B))) ^ 2)
      (hbd.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_channel_le S) ℓ hGB h) 2)
  have hi₂ : Integrable (fun ω => ‖ℓ (S.firstBorn (η ω))‖ ^ 2) P :=
    Integrable.of_bound hm₂ ((‖ℓ‖ * (‖S.M‖ * ‖S.u₀‖ * B)) ^ 2)
      (hbd.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine pow_le_pow_left₀ (norm_nonneg _) (((channel_bounds S) ℓ hGB h).2.trans ?_) 2
        gcongr)
  have i3 := integrable_norm_pow_of_bound hη hbd 3
  have i4 := integrable_norm_pow_of_bound hη hbd 4
  have hR : ‖ℓ‖ ^ 2 * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ∫ ω, ‖η ω‖ ^ 3 ∂P +
        bornBiasConst S B ^ 2 * ∫ ω, ‖η ω‖ ^ 4 ∂P) =
      ∫ ω, ‖ℓ‖ ^ 2 * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ‖η ω‖ ^ 3 +
        bornBiasConst S B ^ 2 * ‖η ω‖ ^ 4) ∂P := by
    rw [integral_const_mul, integral_add (i3.const_mul _) (i4.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hR, ← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((i3.const_mul _).add (i4.const_mul _)).const_mul _)
    (hbd.mono fun ω h => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_powerSpectrum_sub_le S) ℓ hGB h

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Covariance of two measurement channels.** `𝔼[ℓ₁ Φ(η) · conj (ℓ₂ Φ(η))]` agrees with the
first-Born covariance `𝔼[ℓ₁ K₁ η · conj (ℓ₂ K₁ η)]` up to an explicit `O(𝔼‖η‖³ + 𝔼‖η‖⁴)` bias. -/
theorem randomMedium_covariance_bias [IsProbabilityMeasure P]
    (S : LippmannSchwingerSystem ℂ E U F) (ℓ₁ ℓ₂ : F →L[ℂ] ℂ) {η : Ω → E}
    (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B) (hGB : ‖S.G‖ * B < 1)
    (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    ‖(∫ ω, ℓ₁ (S.forwardMap (η ω)) * (starRingEnd ℂ) (ℓ₂ (S.forwardMap (η ω))) ∂P) -
        ∫ ω, ℓ₁ (S.firstBorn (η ω)) * (starRingEnd ℂ) (ℓ₂ (S.firstBorn (η ω))) ∂P‖ ≤
      ‖ℓ₁‖ * ‖ℓ₂‖ * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ∫ ω, ‖η ω‖ ^ 3 ∂P +
        bornBiasConst S B ^ 2 * ∫ ω, ‖η ω‖ ^ 4 ∂P) := by
  have hm₁ := ((aestronglyMeasurable_channel S) ℓ₁ hη hB hGB hbd).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable
      ((aestronglyMeasurable_channel S) ℓ₂ hη hB hGB hbd))
  have hm₂ := ((ℓ₁.comp S.firstBorn).continuous.comp_aestronglyMeasurable hη).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable
      ((ℓ₂.comp S.firstBorn).continuous.comp_aestronglyMeasurable hη))
  have hi₁ : Integrable
      (fun ω => ℓ₁ (S.forwardMap (η ω)) * (starRingEnd ℂ) (ℓ₂ (S.forwardMap (η ω)))) P :=
    Integrable.of_bound hm₁ ((‖ℓ₁‖ * (‖S.M‖ * ‖S.u₀‖ * B / (1 - ‖S.G‖ * B))) *
      (‖ℓ₂‖ * (‖S.M‖ * ‖S.u₀‖ * B / (1 - ‖S.G‖ * B))))
      (hbd.mono fun ω h => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul ((norm_channel_le S) ℓ₁ hGB h) ((norm_channel_le S) ℓ₂ hGB h)
          (norm_nonneg _) (by have := (norm_channel_le S) ℓ₁ hGB h; positivity))
  have hi₂ : Integrable
      (fun ω => ℓ₁ (S.firstBorn (η ω)) * (starRingEnd ℂ) (ℓ₂ (S.firstBorn (η ω)))) P :=
    Integrable.of_bound hm₂ ((‖ℓ₁‖ * (‖S.M‖ * ‖S.u₀‖ * B)) * (‖ℓ₂‖ * (‖S.M‖ * ‖S.u₀‖ * B)))
      (hbd.mono fun ω h => by
        rw [norm_mul, Complex.norm_conj]
        have h₁ := ((channel_bounds S) ℓ₁ hGB h).2
        have h₂ := ((channel_bounds S) ℓ₂ hGB h).2
        have hB0 : 0 ≤ B := (norm_nonneg _).trans h
        refine mul_le_mul (h₁.trans (by gcongr)) (h₂.trans (by gcongr)) (norm_nonneg _)
          (by positivity))
  have i3 := integrable_norm_pow_of_bound hη hbd 3
  have i4 := integrable_norm_pow_of_bound hη hbd 4
  have hR : ‖ℓ₁‖ * ‖ℓ₂‖ * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ∫ ω, ‖η ω‖ ^ 3 ∂P +
        bornBiasConst S B ^ 2 * ∫ ω, ‖η ω‖ ^ 4 ∂P) =
      ∫ ω, ‖ℓ₁‖ * ‖ℓ₂‖ * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ‖η ω‖ ^ 3 +
        bornBiasConst S B ^ 2 * ‖η ω‖ ^ 4) ∂P := by
    rw [integral_const_mul, integral_add (i3.const_mul _) (i4.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hR, ← integral_sub hi₁ hi₂]
  exact norm_integral_le_of_norm_le (((i3.const_mul _).add (i4.const_mul _)).const_mul _)
    (hbd.mono fun ω h => (norm_covariance_sub_le S) ℓ₁ ℓ₂ hGB h)

/-- **Empirical `N`-sample concentration (Chebyshev).** For pairwise independent real samples
with common mean `μ` and `|Xᵢ| ≤ C` a.s., the empirical mean deviates from `μ` by at least `t`
with probability at most `C² / (N t²)`. -/
theorem empirical_mean_concentration [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {C μ t : ℝ}
    {N : ℕ} (hN : 0 < N) (ht : 0 < t) (hmeas : ∀ i, AEStronglyMeasurable (X i) P)
    (hbd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ C) (hind : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ) :
    P {ω | t ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω - μ|} ≤
      ENNReal.ofReal (C ^ 2 / (N * t ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmem : ∀ i, MemLp (X i) 2 P := fun i =>
    MemLp.of_bound (hmeas i) C ((hbd i).mono fun ω h => by rwa [Real.norm_eq_abs])
  have hsum_fun : (fun ω => ∑ i ∈ Finset.range N, X i ω) = ∑ i ∈ Finset.range N, X i := by
    ext ω; simp [Finset.sum_apply]
  have hSmem : MemLp (fun ω => ∑ i ∈ Finset.range N, X i ω) 2 P := by
    rw [hsum_fun]; exact memLp_finsetSum' _ fun i _ => hmem i
  have hYmem : MemLp (fun ω => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω) 2 P :=
    hSmem.const_mul _
  have hEY : ∫ ω, (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω ∂P = μ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hmem i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ => hmean i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hVar_i : ∀ i, variance (X i) P ≤ C ^ 2 := fun i => by
    refine (variance_le_expectation_sq (hmeas i)).trans ?_
    calc ∫ ω, (X i ^ 2) ω ∂P ≤ ∫ _ω, C ^ 2 ∂P :=
          integral_mono_ae (hmem i).integrable_sq (integrable_const _)
            ((hbd i).mono fun ω h => by
              simp only [Pi.pow_apply]
              exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2)
      _ = C ^ 2 := by simp
  have hVarY : variance (fun ω => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω) P ≤ C ^ 2 / N := by
    rw [variance_const_mul, hsum_fun,
      IndepFun.variance_sum (fun i _ => hmem i) fun i _ j _ hij => hind hij]
    calc ((N : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range N, variance (X i) P
        ≤ ((N : ℝ)⁻¹) ^ 2 * ∑ _i ∈ Finset.range N, C ^ 2 := by
          gcongr with i; exact hVar_i i
      _ = C ^ 2 / N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hcheb := meas_ge_le_variance_div_sq hYmem ht
  rw [hEY] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc variance (fun ω => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω) P / t ^ 2
      ≤ (C ^ 2 / N) / t ^ 2 := div_le_div_of_nonneg_right hVarY (sq_nonneg t)
    _ = C ^ 2 / (N * t ^ 2) := by rw [div_div]

/-- **`O(N^{-1/2})` rate.** With probability at least `1 - δ`, the empirical mean of `N`
pairwise independent samples bounded by `C` is within `C / √(N δ)` of the common mean. -/
theorem empirical_mean_concentration_sqrt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {C μ δ : ℝ}
    {N : ℕ} (hN : 0 < N) (hC : 0 < C) (hδ : 0 < δ) (hmeas : ∀ i, AEStronglyMeasurable (X i) P)
    (hbd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ C) (hind : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ) :
    P {ω | C / Real.sqrt (N * δ) ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i ω - μ|} ≤
      ENNReal.ofReal δ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNδ : 0 < (N : ℝ) * δ := mul_pos hNpos hδ
  have ht : 0 < C / Real.sqrt (N * δ) := div_pos hC (Real.sqrt_pos.mpr hNδ)
  refine (empirical_mean_concentration hN ht hmeas hbd hind hmean).trans (le_of_eq ?_)
  congr 1
  rw [div_pow, Real.sq_sqrt hNδ.le]
  field_simp

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Empirical power-spectrum estimator.** For `N` pairwise independent, identically distributed
sub-Born random contrasts `η i`, the empirical intensity mean `N⁻¹ ∑ |ℓ Φ(η i)|²` misses the
first-Born power spectrum `𝔼 |ℓ K₁ η₀|²` by more than `t + bias` with probability at most
`K⁴ / (N t²)`, where `K = ‖ℓ‖ ‖M‖ ‖u₀‖ B / (1 - ‖G‖ B)` bounds every channel value. -/
theorem randomMedium_empirical_powerSpectrum [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] (S : LippmannSchwingerSystem ℂ E U F) (ℓ : F →L[ℂ] ℂ)
    {η : ℕ → Ω → E} (hη : ∀ i, AEStronglyMeasurable (η i) P)
    (hident : ∀ i, IdentDistrib (η i) (η 0) P P) (hind : Pairwise fun i j => η i ⟂ᵢ[P] η j)
    {B : ℝ} (hB : 0 < B) (hGB : ‖S.G‖ * B < 1) (hbd : ∀ i, ∀ᵐ ω ∂P, ‖η i ω‖ ≤ B)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    P {ω | t + ‖ℓ‖ ^ 2 * (2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ∫ ω, ‖η 0 ω‖ ^ 3 ∂P +
          bornBiasConst S B ^ 2 * ∫ ω, ‖η 0 ω‖ ^ 4 ∂P) ≤
        |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ‖ℓ (S.forwardMap (η i ω))‖ ^ 2 -
          ∫ ω', ‖ℓ (S.firstBorn (η 0 ω'))‖ ^ 2 ∂P|} ≤
      ENNReal.ofReal (((‖ℓ‖ * (‖S.M‖ * ‖S.u₀‖ * B / (1 - ‖S.G‖ * B))) ^ 2) ^ 2 /
        (N * t ^ 2)) := by
  have hφc : Continuous fun x => ‖ℓ (S.forwardMap (subBornClamp B x))‖ ^ 2 :=
    ((ℓ.continuous.comp (continuous_forwardMap_comp_clamp S hB hGB)).norm.pow 2)
  have hφm := hφc.measurable
  have hYφ : ∀ i, ((fun x => ‖ℓ (S.forwardMap (subBornClamp B x))‖ ^ 2) ∘ η i) =ᵐ[P]
      fun ω => ‖ℓ (S.forwardMap (η i ω))‖ ^ 2 := fun i =>
    (hbd i).mono fun ω h => by simp only [Function.comp_apply, subBornClamp_of_norm_le hB h]
  have hYm : ∀ i, AEStronglyMeasurable (fun ω => ‖ℓ (S.forwardMap (η i ω))‖ ^ 2) P := fun i =>
    (aestronglyMeasurable_channel S ℓ (hη i) hB hGB (hbd i)).norm.pow 2
  have hYbd : ∀ i, ∀ᵐ ω ∂P, |‖ℓ (S.forwardMap (η i ω))‖ ^ 2| ≤
      (‖ℓ‖ * (‖S.M‖ * ‖S.u₀‖ * B / (1 - ‖S.G‖ * B))) ^ 2 := fun i =>
    (hbd i).mono fun ω h => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_channel_le S ℓ hGB h) 2
  have hYind : Pairwise fun i j => (fun ω => ‖ℓ (S.forwardMap (η i ω))‖ ^ 2) ⟂ᵢ[P]
      (fun ω => ‖ℓ (S.forwardMap (η j ω))‖ ^ 2) := fun i j hij =>
    ((hind hij).comp hφm hφm).congr (hYφ i) (hYφ j)
  have hYmean : ∀ i, ∫ ω, ‖ℓ (S.forwardMap (η i ω))‖ ^ 2 ∂P =
      ∫ ω, ‖ℓ (S.forwardMap (η 0 ω))‖ ^ 2 ∂P := fun i => by
    rw [← integral_congr_ae (hYφ i), ← integral_congr_ae (hYφ 0)]
    exact ((hident i).comp hφm).integral_eq
  have hconc := empirical_mean_concentration hN ht hYm hYbd hYind hYmean
  have hbias := randomMedium_powerSpectrum_bias S ℓ (hη 0) hB hGB (hbd 0)
  refine le_trans (measure_mono fun ω hω => ?_) hconc
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htri := abs_sub_le ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ‖ℓ (S.forwardMap (η i ω))‖ ^ 2)
    (∫ ω, ‖ℓ (S.forwardMap (η 0 ω))‖ ^ 2 ∂P) (∫ ω', ‖ℓ (S.firstBorn (η 0 ω'))‖ ^ 2 ∂P)
  linarith

end Abstract

section Helmholtz3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open scoped RealInnerProductSpace FourierTransform ENNReal

/-- The physical Neumann constant of the 3D Helmholtz volume potential on `X ⊆ closedBall 0 R`:
`‖G‖ ≤ k² √(R / 2π)`. -/
noncomputable def helmholtzNeumannConst (k R : ℝ) : ℝ := k ^ 2 * Real.sqrt (R / (2 * Real.pi))

theorem helmholtzNeumannConst_nonneg (k R : ℝ) : 0 ≤ helmholtzNeumannConst k R := by
  unfold helmholtzNeumannConst; positivity

/-- Physical sub-Born constants of the concrete 3D Helmholtz system. -/
theorem helmholtz3D_subBorn_consts (k : ℝ) (θ : R3) {X Y : Set R3} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {B : ℝ} (hB : 0 ≤ B) (hcB : helmholtzNeumannConst k R * B < 1) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ‖S.G‖ * B < 1 ∧ ‖S.M‖ * ‖S.u₀‖ ≤ 1 ∧
      bornBiasConst S B ≤ helmholtzNeumannConst k R / (1 - helmholtzNeumannConst k R * B) := by
  intro S
  have hG : ‖S.G‖ ≤ helmholtzNeumannConst k R := norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hM : ‖S.M‖ ≤ 1 := norm_helmholtzMaskedMeasBilin_le_one k θ hX hY
  have hu : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hGB : ‖S.G‖ * B ≤ helmholtzNeumannConst k R * B := mul_le_mul_of_nonneg_right hG hB
  have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 :=
    (mul_le_mul hM hu (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
  refine ⟨hGB.trans_lt hcB, hMu, ?_⟩
  have h1 : 0 < 1 - helmholtzNeumannConst k R * B := by linarith
  unfold bornBiasConst
  calc ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ / (1 - ‖S.G‖ * B)
      ≤ helmholtzNeumannConst k R / (1 - ‖S.G‖ * B) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        calc ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ ≤ 1 * helmholtzNeumannConst k R :=
              mul_le_mul hMu hG (norm_nonneg S.G) zero_le_one
          _ = helmholtzNeumannConst k R := one_mul _
    _ ≤ helmholtzNeumannConst k R / (1 - helmholtzNeumannConst k R * B) :=
        div_le_div_of_nonneg_left (helmholtzNeumannConst_nonneg k R) h1 (by linarith)

/-- **Concrete 3D random-medium mean recovery (super-resolved).** For a bounded scatterer
`X ⊆ closedBall 0 R`, any frequency mask `Y` with spatial-spectral contraction `‖P_X P_Y‖ ≤ α < 1`,
and a random contrast `η` that is a.s. sub-Born (`‖η‖ ≤ B`, `k² √(R/2π) B < 1`), the closed-form
Papoulis–Gerchberg left inverse `K_SR` applied to the MEAN nonlinear 3D Helmholtz data recovers
`𝔼 η` up to the multiple-scattering bias `(1 - α)⁻¹ c / (1 - c B) · 𝔼 ‖η‖²`, `c = k² √(R/2π)`. -/
theorem helmholtz3D_randomMedium_mean_recovery (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ}
    (hnorm : ‖(spatialProj X hX).comp (spectralProj Y hY)‖ ≤ α) (hα : α < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (η : Ω → SupportedL2 X hX) (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B)
    (hcB : helmholtzNeumannConst k R * B < 1) (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ∃ K_SR : L2R 3 →L[ℂ] SupportedL2 X hX,
      ‖K_SR‖ ≤ (1 - α)⁻¹ ∧ (∀ e : SupportedL2 X hX, K_SR (S.firstBorn e) = e) ∧
      ‖K_SR (∫ ω, S.forwardMap (η ω) ∂P) - ∫ ω, η ω ∂P‖ ≤
        (1 - α)⁻¹ * (helmholtzNeumannConst k R / (1 - helmholtzNeumannConst k R * B) *
          ∫ ω, ‖η ω‖ ^ 2 ∂P) := by
  intro S
  obtain ⟨K_SR, hK, hleft, -⟩ := helmholtz3D_closedForm_of_contraction k θ hX hY hR hXsub hnorm hα
  obtain ⟨hGB, -, hc⟩ := helmholtz3D_subBorn_consts k θ hX hY hR hXsub hB.le hcB
  refine ⟨K_SR, hK, hleft, ?_⟩
  refine (randomMedium_mean_recovery S K_SR hleft hη hB hGB hbd).trans ?_
  have hI : 0 ≤ ∫ ω, ‖η ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  have hα' : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_le_mul hK (mul_le_mul_of_nonneg_right hc hI)
    (mul_nonneg (bornBiasConst_nonneg S hGB) hI) hα'

/-- With the empty frequency mask, the spectral projection onto `∅ᶜ` is the identity. -/
theorem spectralProj_compl_empty_apply (h : MeasurableSet (∅ᶜ : Set R3)) (f : L2R 3) :
    spectralProj (∅ᶜ : Set R3) h f = f := by
  have hP : spatialProj (∅ᶜ : Set R3) h (𝓕 f) = 𝓕 f := by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn (∅ᶜ : Set R3) h (𝓕 f)] with x hx
    rw [hx, Set.compl_empty, Set.indicator_univ]
  change 𝓕⁻ (spatialProj (∅ᶜ : Set R3) h (𝓕 f)) = f
  rw [hP]
  exact FourierPair.fourierInv_fourier_eq f

/-- Far-field test function `g_ξ(x) = 1_X(x) e^{2π i ⟨x, ξ⟩}`. -/
noncomputable def farFieldTestFun (X : Set R3) (ξ : R3) : R3 → ℂ :=
  X.indicator fun x => Complex.exp (↑(2 * Real.pi * ⟪x, ξ⟫) * Complex.I)

theorem memLp_farFieldTestFun {X : Set R3} (hX : MeasurableSet X) (hfin : volume X ≠ ⊤)
    (ξ : R3) : MemLp (farFieldTestFun X ξ) 2 volume := by
  unfold farFieldTestFun
  rw [memLp_indicator_iff_restrict hX.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict X) := isFiniteMeasure_restrict.mpr hfin
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

/-- The far-field test vector `g_ξ ∈ L²(ℝ³)`. -/
noncomputable def farFieldTest {X : Set R3} (hX : MeasurableSet X) (hfin : volume X ≠ ⊤)
    (ξ : R3) : L2R 3 :=
  (memLp_farFieldTestFun hX hfin ξ).toLp _

/-- `⟪g_ξ, f⟫ = 𝓕 f ξ` for every `f ∈ L²(ℝ³)` that vanishes a.e. off `X`. -/
theorem inner_farFieldTest {X : Set R3} (hX : MeasurableSet X) (hfin : volume X ≠ ⊤) (ξ : R3)
    (f : L2R 3) (hf : (f : R3 → ℂ) =ᵐ[volume] X.indicator (f : R3 → ℂ)) :
    inner ℂ (farFieldTest hX hfin ξ) f = 𝓕 (f : R3 → ℂ) ξ := by
  rw [MeasureTheory.L2.inner_def, Real.fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_farFieldTestFun hX hfin ξ).coeFn_toLp, hf] with x hg hfx
  rw [farFieldTest, hg, RCLike.inner_apply', Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply]
  by_cases hx : x ∈ X
  · rw [farFieldTestFun, Set.indicator_of_mem hx, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  · rw [hfx, Set.indicator_of_notMem hx]
    simp

theorem norm_farFieldTest_sq_le {X : Set R3} (hX : MeasurableSet X) (hfin : volume X ≠ ⊤)
    (ξ : R3) : ‖farFieldTest hX hfin ξ‖ ^ 2 ≤ (volume X).toReal := by
  have hb : eLpNorm (farFieldTestFun X ξ) 2 volume ≤
      (volume X) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 := by
    unfold farFieldTestFun
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
    have := eLpNorm_le_of_ae_bound (μ := volume.restrict X) (p := 2) (C := 1)
      (f := fun x : R3 => Complex.exp (↑(2 * Real.pi * ⟪x, ξ⟫) * Complex.I))
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    rwa [Measure.restrict_apply_univ] at this
  have hn : ‖farFieldTest hX hfin ξ‖ ≤ (volume X).toReal ^ (2⁻¹ : ℝ) := by
    rw [farFieldTest, Lp.norm_toLp]
    refine (ENNReal.toReal_mono (by simp [ENNReal.rpow_eq_top_iff, hfin]) hb).trans
      (le_of_eq ?_)
    simp [ENNReal.toReal_rpow]
  calc ‖farFieldTest hX hfin ξ‖ ^ 2 ≤ ((volume X).toReal ^ (2⁻¹ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = (volume X).toReal := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num

/-- The concrete 3D Helmholtz far-field amplitude
`A_∞(ω̂, θ; η) = ∫_X e^{-i k ⟨x, ω̂⟩} η(x) u_η(x) dx` of the nonlinear (all-orders) total field. -/
noncomputable def helmholtzFarField (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (e : SupportedL2 X hX) : ℂ :=
  ∫ x in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, ω⟫ : ℂ))) *
    (((e : L2R 3) : R3 → ℂ) x *
      ((helmholtz3DSystem k θ hX MeasurableSet.empty hR hXsub).totalField e) x)

/-- **Concrete 3D random-medium power spectrum.** With full far-field data (no frequency mask),
for any observation / incidence pair `(ω̂, θ)` and momentum transfer `ξ = (k / 2π) (ω̂ - θ)`,
the far-field intensity moment `𝔼 |A_∞(ω̂, θ; η)|²` equals the power spectrum `𝔼 |𝓕 η (ξ)|²` of
the random contrast up to `|X| (2 c' 𝔼‖η‖³ + c'² 𝔼‖η‖⁴)`, `c' = c / (1 - c B)`. -/
theorem helmholtz3D_randomMedium_powerSpectrum (k : ℝ) (θ ω₀ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (η : Ω → SupportedL2 X hX) (hη : AEStronglyMeasurable η P) {B : ℝ} (hB : 0 < B)
    (hcB : helmholtzNeumannConst k R * B < 1) (hbd : ∀ᵐ ω ∂P, ‖η ω‖ ≤ B) :
    |(∫ ω, ‖helmholtzFarField k θ ω₀ hX hR hXsub (η ω)‖ ^ 2 ∂P) -
        ∫ ω, ‖𝓕 (((η ω : SupportedL2 X hX) : L2R 3) : R3 → ℂ)
          ((k / (2 * Real.pi)) • (ω₀ - θ))‖ ^ 2 ∂P| ≤
      (volume X).toReal *
        (2 * (helmholtzNeumannConst k R / (1 - helmholtzNeumannConst k R * B)) *
            ∫ ω, ‖η ω‖ ^ 3 ∂P +
          (helmholtzNeumannConst k R / (1 - helmholtzNeumannConst k R * B)) ^ 2 *
            ∫ ω, ‖η ω‖ ^ 4 ∂P) := by
  set S := helmholtz3DSystem k θ hX MeasurableSet.empty hR hXsub with hS
  set ξ : R3 := (k / (2 * Real.pi)) • (ω₀ - θ)
  have hfin : volume X ≠ ⊤ :=
    ((measure_mono hXsub).trans_lt measure_closedBall_lt_top).ne
  set g := farFieldTest hX hfin ξ
  obtain ⟨hGB, hMu, hc⟩ :=
    helmholtz3D_subBorn_consts k θ hX MeasurableSet.empty hR hXsub hB.le hcB
  have hdata : ∀ e : SupportedL2 X hX,
      innerSL ℂ g (S.forwardMap e) = helmholtzFarField k θ ω₀ hX hR hXsub e := by
    intro e
    have hM : S.forwardMap e = scatteredSourceOp k θ hX e (S.totalField e) := by
      change helmholtzMaskedMeasBilin k θ hX MeasurableSet.empty e (S.totalField e) = _
      simp only [helmholtzMaskedMeasBilin, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, ContinuousLinearMap.comp_apply]
      exact spectralProj_compl_empty_apply _ _
    have hae := scatteredSourceOp_coeFn k θ hX e (S.totalField e)
    have hsupp : ((scatteredSourceOp k θ hX e (S.totalField e) : L2R 3) : R3 → ℂ) =ᵐ[volume]
        X.indicator ((scatteredSourceOp k θ hX e (S.totalField e) : L2R 3) : R3 → ℂ) := by
      filter_upwards [hae] with x hx
      by_cases hxX : x ∈ X
      · rw [Set.indicator_of_mem hxX]
      · rw [Set.indicator_of_notMem hxX, hx, scatteredSourceFun, Set.indicator_of_notMem hxX]
    rw [innerSL_apply_apply, hM, inner_farFieldTest hX hfin ξ _ hsupp, helmholtzFarField,
      ← helmholtzNonlinearFarField_eq_fourier k θ ω₀ e (S.totalField e), Real.fourier_eq,
      Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hborn : ∀ e : SupportedL2 X hX,
      innerSL ℂ g (S.firstBorn e) = 𝓕 (((e : SupportedL2 X hX) : L2R 3) : R3 → ℂ) ξ := by
    intro e
    have hK : S.firstBorn e = (e : L2R 3) := by
      rw [firstBorn_apply]
      change helmholtzMaskedMeasBilin k θ hX MeasurableSet.empty e (incidentPlaneWave k θ X) = _
      rw [helmholtzMaskedMeasBilin_incidentPlaneWave, spectralProj_compl_empty_apply]
    have hsupp : ((e : L2R 3) : R3 → ℂ) =ᵐ[volume] X.indicator ((e : L2R 3) : R3 → ℂ) := by
      have h1 := spatialProj_coeFn X hX (e : L2R 3)
      rw [spatialProj_apply_of_mem_supportedL2] at h1
      exact h1
    rw [innerSL_apply_apply, hK, inner_farFieldTest hX hfin ξ _ hsupp]
  have h := randomMedium_powerSpectrum_bias S (innerSL ℂ g) hη hB hGB hbd
  simp only [hdata, hborn, innerSL_apply_norm] at h
  refine h.trans ?_
  have hg := norm_farFieldTest_sq_le hX hfin ξ
  have hcB0 := bornBiasConst_nonneg S hGB
  have hI3 : 0 ≤ ∫ ω, ‖η ω‖ ^ 3 ∂P := integral_nonneg fun _ => by positivity
  have hI4 : 0 ≤ ∫ ω, ‖η ω‖ ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have e1 : 2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B * ∫ ω, ‖η ω‖ ^ 3 ∂P +
        bornBiasConst S B ^ 2 * ∫ ω, ‖η ω‖ ^ 4 ∂P ≤
      2 * (helmholtzNeumannConst k R / (1 - helmholtzNeumannConst k R * B)) *
          ∫ ω, ‖η ω‖ ^ 3 ∂P +
        (helmholtzNeumannConst k R / (1 - helmholtzNeumannConst k R * B)) ^ 2 *
          ∫ ω, ‖η ω‖ ^ 4 ∂P := by
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hI3)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcB0 hc 2) hI4)
    calc 2 * (‖S.M‖ * ‖S.u₀‖) * bornBiasConst S B ≤ 2 * 1 * bornBiasConst S B := by
          gcongr
      _ ≤ 2 * (helmholtzNeumannConst k R / (1 - helmholtzNeumannConst k R * B)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hc zero_le_two
  exact mul_le_mul hg e1 (add_nonneg (mul_nonneg (by positivity) hI3)
    (mul_nonneg (sq_nonneg _) hI4)) ENNReal.toReal_nonneg

/-- A contrast of any prescribed norm `B > 0` supported in `X` exists whenever `0 < |X| < ∞`. -/
theorem exists_supportedL2_norm_eq {X : Set R3} (hX : MeasurableSet X) (hfin : volume X ≠ ⊤)
    (hpos : volume X ≠ 0) {B : ℝ} (hB : 0 < B) : ∃ η₀ : SupportedL2 X hX, ‖η₀‖ = B := by
  set f : L2R 3 := indicatorConstLp 2 hX hfin (1 : ℂ) with hfdef
  have hf : f ∈ SupportedL2 X hX := by
    rw [mem_supportedL2_iff]
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX f,
      indicatorConstLp_coeFn (p := 2) (hs := hX) (hμs := hfin) (c := (1 : ℂ))] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hfdef, h2, Set.indicator_of_notMem hx]
  have hreal : 0 < volume.real X := ENNReal.toReal_pos hpos hfin
  have hfpos : 0 < ‖f‖ := by
    rw [hfdef, norm_indicatorConstLp' two_ne_zero hpos, norm_one, one_mul]
    positivity
  refine ⟨((B / ‖f‖ : ℝ) : ℂ) • ⟨f, hf⟩, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  change B / ‖f‖ * ‖f‖ = B
  exact div_mul_cancel₀ B hfpos.ne'

/-- **Witness (non-vacuity).** For every bounded scatterer of positive volume and every random
amplitude `s` with `|s| ≤ 1` a.s. on any probability space, the random medium `η = s • η₀` with
`‖η₀‖ = B = 1 / (2 (c + 1))` meets every hypothesis of the concrete theorems above (measurable,
a.s. sub-Born with `c B < 1`, `η₀ ≠ 0`), and its mean is `𝔼 η = (𝔼 s) • η₀`. -/
theorem helmholtz3D_randomMedium_witness (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hpos : volume X ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (s : Ω → ℂ)
    (hs : AEStronglyMeasurable s P) (hs1 : ∀ᵐ ω ∂P, ‖s ω‖ ≤ 1) :
    ∃ (B : ℝ) (η₀ : SupportedL2 X hX), 0 < B ∧ helmholtzNeumannConst k R * B < 1 ∧
      ‖η₀‖ = B ∧ η₀ ≠ 0 ∧ AEStronglyMeasurable (fun ω => s ω • η₀) P ∧
      (∀ᵐ ω ∂P, ‖s ω • η₀‖ ≤ B) ∧ ∫ ω, s ω • η₀ ∂P = (∫ ω, s ω ∂P) • η₀ := by
  have hfin : volume X ≠ ⊤ :=
    ((measure_mono hXsub).trans_lt measure_closedBall_lt_top).ne
  have hc := helmholtzNeumannConst_nonneg k R
  set B : ℝ := 1 / (2 * (helmholtzNeumannConst k R + 1)) with hBdef
  have hB : 0 < B := by positivity
  obtain ⟨η₀, hη₀⟩ := exists_supportedL2_norm_eq hX hfin hpos hB
  refine ⟨B, η₀, hB, ?_, hη₀, ?_, hs.smul_const η₀, ?_, integral_smul_const s η₀⟩
  · rw [hBdef, mul_one_div, div_lt_one (by positivity)]
    linarith
  · intro h; rw [h, norm_zero] at hη₀; exact hB.ne' hη₀.symm
  · filter_upwards [hs1] with ω h
    rw [norm_smul, hη₀]
    exact mul_le_of_le_one_left hB.le h

end Helmholtz3D

end MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D
