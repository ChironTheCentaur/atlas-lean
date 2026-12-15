/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-!
# Lossy (Attenuating) 3D Helmholtz Volume Scattering and Tomography

Track B, rung S2: the 3D Helmholtz scattering pipeline of Bridge 4 for a **complex wavenumber**
`k = k_r + i κ` with damping `κ > 0`, whose outgoing Green's function is
`G_k(z) = exp (i k_r ‖z‖ - κ ‖z‖) / (4 π ‖z‖)`.

## Main results

1. **Lossy Green's function (`lossyGreen3D`, `norm_lossyGreen3D`, `lossyGreen3D_eq_dampedGreen3D`,
   `lossyGreen3D_zero`):** `‖G_k(z)‖ = exp (-κ ‖z‖) / (4 π ‖z‖)`; `G_k` is `dampedGreen3D` at
   `α = κ - i k_r`, and reduces to `helmholtzGreen3D k_r` at `κ = 0`.
2. **Exact `L²` mass and strictly better volume-operator bound
   (`lintegral_eNorm_sq_lossyGreen3D_ball`, `lossyKernelSq_lt`, `norm_lossyVolumeBilin_le`,
   `lossyVolumeBound_lt`):** `∫⁻_{B(0,ρ)} ‖G_k‖ₑ² = (1 - e^{-2κρ}) / (8πκ)` exactly (polar
   coordinates), hence `‖V_{k,X}‖ ≤ |k|² √((1 - e^{-4κR}) / (8πκ))`, strictly below the lossless
   formula `|k|² √(R / (2π))` at the same `|k|` for every `κ, R > 0`.
3. **Exponential exterior decay (`norm_lossyVolumeRaw_exterior_le`):** for `‖x‖ > R` the
   scattered field is bounded by `|k|² e^{-κ(‖x‖-R)} / (4π(‖x‖-R)) · √(4πR³/3) · ‖η‖ ‖u‖`.
4. **Fundamental solution (`lossyGreen3D_distributional_fundamental_solution`,
   `lossy_helmholtz_green3D_away_zero`):** `∫ G_k (Δφ + k²φ) = -φ(0)` for every Schwartz `φ`
   (analytic continuation of `dampedGreenPairing`), and the classical PDE
   `Δ G_k(z) + k² G_k(z) = 0` for `z ≠ 0` (proved for every complex `k`,
   `cHelmholtz_green3D_away_zero`).
5. **Lossy Lippmann–Schwinger system and recovery (`lossyHelmholtz3DSystem`,
   `lossyHelmholtz3DSystem_firstBorn`, `lossyHelmholtz3D_inverseBorn_recovers`,
   `lossyHelmholtz3D_doublyTruncated_noisy_optimal_rate`):** incident wave `exp (i k ⟨x, θ⟩)`,
   demodulated masked data with exact first-Born map `P_{Yᶜ} η`, closed-form Inverse Born recovery
   and the optimal `O(δ)` doubly-truncated noisy rate under the damped threshold.

## Honest scope

* A lossy plane wave cannot have constant modulus (`|u₀| = e^{-κ⟨x,θ⟩}`), so `‖u₀‖_∞` and the
  demodulated measurement each cost `e^{κR}` on `X ⊆ closedBall 0 R`. The recovery threshold is
  therefore `|k|² √((1 - e^{-4κR})/(8πκ)) ‖η‖ < c · sharpDataRadius ((1 - α)⁻¹ e^{2κR})`: the
  volume-operator factor is strictly smaller than the lossless one, but the Inverse Born radius is
  NOT claimed to be larger in general.
* Not in this module: the classical exterior PDE for the lossy volume potential and the whole-space
  distributional PDE `(Δ + k²(1 + 1_X η)) u = 0` for the lossy total field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LossyHelmholtzTomography

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: The lossy Green's function and its exact `L²` mass on balls -/

section LossyGreen

/-- The lossy wavenumber `k = k_r + i κ`. -/
def lossyWavenumber (kr κ : ℝ) : ℂ :=
  (kr : ℂ) + (κ : ℂ) * Complex.I

theorem norm_sq_lossyWavenumber (kr κ : ℝ) :
    ‖lossyWavenumber kr κ‖ ^ 2 = kr ^ 2 + κ ^ 2 := by
  rw [lossyWavenumber, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem norm_lossyWavenumber_sq (kr κ : ℝ) :
    ‖lossyWavenumber kr κ ^ 2‖ = kr ^ 2 + κ ^ 2 := by
  rw [norm_pow, norm_sq_lossyWavenumber]

/-- **Lossy 3D outgoing Helmholtz Green's function**
`G_k(z) = exp (i k ‖z‖) / (4 π ‖z‖) = exp (i k_r ‖z‖ - κ ‖z‖) / (4 π ‖z‖)` for `k = k_r + i κ`
(totalized to `0` at `z = 0`). -/
def lossyGreen3D (kr κ : ℝ) (z : R3) : ℂ :=
  Complex.exp (Complex.I * lossyWavenumber kr κ * (‖z‖ : ℂ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)

/-- With zero damping the lossy Green's function is the lossless one. -/
theorem lossyGreen3D_zero (kr : ℝ) : lossyGreen3D kr 0 = helmholtzGreen3D kr := by
  ext z
  simp [lossyGreen3D, helmholtzGreen3D, lossyWavenumber]

/-- The lossy Green's function is the lossless one times the damping factor `exp (-κ ‖z‖)`. -/
theorem lossyGreen3D_eq_mul (kr κ : ℝ) (z : R3) :
    lossyGreen3D kr κ z = helmholtzGreen3D kr z * Real.exp (-κ * ‖z‖) := by
  unfold lossyGreen3D helmholtzGreen3D lossyWavenumber
  rw [Complex.ofReal_exp, div_mul_eq_mul_div, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The lossy Green's function is the complex-parameter damped Green's function
`dampedGreen3D α` at `α = κ - i k_r`. -/
theorem lossyGreen3D_eq_dampedGreen3D (kr κ : ℝ) :
    lossyGreen3D kr κ =
      HelmholtzPDERadiation.dampedGreen3D ((κ : ℂ) - Complex.I * (kr : ℂ)) := by
  ext z
  unfold lossyGreen3D HelmholtzPDERadiation.dampedGreen3D lossyWavenumber
  congr 2
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_lossyGreen3D (kr κ : ℝ) (z : R3) :
    ‖lossyGreen3D kr κ z‖ = Real.exp (-κ * ‖z‖) * (4 * Real.pi * ‖z‖)⁻¹ := by
  rw [lossyGreen3D_eq_mul, norm_mul, norm_helmholtzGreen3D, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]

theorem measurable_lossyGreen3D (kr κ : ℝ) : Measurable (lossyGreen3D kr κ) := by
  have h : lossyGreen3D kr κ =
      fun z => helmholtzGreen3D kr z * ((Real.exp (-κ * ‖z‖) : ℝ) : ℂ) := by
    ext z; exact lossyGreen3D_eq_mul kr κ z
  rw [h]
  exact (measurable_helmholtzGreen3D kr).mul
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm))).measurable

/-- Radial profile of `‖G_k‖²` truncated to radii `< ρ`. -/
def lossyRadialSq (κ ρ : ℝ) (r : ℝ) : ℝ :=
  (Iio ρ).indicator (fun r => Real.exp (-(2 * κ) * r) * ((4 * Real.pi * r)⁻¹) ^ 2) r

theorem lossyRadialSq_nonneg (κ ρ r : ℝ) : 0 ≤ lossyRadialSq κ ρ r := by
  unfold lossyRadialSq
  exact Set.indicator_nonneg (fun r _ => by positivity) r

theorem eNorm_sq_lossyGreen3D_indicator (kr κ ρ : ℝ) (z : R3) :
    (ball (0 : R3) ρ).indicator (fun z => ‖lossyGreen3D kr κ z‖ₑ ^ 2) z =
      ENNReal.ofReal (lossyRadialSq κ ρ ‖z‖) := by
  unfold lossyRadialSq
  by_cases hz : z ∈ ball (0 : R3) ρ
  · have hz' : ‖z‖ ∈ Iio ρ := by simpa [mem_ball, dist_zero_right] using hz
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', ← ofReal_norm, norm_lossyGreen3D,
      ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  · have hz' : ‖z‖ ∉ Iio ρ := by simpa [mem_ball, dist_zero_right] using hz
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', ENNReal.ofReal_zero]

theorem radial_lossyRadialSq_eqOn (κ ρ : ℝ) :
    EqOn (fun y : ℝ => y ^ 2 * lossyRadialSq κ ρ y)
      ((Iio ρ).indicator fun y => (16 * Real.pi ^ 2)⁻¹ * Real.exp (-(2 * κ) * y)) (Ioi 0) := by
  intro y hy
  have hy0 : y ≠ 0 := (ne_of_gt hy)
  unfold lossyRadialSq
  by_cases hyρ : y ∈ Iio ρ
  · simp only [Set.indicator_of_mem hyρ]
    field_simp
    ring
  · simp [Set.indicator_of_notMem hyρ]

theorem integrableOn_radial_lossy (κ ρ : ℝ) :
    IntegrableOn ((Iio ρ).indicator fun y => (16 * Real.pi ^ 2)⁻¹ * Real.exp (-(2 * κ) * y))
      (Ioi 0) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio]
  have hcont : Continuous fun y : ℝ => (16 * Real.pi ^ 2)⁻¹ * Real.exp (-(2 * κ) * y) := by
    fun_prop
  exact (hcont.integrableOn_Icc (a := 0) (b := ρ)).mono_set
    (fun y hy => ⟨hy.2.le, hy.1.le⟩)

theorem integral_radial_lossy {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∫ y in Ioi (0 : ℝ), (Iio ρ).indicator
        (fun y => (16 * Real.pi ^ 2)⁻¹ * Real.exp (-(2 * κ) * y)) y =
      (16 * Real.pi ^ 2)⁻¹ * ((1 - Real.exp (-(2 * κ) * ρ)) / (2 * κ)) := by
  rw [setIntegral_indicator measurableSet_Iio]
  have hset : Ioi (0 : ℝ) ∩ Iio ρ = Ioo 0 ρ := rfl
  rw [hset, integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hρ.le,
    intervalIntegral.integral_const_mul]
  congr 1
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) ρ,
      HasDerivAt (fun y : ℝ => -Real.exp (-(2 * κ) * y) / (2 * κ))
        (Real.exp (-(2 * κ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(2 * κ) * y) (-(2 * κ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 * κ))
    have h2 := (h1.exp.neg).div_const (2 * κ)
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(2 * κ) * y)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- **Exact `L²` mass of the lossy Green's kernel on `B(0, ρ)` (`κ, ρ > 0`):**
`∫⁻ z in ball 0 ρ, ‖G_k(z)‖ₑ ^ 2 = ENNReal.ofReal ((1 - exp (-2 κ ρ)) / (8 π κ))`. -/
theorem lintegral_eNorm_sq_lossyGreen3D_ball (kr : ℝ) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∫⁻ z in ball (0 : R3) ρ, ‖lossyGreen3D kr κ z‖ₑ ^ 2 =
      ENNReal.ofReal ((1 - Real.exp (-(2 * κ) * ρ)) / (8 * Real.pi * κ)) := by
  rw [← lintegral_indicator measurableSet_ball]
  simp_rw [eNorm_sq_lossyGreen3D_indicator]
  have hint : Integrable (fun z : R3 => lossyRadialSq κ ρ ‖z‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure R3), finrank_euclideanSpace_fin]
    refine (integrableOn_radial_lossy κ ρ).congr_fun ?_ measurableSet_Ioi
    intro y hy
    simp only [smul_eq_mul, show (3 : ℕ) - 1 = 2 from rfl]
    exact (radial_lossyRadialSq_eqOn κ ρ hy).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => lossyRadialSq_nonneg κ ρ ‖z‖)]
  congr 1
  rw [integral_fun_norm_addHaar (volume : Measure R3), finrank_euclideanSpace_fin]
  have hball : (volume : Measure R3).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, volume_ball_R3 0 zero_le_one, ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hball]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • lossyRadialSq κ ρ y =
      ∫ y in Ioi (0 : ℝ), (Iio ρ).indicator
        (fun y => (16 * Real.pi ^ 2)⁻¹ * Real.exp (-(2 * κ) * y)) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [smul_eq_mul, show (3 : ℕ) - 1 = 2 from rfl]
    exact radial_lossyRadialSq_eqOn κ ρ hy
  rw [hrad, integral_radial_lossy hκ hρ, nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring

end LossyGreen

/-! ### Section 2: Scatterer-domain kernel bound, strictly below the lossless one -/

section KernelBound

/-- The lossy scatterer-domain kernel constant `(1 - exp (-4 κ R)) / (8 π κ)`. -/
def lossyKernelSq (R κ : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * κ) * (2 * R))) / (8 * Real.pi * κ)

theorem lossyKernelSq_pos {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) : 0 < lossyKernelSq R κ := by
  unfold lossyKernelSq
  have h : Real.exp (-(2 * κ) * (2 * R)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have : 0 < 1 - Real.exp (-(2 * κ) * (2 * R)) := by linarith
  positivity

/-- **Strict improvement over the lossless kernel constant:** for `κ, R > 0`,
`(1 - exp (-4 κ R)) / (8 π κ) < R / (2 π)`. -/
theorem lossyKernelSq_lt {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) :
    lossyKernelSq R κ < R / (2 * Real.pi) := by
  unfold lossyKernelSq
  have hx : -(2 * κ) * (2 * R) ≠ 0 := by nlinarith
  have hexp := Real.add_one_lt_exp hx
  have hnum : 1 - Real.exp (-(2 * κ) * (2 * R)) < 4 * κ * R := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpi := Real.pi_pos
  nlinarith [mul_lt_mul_of_pos_right hnum (by positivity : (0 : ℝ) < 2 * Real.pi)]

theorem lintegral_eNorm_sq_lossyGreen3D_closedBall (kr : ℝ) {κ ρ : ℝ} (hκ : 0 < κ)
    (hρ : 0 < ρ) :
    ∫⁻ z in closedBall (0 : R3) ρ, ‖lossyGreen3D kr κ z‖ₑ ^ 2 =
      ENNReal.ofReal ((1 - Real.exp (-(2 * κ) * ρ)) / (8 * Real.pi * κ)) := by
  have hdiff : volume (closedBall (0 : R3) ρ \ ball (0 : R3) ρ) = 0 := by
    rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
  have hae : (closedBall (0 : R3) ρ : Set R3) =ᵐ[volume] ball (0 : R3) ρ := by
    rw [ae_eq_set]
    exact ⟨hdiff, by rw [Set.sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]⟩
  rw [Measure.restrict_congr_set hae]
  exact lintegral_eNorm_sq_lossyGreen3D_ball kr hκ hρ

/-- **Lossy scatterer-domain kernel bound:** for every `x ∈ X ⊆ closedBall 0 R`,
`∫⁻ y in X, ‖G_k(x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal ((1 - exp (-4 κ R)) / (8 π κ))`. -/
theorem lintegral_eNorm_sq_lossyGreen3D_sub_le (kr : ℝ) {κ : ℝ} (hκ : 0 < κ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {x : R3}
    (hx : x ∈ X) :
    ∫⁻ y in X, ‖lossyGreen3D kr κ (x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (lossyKernelSq R κ) := by
  have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hx
  calc ∫⁻ y in X, ‖lossyGreen3D kr κ (x - y)‖ₑ ^ 2
      = ∫⁻ y : R3, X.indicator (fun y => ‖lossyGreen3D kr κ (x - y)‖ₑ ^ 2) y :=
        (lintegral_indicator hX _).symm
    _ ≤ ∫⁻ y : R3, (closedBall (0 : R3) (2 * R)).indicator
          (fun z => ‖lossyGreen3D kr κ z‖ₑ ^ 2) (x - y) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ X
        · have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hy
          have hxy : x - y ∈ closedBall (0 : R3) (2 * R) := by
            rw [mem_closedBall, dist_zero_right]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ R + R := add_le_add hxR hyR
              _ = 2 * R := by ring
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        · rw [Set.indicator_of_notMem hy]
          exact bot_le
    _ = ∫⁻ z : R3, (closedBall (0 : R3) (2 * R)).indicator
          (fun z => ‖lossyGreen3D kr κ z‖ₑ ^ 2) z :=
        ((volume : Measure R3).measurePreserving_sub_left x).lintegral_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding _
    _ = ∫⁻ z in closedBall (0 : R3) (2 * R), ‖lossyGreen3D kr κ z‖ₑ ^ 2 :=
        lintegral_indicator measurableSet_closedBall _
    _ = ENNReal.ofReal (lossyKernelSq R κ) :=
        lintegral_eNorm_sq_lossyGreen3D_closedBall kr hκ (by positivity)

/-- Generic Cauchy–Schwarz step: a measurable kernel `K` with `∫⁻_X ‖K‖ₑ² ≤ B` pairs with
`η u` (`η ∈ L²_X`, `u ∈ L^∞(X)`) integrably, with `‖∫_X K η u‖ ≤ √B ‖η‖ ‖u‖`. -/
theorem integrable_kernel_mul_of_lintegral_le {K : R3 → ℂ} (hK : Measurable K) {X : Set R3}
    {hX : MeasurableSet X} {B : ℝ} (hB : 0 ≤ B)
    (hKB : ∫⁻ y in X, ‖K y‖ₑ ^ 2 ≤ ENNReal.ofReal B)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (fun y : R3 => K y * ((η : L2R 3) y * u y)) ((volume : Measure R3).restrict X) ∧
    ‖∫ y in X, K y * ((η : L2R 3) y * u y)‖ ≤ Real.sqrt B * ‖η‖ * ‖u‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hprod_mble : AEStronglyMeasurable (fun y : R3 => K y * ((η : L2R 3) y * u y)) μX :=
    hK.aestronglyMeasurable.mul hηu_mble
  have hHolder : ∫⁻ y, ‖K y * ((η : L2R 3) y * u y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt B * ‖η‖ * ‖u‖) := by
    have hmul_eq : (fun y : R3 => ‖K y * ((η : L2R 3) y * u y)‖ₑ) =
        (fun y : R3 => ‖K y‖ₑ) * (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ) := by
      ext y; simp
    rw [hmul_eq]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hK.eNorm.aemeasurable hηu_mble.eNorm
    have hK_sq : (∫⁻ y, ‖K y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt B) := by
      have hr2 : (fun y : R3 => ‖K y‖ₑ ^ (2 : ℝ)) = fun y : R3 => ‖K y‖ₑ ^ (2 : ℕ) := by
        ext y; exact ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖K y‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal B) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hKB (by norm_num)
        _ = ENNReal.ofReal (B ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg hB (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt B) := by rw [Real.sqrt_eq_rpow]
    have hηu_sq := lintegral_eNorm_sq_mul_le η u
    calc ∫⁻ y, ((fun y => ‖K y‖ₑ) * (fun y => ‖(η : L2R 3) y * u y‖ₑ)) y ∂μX
        ≤ (∫⁻ y, ‖K y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt B) * (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' hK_sq hηu_sq
      _ = ENNReal.ofReal (Real.sqrt B * ‖η‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  have hint : Integrable (fun y : R3 => K y * ((η : L2R 3) y * u y)) μX :=
    ⟨hprod_mble, lt_of_le_of_lt hHolder ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  calc ‖∫ y in X, K y * ((η : L2R 3) y * u y)‖
      ≤ ∫ y in X, ‖K y * ((η : L2R 3) y * u y)‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ y, ‖K y * ((η : L2R 3) y * u y)‖ₑ ∂μX).toReal :=
        integral_norm_eq_lintegral_eNorm hprod_mble
    _ ≤ (ENNReal.ofReal (Real.sqrt B * ‖η‖ * ‖u‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
    _ = Real.sqrt B * ‖η‖ * ‖u‖ := ENNReal.toReal_ofReal (by positivity)

end KernelBound

/-! ### Section 3: The damped volume-integral operator -/

section LossyVolumeOperator

variable (kr : ℝ) {κ : ℝ} (hκ : 0 < κ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
  (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)

/-- Pointwise lossy volume potential `x ↦ k² ∫_{y ∈ X} G_k(x - y) η(y) u(y) dy`,
`k = k_r + i κ`. -/
def lossyVolumeRaw (kr κ : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) : ℂ :=
  lossyWavenumber kr κ ^ 2 * ∫ y in X, lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y)

include hκ hR hXsub in
theorem integrable_lossyGreen_mul (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    Integrable (fun y : R3 => lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) ∧
    ‖∫ y in X, lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y)‖ ≤
      Real.sqrt (lossyKernelSq R κ) * ‖η‖ * ‖u‖ :=
  integrable_kernel_mul_of_lintegral_le
    ((measurable_lossyGreen3D kr κ).comp (measurable_const.sub measurable_id))
    (lossyKernelSq_pos hR hκ).le
    (lintegral_eNorm_sq_lossyGreen3D_sub_le kr hκ hX hR hXsub hx) η u

include hκ hR hXsub in
theorem lossyVolumeRaw_norm_le (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    ‖lossyVolumeRaw kr κ η u x‖ ≤
      (kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ) * ‖η‖ * ‖u‖ := by
  unfold lossyVolumeRaw
  rw [norm_mul, norm_lossyWavenumber_sq]
  have hbd := (integrable_lossyGreen_mul kr hκ hX hR hXsub η u hx).2
  calc (kr ^ 2 + κ ^ 2) * ‖∫ y in X, lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y)‖
      ≤ (kr ^ 2 + κ ^ 2) * (Real.sqrt (lossyKernelSq R κ) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = _ := by ring

theorem aestronglyMeasurable_lossyVolumeRaw (η : SupportedL2 X hX) (u : LInfR3 X) :
    AEStronglyMeasurable (lossyVolumeRaw kr κ η u) ((volume : Measure R3).restrict X) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_prod : Measurable (fun p : R3 × R3 => lossyGreen3D kr κ (p.1 - p.2)) :=
    (measurable_lossyGreen3D kr κ).comp (measurable_fst.sub measurable_snd)
  have hηu_prod : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u p.2)
      (μX.prod μX) :=
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
  have hint_mble : AEStronglyMeasurable
      (fun x : R3 => ∫ y, lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y) ∂μX) μX :=
    (hG_prod.aestronglyMeasurable.mul hηu_prod).integral_prod_right'
  exact aestronglyMeasurable_const.mul hint_mble

include hκ hR hXsub in
theorem memLp_lossyVolumeRaw (η : SupportedL2 X hX) (u : LInfR3 X) :
    MemLp (lossyVolumeRaw kr κ η u) ∞ ((volume : Measure R3).restrict X) := by
  have hmeas := aestronglyMeasurable_lossyVolumeRaw kr (κ := κ) hX η u
  have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖lossyVolumeRaw kr κ η u x‖ ≤
      (kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ) * ‖η‖ * ‖u‖ := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact lossyVolumeRaw_norm_le kr hκ hX hR hXsub η u hx
  have hle : eLpNorm (lossyVolumeRaw kr κ η u) ∞ ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal ((kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ) * ‖η‖ * ‖u‖) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- **Lossy 3D volume-integral operator `V_{k, X}(η) : L^∞(X) →L[ℂ] L^∞(X)`**. -/
def lossyVolumeOp (η : SupportedL2 X hX) : LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        (memLp_lossyVolumeRaw kr hκ hX hR hXsub η u).toLp (lossyVolumeRaw kr κ η u)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_lossyVolumeRaw kr hκ hX hR hXsub η (u + v)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_lossyVolumeRaw kr hκ hX hR hXsub η u).toLp (lossyVolumeRaw kr κ η u))
            ((memLp_lossyVolumeRaw kr hκ hX hR hXsub η v).toLp (lossyVolumeRaw kr κ η v)),
          (memLp_lossyVolumeRaw kr hκ hX hR hXsub η u).coeFn_toLp,
          (memLp_lossyVolumeRaw kr hκ hX hR hXsub η v).coeFn_toLp,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold lossyVolumeRaw
        have hcongr : (fun y : R3 => lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * (u + v) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 =>
              lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y) +
              lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * v y) := by
          filter_upwards [Lp.coeFn_add u v] with y hy
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_lossyGreen_mul kr hκ hX hR hXsub η u hx).1
            (integrable_lossyGreen_mul kr hκ hX hR hXsub η v hx).1, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_lossyVolumeRaw kr hκ hX hR hXsub η (c • u)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_lossyVolumeRaw kr hκ hX hR hXsub η u).toLp (lossyVolumeRaw kr κ η u)),
          (memLp_lossyVolumeRaw kr hκ hX hR hXsub η u).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold lossyVolumeRaw
        have hcongr : (fun y : R3 => lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * (c • u) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y)) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    ((kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ) * ‖η‖)
    fun u => by
      change ‖(memLp_lossyVolumeRaw kr hκ hX hR hXsub η u).toLp (lossyVolumeRaw kr κ η u)‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_exponent_top (aestronglyMeasurable_lossyVolumeRaw kr hX η u)]
      have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖lossyVolumeRaw kr κ η u x‖ ≤
          (kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ) * ‖η‖ * ‖u‖ := by
        filter_upwards [ae_restrict_mem hX] with x hx
        exact lossyVolumeRaw_norm_le kr hκ hX hR hXsub η u hx
      have hle := eLpNormEssSup_le_of_ae_bound hae
      calc (eLpNormEssSup (lossyVolumeRaw kr κ η u) ((volume : Measure R3).restrict X)).toReal
          ≤ (ENNReal.ofReal ((kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ) * ‖η‖ *
              ‖u‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = (kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ) * ‖η‖ * ‖u‖ :=
            ENNReal.toReal_ofReal (by positivity)

theorem lossyVolumeOp_coeFn (η : SupportedL2 X hX) (u : LInfR3 X) :
    (lossyVolumeOp kr hκ hX hR hXsub η u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      lossyVolumeRaw kr κ η u := by
  simp only [lossyVolumeOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_lossyVolumeRaw kr hκ hX hR hXsub η u).coeFn_toLp

theorem norm_lossyVolumeOp_le (η : SupportedL2 X hX) :
    ‖lossyVolumeOp kr hκ hX hR hXsub η‖ ≤
      (kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ) * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Lossy bilinear multiple-scattering propagator**
`(η, u) ↦ (x ↦ k² ∫_{y ∈ X} G_k(x - y) η(y) u(y) dy)`, `k = k_r + i κ`. -/
def lossyVolumeBilin : SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := lossyVolumeOp kr hκ hX hR hXsub
      map_add' := fun η₁ η₂ => by
        ext1 u
        apply Lp.ext
        rw [add_apply]
        filter_upwards [lossyVolumeOp_coeFn kr hκ hX hR hXsub (η₁ + η₂) u,
          Lp.coeFn_add (lossyVolumeOp kr hκ hX hR hXsub η₁ u)
            (lossyVolumeOp kr hκ hX hR hXsub η₂ u),
          lossyVolumeOp_coeFn kr hκ hX hR hXsub η₁ u,
          lossyVolumeOp_coeFn kr hκ hX hR hXsub η₂ u,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold lossyVolumeRaw
        have hcongr : (fun y : R3 =>
              lossyGreen3D kr κ (x - y) * (((η₁ + η₂ : SupportedL2 X hX) : L2R 3) y * u y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 =>
              lossyGreen3D kr κ (x - y) * ((η₁ : L2R 3) y * u y) +
              lossyGreen3D kr κ (x - y) * ((η₂ : L2R 3) y * u y) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (η₁ : L2R 3) (η₂ : L2R 3))] with y hy
          change lossyGreen3D kr κ (x - y) * (((η₁ : L2R 3) + (η₂ : L2R 3)) y * u y) = _
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_lossyGreen_mul kr hκ hX hR hXsub η₁ u hx).1
            (integrable_lossyGreen_mul kr hκ hX hR hXsub η₂ u hx).1, mul_add]
      map_smul' := fun c η => by
        ext1 u
        apply Lp.ext
        simp only [RingHom.id_apply, smul_apply]
        filter_upwards [lossyVolumeOp_coeFn kr hκ hX hR hXsub (c • η) u,
          Lp.coeFn_smul c (lossyVolumeOp kr hκ hX hR hXsub η u),
          lossyVolumeOp_coeFn kr hκ hX hR hXsub η u] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold lossyVolumeRaw
        have hcongr : (fun y : R3 =>
              lossyGreen3D kr κ (x - y) * (((c • η : SupportedL2 X hX) : L2R 3) y * u y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y)) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η : L2R 3))] with y hy
          change lossyGreen3D kr κ (x - y) * ((c • (η : L2R 3)) y * u y) = _
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    ((kr ^ 2 + κ ^ 2) * Real.sqrt (lossyKernelSq R κ))
    fun η => norm_lossyVolumeOp_le kr hκ hX hR hXsub η

theorem lossyVolumeBilin_apply (η : SupportedL2 X hX) :
    lossyVolumeBilin kr hκ hX hR hXsub η = lossyVolumeOp kr hκ hX hR hXsub η := by
  simp only [lossyVolumeBilin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- **Damped volume-operator bound:**
`‖V_{k, X}‖ ≤ |k|² √((1 - exp (-4 κ R)) / (8 π κ))`. -/
theorem norm_lossyVolumeBilin_le :
    ‖lossyVolumeBilin kr hκ hX hR hXsub‖ ≤
      ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (lossyKernelSq R κ) := by
  rw [norm_sq_lossyWavenumber]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

include hκ hR in
/-- **The damped bound is strictly better than the lossless formula at the same `|k|`:**
`|k|² √((1 - exp (-4 κ R)) / (8 π κ)) < |k|² √(R / (2 π))` for every `κ, R > 0`. -/
theorem lossyVolumeBound_lt :
    ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (lossyKernelSq R κ) <
      ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (R / (2 * Real.pi)) := by
  rw [norm_sq_lossyWavenumber]
  have hk : 0 < kr ^ 2 + κ ^ 2 := by positivity
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (lossyKernelSq_pos hR hκ).le (lossyKernelSq_lt hR hκ)) hk

end LossyVolumeOperator

/-! ### Section 4: Exponential exterior decay of the scattered field -/

section ExteriorDecay

theorem norm_lossyGreen3D_le_of_le {kr κ : ℝ} (hκ : 0 ≤ κ) {d : ℝ} (hd : 0 < d) {z : R3}
    (hz : d ≤ ‖z‖) :
    ‖lossyGreen3D kr κ z‖ ≤ Real.exp (-κ * d) * (4 * Real.pi * d)⁻¹ := by
  rw [norm_lossyGreen3D]
  have hz0 : 0 < ‖z‖ := hd.trans_le hz
  exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith))
    (inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])) (by positivity) (by positivity)

/-- **Exponential exterior decay of the lossy scattered field:** for `X ⊆ closedBall 0 R` and
every observation point `‖x‖ > R`,
`‖k² ∫_X G_k(x - y) η(y) u(y) dy‖ ≤
   |k|² · exp (-κ (‖x‖ - R)) / (4 π (‖x‖ - R)) · √(4 π R³ / 3) · ‖η‖ ‖u‖`. -/
theorem norm_lossyVolumeRaw_exterior_le (kr : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : R < ‖x‖) :
    ‖lossyVolumeRaw kr κ η u x‖ ≤
      ‖lossyWavenumber kr κ‖ ^ 2 *
        (Real.exp (-κ * (‖x‖ - R)) * (4 * Real.pi * (‖x‖ - R))⁻¹) *
        Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖ * ‖u‖ := by
  set d := ‖x‖ - R with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  set c := Real.exp (-κ * d) * (4 * Real.pi * d)⁻¹ with hc_def
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ y ∈ X, ‖lossyGreen3D kr κ (x - y)‖ ≤ c := fun y hy => by
    apply norm_lossyGreen3D_le_of_le hκ hd
    have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hy
    have := norm_sub_norm_le x y
    linarith
  have hKB : ∫⁻ y in X, ‖lossyGreen3D kr κ (x - y)‖ₑ ^ 2 ≤
      ENNReal.ofReal (c ^ 2 * (4 * Real.pi / 3 * R ^ 3)) := by
    calc ∫⁻ y in X, ‖lossyGreen3D kr κ (x - y)‖ₑ ^ 2
        ≤ ∫⁻ _ in X, ENNReal.ofReal (c ^ 2) := by
          refine setLIntegral_mono measurable_const fun y hy => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hpt y hy) 2)
      _ = ENNReal.ofReal (c ^ 2) * volume X := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (c ^ 2) * volume (closedBall (0 : R3) R) := by gcongr
      _ = ENNReal.ofReal (c ^ 2 * (4 * Real.pi / 3 * R ^ 3)) := by
          rw [volume_closedBall_R3 0 hR.le, ← ENNReal.ofReal_mul (by positivity)]
  have hbd := (integrable_kernel_mul_of_lintegral_le
    ((measurable_lossyGreen3D kr κ).comp (measurable_const.sub measurable_id))
    (by positivity) hKB η u).2
  unfold lossyVolumeRaw
  rw [norm_mul, norm_pow]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc] at hbd
  calc ‖lossyWavenumber kr κ‖ ^ 2 *
        ‖∫ y in X, lossyGreen3D kr κ (x - y) * ((η : L2R 3) y * u y)‖
      ≤ ‖lossyWavenumber kr κ‖ ^ 2 *
          (c * Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = _ := by ring

end ExteriorDecay

/-! ### Section 5: Distributional fundamental solution `(Δ + k²) G_k = -δ₀` for `κ > 0` -/

section LossyFundamentalSolution

open scoped SchwartzMap Laplacian

/-- **Literal distributional lossy 3D Helmholtz fundamental solution:** for `k = k_r + i κ`,
`κ > 0`, and every Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`,
`∫_{ℝ³} G_k(z) (Δ φ(z) + k² φ(z)) dz = -φ(0)`. -/
theorem lossyGreen3D_distributional_fundamental_solution (kr : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (φ : 𝓢(R3, ℂ)) :
    ∫ z : R3, lossyGreen3D kr κ z * (Δ φ z + lossyWavenumber kr κ ^ 2 * φ z) = -φ 0 := by
  have hα : 0 < ((κ : ℂ) - Complex.I * (kr : ℂ)).re := by simpa using hκ
  have h := HelmholtzPDERadiation.dampedGreenPairing_eq_neg_eval_zero φ hα
  rw [← h, HelmholtzPDERadiation.dampedGreenPairing, lossyGreen3D_eq_dampedGreen3D]
  congr 1
  ext z
  congr 1
  unfold lossyWavenumber
  ring_nf
  rw [Complex.I_sq]
  ring

end LossyFundamentalSolution

/-! ### Section 6: Lossy plane-wave illumination, Lippmann–Schwinger system & recovery -/

section LossySystem

open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-- Lossy incident plane wave `x ↦ exp (i k ⟨x, θ⟩)`, `k = k_r + i κ`. It solves
`(Δ + k²) u₀ = 0` for unit `θ`, and `|u₀(x)| = exp (-κ ⟨x, θ⟩)`. -/
def lossyPlaneWaveFun (kr κ : ℝ) (θ : R3) (x : R3) : ℂ :=
  Complex.exp (Complex.I * lossyWavenumber kr κ * (⟪x, θ⟫ : ℂ))

/-- Demodulation weight `x ↦ exp (κ ⟨x, θ⟩)` undoing the attenuation of the incident wave. -/
def lossyDemodFun (κ : ℝ) (θ : R3) (x : R3) : ℂ :=
  ((Real.exp (κ * ⟪x, θ⟫) : ℝ) : ℂ)

theorem norm_lossyPlaneWaveFun (kr κ : ℝ) (θ x : R3) :
    ‖lossyPlaneWaveFun kr κ θ x‖ = Real.exp (-κ * ⟪x, θ⟫) := by
  unfold lossyPlaneWaveFun lossyWavenumber
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_lossyDemodFun (κ : ℝ) (θ x : R3) :
    ‖lossyDemodFun κ θ x‖ = Real.exp (κ * ⟪x, θ⟫) := by
  rw [lossyDemodFun, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem lossyDemodFun_mul_lossyPlaneWaveFun (kr κ : ℝ) (θ x : R3) :
    lossyDemodFun κ θ x * lossyPlaneWaveFun kr κ θ x = planeWaveFun kr θ x := by
  unfold lossyDemodFun lossyPlaneWaveFun planeWaveFun lossyWavenumber
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem abs_inner_le_of_mem {R : ℝ} {X : Set R3} (hXsub : X ⊆ closedBall (0 : R3) R)
    (θ : R3) {x : R3} (hx : x ∈ X) : |⟪x, θ⟫| ≤ R * ‖θ‖ := by
  have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hx
  exact (abs_real_inner_le_norm x θ).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg θ))

theorem norm_lossyPlaneWaveFun_le {kr κ : ℝ} (hκ : 0 ≤ κ) {R : ℝ} {X : Set R3}
    (hXsub : X ⊆ closedBall (0 : R3) R) (θ : R3) {x : R3} (hx : x ∈ X) :
    ‖lossyPlaneWaveFun kr κ θ x‖ ≤ Real.exp (κ * (R * ‖θ‖)) := by
  rw [norm_lossyPlaneWaveFun]
  have h := abs_inner_le_of_mem hXsub θ hx
  exact Real.exp_le_exp.2 (by nlinarith [neg_abs_le ⟪x, θ⟫])

theorem norm_lossyDemodFun_le {κ : ℝ} (hκ : 0 ≤ κ) {R : ℝ} {X : Set R3}
    (hXsub : X ⊆ closedBall (0 : R3) R) (θ : R3) {x : R3} (hx : x ∈ X) :
    ‖lossyDemodFun κ θ x‖ ≤ Real.exp (κ * (R * ‖θ‖)) := by
  rw [norm_lossyDemodFun]
  have h := abs_inner_le_of_mem hXsub θ hx
  exact Real.exp_le_exp.2 (by nlinarith [le_abs_self ⟪x, θ⟫])

theorem continuous_lossyPlaneWaveFun (kr κ : ℝ) (θ : R3) :
    Continuous (lossyPlaneWaveFun kr κ θ) := by
  unfold lossyPlaneWaveFun
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))

theorem continuous_lossyDemodFun (κ : ℝ) (θ : R3) : Continuous (lossyDemodFun κ θ) := by
  unfold lossyDemodFun
  exact Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.inner continuous_const)))

variable (kr : ℝ) {κ : ℝ} (hκ : 0 < κ) (θ : R3) {X Y : Set R3} (hX : MeasurableSet X)
  (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)

include hκ hXsub hX in
theorem memLp_lossyPlaneWaveFun :
    MemLp (lossyPlaneWaveFun kr κ θ) ∞ ((volume : Measure R3).restrict X) := by
  have hmeas : AEStronglyMeasurable (lossyPlaneWaveFun kr κ θ)
      ((volume : Measure R3).restrict X) :=
    (continuous_lossyPlaneWaveFun kr κ θ).aestronglyMeasurable
  rw [MemLp, eLpNorm_exponent_top hmeas]
  refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (C := Real.exp (κ * (R * ‖θ‖))) ?_)
    ENNReal.ofReal_lt_top
  filter_upwards [ae_restrict_mem hX] with x hx
  exact norm_lossyPlaneWaveFun_le hκ.le hXsub θ hx

/-- **Lossy incident plane wave** in `L^∞(X)`, with `‖u₀‖_∞ ≤ exp (κ R ‖θ‖)`. -/
def lossyIncidentWave : LInfR3 X :=
  (memLp_lossyPlaneWaveFun kr hκ θ hX hXsub).toLp (lossyPlaneWaveFun kr κ θ)

theorem lossyIncidentWave_coeFn :
    (lossyIncidentWave kr hκ θ hX hXsub : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      lossyPlaneWaveFun kr κ θ :=
  (memLp_lossyPlaneWaveFun kr hκ θ hX hXsub).coeFn_toLp

theorem norm_lossyIncidentWave_le :
    ‖lossyIncidentWave kr hκ θ hX hXsub‖ ≤ Real.exp (κ * (R * ‖θ‖)) := by
  rw [lossyIncidentWave, Lp.norm_toLp,
    eLpNorm_exponent_top (continuous_lossyPlaneWaveFun kr κ θ).aestronglyMeasurable]
  have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖lossyPlaneWaveFun kr κ θ x‖ ≤ Real.exp (κ * (R * ‖θ‖)) := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact norm_lossyPlaneWaveFun_le hκ.le hXsub θ hx
  have hle := eLpNormEssSup_le_of_ae_bound hae
  calc (eLpNormEssSup (lossyPlaneWaveFun kr κ θ) ((volume : Measure R3).restrict X)).toReal
      ≤ (ENNReal.ofReal (Real.exp (κ * (R * ‖θ‖)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = Real.exp (κ * (R * ‖θ‖)) := ENNReal.toReal_ofReal (Real.exp_pos _).le

include hκ hXsub hX in
theorem memLp_lossyDemod_mul (u : LInfR3 X) :
    MemLp (fun x => lossyDemodFun κ θ x * u x) ∞ ((volume : Measure R3).restrict X) := by
  refine (Lp.memLp u).of_le_mul (c := Real.exp (κ * (R * ‖θ‖)))
    ((continuous_lossyDemodFun κ θ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_restrict_mem hX] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_lossyDemodFun_le hκ.le hXsub θ hx) (norm_nonneg _)

/-- Bounded demodulation operator `u ↦ exp (κ ⟨·, θ⟩) u` on `L^∞(X)`. -/
def lossyDemodCLM : LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_lossyDemod_mul hκ θ hX hXsub u).toLp
        (fun x => lossyDemodFun κ θ x * u x)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_lossyDemod_mul hκ θ hX hXsub (u + v)).coeFn_toLp,
          (memLp_lossyDemod_mul hκ θ hX hXsub u).coeFn_toLp,
          (memLp_lossyDemod_mul hκ θ hX hXsub v).coeFn_toLp,
          Lp.coeFn_add u v,
          Lp.coeFn_add ((memLp_lossyDemod_mul hκ θ hX hXsub u).toLp
              (fun x => lossyDemodFun κ θ x * u x))
            ((memLp_lossyDemod_mul hκ θ hX hXsub v).toLp
              (fun x => lossyDemodFun κ θ x * v x))] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, mul_add, h5, Pi.add_apply, h2, h3]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(memLp_lossyDemod_mul hκ θ hX hXsub (c • u)).coeFn_toLp,
          (memLp_lossyDemod_mul hκ θ hX hXsub u).coeFn_toLp,
          Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((memLp_lossyDemod_mul hκ θ hX hXsub u).toLp
              (fun x => lossyDemodFun κ θ x * u x))] with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h4 ⊢
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.smul_apply, smul_eq_mul, h2]
        ring }
    (Real.exp (κ * (R * ‖θ‖)))
    fun u => by
      change ‖(memLp_lossyDemod_mul hκ θ hX hXsub u).toLp
        (fun x => lossyDemodFun κ θ x * u x)‖ ≤ _
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_lossyDemod_mul hκ θ hX hXsub u).coeFn_toLp,
        ae_restrict_mem hX] with x h1 hx
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_lossyDemodFun_le hκ.le hXsub θ hx) (norm_nonneg _)

theorem norm_lossyDemodCLM_le :
    ‖lossyDemodCLM hκ θ hX hXsub‖ ≤ Real.exp (κ * (R * ‖θ‖)) :=
  LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _

/-- Demodulating the lossy incident wave returns the lossless plane wave at `k_r`. -/
theorem lossyDemodCLM_lossyIncidentWave :
    lossyDemodCLM hκ θ hX hXsub (lossyIncidentWave kr hκ θ hX hXsub) =
      incidentPlaneWave kr θ X := by
  apply Lp.ext
  simp only [lossyDemodCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards [(memLp_lossyDemod_mul hκ θ hX hXsub
      (lossyIncidentWave kr hκ θ hX hXsub)).coeFn_toLp,
    lossyIncidentWave_coeFn kr hκ θ hX hXsub, incidentPlaneWave_coeFn kr θ X] with x h1 h2 h3
  rw [h1, h2, h3, lossyDemodFun_mul_lossyPlaneWaveFun]

/-- Lossy demodulated, frequency-masked measurement `M(η)(u) = P_{Yᶜ}(1_X η · e^{κ⟨·,θ⟩} u ·
e^{-i k_r ⟨·, θ⟩})`. -/
def lossyMeasBilin : SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] L2R 3 :=
  ((ContinuousLinearMap.compL ℂ (LInfR3 X) (LInfR3 X) (L2R 3)).flip
    (lossyDemodCLM hκ θ hX hXsub)).comp (helmholtzMaskedMeasBilin kr θ hX hY)

theorem lossyMeasBilin_apply (η : SupportedL2 X hX) (u : LInfR3 X) :
    lossyMeasBilin kr hκ θ hX hY hXsub η u =
      helmholtzMaskedMeasBilin kr θ hX hY η (lossyDemodCLM hκ θ hX hXsub u) := rfl

theorem norm_lossyMeasBilin_le :
    ‖lossyMeasBilin kr hκ θ hX hY hXsub‖ ≤ Real.exp (κ * (R * ‖θ‖)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [lossyMeasBilin_apply]
  calc ‖helmholtzMaskedMeasBilin kr θ hX hY η (lossyDemodCLM hκ θ hX hXsub u)‖
      ≤ ‖helmholtzMaskedMeasBilin kr θ hX hY η‖ * ‖lossyDemodCLM hκ θ hX hXsub u‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖helmholtzMaskedMeasBilin kr θ hX hY‖ * ‖η‖) *
          (‖lossyDemodCLM hκ θ hX hXsub‖ * ‖u‖) :=
        mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖η‖) * (Real.exp (κ * (R * ‖θ‖)) * ‖u‖) := by
        gcongr
        · exact norm_helmholtzMaskedMeasBilin_le_one kr θ hX hY
        · exact norm_lossyDemodCLM_le hκ θ hX hXsub
    _ = Real.exp (κ * (R * ‖θ‖)) * ‖η‖ * ‖u‖ := by ring

/-- **Concrete lossy 3D Helmholtz Lippmann–Schwinger system** `u = u₀ + V_k(η) u` on
`X ⊆ closedBall 0 R` with lossy incident wave `exp (i k ⟨x, θ⟩)`, `k = k_r + i κ`. -/
def lossyHelmholtz3DSystem :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (L2R 3) where
  G := lossyVolumeBilin kr hκ hX hR hXsub
  M := lossyMeasBilin kr hκ θ hX hY hXsub
  u₀ := lossyIncidentWave kr hκ θ hX hXsub

/-- The lossy first-Born map is exactly the masked contrast: `K₁(η) = P_{Yᶜ} η`. -/
theorem lossyHelmholtz3DSystem_firstBorn (η : SupportedL2 X hX) :
    (lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub).firstBorn η =
      spectralProj Yᶜ hY.compl (η : L2R 3) := by
  rw [firstBorn_apply]
  change helmholtzMaskedMeasBilin kr θ hX hY η
      (lossyDemodCLM hκ θ hX hXsub (lossyIncidentWave kr hκ θ hX hXsub)) = _
  rw [lossyDemodCLM_lossyIncidentWave, helmholtzMaskedMeasBilin_incidentPlaneWave]

theorem lossy_radius_arg_le {α : ℝ} (hα1 : α < 1) (hθ : ‖θ‖ = 1)
    {c : ℝ} (hK : c ≤ (1 - α)⁻¹) :
    c * ‖(lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub).M‖ *
        ‖(lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub).u₀‖ ≤
      (1 - α)⁻¹ * Real.exp (2 * κ * R) := by
  have hM : ‖(lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub).M‖ ≤ Real.exp (κ * R) := by
    have := norm_lossyMeasBilin_le kr hκ θ hX hY hXsub
    rwa [hθ, mul_one] at this
  have hu : ‖(lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub).u₀‖ ≤ Real.exp (κ * R) := by
    have := norm_lossyIncidentWave_le kr hκ θ hX hXsub
    rwa [hθ, mul_one] at this
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  calc c * ‖(lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub).M‖ *
        ‖(lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub).u₀‖
      ≤ (1 - α)⁻¹ * Real.exp (κ * R) * Real.exp (κ * R) := by gcongr
    _ = (1 - α)⁻¹ * Real.exp (2 * κ * R) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- **Closed-form lossy 3D Inverse Born recovery:** for `X ⊆ closedBall 0 R`, unit `θ`, a mask
with `‖P_X P_Y‖ ≤ α < 1`, and every contrast below the damped threshold
`|k|² √((1 - e^{-4κR}) / (8πκ)) ‖η‖ < sharpDataRadius ((1 - α)⁻¹ e^{2κR}) / 2`,
the Inverse Born Series with the Papoulis–Gerchberg preconditioner recovers `η` exactly from
the lossy nonlinear data. -/
theorem lossyHelmholtz3D_inverseBorn_recovers (hθ : ‖θ‖ = 1) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα1 : α < 1) {η : SupportedL2 X hX}
    (hη : ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (lossyKernelSq R κ) * ‖η‖ <
      sharpDataRadius ((1 - α)⁻¹ * Real.exp (2 * κ * R)) / 2) :
    let S := lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub
    HasSum (S.invBornTerm (papoulisGerchbergCLM X Y hX hY (hnorm.trans_lt hα1))
      (S.forwardMap η)) η := by
  intro S
  set K := papoulisGerchbergCLM X Y hX hY (hnorm.trans_lt hα1)
  have hleft : ∀ x : SupportedL2 X hX, K (S.firstBorn x) = x := fun x => by
    rw [lossyHelmholtz3DSystem_firstBorn]
    exact papoulisGerchbergCLM_leftInverse X Y hX hY _ x
  have hK : ‖K‖ ≤ (1 - α)⁻¹ := norm_papoulisGerchbergCLM_le X Y hX hY hnorm hα1
  have hG : ‖S.G‖ ≤ ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (lossyKernelSq R κ) :=
    norm_lossyVolumeBilin_le kr hκ hX hR hXsub
  have hr := lossy_radius_arg_le kr hκ θ hX hY hR hXsub hα1 hθ hK
  refine inverseBornSeries_recovers_of_contrast_bound S K hleft ?_
  calc ‖S.G‖ * ‖η‖ ≤ ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (lossyKernelSq R κ) * ‖η‖ :=
        mul_le_mul_of_nonneg_right hG (norm_nonneg η)
    _ < sharpDataRadius ((1 - α)⁻¹ * Real.exp (2 * κ * R)) / 2 := hη
    _ ≤ sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2 := by
        gcongr
        exact sharpDataRadius_anti (by positivity) hr

/-- **Lossy 3D doubly-truncated noisy recovery at the optimal `O(δ)` rate:** under the damped
threshold `|k|² √((1 - e^{-4κR}) / (8πκ)) ‖η‖ < (ρ / 4) sharpDataRadius ((1 - α)⁻¹ e^{2κR})`,
the purely finite estimator with `M(δ) = ⌈log δ / log α⌉` Papoulis–Gerchberg steps and
`N(δ) = max 1 ⌈log δ / log ρ⌉` Inverse Born terms satisfies `‖η_{N,M}(ϕ_δ) - η‖ ≤ C δ` on every
noisy lossy dataset `‖ϕ_δ - Φ(η)‖ ≤ δ`. -/
theorem lossyHelmholtz3D_doublyTruncated_noisy_optimal_rate (hθ : ‖θ‖ = 1) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : SupportedL2 X hX}
    (hη : ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (lossyKernelSq R κ) * ‖η‖ <
      (ρ / 4) * sharpDataRadius ((1 - α)⁻¹ * Real.exp (2 * κ * R))) :
    let S := lossyHelmholtz3DSystem kr hκ θ hX hY hR hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S (papoulisGerchbergTruncCLM X Y hX hY (optimalTruncOrder α δ)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ := by
  intro S
  have hT := hnorm.trans_lt hα1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set K := papoulisGerchbergCLM X Y hX hY hT
  have hleft : ∀ x : SupportedL2 X hX, K (S.firstBorn x) = x := fun x => by
    rw [lossyHelmholtz3DSystem_firstBorn]
    exact papoulisGerchbergCLM_leftInverse X Y hX hY hT x
  have hK : ‖K‖ ≤ (1 - α)⁻¹ := norm_papoulisGerchbergCLM_le X Y hX hY hnorm hα1
  have hKM : ∀ M, ‖papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ (1 - α)⁻¹ :=
    norm_papoulisGerchbergTruncCLM_le X Y hX hY hnorm hα1
  have hKerr : ∀ M, ‖papoulisGerchbergTruncCLM X Y hX hY M - K‖ ≤ (1 - α)⁻¹ * α ^ M :=
    fun M => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
      rw [sub_apply, norm_sub_rev, ← sub_apply]
      have hsub : ‖K - papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ (1 - α)⁻¹ * α ^ M :=
        (norm_papoulisGerchbergCLM_sub_trunc_le X Y hX hY hnorm hα1 M).trans (le_of_eq (by ring))
      exact ((K - papoulisGerchbergTruncCLM X Y hX hY M).le_opNorm ψ).trans
        (mul_le_mul_of_nonneg_right hsub (norm_nonneg ψ))
  have hG : ‖S.G‖ ≤ ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (lossyKernelSq R κ) :=
    norm_lossyVolumeBilin_le kr hκ hX hR hXsub
  have hr : (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ ≤ (1 - α)⁻¹ * Real.exp (2 * κ * R) :=
    lossy_radius_arg_le kr hκ θ hX hY hR hXsub hα1 hθ (le_refl _)
  have hη_sys : ‖S.G‖ * ‖η‖ < (ρ / 4) * sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) := by
    calc ‖S.G‖ * ‖η‖
        ≤ ‖lossyWavenumber kr κ‖ ^ 2 * Real.sqrt (lossyKernelSq R κ) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG (norm_nonneg η)
      _ < (ρ / 4) * sharpDataRadius ((1 - α)⁻¹ * Real.exp (2 * κ * R)) := hη
      _ ≤ (ρ / 4) * sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) :=
          mul_le_mul_of_nonneg_left (sharpDataRadius_anti (by positivity) hr) (by positivity)
  exact exists_optimal_linear_rate_doublyTruncated_schedule S (inv_nonneg.mpr h1α.le) hα0 hα1
    (inv_nonneg.mpr h1α.le) hρ0 hρ1 K (papoulisGerchbergTruncCLM X Y hX hY) hleft hK hKM hKerr
    hη_sys

end LossySystem

/-! ### Section 7: Classical exterior PDE `(Δ + k²) G_k = 0` away from `0`, for complex `k` -/

section ComplexClassicalPDE

open scoped Laplacian
open _root_.InnerProductSpace
open HelmholtzPDERadiation (innerCLM innerCLM_apply_apply csmulRight csmulRight_apply
  hasFDerivAt_norm_R3)

/-- The 3D Helmholtz Green's function `exp (i k ‖z‖) / (4 π ‖z‖)` for a complex wavenumber
`k : ℂ`. -/
def cGreen3D (k : ℂ) (z : R3) : ℂ :=
  Complex.exp (Complex.I * k * (‖z‖ : ℂ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)

theorem lossyGreen3D_eq_cGreen3D (kr κ : ℝ) :
    lossyGreen3D kr κ = cGreen3D (lossyWavenumber kr κ) := rfl

private theorem isBoundedBilinearMap_csmul_clm' :
    IsBoundedBilinearMap ℝ (fun p : ℂ × (R3 →L[ℝ] ℂ) => p.1 • p.2) :=
  { add_left := fun a₁ a₂ y => add_smul a₁ a₂ y
    smul_left := fun r a y => by
      ext v; simp [Complex.real_smul, mul_assoc]
    add_right := fun a y₁ y₂ => smul_add a y₁ y₂
    smul_right := fun r a y => by
      ext v; simp [Complex.real_smul, mul_left_comm]
    bound := ⟨1, zero_lt_one, fun a y => by rw [one_mul, norm_smul]⟩ }

private theorem hasFDerivAt_csmul_clm' {f : R3 → ℂ} {f' : R3 →L[ℝ] ℂ}
    {g : R3 → (R3 →L[ℝ] ℂ)} {g' : R3 →L[ℝ] (R3 →L[ℝ] ℂ)} {x : R3}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y • g y) (f x • g' + csmulRight f' (g x)) x := by
  have hcomp := (isBoundedBilinearMap_csmul_clm'.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  have heq : (isBoundedBilinearMap_csmul_clm'.deriv (f x, g x)).comp (f'.prod g') =
      f x • g' + csmulRight f' (g x) := by
    ext v w
    simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.prod_apply, add_apply, smul_apply, csmulRight_apply]
  rw [heq] at hcomp
  exact hcomp


def cGreenScalar (k : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * k * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ)

/-- Divided first radial derivative `h_k(r) = g_k'(r) / r = (i k - r⁻¹) g_k(r) / r`. -/
def cGreenH1 (k : ℂ) (r : ℝ) : ℂ :=
  (Complex.I * k - ((r : ℝ) : ℂ)⁻¹) * cGreenScalar k r * ((r : ℝ) : ℂ)⁻¹

/-- Radial derivative `h_k'(r) = (-k² - 3 i k r⁻¹ + 3 r⁻²) g_k(r) / r`. -/
def cGreenH1Deriv (k : ℂ) (r : ℝ) : ℂ :=
  (-k ^ 2 - 3 * Complex.I * k * ((r : ℝ) : ℂ)⁻¹ +
      3 * (((r ^ 2 : ℝ) : ℂ))⁻¹) *
    cGreenScalar k r * ((r : ℝ) : ℂ)⁻¹

theorem cGreen3D_eq_cGreenScalar (k : ℂ) (z : R3) :
    cGreen3D k z = cGreenScalar k ‖z‖ := rfl

/-- Exact 3D radial Helmholtz ODE identity: `r h_k'(r) + 3 h_k(r) + k² g_k(r) = 0`. -/
theorem radial_cHelmholtz_green_identity (k : ℂ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * cGreenH1Deriv k r + 3 * cGreenH1 k r + k ^ 2 * cGreenScalar k r = 0 := by
  unfold cGreenH1Deriv cGreenH1
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]
  ring

theorem hasDerivAt_cGreenScalar (k : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cGreenScalar k) (cGreenH1 k r * (r : ℂ)) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hnum : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * k * (t : ℂ)))
      (Complex.exp (Complex.I * k * (r : ℂ)) * (Complex.I * k)) r := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * k * (t : ℂ))
        (Complex.I * k * 1) r := (Complex.ofRealCLM.hasDerivAt).const_mul _
    simpa only [mul_one] using h1.cexp
  have hden : HasDerivAt (fun t : ℝ => ((4 * Real.pi : ℝ) : ℂ) * (t : ℂ))
      (((4 * Real.pi : ℝ) : ℂ) * 1) r := (Complex.ofRealCLM.hasDerivAt).const_mul _
  have hdiv := hnum.div hden (mul_ne_zero h4pi hrC)
  have hfun : ((fun t : ℝ => Complex.exp (Complex.I * k * (t : ℂ))) /
      fun t : ℝ => ((4 * Real.pi : ℝ) : ℂ) * (t : ℂ)) = cGreenScalar k := by
    ext t; simp [cGreenScalar]
  rw [hfun] at hdiv
  have hval :
      (Complex.exp (Complex.I * k * (r : ℂ)) * (Complex.I * k) *
          (((4 * Real.pi : ℝ) : ℂ) * (r : ℂ)) -
        Complex.exp (Complex.I * k * (r : ℂ)) * (((4 * Real.pi : ℝ) : ℂ) * 1)) /
        (((4 * Real.pi : ℝ) : ℂ) * (r : ℂ)) ^ 2 =
      cGreenH1 k r * (r : ℂ) := by
    unfold cGreenH1 cGreenScalar
    push_cast
    field_simp [h4pi, hrC]
  rwa [hval] at hdiv

theorem hasDerivAt_cGreenH1 (k : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cGreenH1 k) (cGreenH1Deriv k r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv : HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) (-((r : ℂ) ^ 2)⁻¹) r := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := r)).inv hrC
    change HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) _ r at h1
    convert h1 using 1
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
    ring
  have hfac : HasDerivAt (fun t : ℝ => Complex.I * k - ((t : ℂ))⁻¹)
      ((r : ℂ) ^ 2)⁻¹ r := by
    have h1 := (hasDerivAt_const r (Complex.I * k)).sub hinv
    change HasDerivAt (fun t : ℝ => Complex.I * k - ((t : ℂ))⁻¹) _ r at h1
    convert h1 using 1
    ring
  have hg := hasDerivAt_cGreenScalar k hr
  have hprod := (hfac.mul hg).mul hinv
  have hval :
      ((((r : ℂ) ^ 2)⁻¹ * cGreenScalar k r +
          (Complex.I * k - (r : ℂ)⁻¹) * (cGreenH1 k r * (r : ℂ))) * (r : ℂ)⁻¹ +
        (Complex.I * k - (r : ℂ)⁻¹) * cGreenScalar k r * -((r : ℂ) ^ 2)⁻¹) =
      cGreenH1Deriv k r := by
    unfold cGreenH1Deriv cGreenH1
    push_cast
    field_simp [hrC]
    ring_nf
    simp only [Complex.I_sq]
    ring
  change HasDerivAt (cGreenH1 k) _ r at hprod
  simp only [Pi.mul_apply] at hprod
  rwa [hval] at hprod

/-- Explicit first Fréchet derivative of `cGreen3D k` at `z ≠ 0`. -/
def cGreenFDeriv1 (k : ℂ) (z : R3) : R3 →L[ℝ] ℂ :=
  cGreenH1 k ‖z‖ • innerCLM z

/-- Explicit second Fréchet derivative of `cGreen3D k` at `z ≠ 0`. -/
def cGreenFDeriv2 (k : ℂ) (z : R3) : R3 →L[ℝ] (R3 →L[ℝ] ℂ) :=
  cGreenH1 k ‖z‖ • innerCLM +
    csmulRight ((cGreenH1Deriv k ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)

theorem hasFDerivAt_cGreen3D (k : ℂ) {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (cGreen3D k) (cGreenFDeriv1 k z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 := (hasDerivAt_cGreenScalar k hpos).hasFDerivAt.comp z (hasFDerivAt_norm_R3 hz)
  change HasFDerivAt (cGreen3D k) _ z at h1
  convert h1 using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, cGreenFDeriv1, innerCLM_apply_apply, Complex.real_smul, smul_eq_mul]
  have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  push_cast
  field_simp [hzC]

theorem hasFDerivAt_cGreenFDeriv1 (k : ℂ) {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (cGreenFDeriv1 k) (cGreenFDeriv2 k z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : HasFDerivAt (fun x : R3 => cGreenH1 k ‖x‖)
      ((cGreenH1Deriv k ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) z := by
    have h1 := (hasDerivAt_cGreenH1 k hpos).hasFDerivAt.comp z (hasFDerivAt_norm_R3 hz)
    change HasFDerivAt (fun x : R3 => cGreenH1 k ‖x‖) _ z at h1
    convert h1 using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, innerCLM_apply_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  exact hasFDerivAt_csmul_clm' hc innerCLM.hasFDerivAt

/-- Symmetry of the Hessian `cGreenFDeriv2 k z v w = cGreenFDeriv2 k z w v`. -/
theorem cGreenFDeriv2_symm (k : ℂ) (z v w : R3) :
    cGreenFDeriv2 k z v w = cGreenFDeriv2 k z w v := by
  unfold cGreenFDeriv2
  simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul,
    real_inner_comm v w]
  ring

/-- Trace of `cGreenFDeriv2 k z` over any orthonormal basis equals `-(k²) G_k(z)` for `z ≠ 0`. -/
theorem trace_cGreenFDeriv2 (k : ℂ) (b : OrthonormalBasis (Fin 3) ℝ R3) {z : R3} (hz : z ≠ 0) :
    ∑ j : Fin 3, cGreenFDeriv2 k z (b j) (b j) = -(k ^ 2) * cGreen3D k z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hnorm_sum : ∑ j : Fin 3, (⟪z, b j⟫ : ℂ) ^ 2 = (‖z‖ : ℂ) ^ 2 := by
    have hR : ∑ j : Fin 3, ⟪z, b j⟫ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner z z]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, real_inner_comm (b j) z]
    rw [← Complex.ofReal_pow, ← hR, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hdiag : ∀ j : Fin 3, (⟪b j, b j⟫ : ℂ) = 1 := fun j => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, Complex.ofReal_one]
  have hterm : ∀ j : Fin 3,
      cGreenFDeriv2 k z (b j) (b j) =
        cGreenH1 k ‖z‖ + (cGreenH1Deriv k ‖z‖ * (‖z‖ : ℂ)⁻¹) * (⟪z, b j⟫ : ℂ) ^ 2 := by
    intro j
    unfold cGreenFDeriv2
    simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul, hdiag j,
      mul_one]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, hnorm_sum]
  have hode := radial_cHelmholtz_green_identity k hpos
  have hsimp : (3 : ℂ) * cGreenH1 k ‖z‖ + cGreenH1Deriv k ‖z‖ * (‖z‖ : ℂ)⁻¹ * (‖z‖ : ℂ) ^ 2 =
      (‖z‖ : ℂ) * cGreenH1Deriv k ‖z‖ + 3 * cGreenH1 k ‖z‖ := by
    field_simp [hzC]
    ring
  rw [hsimp, cGreen3D_eq_cGreenScalar]
  linear_combination hode

/-- **Literal Classical 3D Helmholtz PDE for the Outgoing Green's Function Away from `0`:**
`Δ (cGreen3D k) z + k² cGreen3D k z = 0` for EVERY `z ≠ 0`. -/
theorem cHelmholtz_green3D_away_zero (k : ℂ) {z : R3} (hz : z ≠ 0) :
    Δ (cGreen3D k) z + k ^ 2 * cGreen3D k z = 0 := by
  have hnhds : {x : R3 | x ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
  have hfderiv_ev : fderiv ℝ (cGreen3D k) =ᶠ[𝓝 z] cGreenFDeriv1 k := by
    filter_upwards [hnhds] with x hx
    exact (hasFDerivAt_cGreen3D k hx).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (cGreen3D k)) z = cGreenFDeriv2 k z := by
    rw [hfderiv_ev.fderiv_eq]
    exact (hasFDerivAt_cGreenFDeriv1 k hz).fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2]
  rw [trace_cGreenFDeriv2 k (EuclideanSpace.basisFun (Fin 3) ℝ) hz]
  ring

/-- **Classical lossy 3D Helmholtz PDE away from the source:** for `k = k_r + i κ` and every
`z ≠ 0`, `Δ G_k(z) + k² G_k(z) = 0`. -/
theorem lossy_helmholtz_green3D_away_zero (kr κ : ℝ) {z : R3} (hz : z ≠ 0) :
    Δ (lossyGreen3D kr κ) z + lossyWavenumber kr κ ^ 2 * lossyGreen3D kr κ z = 0 :=
  cHelmholtz_green3D_away_zero (lossyWavenumber kr κ) hz

end ComplexClassicalPDE

end MathlibExt.Analysis.Scattering.LossyHelmholtzTomography
