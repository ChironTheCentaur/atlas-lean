/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Biharmonic (Kirchhoff plate) inverse scattering in `ℝ³`

The time-harmonic plate / biharmonic wave equation with a contrast `η`,
`(Δ² - k⁴) u = k⁴ η u`, on `ℝ³`, for a wavenumber `k > 0`.

## Main results

1. **Factorization** (`fourier_biharmonic_symbol`, `bihSymbol_eq_zero_iff`,
   `helmholtz_comp_yukawa_schwartz`, `yukawa_comp_helmholtz_schwartz`): on Schwartz space
   `(Δ + k²)(Δ - k²) φ = (Δ - k²)(Δ + k²) φ = Δ²φ - k⁴ φ`; on the Fourier side the symbol is
   `(4π²‖ξ‖² - k²)(4π²‖ξ‖² + k²)`, which vanishes exactly on the sphere `2π‖ξ‖ = |k|`
   (the Yukawa factor never vanishes).
2. **Green's function** `bihGreen3D k = (G_k - Y_k) / (2k²)` with the outgoing Helmholtz kernel
   `G_k(z) = e^{ik‖z‖}/(4π‖z‖)` of `main` and the Yukawa kernel `Y_k(z) = e^{-k‖z‖}/(4π‖z‖)`:
   * `bihGreen3D_distributional_fundamental_solution`: `(Δ² - k⁴) bihGreen3D k = δ₀` against
     every Schwartz test function (sign: `+δ₀`, since `(Δ + k²) G_k = -δ₀` and
     `(Δ - k²) Y_k = -δ₀`);
   * `norm_bihGreen3D_le`: the kernel is bounded, `‖bihGreen3D k z‖ ≤ (4πk)⁻¹`;
   * `tendsto_bihGreen3D_zero`: it is regular at the origin, with limit `(1 + i)/(8πk)`.
3. **Free solutions and CGO pairs** (`biharmonic_cgoPlaneWaveND`, `biharmonic_planeWaveFun`,
   `cgo_pair_biharmonic`): every complex plane wave `e^{iζ·x}` with `ζ·ζ = ±k²` solves
   `Δ²u = k⁴u`; for every `ξ` and every `s ≥ 0` there is a pair of such waves with imaginary
   part at least `s` whose product is `e^{-i⟨ξ,x⟩}`, so the Born CGO data is `𝓕 η (ξ / 2π)`
   (`bornCGOData_eq_fourier`).
4. **Born far field and Fourier recovery** (`tendsto_scatteredField_farField`,
   `bornFarField_eq_fourier`, `exists_ewald_directions`, `fourier_eq_of_bornFarField`,
   `norm_fourier_sub_le_of_noisy`, `contrast_ae_eq_of_bornFarField`): the scattered field
   `k⁴ ∫ bihGreen3D k (x - y) η(y) w(y) dy` radiates `r⁻¹ e^{ikr}` times the amplitude
   `(k²/8π) ∫ e^{-ik⟨y,ω⟩} η w` (half the Helmholtz amplitude; the Yukawa part is evanescent).
   In the Born approximation this is `(k²/8π) 𝓕 η ((k/2π)(ω - θ))`; every `‖ξ‖ ≤ k/π` is
   reached, `𝓕 η ξ` is recovered in closed form with an `O(δ)` noise bound, and data at all
   wavenumbers determine `η` almost everywhere.
5. **Nonlinear Lippmann–Schwinger** (`bihLS_unique`, `norm_bihLS_sub_planeWave_le`,
   `norm_farFieldAmp_sub_born_le`): with `q = k³ ‖η‖₁ / (4π) < 1`, bounded solutions of
   `u = e^{ik⟨x,θ⟩} + k⁴ ∫ bihGreen3D k (x - y) η(y) u(y) dy` are unique and lie within
   `q / (1 - q)` of the incident wave; the far-field amplitude is within
   `(k²/8π) ‖η‖₁ q/(1 - q)` of the Born one.

Existence of a solution of the nonlinear equation, the classical pointwise equation
`Δ² bihGreen3D = k⁴ bihGreen3D` off the origin, and stability beyond the Born level are not
proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-! ### Section 1: Factorization `Δ² - k⁴ = (Δ - k²)(Δ + k²)` -/

section Factorization

/-- Fourier symbol of `Δ² - k⁴` (Mathlib's `𝓕` convention `e^{-2πi⟨x,ξ⟩}`). -/
def bihSymbol (k : ℝ) (ξ : R3) : ℝ :=
  (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + k ^ 2)

/-- `𝓕 (Δ²φ) ξ - k⁴ 𝓕 φ ξ = (4π²‖ξ‖² - k²)(4π²‖ξ‖² + k²) 𝓕 φ ξ` on `𝓢(ℝ³, ℂ)`. -/
theorem fourier_biharmonic_symbol (k : ℝ) (φ : 𝓢(R3, ℂ)) (ξ : R3) :
    𝓕 (Δ (Δ φ)) ξ - (k : ℂ) ^ 4 * 𝓕 φ ξ = ((bihSymbol k ξ : ℝ) : ℂ) * 𝓕 φ ξ := by
  rw [fourier_schwartz_laplacian, fourier_schwartz_laplacian, bihSymbol]
  push_cast
  ring

/-- The symbol vanishes exactly on the Helmholtz sphere `2π‖ξ‖ = |k|`. -/
theorem bihSymbol_eq_zero_iff (k : ℝ) (ξ : R3) :
    bihSymbol k ξ = 0 ↔ 2 * Real.pi * ‖ξ‖ = |k| := by
  have ha : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
  have hsq : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 = (2 * Real.pi * ‖ξ‖) ^ 2 := by ring
  rw [bihSymbol, hsq]
  constructor
  · intro h
    have h2 : (2 * Real.pi * ‖ξ‖) ^ 2 = k ^ 2 := by
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖), sq_nonneg k]
    rw [← abs_of_nonneg ha]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp h2
  · intro h
    have h2 : (2 * Real.pi * ‖ξ‖) ^ 2 = k ^ 2 := by
      rw [h, sq_abs]
    rw [h2]
    ring

private theorem laplacian_sub_smul (f g : 𝓢(R3, ℂ)) (c : ℂ) :
    Δ (f - c • g) = Δ f - c • Δ g := by
  simp only [← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ), map_sub, map_smul]

private theorem laplacian_add_smul (f g : 𝓢(R3, ℂ)) (c : ℂ) :
    Δ (f + c • g) = Δ f + c • Δ g := by
  simp only [← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ), map_add, map_smul]

/-- `(Δ + k²)(Δ - k²) φ = Δ²φ - k⁴ φ` on `𝓢(ℝ³, ℂ)`. -/
theorem helmholtz_comp_yukawa_schwartz (k : ℝ) (φ : 𝓢(R3, ℂ)) :
    Δ (Δ φ - ((k : ℂ) ^ 2) • φ) + ((k : ℂ) ^ 2) • (Δ φ - ((k : ℂ) ^ 2) • φ) =
      Δ (Δ φ) - ((k : ℂ) ^ 4) • φ := by
  rw [laplacian_sub_smul, smul_sub, smul_smul]
  have h : (k : ℂ) ^ 2 * (k : ℂ) ^ 2 = (k : ℂ) ^ 4 := by ring
  rw [h]
  abel

/-- `(Δ - k²)(Δ + k²) φ = Δ²φ - k⁴ φ` on `𝓢(ℝ³, ℂ)`. -/
theorem yukawa_comp_helmholtz_schwartz (k : ℝ) (φ : 𝓢(R3, ℂ)) :
    Δ (Δ φ + ((k : ℂ) ^ 2) • φ) - ((k : ℂ) ^ 2) • (Δ φ + ((k : ℂ) ^ 2) • φ) =
      Δ (Δ φ) - ((k : ℂ) ^ 4) • φ := by
  rw [laplacian_add_smul, smul_add, smul_smul]
  have h : (k : ℂ) ^ 2 * (k : ℂ) ^ 2 = (k : ℂ) ^ 4 := by ring
  rw [h]
  abel

/-- The Laplacian of a `C⁴` function is `C²`. -/
theorem contDiff_laplacian {u : R3 → ℂ} (hu : ContDiff ℝ 4 u) : ContDiff ℝ 2 (Δ u) := by
  have hfun : Δ u = fun x => ∑ i, iteratedFDeriv ℝ 2 u x
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] := by
    exact laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)
  rw [hfun]
  have hD : ContDiff ℝ 2 (iteratedFDeriv ℝ 2 u) :=
    hu.iteratedFDeriv_right (by norm_num)
  refine ContDiff.sum fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℂ _).contDiff.comp hD

/-- **Factorization on `C⁴` functions:** `(Δ + k²)(Δ - k²) u = Δ²u - k⁴ u` pointwise. -/
theorem helmholtz_comp_yukawa_fun {u : R3 → ℂ} (hu : ContDiff ℝ 4 u) (k : ℝ) (x : R3) :
    Δ (Δ u - ((k : ℂ) ^ 2) • u) x + (k : ℂ) ^ 2 * (Δ u x - (k : ℂ) ^ 2 * u x) =
      Δ (Δ u) x - (k : ℂ) ^ 4 * u x := by
  have h2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hs : ContDiffAt ℝ 2 (((k : ℂ) ^ 2) • u) x := (h2.const_smul ((k : ℂ) ^ 2)).contDiffAt
  rw [(contDiff_laplacian hu).contDiffAt.laplacian_sub hs,
    laplacian_smul _ h2.contDiffAt, smul_eq_mul]
  ring

/-- **Factorization on `C⁴` functions:** `(Δ - k²)(Δ + k²) u = Δ²u - k⁴ u` pointwise. -/
theorem yukawa_comp_helmholtz_fun {u : R3 → ℂ} (hu : ContDiff ℝ 4 u) (k : ℝ) (x : R3) :
    Δ (Δ u + ((k : ℂ) ^ 2) • u) x - (k : ℂ) ^ 2 * (Δ u x + (k : ℂ) ^ 2 * u x) =
      Δ (Δ u) x - (k : ℂ) ^ 4 * u x := by
  have h2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hs : ContDiffAt ℝ 2 (((k : ℂ) ^ 2) • u) x := (h2.const_smul ((k : ℂ) ^ 2)).contDiffAt
  rw [(contDiff_laplacian hu).contDiffAt.laplacian_add hs,
    laplacian_smul _ h2.contDiffAt, smul_eq_mul]
  ring

end Factorization

/-! ### Section 2: The biharmonic Green's function `(G_k - Y_k) / (2k²)` -/

section Green

/-- Biharmonic outgoing Green's function `(G_k(z) - Y_k(z)) / (2k²)`, with
`G_k(z) = e^{ik‖z‖}/(4π‖z‖)` and `Y_k(z) = e^{-k‖z‖}/(4π‖z‖)` (both totalized to `0` at `0`). -/
def bihGreen3D (k : ℝ) (z : R3) : ℂ :=
  (helmholtzGreen3D k z - yukawaGreen3D k z) / (2 * (k : ℂ) ^ 2)

theorem dampedGreen3D_ofReal (k : ℝ) (z : R3) : dampedGreen3D (k : ℂ) z = yukawaGreen3D k z := by
  unfold dampedGreen3D yukawaGreen3D
  rw [Complex.ofReal_div, Complex.ofReal_exp]
  push_cast
  ring_nf

theorem measurable_yukawaGreen3D (k : ℝ) : Measurable (yukawaGreen3D k) := by
  unfold yukawaGreen3D
  fun_prop

theorem measurable_bihGreen3D (k : ℝ) : Measurable (bihGreen3D k) := by
  unfold bihGreen3D
  exact ((measurable_helmholtzGreen3D k).sub (measurable_yukawaGreen3D k)).div_const _

theorem norm_yukawaGreen3D_le {k : ℝ} (hk : 0 ≤ k) (z : R3) :
    ‖yukawaGreen3D k z‖ ≤ (4 * Real.pi * ‖z‖)⁻¹ := by
  unfold yukawaGreen3D
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * ‖z‖)]
  have h1 : Real.exp (-k * ‖z‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg z])
  calc Real.exp (-k * ‖z‖) * (4 * Real.pi * ‖z‖)⁻¹ ≤ 1 * (4 * Real.pi * ‖z‖)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (4 * Real.pi * ‖z‖)⁻¹ := one_mul _

/-- **Distributional fundamental solution:** `(Δ² - k⁴) bihGreen3D k = δ₀` for every `k > 0`,
i.e. `∫ bihGreen3D k z (Δ²φ(z) - k⁴ φ(z)) dz = φ(0)` for every `φ ∈ 𝓢(ℝ³, ℂ)`. -/
theorem bihGreen3D_distributional_fundamental_solution {k : ℝ} (hk : 0 < k) (φ : 𝓢(R3, ℂ)) :
    ∫ z : R3, bihGreen3D k z * (Δ (Δ φ) z - (k : ℂ) ^ 4 * φ z) = φ 0 := by
  set F : 𝓢(R3, ℂ) := Δ (Δ φ) - ((k : ℂ) ^ 4) • φ with hF
  have hFz : ∀ z, F z = Δ (Δ φ) z - (k : ℂ) ^ 4 * φ z := fun z => by simp [hF]
  have h1 := helmholtzGreen3D_distributional_fundamental_solution k
    (Δ φ - ((k : ℂ) ^ 2) • φ)
  have h2 := dampedGreenPairing_ofReal_pos (Δ φ + ((k : ℂ) ^ 2) • φ) hk
  unfold dampedGreenPairing at h2
  have hψF : ∀ z, Δ (Δ φ - ((k : ℂ) ^ 2) • φ) z + (k : ℂ) ^ 2 * (Δ φ - ((k : ℂ) ^ 2) • φ) z =
      F z := fun z => by
    have := congrArg (fun f : 𝓢(R3, ℂ) => f z) (helmholtz_comp_yukawa_schwartz k φ)
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at this
    rw [hFz, ← this, sub_apply, smul_apply, smul_eq_mul]
  have hχF : ∀ z, Δ (Δ φ + ((k : ℂ) ^ 2) • φ) z - (k : ℂ) ^ 2 * (Δ φ + ((k : ℂ) ^ 2) • φ) z =
      F z := fun z => by
    have := congrArg (fun f : 𝓢(R3, ℂ) => f z) (yukawa_comp_helmholtz_schwartz k φ)
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at this
    rw [hFz, ← this, add_apply, smul_apply, smul_eq_mul]
  simp_rw [hψF] at h1
  simp_rw [hχF, dampedGreen3D_ofReal] at h2
  have hbound := integrable_inv_norm_mul_schwartz F
  have hint1 : Integrable (fun z => helmholtzGreen3D k z * F z) volume := by
    refine hbound.mono' ((measurable_helmholtzGreen3D k).aestronglyMeasurable.mul
      F.continuous.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_helmholtzGreen3D]
  have hint2 : Integrable (fun z => yukawaGreen3D k z * F z) volume := by
    refine hbound.mono' ((measurable_yukawaGreen3D k).aestronglyMeasurable.mul
      F.continuous.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_yukawaGreen3D_le hk.le z) (norm_nonneg _)
  have hk2 : (2 * (k : ℂ) ^ 2) ≠ 0 := by
    have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 this)
  have hsplit : ∀ z, bihGreen3D k z * (Δ (Δ φ) z - (k : ℂ) ^ 4 * φ z) =
      (helmholtzGreen3D k z * F z - yukawaGreen3D k z * F z) / (2 * (k : ℂ) ^ 2) := by
    intro z
    rw [← hFz, bihGreen3D]
    ring
  simp_rw [hsplit]
  rw [integral_div, integral_sub hint1 hint2, h1, h2]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Algebraic form of the kernel off the origin. -/
theorem bihGreen3D_eq_of_ne {k : ℝ} (hk : k ≠ 0) {z : R3} (hz : z ≠ 0) :
    bihGreen3D k z = (Complex.exp (Complex.I * (k * ‖z‖ : ℝ)) - (Real.exp (-(k * ‖z‖)) : ℂ)) *
      ((8 * Real.pi * k ^ 2 * ‖z‖ : ℝ) : ℂ)⁻¹ := by
  have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold bihGreen3D helmholtzGreen3D yukawaGreen3D
  rw [Complex.ofReal_div, Complex.ofReal_exp]
  push_cast
  field_simp
  ring_nf

theorem bihGreen3D_zero (k : ℝ) : bihGreen3D k 0 = 0 := by
  simp [bihGreen3D, helmholtzGreen3D, yukawaGreen3D]

/-- **Bounded kernel:** `‖bihGreen3D k z‖ ≤ (4πk)⁻¹` for every `z` (`k > 0`); unlike `G_k`, the
biharmonic Green's function has no singularity. -/
theorem norm_bihGreen3D_le {k : ℝ} (hk : 0 < k) (z : R3) :
    ‖bihGreen3D k z‖ ≤ (4 * Real.pi * k)⁻¹ := by
  by_cases hz : z = 0
  · rw [hz, bihGreen3D_zero, norm_zero]
    positivity
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [bihGreen3D_eq_of_ne hk.ne' hz, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi * k ^ 2 * ‖z‖)]
  set t : ℝ := k * ‖z‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have hA : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ t := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rwa [Real.norm_eq_abs, abs_of_nonneg ht0] at this
  have hB : ‖(1 : ℂ) - (Real.exp (-t) : ℂ)‖ ≤ t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)])]
    linarith [Real.add_one_le_exp (-t)]
  have hnum : ‖Complex.exp (Complex.I * (t : ℂ)) - (Real.exp (-t) : ℂ)‖ ≤ 2 * t := by
    calc ‖Complex.exp (Complex.I * (t : ℂ)) - (Real.exp (-t) : ℂ)‖
        = ‖(Complex.exp (Complex.I * (t : ℂ)) - 1) + (1 - (Real.exp (-t) : ℂ))‖ := by ring_nf
      _ ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ + ‖(1 : ℂ) - (Real.exp (-t) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ 2 * t := by linarith
  calc ‖Complex.exp (Complex.I * (t : ℂ)) - (Real.exp (-t) : ℂ)‖ *
        (8 * Real.pi * k ^ 2 * ‖z‖)⁻¹ ≤ 2 * t * (8 * Real.pi * k ^ 2 * ‖z‖)⁻¹ :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (4 * Real.pi * k)⁻¹ := by
        rw [ht]
        field_simp
        ring

/-- **Regular at the origin:** `bihGreen3D k z → (1 + i)/(8πk)` as `z → 0`, `z ≠ 0`. -/
theorem tendsto_bihGreen3D_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (bihGreen3D k) (𝓝[≠] (0 : R3))
      (𝓝 ((1 + Complex.I) / ((8 * Real.pi * k : ℝ) : ℂ))) := by
  set f : ℝ → ℂ := fun r => Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) -
    (Real.exp (-(k * r)) : ℂ) with hf
  have hderiv : HasDerivAt f (Complex.I * k + k) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => Complex.I * ((k * r : ℝ) : ℂ)) (Complex.I * k) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp.const_mul Complex.I
      simpa using this
    have h2 : HasDerivAt (fun r : ℝ => ((Real.exp (-(k * r)) : ℝ) : ℂ)) (-k) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul k).neg.exp).ofReal_comp
      simpa using this
    have h1' := h1.cexp
    have := h1'.sub h2
    rw [hf]
    convert this using 1
    simp
  have hslope := hderiv.tendsto_slope_zero
  have hf0 : f 0 = 0 := by simp [hf]
  have hnorm : Tendsto (fun z : R3 => ‖z‖) (𝓝[≠] (0 : R3)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (continuous_norm (E := R3)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_ne_zero_iff.mpr hz
  have hcomp := (hslope.comp hnorm).mul_const ((8 * Real.pi * k ^ 2 : ℝ) : ℂ)⁻¹
  have hlim : (Complex.I * k + k) * ((8 * Real.pi * k ^ 2 : ℝ) : ℂ)⁻¹ =
      (1 + Complex.I) / ((8 * Real.pi * k : ℝ) : ℂ) := by
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
    ring
  rw [hlim] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  simp only [Function.comp_apply, hf0, sub_zero, zero_add, Complex.real_smul]
  rw [bihGreen3D_eq_of_ne hk.ne' hz, hf]
  push_cast
  field_simp

end Green

/-! ### Section 3: Free biharmonic waves and CGO pairs -/

section FreeWaves

/-- Componentwise negation of a complex wavevector. -/
def negVec (ζ : ComplexVec 3) : ComplexVec 3 := ⟨-ζ.re, -ζ.im⟩

theorem cdotND_negVec (ζ : ComplexVec 3) : cdotND (negVec ζ) (negVec ζ) = cdotND ζ ζ := by
  simp [cdotND, negVec]

theorem cgoPlaneWaveND_negVec (ζ : ComplexVec 3) (x : R3) :
    cgoPlaneWaveND (negVec ζ) x = Complex.exp (-Complex.I * evalRND ζ x) := by
  unfold cgoPlaneWaveND evalRND negVec
  simp only [inner_neg_left, Complex.ofReal_neg]
  congr 1
  ring

theorem contDiff_cgoPlaneWaveND (ζ : ComplexVec 3) : ContDiff ℝ 2 (cgoPlaneWaveND ζ) := by
  have h : cgoPlaneWaveND ζ = fun y => Complex.exp ((Complex.I • evalRCLMND ζ) y) := by
    ext y
    simp [cgoPlaneWaveND]
  rw [h]
  exact (Complex.I • evalRCLMND ζ).contDiff.cexp

/-- Every complex plane wave `e^{iζ·x}` with `ζ·ζ = k²` (propagating / Helmholtz branch) or
`ζ·ζ = -k²` (evanescent / Yukawa branch) solves `Δ²u = k⁴u` everywhere on `ℝ³`. -/
theorem biharmonic_cgoPlaneWaveND {ζ : ComplexVec 3} {k : ℝ}
    (hζ : cdotND ζ ζ = (k : ℂ) ^ 2 ∨ cdotND ζ ζ = -(k : ℂ) ^ 2) (x : R3) :
    Δ (Δ (cgoPlaneWaveND ζ)) x = (k : ℂ) ^ 4 * cgoPlaneWaveND ζ x := by
  set c := cdotND ζ ζ
  have hΔ : Δ (cgoPlaneWaveND ζ) = (-c) • cgoPlaneWaveND ζ := by
    ext y
    have := laplacian_cgoPlaneWaveND ζ y
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination this
  rw [hΔ, laplacian_smul (-c) (contDiff_cgoPlaneWaveND ζ).contDiffAt, smul_eq_mul]
  have := laplacian_cgoPlaneWaveND ζ x
  have hc : c ^ 2 = (k : ℂ) ^ 4 := by
    rcases hζ with h | h <;> rw [h] <;> ring
  linear_combination (-c) * this + cgoPlaneWaveND ζ x * hc

/-- The incident plane wave `e^{ik⟨x,θ⟩}` (`‖θ‖ = 1`) solves `Δ²u = k⁴u`. -/
theorem biharmonic_planeWaveFun (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (x : R3) :
    Δ (Δ (planeWaveFun k θ)) x = (k : ℂ) ^ 4 * planeWaveFun k θ x := by
  let ζ : ComplexVec 3 := ⟨k • θ, 0⟩
  have hfun : planeWaveFun k θ = cgoPlaneWaveND ζ := by
    ext y
    simp only [planeWaveFun, cgoPlaneWaveND, evalRND, ζ, inner_zero_left, Complex.ofReal_zero,
      mul_zero, add_zero, real_inner_smul_left, Complex.ofReal_mul, real_inner_comm θ y]
    ring_nf
  have hc : cdotND ζ ζ = (k : ℂ) ^ 2 := by
    simp only [cdotND, ζ, inner_zero_left, inner_zero_right, sub_zero, add_zero,
      Complex.ofReal_zero, mul_zero, real_inner_self_eq_norm_sq]
    have : ‖k • θ‖ ^ 2 = k ^ 2 := by rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs]
    exact_mod_cast this
  rw [hfun]
  exact biharmonic_cgoPlaneWaveND (Or.inl hc) x

/-- Incoming CGO wavevector `-ζ₁` of the Sylvester–Uhlmann pair (main's `cgoVec1ND`, `d = 3`). -/
def cgoIn (ξ : R3) (k s : ℝ) : ComplexVec 3 := negVec (cgoVec1ND (le_refl 3) ξ k s)

/-- Outgoing CGO wavevector `ζ₂` of the Sylvester–Uhlmann pair (main's `cgoVec2ND`, `d = 3`). -/
def cgoOut (ξ : R3) (k s : ℝ) : ComplexVec 3 := cgoVec2ND (le_refl 3) ξ k s

/-- **CGO pair for the plate operator:** for every `ξ ∈ ℝ³`, `k`, and `s ≥ 0`, the waves
`u₁ = e^{i(-ζ₁)·x}` and `u₂ = e^{iζ₂·x}` both solve `Δ²u = k⁴u`, their product is
`e^{-i⟨ξ,x⟩}`, and their imaginary wavevectors have length at least `s`. -/
theorem cgo_pair_biharmonic (ξ : R3) (k : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∀ x, Δ (Δ (cgoPlaneWaveND (cgoIn ξ k s))) x =
      (k : ℂ) ^ 4 * cgoPlaneWaveND (cgoIn ξ k s) x) ∧
    (∀ x, Δ (Δ (cgoPlaneWaveND (cgoOut ξ k s))) x =
      (k : ℂ) ^ 4 * cgoPlaneWaveND (cgoOut ξ k s) x) ∧
    (∀ x, cgoPlaneWaveND (cgoIn ξ k s) x * cgoPlaneWaveND (cgoOut ξ k s) x =
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) ∧
    s ≤ ‖(cgoIn ξ k s).im‖ ∧ s ≤ ‖(cgoOut ξ k s).im‖ := by
  have hn2 : ‖cgoFrameND (le_refl 3) ξ (idx2 (le_refl 3))‖ = 1 :=
    (cgoFrameND (le_refl 3) ξ).orthonormal.1 _
  have hβ := cgoBetaND_ge_self ξ hs
  have hβ0 : 0 ≤ cgoBetaND ξ s := hs.trans hβ
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · refine biharmonic_cgoPlaneWaveND (Or.inl ?_) x
    rw [cgoIn, cdotND_negVec, cdotND_cgoVec1ND_self]
  · exact biharmonic_cgoPlaneWaveND (Or.inl (cdotND_cgoVec2ND_self _ ξ k s)) x
  · rw [cgoIn, cgoOut, cgoPlaneWaveND_negVec, cgoPlaneWaveND]
    exact cgoPlaneWaveND_cancel (le_refl 3) ξ k s x
  · simp only [cgoIn, negVec, norm_neg, cgoVec1ND, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hβ0, hn2, mul_one]
    exact hβ
  · simp only [cgoOut, cgoVec2ND, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0, hn2, mul_one]
    exact hβ

/-- Born-level CGO data `∫ η u₁ u₂` of a contrast `η`. -/
def bornCGOData (η : R3 → ℂ) (ξ : R3) (k s : ℝ) : ℂ :=
  ∫ x, η x * (cgoPlaneWaveND (cgoIn ξ k s) x * cgoPlaneWaveND (cgoOut ξ k s) x)

theorem integral_exp_inner_eq_fourier (f : R3 → ℂ) (ξ : R3) :
    ∫ x, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * f x = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  congr 1
  rw [real_inner_comm]
  push_cast
  field_simp

/-- **Born CGO recovery:** for every `s ≥ 0` the CGO data equal `𝓕 η (ξ / 2π)`. -/
theorem bornCGOData_eq_fourier (η : R3 → ℂ) (ξ : R3) (k : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    bornCGOData η ξ k s = 𝓕 η ((2 * Real.pi)⁻¹ • ξ) := by
  rw [← integral_exp_inner_eq_fourier, bornCGOData]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [(cgo_pair_biharmonic ξ k hs).2.2.1 x, mul_comm]

end FreeWaves

/-! ### Section 4: Far field, Born approximation and Fourier recovery -/

section FarField

/-- Scattered plate field `k⁴ ∫ bihGreen3D k (x - y) η(y) w(y) dy` of the source `η w`. -/
def scatteredField (k : ℝ) (η w : R3 → ℂ) (x : R3) : ℂ :=
  (k : ℂ) ^ 4 * ∫ y, bihGreen3D k (x - y) * (η y * w y)

/-- Far-field amplitude `(k²/8π) ∫ e^{-ik⟨y,ω⟩} η(y) w(y) dy`. -/
def farFieldAmp (k : ℝ) (η w : R3 → ℂ) (ω : R3) : ℂ :=
  ((k ^ 2 / (8 * Real.pi) : ℝ) : ℂ) *
    ∫ y, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * (η y * w y)

/-- Born far field: the far-field amplitude with the incident wave `e^{ik⟨y,θ⟩}` as field. -/
def bornFarField (k : ℝ) (η : R3 → ℂ) (ω θ : R3) : ℂ :=
  farFieldAmp k η (planeWaveFun k θ) ω

/-- Far-field error rate `(k²/2) ((2R + kR²)/(4π) / r + e^{-kr/2}/(2π))`. -/
def farFieldRate (k R r : ℝ) : ℝ :=
  k ^ 2 / 2 * ((2 * R + k * R ^ 2) / (4 * Real.pi) / r + Real.exp (-(k * r / 2)) / (2 * Real.pi))

theorem tendsto_farFieldRate {k : ℝ} (hk : 0 < k) (R : ℝ) :
    Tendsto (farFieldRate k R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => (2 * R + k * R ^ 2) / (4 * Real.pi) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun r : ℝ => Real.exp (-(k * r / 2))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact (tendsto_id.const_mul_atTop hk).atTop_div_const two_pos
  have := ((h1.add (h2.div_const (2 * Real.pi))).const_mul (k ^ 2 / 2))
  simp only [zero_div, add_zero, mul_zero] at this
  exact this

/-- **Pointwise far-field kernel bound:** for `‖ω‖ = 1`, `‖y‖ ≤ R`, `r ≥ 2R`,
`‖r e^{-ikr} k⁴ bihGreen3D k (rω - y) - (k²/8π) e^{-ik⟨y,ω⟩}‖ ≤ farFieldRate k R r`. -/
theorem norm_farKernel_sub_le {k : ℝ} (hk : 0 < k) {ω y : R3} {R r : ℝ} (hω : ‖ω‖ = 1)
    (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖(r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
          ((k : ℂ) ^ 4 * bihGreen3D k (r • ω - y)) -
        ((k ^ 2 / (8 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ ≤ farFieldRate k R r := by
  have hr0 : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hz0 : 0 < ‖r • ω - y‖ := lt_of_lt_of_le (by linarith) hhalf
  set E := Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) with hE
  set A := helmholtzGreen3D k (r • ω - y) -
    Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) with hA
  set Y := yukawaGreen3D k (r • ω - y) with hY
  have hEe : E * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) = 1 := by
    rw [hE, ← Complex.exp_add]
    simp
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hid : (r : ℂ) * E * ((k : ℂ) ^ 4 * bihGreen3D k (r • ω - y)) -
      ((k ^ 2 / (8 * Real.pi) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) =
      ((k ^ 2 / 2 : ℝ) : ℂ) * ((r : ℂ) * E * A - (r : ℂ) * E * Y) := by
    have hG : helmholtzGreen3D k (r • ω - y) = A +
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) := by rw [hA]; ring
    set Ex := Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))
    set e2 := Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))
    have hm : (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2)⁻¹ = (k : ℂ) ^ 2 / 2 := by field_simp
    have ha : (r : ℂ) * ((4 * Real.pi * r : ℝ) : ℂ)⁻¹ = (4 * (Real.pi : ℂ))⁻¹ := by
      push_cast; field_simp
    have hd : ((k ^ 2 / (8 * Real.pi) : ℝ) : ℂ) = (k : ℂ) ^ 2 / 2 * (4 * (Real.pi : ℂ))⁻¹ := by
      push_cast; field_simp; ring
    have hk2 : ((k ^ 2 / 2 : ℝ) : ℂ) = (k : ℂ) ^ 2 / 2 := by push_cast; ring
    rw [bihGreen3D, hG, div_eq_mul_inv, div_eq_mul_inv Ex, hk2]
    linear_combination ((r : ℂ) * E * (A - Y) + e2 * (4 * (Real.pi : ℂ))⁻¹) * hm +
      e2 * (E * Ex) * ((k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2)⁻¹) * ha +
      e2 * (4 * (Real.pi : ℂ))⁻¹ * ((k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2)⁻¹) * hEe - e2 * hd
  rw [hid]
  have hEn : ‖E‖ = 1 := by
    rw [hE, Complex.norm_exp]
    simp
  have hAn : ‖A‖ ≤ (2 * R + |k| * R ^ 2) / (4 * Real.pi * r ^ 2) :=
    norm_helmholtzGreen3D_sub_asymptotic_le k hω hy hR hr
  have hYn : ‖Y‖ ≤ Real.exp (-(k * r / 2)) / (4 * Real.pi * (r / 2)) := by
    rw [hY, yukawaGreen3D, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have he : Real.exp (-k * ‖r • ω - y‖) ≤ Real.exp (-(k * r / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact div_le_div₀ (Real.exp_pos _).le he (by positivity)
      (by nlinarith [Real.pi_pos])
  rw [abs_of_pos hk] at hAn
  calc ‖((k ^ 2 / 2 : ℝ) : ℂ) * ((r : ℂ) * E * A - (r : ℂ) * E * Y)‖
      ≤ k ^ 2 / 2 * (r * ‖A‖ + r * ‖Y‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, hEn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, mul_one]
    _ ≤ k ^ 2 / 2 * (r * ((2 * R + k * R ^ 2) / (4 * Real.pi * r ^ 2)) +
          r * (Real.exp (-(k * r / 2)) / (4 * Real.pi * (r / 2)))) := by
        gcongr
    _ = farFieldRate k R r := by
        rw [farFieldRate]
        field_simp
        ring

theorem integrable_mul_of_bdd {η w : R3 → ℂ} (hη : Integrable η)
    (hw : AEStronglyMeasurable w volume) {M : ℝ} (hM : ∀ y, ‖w y‖ ≤ M) :
    Integrable (fun y => η y * w y) volume :=
  hη.mul_bdd hw (Eventually.of_forall hM)

theorem integrable_bihGreen_mul {k : ℝ} (hk : 0 < k) (x : R3) {F : R3 → ℂ}
    (hF : Integrable F volume) : Integrable (fun y => bihGreen3D k (x - y) * F y) volume :=
  hF.bdd_mul
    ((measurable_bihGreen3D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => norm_bihGreen3D_le hk (x - y))

theorem integrable_exp_mul (k : ℝ) (ω : R3) {F : R3 → ℂ} (hF : Integrable F volume) :
    Integrable (fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * F y) volume := by
  refine hF.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Complex.norm_exp]
  simp

/-- **Outgoing far field of the plate equation:** for a contrast `η ∈ L¹` supported in
`closedBall 0 R` and any bounded measurable field `w`,
`r e^{-ikr} scatteredField k η w (rω) → farFieldAmp k η w ω` as `r → ∞` (`‖ω‖ = 1`). -/
theorem tendsto_scatteredField_farField {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    {η w : R3 → ℂ} (hη : Integrable η volume) (hsupp : ∀ y, R < ‖y‖ → η y = 0)
    (hw : AEStronglyMeasurable w volume) {M : ℝ} (hM : ∀ y, ‖w y‖ ≤ M) {ω : R3}
    (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        scatteredField k η w (r • ω)) atTop (𝓝 (farFieldAmp k η w ω)) := by
  set F : R3 → ℂ := fun y => η y * w y with hFdef
  have hF : Integrable F volume := integrable_mul_of_bdd hη hw hM
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_farFieldRate hk R).mul_const (∫ y, ‖F y‖)
  rw [zero_mul] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (2 * R)] with r hr
  set c : ℂ := (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) * (k : ℂ) ^ 4
  set d : ℂ := ((k ^ 2 / (8 * Real.pi) : ℝ) : ℂ)
  have h1 : (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
      scatteredField k η w (r • ω) = ∫ y, c * (bihGreen3D k (r • ω - y) * F y) := by
    rw [integral_const_mul, scatteredField]
    ring
  have h2 : farFieldAmp k η w ω =
      ∫ y, d * (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * F y) := by
    rw [integral_const_mul, farFieldAmp]
  rw [h1, h2, ← integral_sub ((integrable_bihGreen_mul hk _ hF).const_mul c)
    ((integrable_exp_mul k ω hF).const_mul d)]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hF.norm).const_mul _) (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · have hk' := norm_farKernel_sub_le hk hω hy hR hr
    calc ‖c * (bihGreen3D k (r • ω - y) * F y) -
          d * (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * F y)‖
        = ‖((r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
            ((k : ℂ) ^ 4 * bihGreen3D k (r • ω - y)) -
            d * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) * F y‖ := by
          congr 1; ring
      _ ≤ farFieldRate k R r * ‖F y‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hk' (norm_nonneg _)
  · have hFy : F y = 0 := by simp [hFdef, hsupp y (lt_of_not_ge hy)]
    simp [hFy]

/-- **Born far field = Fourier transform on the Ewald sphere:**
`bornFarField k η ω θ = (k²/8π) 𝓕 η ((k/2π)(ω - θ))`. -/
theorem bornFarField_eq_fourier (k : ℝ) (η : R3 → ℂ) (ω θ : R3) :
    bornFarField k η ω θ =
      ((k ^ 2 / (8 * Real.pi) : ℝ) : ℂ) * 𝓕 η ((k / (2 * Real.pi)) • (ω - θ)) := by
  rw [bornFarField, farFieldAmp, Real.fourier_eq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [planeWaveFun, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    real_inner_smul_right]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp1 : Complex.exp (↑(2 * Real.pi * -((k / (2 * Real.pi)) * ⟪x, ω - θ⟫)) * Complex.I) =
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, ω - θ⟫ : ℂ))) := by
    congr 1; push_cast; field_simp
  rw [hexp1, ← mul_assoc, mul_comm (Complex.exp _) (η x), mul_assoc, ← Complex.exp_add,
    mul_comm (η x)]
  congr 2
  rw [inner_sub_right]
  push_cast
  ring

/-- **Ewald coverage:** every `‖ξ‖ ≤ k/π` is `(k/2π)(ω - θ)` for some unit `ω, θ`. -/
theorem exists_ewald_directions {k : ℝ} (hk : 0 < k) {ξ : R3} (hξ : ‖ξ‖ ≤ k / Real.pi) :
    ∃ ω θ : R3, ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧ (k / (2 * Real.pi)) • (ω - θ) = ξ := by
  set e : R3 := cgoFrameND (le_refl 3) ξ (idx1 (le_refl 3)) with he
  have he1 : ‖e‖ = 1 := (cgoFrameND (le_refl 3) ξ).orthonormal.1 _
  have hξe : ⟪ξ, e⟫ = 0 :=
    cgoFrameND_inner_ne_zero (le_refl 3) ξ (idx0_ne_idx1 (le_refl 3)).symm
  set p : R3 := (Real.pi / k) • ξ with hp
  have hpn : ‖p‖ ≤ 1 := by
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc Real.pi / k * ‖ξ‖ ≤ Real.pi / k * (k / Real.pi) :=
          mul_le_mul_of_nonneg_left hξ (by positivity)
      _ = 1 := by field_simp
  set c : ℝ := Real.sqrt (1 - ‖p‖ ^ 2) with hc
  have hc2 : c ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg p])
  have hpe : ⟪p, e⟫ = 0 := by rw [hp, real_inner_smul_left, hξe, mul_zero]
  have hpξ : p = (Real.pi / k) • ξ := hp
  clear_value c p e
  have hunit : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ‖σ • p + c • e‖ = 1 := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hsq : ‖σ • p + c • e‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hpe, he1, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hσ2,
        hc2]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  refine ⟨(1 : ℝ) • p + c • e, (-1 : ℝ) • p + c • e, hunit 1 (Or.inl rfl),
    hunit (-1) (Or.inr rfl), ?_⟩
  have hdiff : (1 : ℝ) • p + c • e - ((-1 : ℝ) • p + c • e) = (2 * Real.pi / k) • ξ := by
    rw [hpξ, smul_smul, smul_smul]
    have : (2 * Real.pi / k) = 1 * (Real.pi / k) - (-1) * (Real.pi / k) := by ring
    rw [this, sub_smul]
    abel
  rw [hdiff, smul_smul]
  have : k / (2 * Real.pi) * (2 * Real.pi / k) = 1 := by field_simp
  rw [this, one_smul]

/-- **Closed-form Born inversion:** if `(k/2π)(ω - θ) = ξ` then
`𝓕 η ξ = (8π/k²) bornFarField k η ω θ`. -/
theorem fourier_eq_of_bornFarField {k : ℝ} (hk : k ≠ 0) (η : R3 → ℂ) {ω θ ξ : R3}
    (hξ : (k / (2 * Real.pi)) • (ω - θ) = ξ) :
    𝓕 η ξ = ((8 * Real.pi / k ^ 2 : ℝ) : ℂ) * bornFarField k η ω θ := by
  rw [bornFarField_eq_fourier, hξ, ← mul_assoc, ← Complex.ofReal_mul]
  have : 8 * Real.pi / k ^ 2 * (k ^ 2 / (8 * Real.pi)) = 1 := by field_simp
  rw [this, Complex.ofReal_one, one_mul]

/-- **`O(δ)` stability of the closed-form inversion** under far-field noise of size `δ`. -/
theorem norm_fourier_sub_le_of_noisy {k : ℝ} (hk : k ≠ 0) (η : R3 → ℂ) {ω θ ξ : R3}
    (hξ : (k / (2 * Real.pi)) • (ω - θ) = ξ) {D : ℂ} {δ : ℝ}
    (hD : ‖D - bornFarField k η ω θ‖ ≤ δ) :
    ‖((8 * Real.pi / k ^ 2 : ℝ) : ℂ) * D - 𝓕 η ξ‖ ≤ 8 * Real.pi / k ^ 2 * δ := by
  rw [fourier_eq_of_bornFarField hk η hξ, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hD (by positivity)

/-- **Uniqueness from multi-frequency Born far-field data:** two contrasts in `L¹ ∩ L²` whose
Born far fields agree for every `k > 0` and all unit `ω, θ` are equal almost everywhere. -/
theorem contrast_ae_eq_of_bornFarField {η₁ η₂ : R3 → ℂ} (h₁ : Integrable η₁ volume)
    (h₁' : MemLp η₁ 2 volume) (h₂ : Integrable η₂ volume) (h₂' : MemLp η₂ 2 volume)
    (hdata : ∀ k : ℝ, 0 < k → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      bornFarField k η₁ ω θ = bornFarField k η₂ ω θ) :
    η₁ =ᵐ[volume] η₂ := by
  have hF : ∀ ξ : R3, 𝓕 η₁ ξ = 𝓕 η₂ ξ := by
    intro ξ
    set k : ℝ := Real.pi * ‖ξ‖ + 1 with hkdef
    have hk : 0 < k := by positivity
    have hξ : ‖ξ‖ ≤ k / Real.pi := by
      rw [hkdef, add_div, mul_div_cancel_left₀ _ Real.pi_ne_zero]
      linarith [div_pos one_pos Real.pi_pos]
    obtain ⟨ω, θ, hω, hθ, hξ'⟩ := exists_ewald_directions hk hξ
    rw [fourier_eq_of_bornFarField hk.ne' η₁ hξ', fourier_eq_of_bornFarField hk.ne' η₂ hξ',
      hdata k hk ω θ hω hθ]
  have hLp : (𝓕 (h₁'.toLp η₁) : L2R 3) = 𝓕 (h₂'.toLp η₂) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd h₁ h₁', fourier_ae_eq_L2_Rd h₂ h₂'] with ζ a b
    rw [← a, ← b, hF ζ]
  have hLp_eq : h₁'.toLp η₁ = h₂'.toLp η₂ := (Lp.fourierTransformₗᵢ (Rd 3) ℂ).injective hLp
  filter_upwards [h₁'.coeFn_toLp, h₂'.coeFn_toLp, (Lp.ext_iff.mp hLp_eq)] with x hx1 hx2 hxeq
  rw [← hx1, ← hx2, hxeq]

end FarField

/-! ### Section 5: Nonlinear Lippmann–Schwinger equation -/

section Nonlinear

/-- Contraction ratio `q = k³ ‖η‖₁ / (4π)` of the plate Lippmann–Schwinger operator on bounded
fields (from `‖bihGreen3D k‖ ≤ (4πk)⁻¹`). -/
def lsRatio (k : ℝ) (η : R3 → ℂ) : ℝ := k ^ 3 * (∫ y, ‖η y‖) / (4 * Real.pi)

theorem lsRatio_nonneg {k : ℝ} (hk : 0 ≤ k) (η : R3 → ℂ) : 0 ≤ lsRatio k η := by
  unfold lsRatio
  have : 0 ≤ ∫ y, ‖η y‖ := integral_nonneg fun _ => norm_nonneg _
  positivity

/-- `u` solves the plate Lippmann–Schwinger equation
`u(x) = e^{ik⟨x,θ⟩} + k⁴ ∫ bihGreen3D k (x - y) η(y) u(y) dy` at every `x`. -/
def IsBihLS (k : ℝ) (θ : R3) (η u : R3 → ℂ) : Prop :=
  ∀ x, u x = planeWaveFun k θ x + scatteredField k η u x

/-- `‖scatteredField k η w x‖ ≤ q M` whenever `‖w‖ ≤ M`. -/
theorem norm_scatteredField_le {k : ℝ} (hk : 0 < k) {η w : R3 → ℂ} (hη : Integrable η volume)
    {M : ℝ} (hM : ∀ y, ‖w y‖ ≤ M) (x : R3) :
    ‖scatteredField k η w x‖ ≤ lsRatio k η * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hint : ‖∫ y, bihGreen3D k (x - y) * (η y * w y)‖ ≤ ∫ y, (4 * Real.pi * k)⁻¹ * M * ‖η y‖ := by
    refine norm_integral_le_of_norm_le (hη.norm.const_mul _) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul]
    calc ‖bihGreen3D k (x - y)‖ * (‖η y‖ * ‖w y‖) ≤ (4 * Real.pi * k)⁻¹ * (‖η y‖ * M) := by
          gcongr
          · exact norm_bihGreen3D_le hk _
          · exact hM y
      _ = (4 * Real.pi * k)⁻¹ * M * ‖η y‖ := by ring
  rw [scatteredField, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  calc k ^ 4 * ‖∫ y, bihGreen3D k (x - y) * (η y * w y)‖
      ≤ k ^ 4 * ∫ y, (4 * Real.pi * k)⁻¹ * M * ‖η y‖ :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = lsRatio k η * M := by
        rw [integral_const_mul, lsRatio]
        field_simp

theorem scatteredField_sub {k : ℝ} (hk : 0 < k) {η u v : R3 → ℂ} (hη : Integrable η volume)
    (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume)
    {Mu Mv : ℝ} (hMu : ∀ y, ‖u y‖ ≤ Mu) (hMv : ∀ y, ‖v y‖ ≤ Mv) (x : R3) :
    scatteredField k η u x - scatteredField k η v x = scatteredField k η (u - v) x := by
  have i1 := integrable_bihGreen_mul hk x (integrable_mul_of_bdd hη hu hMu)
  have i2 := integrable_bihGreen_mul hk x (integrable_mul_of_bdd hη hv hMv)
  simp only [scatteredField, ← mul_sub, ← integral_sub i1 i2, Pi.sub_apply]

private theorem bddAbove_norm {f : R3 → ℂ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    BddAbove (Set.range fun x => ‖f x‖) :=
  ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩

/-- **Uniqueness of bounded solutions** of the plate Lippmann–Schwinger equation when
`q = k³ ‖η‖₁ / (4π) < 1`. -/
theorem bihLS_unique {k : ℝ} (hk : 0 < k) {θ : R3} {η u v : R3 → ℂ}
    (hη : Integrable η volume) (hq : lsRatio k η < 1)
    (hu : IsBihLS k θ η u) (hv : IsBihLS k θ η v)
    (hum : AEStronglyMeasurable u volume) (hvm : AEStronglyMeasurable v volume)
    {Mu Mv : ℝ} (hMu : ∀ y, ‖u y‖ ≤ Mu) (hMv : ∀ y, ‖v y‖ ≤ Mv) : u = v := by
  have hw : ∀ x, (u - v) x = scatteredField k η (u - v) x := fun x => by
    rw [← scatteredField_sub hk hη hum hvm hMu hMv, Pi.sub_apply, hu x, hv x]
    ring
  have hMw : ∀ y, ‖(u - v) y‖ ≤ Mu + Mv := fun y =>
    (norm_sub_le _ _).trans (add_le_add (hMu y) (hMv y))
  have hB := bddAbove_norm hMw
  set S := ⨆ x, ‖(u - v) x‖ with hS
  have hle : ∀ x, ‖(u - v) x‖ ≤ S := fun x => le_ciSup hB x
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hle 0)
  have hpt : ∀ x, ‖(u - v) x‖ ≤ lsRatio k η * S := fun x => by
    rw [hw x]
    exact norm_scatteredField_le hk hη hle x
  have hSS : S ≤ lsRatio k η * S := ciSup_le hpt
  have hSz : S ≤ 0 := by nlinarith [lsRatio_nonneg hk.le η]
  funext x
  have := (hle x).trans hSz
  have h0 : (u - v) x = 0 := norm_le_zero_iff.mp this
  simpa [sub_eq_zero] using h0

/-- **Born error for the plate equation:** every bounded solution satisfies
`‖u(x) - e^{ik⟨x,θ⟩}‖ ≤ q / (1 - q)` at every `x`, `q = k³ ‖η‖₁ / (4π) < 1`. -/
theorem norm_bihLS_sub_planeWave_le {k : ℝ} (hk : 0 < k) {θ : R3} {η u : R3 → ℂ}
    (hη : Integrable η volume) (hq : lsRatio k η < 1) (hu : IsBihLS k θ η u)
    {M : ℝ} (hM : ∀ y, ‖u y‖ ≤ M) (x : R3) :
    ‖u x - planeWaveFun k θ x‖ ≤ lsRatio k η / (1 - lsRatio k η) := by
  have hd : ∀ y, u y - planeWaveFun k θ y = scatteredField k η u y := fun y => by
    rw [hu y]; ring
  have hMd : ∀ y, ‖u y - planeWaveFun k θ y‖ ≤ M + 1 := fun y =>
    (norm_sub_le _ _).trans (add_le_add (hM y) (norm_planeWaveFun k θ y).le)
  have hB := bddAbove_norm (f := fun y => u y - planeWaveFun k θ y) hMd
  set S := ⨆ y, ‖u y - planeWaveFun k θ y‖ with hS
  have hle : ∀ y, ‖u y - planeWaveFun k θ y‖ ≤ S := fun y => le_ciSup hB y
  have hu1 : ∀ y, ‖u y‖ ≤ 1 + S := fun y => by
    calc ‖u y‖ = ‖planeWaveFun k θ y + (u y - planeWaveFun k θ y)‖ := by ring_nf
      _ ≤ ‖planeWaveFun k θ y‖ + ‖u y - planeWaveFun k θ y‖ := norm_add_le _ _
      _ ≤ 1 + S := by rw [norm_planeWaveFun]; linarith [hle y]
  have hpt : ∀ y, ‖u y - planeWaveFun k θ y‖ ≤ lsRatio k η * (1 + S) := fun y => by
    rw [hd y]
    exact norm_scatteredField_le hk hη hu1 y
  have hSS : S ≤ lsRatio k η * (1 + S) := ciSup_le hpt
  have h1q : 0 < 1 - lsRatio k η := by linarith
  rw [le_div_iff₀ h1q]
  nlinarith [hle x]

/-- **Far-field Born error:** `‖farFieldAmp k η u ω - bornFarField k η ω θ‖ ≤
(k²/8π) ‖η‖₁ q/(1 - q)` for every bounded measurable solution `u`. -/
theorem norm_farFieldAmp_sub_born_le {k : ℝ} (hk : 0 < k) {θ : R3} {η u : R3 → ℂ}
    (hη : Integrable η volume) (hq : lsRatio k η < 1) (hu : IsBihLS k θ η u)
    (hum : AEStronglyMeasurable u volume) {M : ℝ} (hM : ∀ y, ‖u y‖ ≤ M) (ω : R3) :
    ‖farFieldAmp k η u ω - bornFarField k η ω θ‖ ≤
      k ^ 2 / (8 * Real.pi) * (∫ y, ‖η y‖) * (lsRatio k η / (1 - lsRatio k η)) := by
  have hpw : AEStronglyMeasurable (planeWaveFun k θ) volume := by
    unfold planeWaveFun; fun_prop
  have i1 := integrable_exp_mul k ω (integrable_mul_of_bdd hη hum hM)
  have i2 := integrable_exp_mul k ω (integrable_mul_of_bdd hη hpw
    (fun y => (norm_planeWaveFun k θ y).le))
  set ε := lsRatio k η / (1 - lsRatio k η)
  rw [bornFarField, farFieldAmp, farFieldAmp, ← mul_sub, ← integral_sub i1 i2, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hη.norm.mul_const _) (Eventually.of_forall fun y => ?_)
  have hexp : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  calc ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * (η y * u y) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * (η y * planeWaveFun k θ y)‖
      = ‖η y‖ * ‖u y - planeWaveFun k θ y‖ := by
        rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, hexp, one_mul]
    _ ≤ ‖η y‖ * ε :=
        mul_le_mul_of_nonneg_left (norm_bihLS_sub_planeWave_le hk hη hq hu hM y) (norm_nonneg _)

end Nonlinear

/-! ### Section 6: Witness -/

section Witness

/-- Unit-ball contrast `η = 1_{closedBall 0 1}`. -/
def ballContrast : R3 → ℂ := (Metric.closedBall (0 : R3) 1).indicator fun _ => (1 : ℂ)

/-- **Witness:** the unit-ball contrast meets every hypothesis above (`L¹`, `L²`, support in
`closedBall 0 1`) and has nonzero forward Born far field `(k²/8π)(4π/3)` for `k > 0`. -/
theorem ballContrast_witness {k : ℝ} (hk : 0 < k) (θ : R3) :
    Integrable ballContrast volume ∧ MemLp ballContrast 2 volume ∧
      (∀ y, 1 < ‖y‖ → ballContrast y = 0) ∧
      bornFarField k ballContrast θ θ = ((k ^ 2 / (8 * Real.pi) : ℝ) : ℂ) *
        ((4 * Real.pi / 3 : ℝ) : ℂ) ∧
      bornFarField k ballContrast θ θ ≠ 0 := by
  have hmeas : MeasurableSet (Metric.closedBall (0 : R3) 1) := measurableSet_closedBall
  have hfin : volume (Metric.closedBall (0 : R3) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hvol : volume.real (Metric.closedBall (0 : R3) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, volume_closedBall_R3 0 zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  have hfwd : bornFarField k ballContrast θ θ =
      ((k ^ 2 / (8 * Real.pi) : ℝ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ) := by
    rw [bornFarField_eq_fourier, sub_self, smul_zero, Real.fourier_eq]
    congr 1
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    rw [ballContrast, integral_indicator_const _ hmeas, hvol, Complex.real_smul, mul_one]
  refine ⟨(integrable_indicator_iff hmeas).mpr (integrableOn_const hfin),
    memLp_indicator_const 2 hmeas.nullMeasurableSet 1 (Or.inr hfin), fun y hy => ?_, hfwd, ?_⟩
  · exact Set.indicator_of_notMem (by simpa using hy) _
  · rw [hfwd]
    have hpi := Real.pi_pos
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr (by positivity))

end Witness

end MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D
