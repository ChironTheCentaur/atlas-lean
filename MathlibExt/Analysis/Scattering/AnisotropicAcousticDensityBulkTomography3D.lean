/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Anisotropic Acoustic Density + Bulk-Modulus Tomography in 3D (first Born)

Track F, rung F4. The acoustic medium
`∇·((1 - a_ρ) ∇u) + k² (1 + a_κ) u = 0` on `ℝ³`
(`a_ρ = 1 - ρ₀/ρ` density contrast, `a_κ = κ₀/κ - 1` compressibility contrast) illuminated by the
plane wave `u₀ = e^{ik⟨x,θ⟩}` has, to first order in `(a_κ, a_ρ)`, the scattered source
`S = k² a_κ u₀ - ∇·(a_ρ ∇u₀)` and far-field pattern
$$A_\infty(\omega,\theta)
  = \frac{k^2}{4\pi}\Bigl[\widehat{a_\kappa}(k(\omega-\theta))
     + \langle\omega,\theta\rangle\,\widehat{a_\rho}(k(\omega-\theta))\Bigr],$$
with the physics Fourier transform `â(ξ) = ∫ e^{-i⟨ξ,y⟩} a(y) dy` (`bornAmplitude`).

## Main results

1. `farField_acousticBornSource_eq`: the far-field integral `(4π)⁻¹ ∫ e^{-ik⟨y,ω⟩} S(y) dy` of the
   divergence-form Born source equals the displayed formula `acousticBornFarField`, for integrable
   `a_κ` and `C¹` compactly supported `a_ρ` (integration by parts in each coordinate).
2. `inner_eq_of_momentumTransfer`: for unit `ω, θ` with `k(ω - θ) = ξ` the angle is **forced**,
   `⟨ω,θ⟩ = 1 - ‖ξ‖²/(2k²)`. Hence `sameFrequency_data_eq`: two angle pairs at one frequency that
   hit the same `ξ` give *identical* data, so single-frequency "dual-angle" decoupling is
   impossible.
3. `dualFrequency_exact_decoupling`: two frequencies `k₁ ≠ k₂` hitting the same `ξ ≠ 0` give the
   2×2 system `D_i = â_κ(ξ) + c_i â_ρ(ξ)` with determinant
   `c₁ - c₂ = (‖ξ‖²/2)(1/k₂² - 1/k₁²) ≠ 0`, solved in closed form by `decoupleBulk`,
   `decoupleDensity`; `dualFrequency_noisy_decoupling` gives the explicit conditioning.
4. `canonical_decoupling`, `canonical_noisy_decoupling`: at `k₁ = ‖ξ‖/√2` (`⟨ω,θ⟩ = 0`) and
   `k₂ = ‖ξ‖`: `â_κ(ξ) = (8π/‖ξ‖²) A_{k₁}`, `â_ρ(ξ) = 2((4π/‖ξ‖²) A_{k₂} - (8π/‖ξ‖²) A_{k₁})`,
   with noise amplification `8π/‖ξ‖²` and `24π/‖ξ‖²`.
5. `acoustic_reconstruction`: for Schwartz `a_κ, a_ρ`, both are the inverse Fourier transforms of
   explicit functions of the dual-frequency data (`recoveredBulkSpectrum`,
   `recoveredDensitySpectrum`); `acoustic_uniqueness` follows.
6. `acoustic_density_witness`: a smooth compactly supported bump pair for which the density term
   is visible in the data and all hypotheses of 1 and 5 hold.

## Scope

First-Born (linearised) model only, as in the target formula. The nonlinear acoustic forward map
and its Born remainder are not formalised here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: forward model -/

section Forward

/-- **First-Born acoustic far field** (poster's formula):
`A(ω,θ) = (k²/4π) [â_κ(k(ω-θ)) + ⟨ω,θ⟩ â_ρ(k(ω-θ))]`, with `â(k(ω-θ)) = bornAmplitude k a ω θ`. -/
def acousticBornFarField (k : ℝ) (aκ aρ : R3 → ℂ) (ω θ : R3) : ℂ :=
  ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
    (bornAmplitude k aκ ω θ + (⟪ω, θ⟫ : ℂ) * bornAmplitude k aρ ω θ)

/-- Coordinate partial derivative `∂_j f`. -/
def partialDir (j : Fin 3) (f : R3 → ℂ) (y : R3) : ℂ :=
  fderiv ℝ f y (EuclideanSpace.single j 1)

/-- Divergence-form term `∇·(a ∇u) = ∑_j ∂_j (a ∂_j u)`. -/
def densityDivTerm (a u : R3 → ℂ) (y : R3) : ℂ :=
  ∑ j : Fin 3, partialDir j (fun z => a z * partialDir j u z) y

/-- **First-Born acoustic source** `S = k² a_κ u₀ - ∇·(a_ρ ∇u₀)` for the incident plane wave
`u₀ = e^{ik⟨x,θ⟩}` in `∇·((1 - a_ρ)∇u) + k²(1 + a_κ)u = 0`. -/
def acousticBornSource (k : ℝ) (aκ aρ : R3 → ℂ) (θ : R3) (y : R3) : ℂ :=
  (k : ℂ) ^ 2 * aκ y * planeWaveFun k θ y - densityDivTerm aρ (planeWaveFun k θ) y

theorem hasFDerivAt_planeWaveFun (k : ℝ) (θ x : R3) :
    HasFDerivAt (planeWaveFun k θ)
      (planeWaveFun k θ x • ((Complex.I * (k : ℂ)) •
        (Complex.ofRealCLM.comp (innerSL ℝ θ)))) x := by
  have h1 : HasFDerivAt (fun y : R3 => ((⟪y, θ⟫ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ θ)) x := by
    have := (Complex.ofRealCLM.comp (innerSL ℝ θ)).hasFDerivAt (x := x)
    convert this using 1
    funext y
    simp [real_inner_comm]
  have h2 := (h1.const_mul (Complex.I * (k : ℂ))).cexp
  exact h2

theorem fderiv_planeWaveFun_apply (k : ℝ) (θ x v : R3) :
    fderiv ℝ (planeWaveFun k θ) x v =
      Complex.I * (k : ℂ) * (⟪v, θ⟫ : ℂ) * planeWaveFun k θ x := by
  rw [(hasFDerivAt_planeWaveFun k θ x).fderiv]
  simp [real_inner_comm]
  ring

theorem contDiff_planeWaveFun (k : ℝ) (θ : R3) : ContDiff ℝ ⊤ (planeWaveFun k θ) := by
  unfold planeWaveFun
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)))

theorem partialDir_planeWaveFun (k : ℝ) (θ : R3) (j : Fin 3) :
    partialDir j (planeWaveFun k θ) =
      fun x => Complex.I * (k : ℂ) * (θ j : ℂ) * planeWaveFun k θ x := by
  funext x
  rw [partialDir, fderiv_planeWaveFun_apply]
  simp [EuclideanSpace.inner_single_left]

theorem planeWaveFun_neg_mul (k : ℝ) (ω θ y : R3) :
    planeWaveFun (-k) ω y * planeWaveFun k θ y =
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω - θ⟫ : ℂ))) := by
  unfold planeWaveFun
  rw [← Complex.exp_add, inner_sub_right]
  congr 1
  push_cast
  ring

/-- **Born source → poster's formula.** The far-field integral of the divergence-form first-Born
acoustic source equals `acousticBornFarField`. -/
theorem farField_acousticBornSource_eq (k : ℝ) {aκ aρ : R3 → ℂ} (hκ : Integrable aκ)
    (hρ : ContDiff ℝ 1 aρ) (hρc : HasCompactSupport aρ) (ω θ : R3) :
    ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y, planeWaveFun (-k) ω y * acousticBornSource k aκ aρ θ y =
      acousticBornFarField k aκ aρ ω θ := by
  set u := planeWaveFun k θ with hu
  set f := planeWaveFun (-k) ω with hf
  set g : R3 → ℂ := fun z => aρ z * u z with hg
  set e := fun j : Fin 3 => (EuclideanSpace.single j (1 : ℝ) : R3)
  have hu1 : ContDiff ℝ 1 u := (contDiff_planeWaveFun k θ).of_le le_top
  have hf1 : ContDiff ℝ 1 f := (contDiff_planeWaveFun (-k) ω).of_le le_top
  have hg1 : ContDiff ℝ 1 g := hρ.mul hu1
  have hgc : HasCompactSupport g := hρc.mul_right
  have hgd : Differentiable ℝ g := hg1.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf1.differentiable one_ne_zero
  have hfb : ∀ y, ‖f y‖ = 1 := fun y => norm_planeWaveFun (-k) ω y
  have hfc : Continuous f := continuous_planeWaveFun (-k) ω
  -- the density flux is a constant multiple of `g`
  have hG : ∀ j : Fin 3, (fun z => aρ z * partialDir j u z) =
      fun z => (Complex.I * (k : ℂ) * (θ j : ℂ)) * g z := by
    intro j
    funext z
    rw [hu, partialDir_planeWaveFun]
    simp only [hg, hu]
    ring
  have hdiv : ∀ y, densityDivTerm aρ u y =
      ∑ j : Fin 3, (Complex.I * (k : ℂ) * (θ j : ℂ)) * fderiv ℝ g y (e j) := by
    intro y
    unfold densityDivTerm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG j, partialDir, fderiv_const_mul (hgd y)]
    rfl
  -- integration by parts in each coordinate
  have hibp : ∀ j : Fin 3, ∫ y, f y * fderiv ℝ g y (e j) =
      Complex.I * (k : ℂ) * (ω j : ℂ) * ∫ y, f y * g y := by
    intro j
    have hcont' : Continuous fun y => fderiv ℝ g y (e j) :=
      (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h1 : Integrable (fun y => fderiv ℝ f y (e j) * g y) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hgc.mul_left
      exact ((hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (hg1.continuous)
    have h2 : Integrable (fun y => f y * fderiv ℝ g y (e j)) :=
      Continuous.integrable_of_hasCompactSupport (hfc.mul hcont')
        (hgc.fderiv_apply (𝕜 := ℝ) (e j)).mul_left
    have h3 : Integrable (fun y => f y * g y) :=
      Continuous.integrable_of_hasCompactSupport (hfc.mul hg1.continuous) hgc.mul_left
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ => hfd x) (fun x _ => hgd x)]
    have hfe : ∀ y, fderiv ℝ f y (e j) = Complex.I * ((-k : ℝ) : ℂ) * (ω j : ℂ) * f y := by
      intro y
      rw [hf, fderiv_planeWaveFun_apply]
      simp [e, EuclideanSpace.inner_single_left]
    simp_rw [hfe, mul_assoc]
    rw [integral_const_mul]
    push_cast
    rw [integral_const_mul, integral_const_mul]
    ring
  have hfg : ∀ y, f y * g y = Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω - θ⟫ : ℂ))) * aρ y := by
    intro y
    rw [← planeWaveFun_neg_mul k ω θ y]
    simp only [hg, hf, hu]
    ring
  have hfκ : ∀ y, f y * ((k : ℂ) ^ 2 * aκ y * u y) =
      (k : ℂ) ^ 2 * (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω - θ⟫ : ℂ))) * aκ y) := by
    intro y
    rw [← planeWaveFun_neg_mul k ω θ y]
    simp only [hf, hu]
    ring
  have hint_κ : Integrable fun y =>
      (k : ℂ) ^ 2 * (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω - θ⟫ : ℂ))) * aκ y) := by
    refine Integrable.const_mul ?_ _
    refine hκ.bdd_mul (c := 1) ?_ (Eventually.of_forall fun y => ?_)
    · exact (Continuous.cexp (by fun_prop)).aestronglyMeasurable
    · rw [← planeWaveFun_neg_mul k ω θ y, norm_mul, norm_planeWaveFun, norm_planeWaveFun,
        one_mul]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Integrable fun y =>
      (Complex.I * (k : ℂ) * (θ j : ℂ)) * (f y * fderiv ℝ g y (e j)) := by
    intro j _
    refine Integrable.const_mul ?_ _
    exact Continuous.integrable_of_hasCompactSupport
      (hfc.mul ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (hgc.fderiv_apply (𝕜 := ℝ) (e j)).mul_left
  have hpt : ∀ y, f y * acousticBornSource k aκ aρ θ y =
      (k : ℂ) ^ 2 * (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω - θ⟫ : ℂ))) * aκ y) -
        ∑ j : Fin 3, (Complex.I * (k : ℂ) * (θ j : ℂ)) * (f y * fderiv ℝ g y (e j)) := by
    intro y
    rw [acousticBornSource, ← hu, hdiv y, mul_sub, hfκ y, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_sub hint_κ (integrable_finsetSum _ hint_j), integral_const_mul,
    integral_finsetSum _ hint_j]
  simp_rw [integral_const_mul, hibp, hfg]
  rw [acousticBornFarField, bornAmplitude_eq_integral, bornAmplitude_eq_integral]
  have hin : ((⟪ω, θ⟫ : ℝ) : ℂ) = ∑ j : Fin 3, (ω j : ℂ) * (θ j : ℂ) := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hin]
  simp only [Fin.sum_univ_three]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end Forward

/-! ### Section 2: forced angle, single-frequency degeneracy, dual-frequency decoupling -/

section Decoupling

theorem inner_eq_of_momentumTransfer {k : ℝ} (hk : k ≠ 0) {ω θ ξ : R3} (hω : ‖ω‖ = 1)
    (hθ : ‖θ‖ = 1) (h : k • (ω - θ) = ξ) :
    ⟪ω, θ⟫ = 1 - ‖ξ‖ ^ 2 / (2 * k ^ 2) := by
  have hn : ‖ξ‖ ^ 2 = k ^ 2 * (2 - 2 * ⟪ω, θ⟫) := by
    rw [← h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, hω, hθ]
    ring
  rw [hn]
  field_simp
  ring

theorem bornAmplitude_eq_fourier_of_freq {k : ℝ} {ω θ ζ : R3} (η : R3 → ℂ)
    (h : k • (ω - θ) = (2 * Real.pi) • ζ) : bornAmplitude k η ω θ = 𝓕 η ζ := by
  rw [bornAmplitude]
  refine congrArg (𝓕 η) ?_
  calc (k / (2 * Real.pi)) • (ω - θ)
      = (2 * Real.pi)⁻¹ • (k • (ω - θ)) := by rw [smul_smul]; ring_nf
    _ = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ) := by rw [h]
    _ = ζ := by
        rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]

/-- Angle cosine forced by frequency `k` and physical momentum transfer `ξ`. -/
def angleCos (k : ℝ) (ξ : R3) : ℝ := 1 - ‖ξ‖ ^ 2 / (2 * k ^ 2)

/-- Normalised datum `D = (4π/k²) A`. -/
def normalizedDatum (k : ℝ) (A : ℂ) : ℂ := ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) * A

/-- **Normalised data are a fixed linear combination:** `D = â_κ(ζ) + c(k,ξ) â_ρ(ζ)` with
`ξ = 2πζ` (Mathlib frequency `ζ`) and `c = angleCos k ξ`. -/
theorem normalizedDatum_eq {k : ℝ} (hk : k ≠ 0) {ω θ ζ : R3} (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1)
    (h : k • (ω - θ) = (2 * Real.pi) • ζ) (aκ aρ : R3 → ℂ) :
    normalizedDatum k (acousticBornFarField k aκ aρ ω θ) =
      𝓕 aκ ζ + (angleCos k ((2 * Real.pi) • ζ) : ℂ) * 𝓕 aρ ζ := by
  rw [normalizedDatum, acousticBornFarField, bornAmplitude_eq_fourier_of_freq aκ h,
    bornAmplitude_eq_fourier_of_freq aρ h, inner_eq_of_momentumTransfer hk hω hθ h, angleCos]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have : 4 * Real.pi / k ^ 2 * (k ^ 2 / (4 * Real.pi)) = 1 := by field_simp
  rw [this, Complex.ofReal_one, one_mul]

/-- **Single-frequency degeneracy (no-go for dual-angle decoupling).** Any two angle pairs at the
same frequency `k` with the same momentum transfer give identical data, for every medium. -/
theorem sameFrequency_data_eq {k : ℝ} (hk : k ≠ 0) {ω₁ θ₁ ω₂ θ₂ ξ : R3} (hω₁ : ‖ω₁‖ = 1)
    (hθ₁ : ‖θ₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (h₁ : k • (ω₁ - θ₁) = ξ)
    (h₂ : k • (ω₂ - θ₂) = ξ) (aκ aρ : R3 → ℂ) :
    ⟪ω₁, θ₁⟫ = ⟪ω₂, θ₂⟫ ∧
      acousticBornFarField k aκ aρ ω₁ θ₁ = acousticBornFarField k aκ aρ ω₂ θ₂ := by
  have hi : ⟪ω₁, θ₁⟫ = ⟪ω₂, θ₂⟫ := by
    rw [inner_eq_of_momentumTransfer hk hω₁ hθ₁ h₁, inner_eq_of_momentumTransfer hk hω₂ hθ₂ h₂]
  refine ⟨hi, ?_⟩
  have hd : ω₁ - θ₁ = ω₂ - θ₂ := by
    have := h₁.trans h₂.symm
    exact smul_right_injective R3 hk this
  simp only [acousticBornFarField, bornAmplitude, hd, hi]

/-- Closed-form bulk solution of `D_i = X + c_i Y`. -/
def decoupleBulk (D₁ D₂ : ℂ) (c₁ c₂ : ℝ) : ℂ :=
  ((c₁ : ℂ) * D₂ - (c₂ : ℂ) * D₁) / ((c₁ - c₂ : ℝ) : ℂ)

/-- Closed-form density solution of `D_i = X + c_i Y`. -/
def decoupleDensity (D₁ D₂ : ℂ) (c₁ c₂ : ℝ) : ℂ := (D₁ - D₂) / ((c₁ - c₂ : ℝ) : ℂ)

theorem decouple_solves {X Y : ℂ} {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    decoupleBulk (X + c₁ * Y) (X + c₂ * Y) c₁ c₂ = X ∧
      decoupleDensity (X + c₁ * Y) (X + c₂ * Y) c₁ c₂ = Y := by
  have hc' : ((c₁ - c₂ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hc
  constructor
  · rw [decoupleBulk, div_eq_iff hc']; push_cast; ring
  · rw [decoupleDensity, div_eq_iff hc']; push_cast; ring

/-- Determinant of the dual-frequency system. -/
theorem angleCos_sub (k₁ k₂ : ℝ) (ξ : R3) :
    angleCos k₁ ξ - angleCos k₂ ξ = ‖ξ‖ ^ 2 / 2 * (1 / k₂ ^ 2 - 1 / k₁ ^ 2) := by
  rw [angleCos, angleCos]; ring

theorem angleCos_ne {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂) {ξ : R3}
    (hξ : ξ ≠ 0) : angleCos k₁ ξ ≠ angleCos k₂ ξ := by
  intro h
  have := angleCos_sub k₁ k₂ ξ
  rw [h, sub_self] at this
  have hn : 0 < ‖ξ‖ ^ 2 / 2 := by positivity
  have h3 : 1 / k₂ ^ 2 - 1 / k₁ ^ 2 = 0 := by
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hn.ne'
    · exact h
  have : k₁ ^ 2 = k₂ ^ 2 := by
    field_simp at h3
    linarith
  exact hk (by nlinarith [sq_nonneg (k₁ - k₂), sq_nonneg (k₁ + k₂)])

/-- **Dual-frequency exact decoupling.** Two positive frequencies `k₁ ≠ k₂` whose angle pairs hit
the same `ξ = 2πζ ≠ 0` determine `â_κ(ζ)` and `â_ρ(ζ)` in closed form. -/
theorem dualFrequency_exact_decoupling {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk : k₁ ≠ k₂)
    {ω₁ θ₁ ω₂ θ₂ ζ : R3} (hζ : ζ ≠ 0) (hω₁ : ‖ω₁‖ = 1) (hθ₁ : ‖θ₁‖ = 1) (hω₂ : ‖ω₂‖ = 1)
    (hθ₂ : ‖θ₂‖ = 1) (h₁ : k₁ • (ω₁ - θ₁) = (2 * Real.pi) • ζ)
    (h₂ : k₂ • (ω₂ - θ₂) = (2 * Real.pi) • ζ) (aκ aρ : R3 → ℂ) :
    𝓕 aκ ζ = decoupleBulk (normalizedDatum k₁ (acousticBornFarField k₁ aκ aρ ω₁ θ₁))
        (normalizedDatum k₂ (acousticBornFarField k₂ aκ aρ ω₂ θ₂))
        (angleCos k₁ ((2 * Real.pi) • ζ)) (angleCos k₂ ((2 * Real.pi) • ζ)) ∧
    𝓕 aρ ζ = decoupleDensity (normalizedDatum k₁ (acousticBornFarField k₁ aκ aρ ω₁ θ₁))
        (normalizedDatum k₂ (acousticBornFarField k₂ aκ aρ ω₂ θ₂))
        (angleCos k₁ ((2 * Real.pi) • ζ)) (angleCos k₂ ((2 * Real.pi) • ζ)) := by
  have hξ : (2 * Real.pi) • ζ ≠ 0 := smul_ne_zero (by positivity) hζ
  rw [normalizedDatum_eq hk₁.ne' hω₁ hθ₁ h₁, normalizedDatum_eq hk₂.ne' hω₂ hθ₂ h₂]
  obtain ⟨hX, hY⟩ := decouple_solves (X := 𝓕 aκ ζ) (Y := 𝓕 aρ ζ)
    (angleCos_ne hk₁ hk₂ hk hξ)
  exact ⟨hX.symm, hY.symm⟩

theorem decoupleDensity_sub (D₁ D₂ E₁ E₂ : ℂ) (c₁ c₂ : ℝ) :
    decoupleDensity E₁ E₂ c₁ c₂ - decoupleDensity D₁ D₂ c₁ c₂ =
      decoupleDensity (E₁ - D₁) (E₂ - D₂) c₁ c₂ := by
  simp only [decoupleDensity]; ring

theorem decoupleBulk_sub (D₁ D₂ E₁ E₂ : ℂ) (c₁ c₂ : ℝ) :
    decoupleBulk E₁ E₂ c₁ c₂ - decoupleBulk D₁ D₂ c₁ c₂ =
      decoupleBulk (E₁ - D₁) (E₂ - D₂) c₁ c₂ := by
  simp only [decoupleBulk]; ring

theorem norm_decoupleDensity_le (e₁ e₂ : ℂ) (c₁ c₂ : ℝ) :
    ‖decoupleDensity e₁ e₂ c₁ c₂‖ ≤ (‖e₁‖ + ‖e₂‖) / |c₁ - c₂| := by
  rw [decoupleDensity, norm_div, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact norm_sub_le _ _

theorem norm_decoupleBulk_le (e₁ e₂ : ℂ) (c₁ c₂ : ℝ) :
    ‖decoupleBulk e₁ e₂ c₁ c₂‖ ≤ (|c₁| * ‖e₂‖ + |c₂| * ‖e₁‖) / |c₁ - c₂| := by
  rw [decoupleBulk, norm_div, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

theorem norm_normalizedDatum_sub {k : ℝ} (A B : ℂ) :
    ‖normalizedDatum k A - normalizedDatum k B‖ = 4 * Real.pi / k ^ 2 * ‖A - B‖ := by
  rw [normalizedDatum, normalizedDatum, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- **Dual-frequency noisy decoupling with explicit conditioning.** If the measured far fields
`Ã_i` satisfy `‖Ã_i - A_i‖ ≤ δ`, the closed-form estimates satisfy
`‖â_ρ - ρ̃‖ ≤ (4π/k₁² + 4π/k₂²) δ / |c₁ - c₂|` and
`‖â_κ - κ̃‖ ≤ (|c₁| 4π/k₂² + |c₂| 4π/k₁²) δ / |c₁ - c₂|`, where
`c₁ - c₂ = (‖ξ‖²/2)(1/k₂² - 1/k₁²)`. -/
theorem dualFrequency_noisy_decoupling {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk : k₁ ≠ k₂) {ω₁ θ₁ ω₂ θ₂ ζ : R3} (hζ : ζ ≠ 0) (hω₁ : ‖ω₁‖ = 1) (hθ₁ : ‖θ₁‖ = 1)
    (hω₂ : ‖ω₂‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (h₁ : k₁ • (ω₁ - θ₁) = (2 * Real.pi) • ζ)
    (h₂ : k₂ • (ω₂ - θ₂) = (2 * Real.pi) • ζ) (aκ aρ : R3 → ℂ) {Ã₁ Ã₂ : ℂ} {δ : ℝ}
    (hn₁ : ‖Ã₁ - acousticBornFarField k₁ aκ aρ ω₁ θ₁‖ ≤ δ)
    (hn₂ : ‖Ã₂ - acousticBornFarField k₂ aκ aρ ω₂ θ₂‖ ≤ δ) :
    let c₁ := angleCos k₁ ((2 * Real.pi) • ζ)
    let c₂ := angleCos k₂ ((2 * Real.pi) • ζ)
    c₁ - c₂ = ‖(2 * Real.pi) • ζ‖ ^ 2 / 2 * (1 / k₂ ^ 2 - 1 / k₁ ^ 2) ∧ c₁ ≠ c₂ ∧
    ‖decoupleDensity (normalizedDatum k₁ Ã₁) (normalizedDatum k₂ Ã₂) c₁ c₂ - 𝓕 aρ ζ‖ ≤
      (4 * Real.pi / k₁ ^ 2 + 4 * Real.pi / k₂ ^ 2) * δ / |c₁ - c₂| ∧
    ‖decoupleBulk (normalizedDatum k₁ Ã₁) (normalizedDatum k₂ Ã₂) c₁ c₂ - 𝓕 aκ ζ‖ ≤
      (|c₁| * (4 * Real.pi / k₂ ^ 2) + |c₂| * (4 * Real.pi / k₁ ^ 2)) * δ / |c₁ - c₂| := by
  intro c₁ c₂
  have hξ : (2 * Real.pi) • ζ ≠ 0 := smul_ne_zero (by positivity) hζ
  obtain ⟨hX, hY⟩ := dualFrequency_exact_decoupling hk₁ hk₂ hk hζ hω₁ hθ₁ hω₂ hθ₂ h₁ h₂ aκ aρ
  have e₁ := norm_normalizedDatum_sub (k := k₁) Ã₁ (acousticBornFarField k₁ aκ aρ ω₁ θ₁)
  have e₂ := norm_normalizedDatum_sub (k := k₂) Ã₂ (acousticBornFarField k₂ aκ aρ ω₂ θ₂)
  have b₁ : 4 * Real.pi / k₁ ^ 2 * ‖Ã₁ - acousticBornFarField k₁ aκ aρ ω₁ θ₁‖ ≤
      4 * Real.pi / k₁ ^ 2 * δ := by gcongr
  have b₂ : 4 * Real.pi / k₂ ^ 2 * ‖Ã₂ - acousticBornFarField k₂ aκ aρ ω₂ θ₂‖ ≤
      4 * Real.pi / k₂ ^ 2 * δ := by gcongr
  refine ⟨angleCos_sub k₁ k₂ _, angleCos_ne hk₁ hk₂ hk hξ, ?_, ?_⟩
  · rw [hY, decoupleDensity_sub]
    refine (norm_decoupleDensity_le _ _ _ _).trans ?_
    gcongr
    rw [e₁, e₂]
    linarith
  · rw [hX, decoupleBulk_sub]
    refine (norm_decoupleBulk_le _ _ _ _).trans ?_
    gcongr
    rw [e₁, e₂, add_mul, mul_assoc, mul_assoc]
    gcongr

end Decoupling

/-! ### Section 3: canonical frequencies, closed-form reconstruction, uniqueness, witness -/

section Reconstruction

/-- First canonical frequency `k₁ = ‖ξ‖/√2` (`⟨ω,θ⟩ = 0`), with `ξ = 2πζ`. -/
def canonK₁ (ζ : R3) : ℝ := ‖(2 * Real.pi) • ζ‖ / Real.sqrt 2

/-- Second canonical frequency `k₂ = ‖ξ‖` (`⟨ω,θ⟩ = 1/2`), with `ξ = 2πζ`. -/
def canonK₂ (ζ : R3) : ℝ := ‖(2 * Real.pi) • ζ‖

theorem norm_freq_pos {ζ : R3} (hζ : ζ ≠ 0) : 0 < ‖(2 * Real.pi) • ζ‖ :=
  norm_pos_iff.mpr (smul_ne_zero (by positivity) hζ)

theorem canonK₁_pos {ζ : R3} (hζ : ζ ≠ 0) : 0 < canonK₁ ζ :=
  div_pos (norm_freq_pos hζ) (by positivity)

theorem canonK₁_sq (ζ : R3) : canonK₁ ζ ^ 2 = ‖(2 * Real.pi) • ζ‖ ^ 2 / 2 := by
  rw [canonK₁, div_pow, Real.sq_sqrt (by norm_num)]

theorem angleCos_canonK₁ {ζ : R3} (hζ : ζ ≠ 0) : angleCos (canonK₁ ζ) ((2 * Real.pi) • ζ) = 0 := by
  have h := norm_freq_pos hζ
  rw [angleCos, canonK₁_sq]
  field_simp
  ring

theorem angleCos_canonK₂ {ζ : R3} (hζ : ζ ≠ 0) :
    angleCos (canonK₂ ζ) ((2 * Real.pi) • ζ) = 1 / 2 := by
  have h := norm_freq_pos hζ
  rw [angleCos, canonK₂]
  field_simp
  ring

theorem norm_freq_le_two_canonK₁ (ζ : R3) : ‖(2 * Real.pi) • ζ‖ ≤ 2 * canonK₁ ζ := by
  have hs0 : 0 < Real.sqrt 2 := by positivity
  rw [canonK₁, mul_div_assoc', le_div_iff₀ hs0]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), norm_nonneg ((2 * Real.pi) • ζ),
    Real.sqrt_nonneg 2]

/-- **Canonical dual-frequency closed forms.** With `ξ = 2πζ ≠ 0`, `k₁ = ‖ξ‖/√2`, `k₂ = ‖ξ‖` and any
unit angle pairs realising `ξ`:
`â_κ(ζ) = (8π/‖ξ‖²) A_{k₁}(ω₁,θ₁)` and
`â_ρ(ζ) = 2((4π/‖ξ‖²) A_{k₂}(ω₂,θ₂) - (8π/‖ξ‖²) A_{k₁}(ω₁,θ₁))`. -/
theorem canonical_decoupling {ζ ω₁ θ₁ ω₂ θ₂ : R3} (hζ : ζ ≠ 0) (hω₁ : ‖ω₁‖ = 1)
    (hθ₁ : ‖θ₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) (hθ₂ : ‖θ₂‖ = 1)
    (h₁ : canonK₁ ζ • (ω₁ - θ₁) = (2 * Real.pi) • ζ)
    (h₂ : canonK₂ ζ • (ω₂ - θ₂) = (2 * Real.pi) • ζ) (aκ aρ : R3 → ℂ) :
    𝓕 aκ ζ = ((8 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) *
        acousticBornFarField (canonK₁ ζ) aκ aρ ω₁ θ₁ ∧
    𝓕 aρ ζ = 2 * (((4 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) *
        acousticBornFarField (canonK₂ ζ) aκ aρ ω₂ θ₂ -
      ((8 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) *
        acousticBornFarField (canonK₁ ζ) aκ aρ ω₁ θ₁) := by
  have hr := norm_freq_pos hζ
  have d₁ := normalizedDatum_eq (canonK₁_pos hζ).ne' hω₁ hθ₁ h₁ aκ aρ
  have d₂ := normalizedDatum_eq (by rw [canonK₂]; exact hr.ne') hω₂ hθ₂ h₂ aκ aρ
  rw [angleCos_canonK₁ hζ] at d₁
  rw [angleCos_canonK₂ hζ] at d₂
  have e₁ : 4 * Real.pi / canonK₁ ζ ^ 2 = 8 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 := by
    rw [canonK₁_sq]; field_simp; ring
  rw [normalizedDatum, e₁] at d₁
  rw [normalizedDatum, canonK₂] at d₂
  push_cast at d₁ d₂
  rw [canonK₂]
  push_cast
  constructor
  · linear_combination -d₁
  · linear_combination (-2 : ℂ) * d₂ + 2 * d₁

/-- **Canonical noisy decoupling.** Far-field noise `δ` is amplified by at most `8π/‖ξ‖²` in
`â_κ(ζ)` and `24π/‖ξ‖²` in `â_ρ(ζ)` (`ξ = 2πζ`). -/
theorem canonical_noisy_decoupling {ζ ω₁ θ₁ ω₂ θ₂ : R3} (hζ : ζ ≠ 0) (hω₁ : ‖ω₁‖ = 1)
    (hθ₁ : ‖θ₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) (hθ₂ : ‖θ₂‖ = 1)
    (h₁ : canonK₁ ζ • (ω₁ - θ₁) = (2 * Real.pi) • ζ)
    (h₂ : canonK₂ ζ • (ω₂ - θ₂) = (2 * Real.pi) • ζ) (aκ aρ : R3 → ℂ) {Ã₁ Ã₂ : ℂ} {δ : ℝ}
    (hn₁ : ‖Ã₁ - acousticBornFarField (canonK₁ ζ) aκ aρ ω₁ θ₁‖ ≤ δ)
    (hn₂ : ‖Ã₂ - acousticBornFarField (canonK₂ ζ) aκ aρ ω₂ θ₂‖ ≤ δ) :
    ‖((8 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) * Ã₁ - 𝓕 aκ ζ‖ ≤
        8 * Real.pi * δ / ‖(2 * Real.pi) • ζ‖ ^ 2 ∧
    ‖2 * (((4 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) * Ã₂ -
        ((8 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) * Ã₁) - 𝓕 aρ ζ‖ ≤
        24 * Real.pi * δ / ‖(2 * Real.pi) • ζ‖ ^ 2 := by
  obtain ⟨hX, hY⟩ := canonical_decoupling hζ hω₁ hθ₁ hω₂ hθ₂ h₁ h₂ aκ aρ
  set r := ‖(2 * Real.pi) • ζ‖
  set A₁ := acousticBornFarField (canonK₁ ζ) aκ aρ ω₁ θ₁
  set A₂ := acousticBornFarField (canonK₂ ζ) aκ aρ ω₂ θ₂
  have hr := norm_freq_pos hζ
  have c8 : ‖((8 * Real.pi / r ^ 2 : ℝ) : ℂ)‖ = 8 * Real.pi / r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have c4 : ‖((4 * Real.pi / r ^ 2 : ℝ) : ℂ)‖ = 4 * Real.pi / r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have b₁ : ‖((8 * Real.pi / r ^ 2 : ℝ) : ℂ) * (Ã₁ - A₁)‖ ≤ 8 * Real.pi / r ^ 2 * δ := by
    rw [norm_mul, c8]; gcongr
  have b₂ : ‖((4 * Real.pi / r ^ 2 : ℝ) : ℂ) * (Ã₂ - A₂)‖ ≤ 4 * Real.pi / r ^ 2 * δ := by
    rw [norm_mul, c4]; gcongr
  constructor
  · rw [hX, ← mul_sub]
    calc _ ≤ 8 * Real.pi / r ^ 2 * δ := b₁
      _ = _ := by ring
  · rw [hY]
    have : 2 * (((4 * Real.pi / r ^ 2 : ℝ) : ℂ) * Ã₂ - ((8 * Real.pi / r ^ 2 : ℝ) : ℂ) * Ã₁) -
        2 * (((4 * Real.pi / r ^ 2 : ℝ) : ℂ) * A₂ - ((8 * Real.pi / r ^ 2 : ℝ) : ℂ) * A₁) =
        2 * (((4 * Real.pi / r ^ 2 : ℝ) : ℂ) * (Ã₂ - A₂) -
          ((8 * Real.pi / r ^ 2 : ℝ) : ℂ) * (Ã₁ - A₁)) := by ring
    rw [this, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖((4 * Real.pi / r ^ 2 : ℝ) : ℂ) * (Ã₂ - A₂) -
          ((8 * Real.pi / r ^ 2 : ℝ) : ℂ) * (Ã₁ - A₁)‖
        ≤ 2 * (4 * Real.pi / r ^ 2 * δ + 8 * Real.pi / r ^ 2 * δ) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add b₂ b₁)
      _ = _ := by ring

/-- A chosen unit angle pair `(ω, θ)` with `k(ω - θ) = ξ` whenever `0 < k`, `‖ξ‖ ≤ 2k`. -/
def anglePair (k : ℝ) (ξ : R3) : R3 × R3 :=
  if h : 0 < k ∧ ‖ξ‖ ≤ 2 * k then
    ((ewald_ball_coverage (d := 3) (by norm_num) h.1 h.2).choose,
      (ewald_ball_coverage (d := 3) (by norm_num) h.1 h.2).choose_spec.choose)
  else (0, 0)

theorem anglePair_spec {k : ℝ} {ξ : R3} (hk : 0 < k) (hξ : ‖ξ‖ ≤ 2 * k) :
    ‖(anglePair k ξ).1‖ = 1 ∧ ‖(anglePair k ξ).2‖ = 1 ∧
      k • ((anglePair k ξ).1 - (anglePair k ξ).2) = ξ := by
  unfold anglePair
  rw [dite_eq_left_of_eq_true (eq_true ⟨hk, hξ⟩)]
  exact (ewald_ball_coverage (d := 3) (by norm_num) hk hξ).choose_spec.choose_spec

/-- **Closed-form bulk spectrum from far-field data** `A : k → ω → θ → ℂ`. -/
def recoveredBulkSpectrum (A : ℝ → R3 → R3 → ℂ) (ζ : R3) : ℂ :=
  ((8 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) *
    A (canonK₁ ζ) (anglePair (canonK₁ ζ) ((2 * Real.pi) • ζ)).1
      (anglePair (canonK₁ ζ) ((2 * Real.pi) • ζ)).2

/-- **Closed-form density spectrum from far-field data** `A : k → ω → θ → ℂ`. -/
def recoveredDensitySpectrum (A : ℝ → R3 → R3 → ℂ) (ζ : R3) : ℂ :=
  2 * (((4 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) *
      A (canonK₂ ζ) (anglePair (canonK₂ ζ) ((2 * Real.pi) • ζ)).1
        (anglePair (canonK₂ ζ) ((2 * Real.pi) • ζ)).2 -
    ((8 * Real.pi / ‖(2 * Real.pi) • ζ‖ ^ 2 : ℝ) : ℂ) *
      A (canonK₁ ζ) (anglePair (canonK₁ ζ) ((2 * Real.pi) • ζ)).1
        (anglePair (canonK₁ ζ) ((2 * Real.pi) • ζ)).2)

theorem recovered_spectra_eq {ζ : R3} (hζ : ζ ≠ 0) (aκ aρ : R3 → ℂ) :
    recoveredBulkSpectrum (fun k ω θ => acousticBornFarField k aκ aρ ω θ) ζ = 𝓕 aκ ζ ∧
      recoveredDensitySpectrum (fun k ω θ => acousticBornFarField k aκ aρ ω θ) ζ = 𝓕 aρ ζ := by
  have hr := norm_freq_pos hζ
  obtain ⟨hω₁, hθ₁, h₁⟩ := anglePair_spec (canonK₁_pos hζ) (norm_freq_le_two_canonK₁ ζ)
  obtain ⟨hω₂, hθ₂, h₂⟩ := anglePair_spec (k := canonK₂ ζ) (ξ := (2 * Real.pi) • ζ) hr
    (by rw [canonK₂]; linarith)
  obtain ⟨hX, hY⟩ := canonical_decoupling hζ hω₁ hθ₁ hω₂ hθ₂ h₁ h₂ aκ aρ
  exact ⟨hX.symm, hY.symm⟩

theorem ae_ne_zero_R3 : ∀ᵐ ζ : R3, ζ ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton 0)

theorem fourierInv_congr_ae {F G : R3 → ℂ} (h : F =ᵐ[volume] G) : 𝓕⁻ F = 𝓕⁻ G := by
  funext x
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  exact integral_congr_ae (h.mono fun ζ hζ => by simp only [hζ])

theorem schwartz_eq_fourierInv_fourier (a : 𝓢(R3, ℂ)) : (a : R3 → ℂ) = 𝓕⁻ (𝓕 (a : R3 → ℂ)) := by
  calc (a : R3 → ℂ) = ⇑(𝓕⁻ (𝓕 a : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ)) := by rw [fourierInv_fourier_eq]
    _ = 𝓕⁻ ⇑(𝓕 a : 𝓢(R3, ℂ)) := SchwartzMap.fourierInv_coe _
    _ = 𝓕⁻ (𝓕 (a : R3 → ℂ)) := by rw [SchwartzMap.fourier_coe]

/-- **Closed-form reconstruction.** For Schwartz contrasts, `a_κ` and `a_ρ` are the inverse Fourier
transforms of the explicit dual-frequency functions of the first-Born acoustic data. -/
theorem acoustic_reconstruction (aκ aρ : 𝓢(R3, ℂ)) :
    (aκ : R3 → ℂ) =
        𝓕⁻ (recoveredBulkSpectrum fun k ω θ => acousticBornFarField k aκ aρ ω θ) ∧
      (aρ : R3 → ℂ) =
        𝓕⁻ (recoveredDensitySpectrum fun k ω θ => acousticBornFarField k aκ aρ ω θ) := by
  constructor
  · rw [fourierInv_congr_ae (ae_ne_zero_R3.mono fun ζ hζ => (recovered_spectra_eq hζ _ _).1)]
    exact schwartz_eq_fourierInv_fourier aκ
  · rw [fourierInv_congr_ae (ae_ne_zero_R3.mono fun ζ hζ => (recovered_spectra_eq hζ _ _).2)]
    exact schwartz_eq_fourierInv_fourier aρ

/-- **Uniqueness.** Schwartz density and bulk contrasts are determined by their first-Born
acoustic far fields at positive frequencies and unit directions. -/
theorem acoustic_uniqueness (aκ₁ aρ₁ aκ₂ aρ₂ : 𝓢(R3, ℂ))
    (h : ∀ k : ℝ, 0 < k → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      acousticBornFarField k aκ₁ aρ₁ ω θ = acousticBornFarField k aκ₂ aρ₂ ω θ) :
    aκ₁ = aκ₂ ∧ aρ₁ = aρ₂ := by
  have hpt : ∀ ζ : R3, ζ ≠ 0 →
      𝓕 (aκ₁ : R3 → ℂ) ζ = 𝓕 (aκ₂ : R3 → ℂ) ζ ∧ 𝓕 (aρ₁ : R3 → ℂ) ζ = 𝓕 (aρ₂ : R3 → ℂ) ζ := by
    intro ζ hζ
    have hr := norm_freq_pos hζ
    obtain ⟨hω₁, hθ₁, h₁⟩ := anglePair_spec (canonK₁_pos hζ) (norm_freq_le_two_canonK₁ ζ)
    obtain ⟨hω₂, hθ₂, h₂⟩ := anglePair_spec (k := canonK₂ ζ) (ξ := (2 * Real.pi) • ζ) hr
      (by rw [canonK₂]; linarith)
    obtain ⟨X₁, Y₁⟩ := canonical_decoupling hζ hω₁ hθ₁ hω₂ hθ₂ h₁ h₂ aκ₁ aρ₁
    obtain ⟨X₂, Y₂⟩ := canonical_decoupling hζ hω₁ hθ₁ hω₂ hθ₂ h₁ h₂ aκ₂ aρ₂
    rw [X₁, Y₁, X₂, Y₂, h _ (canonK₁_pos hζ) _ _ hω₁ hθ₁,
      h _ (show 0 < canonK₂ ζ from hr) _ _ hω₂ hθ₂]
    exact ⟨rfl, rfl⟩
  constructor
  · apply DFunLike.coe_injective
    rw [schwartz_eq_fourierInv_fourier aκ₁, schwartz_eq_fourierInv_fourier aκ₂]
    exact fourierInv_congr_ae (ae_ne_zero_R3.mono fun ζ hζ => (hpt ζ hζ).1)
  · apply DFunLike.coe_injective
    rw [schwartz_eq_fourierInv_fourier aρ₁, schwartz_eq_fourierInv_fourier aρ₂]
    exact fourierInv_congr_ae (ae_ne_zero_R3.mono fun ζ hζ => (hpt ζ hζ).2)

/-- Smooth bump on `ℝ³`, `1` on the unit ball and supported in the ball of radius `2`. -/
def bumpR3 : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Complex-valued bump contrast. -/
def bumpC : R3 → ℂ := fun x => ((bumpR3 x : ℝ) : ℂ)

theorem contDiff_bumpC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bumpC :=
  Complex.ofRealCLM.contDiff.comp bumpR3.contDiff

theorem hasCompactSupport_bumpC : HasCompactSupport bumpC :=
  bumpR3.hasCompactSupport.comp_left Complex.ofReal_zero

/-- The bump contrast as a Schwartz function. -/
def bumpSchwartz : 𝓢(R3, ℂ) := hasCompactSupport_bumpC.toSchwartzMap contDiff_bumpC

theorem bumpSchwartz_ne_zero : bumpSchwartz ≠ 0 := by
  intro h
  have h0 := congrArg (fun a : 𝓢(R3, ℂ) => a 0) h
  change bumpC 0 = 0 at h0
  simp only [bumpC] at h0
  rw [bumpR3.one_of_mem_closedBall (mem_closedBall_self bumpR3.rIn_pos.le)] at h0
  norm_num at h0

/-- **Witness.** A smooth compactly supported bulk/density pair satisfying every hypothesis of
`farField_acousticBornSource_eq` and `acoustic_reconstruction`, whose density term is genuinely
visible: the data differ from those of the same bulk contrast with no density contrast. -/
theorem acoustic_density_witness :
    ∃ aκ aρ : 𝓢(R3, ℂ), Integrable (aκ : R3 → ℂ) ∧ ContDiff ℝ 1 (aρ : R3 → ℂ) ∧
      HasCompactSupport (aρ : R3 → ℂ) ∧ aρ ≠ 0 ∧
      ∃ k : ℝ, 0 < k ∧ ∃ ω θ : R3, ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧
        acousticBornFarField k aκ aρ ω θ ≠ acousticBornFarField k aκ (0 : 𝓢(R3, ℂ)) ω θ := by
  refine ⟨bumpSchwartz, bumpSchwartz, bumpSchwartz.integrable,
    bumpSchwartz.smooth 1, hasCompactSupport_bumpC, bumpSchwartz_ne_zero, ?_⟩
  by_contra hcon
  push Not at hcon
  exact bumpSchwartz_ne_zero
    (acoustic_uniqueness bumpSchwartz bumpSchwartz bumpSchwartz 0 hcon).2

end Reconstruction

end MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D
