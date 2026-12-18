/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.RadonTransform
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# X-ray phase-contrast tomography: Paganin filter, transport of intensity, joint `(δ, β)` recovery

Track AA rung AA3 (`XRayPhaseContrastTIETomography3D`). The refractive index of the object is
`n = 1 - δ + iβ`; the probe has wavenumber `k`, propagates along `z`, and the detector plane is
the transverse plane `R2 = EuclideanSpace ℝ (Fin 2)`. Fourier transforms use Mathlib's convention
`𝓕 f ξ = ∫ e^{-2πi⟪x, ξ⟫} f x dx`, so `𝓕 (Δ f) ξ = -(2π)² ‖ξ‖² 𝓕 f ξ`.

## Main results

1. **Paganin multiplier** (`Section Paganin`). `paganinMult z δ μ ξ = 1 + (zδ/μ)·4π²‖ξ‖²`:
   it is `≥ 1` (`> 1` off `ξ = 0` for positive parameters), its inverse lies in `(0, 1]` and decays
   like `μ / (zδ 4π²‖ξ‖²)`. For a Schwartz contact attenuation image `A = I₀ e^{-μT}` the
   single-material near-field intensity model `I_z = A - (zδ/μ) ΔA` has
   `𝓕 I_z = paganinMult · 𝓕 A` (`fourier_paganinIntensity`), so the Paganin filter recovers `𝓕 A`
   exactly, is a contraction for data errors (`norm_paganinFilter_sub_le`), the intensity
   determines `A` (`paganinIntensity_injective`) and the thickness is `T = -log(A/I₀)/μ`.
   **Assumption (Paganin):** single material, i.e. `δ/μ` is one constant over the object.
2. **Transport of intensity** (`Section TIE`). `tieRHS k I φ = -(1/k) ∇·(I ∇φ)` in coordinates.
   Product rule `∇·(I∇φ) = ⟪∇I, ∇φ⟫ + I Δφ`; for constant `I = I₀` this is the Poisson form
   `-(I₀/k) Δφ` (`tieRHS_const`), and the coordinate Laplacian agrees with Mathlib's `Δ`
   (`lap2_eq_laplacian`). **Assumption:** the Poisson form needs constant `I₀`; a positive
   non-constant `I` with `Δφ = 0` but nonzero TIE data is exhibited
   (`tie_poisson_fails_nonconstant`).
   **Obstruction:** `φ` and `φ + c` give identical TIE data for every `I` and `k`
   (`tieRHS_add_const`, `tie_phase_not_identifiable`).
3. **Fourier–Poisson phase recovery.** `𝓕 D = tieMult · 𝓕 φ` with `tieMult = (I₀/k)4π²‖ξ‖²`;
   exact recovery off `ξ = 0`, the zero frequency is invisible (`tieMult_zero`), the exact
   low-frequency error amplification `|k| / (|I₀| 4π²‖ξ‖²)` and the bound on `‖ξ‖ ≥ ρ`; Schwartz
   phases are nevertheless unique (`tie_schwartz_phase_unique`, constants are not Schwartz).
4. **Joint `(δ, β)` Radon–TIE** (`Section JointRadon`). Per transverse slice, the phase projection
   is `-k Rδ` and the attenuation projection `2k Rβ` (planar Radon transform `R` of
   `MathlibExt.Analysis.RadonTransform`, imported, not re-proved). Fourier slice for both, and the
   pair of projection families over all angles determines `(δ, β)` on every slice
   (`joint_radon_tie_unique`); attenuation projections do not involve `δ` while phase projections
   separate it (`phaseProj_injective`); under the single-material relation `δ = r β` the phase is
   read off the attenuation (`single_material_phase_from_absorption`).

## Not attacked

Derivation of the TIE or of the Paganin model from the paraxial wave equation, Fresnel-regime
(non-contact) phase retrieval, multi-distance CTF methods, the TIE with non-constant intensity as a
recovery problem (elliptic solvability), stability of the inverse Radon step, refraction.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D

open Real SchwartzMap
open scoped FourierTransform Laplacian

/-- The transverse (detector) plane. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ## Paganin multiplier and filter -/

section Paganin

/-- Paganin's Fourier multiplier `1 + (zδ/μ) 4π² ‖ξ‖²` at propagation distance `z`. -/
noncomputable def paganinMult (z δ μ : ℝ) (ξ : R2) : ℝ :=
  1 + z * δ / μ * (4 * π ^ 2 * ‖ξ‖ ^ 2)

theorem paganinMult_zero (z δ μ : ℝ) : paganinMult z δ μ 0 = 1 := by
  simp [paganinMult]

theorem one_le_paganinMult {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ξ : R2) :
    1 ≤ paganinMult z δ μ ξ := by
  have : 0 ≤ z * δ / μ * (4 * π ^ 2 * ‖ξ‖ ^ 2) := by positivity
  unfold paganinMult; linarith

theorem paganinMult_pos {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ξ : R2) :
    0 < paganinMult z δ μ ξ :=
  lt_of_lt_of_le one_pos (one_le_paganinMult hz hδ hμ ξ)

theorem one_lt_paganinMult {z δ μ : ℝ} (hz : 0 < z) (hδ : 0 < δ) (hμ : 0 < μ) {ξ : R2}
    (hξ : ξ ≠ 0) : 1 < paganinMult z δ μ ξ := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have : 0 < z * δ / μ * (4 * π ^ 2 * ‖ξ‖ ^ 2) := by positivity
  unfold paganinMult; linarith

theorem inv_paganinMult_mem_Ioc {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ξ : R2) :
    (paganinMult z δ μ ξ)⁻¹ ∈ Set.Ioc 0 1 :=
  ⟨inv_pos.2 (paganinMult_pos hz hδ hμ ξ), inv_le_one_of_one_le₀ (one_le_paganinMult hz hδ hμ ξ)⟩

theorem inv_paganinMult_lt_one {z δ μ : ℝ} (hz : 0 < z) (hδ : 0 < δ) (hμ : 0 < μ) {ξ : R2}
    (hξ : ξ ≠ 0) : (paganinMult z δ μ ξ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_paganinMult hz hδ hμ hξ)

/-- High-frequency damping of the Paganin filter. -/
theorem inv_paganinMult_le {z δ μ : ℝ} (hz : 0 < z) (hδ : 0 < δ) (hμ : 0 < μ) {ξ : R2}
    (hξ : ξ ≠ 0) : (paganinMult z δ μ ξ)⁻¹ ≤ μ / (z * δ * (4 * π ^ 2 * ‖ξ‖ ^ 2)) := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have ha : 0 < z * δ / μ * (4 * π ^ 2 * ‖ξ‖ ^ 2) := by positivity
  calc (paganinMult z δ μ ξ)⁻¹ ≤ (z * δ / μ * (4 * π ^ 2 * ‖ξ‖ ^ 2))⁻¹ :=
        inv_anti₀ ha (by unfold paganinMult; linarith)
    _ = μ / (z * δ * (4 * π ^ 2 * ‖ξ‖ ^ 2)) := by field_simp

/-- The Paganin filter: divide the intensity spectrum by the multiplier. -/
noncomputable def paganinFilter (z δ μ : ℝ) (Ihat : R2 → ℂ) (ξ : R2) : ℂ :=
  Ihat ξ / (paganinMult z δ μ ξ : ℂ)

theorem paganinFilter_mul {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (Ahat : R2 → ℂ) :
    paganinFilter z δ μ (fun ξ => (paganinMult z δ μ ξ : ℂ) * Ahat ξ) = Ahat := by
  funext ξ
  have h : (paganinMult z δ μ ξ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (paganinMult_pos hz hδ hμ ξ).ne'
  simp only [paganinFilter]
  field_simp

/-- The Paganin filter does not amplify data errors at any frequency. -/
theorem norm_paganinFilter_sub_le {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (I₁ I₂ : R2 → ℂ) (ξ : R2) :
    ‖paganinFilter z δ μ I₁ ξ - paganinFilter z δ μ I₂ ξ‖ ≤ ‖I₁ ξ - I₂ ξ‖ := by
  have hp := paganinMult_pos hz hδ hμ ξ
  rw [paganinFilter, paganinFilter, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hp.le]
  exact div_le_self (norm_nonneg _) (one_le_paganinMult hz hδ hμ ξ)

/-- Noisy Paganin retrieval: an intensity-spectrum error `ε` gives an attenuation error `≤ ε`. -/
theorem paganin_noisy {z δ μ ε : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (Ahat Inoisy : R2 → ℂ)
    (h : ∀ ξ, ‖Inoisy ξ - (paganinMult z δ μ ξ : ℂ) * Ahat ξ‖ ≤ ε) (ξ : R2) :
    ‖paganinFilter z δ μ Inoisy ξ - Ahat ξ‖ ≤ ε := by
  have h1 := norm_paganinFilter_sub_le hz hδ hμ Inoisy
    (fun ξ => (paganinMult z δ μ ξ : ℂ) * Ahat ξ) ξ
  rw [paganinFilter_mul hz hδ hμ Ahat] at h1
  exact h1.trans (h ξ)

/-- Mathlib's Fourier convention turns the Laplacian into multiplication by `-(2π)²‖ξ‖²`. -/
theorem fourier_laplacian (f : 𝓢(R2, ℂ)) (ξ : R2) :
    𝓕 (Δ f) ξ = ((-(2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply]
  have hg : Function.HasTemperateGrowth (fun x : R2 => ‖x‖ ^ 2) := by fun_prop
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq, smul_apply,
    smulLeftCLM_apply hg]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  push_cast; ring

/-- Paganin's single-material near-field intensity `I_z = A - (zδ/μ) ΔA` at distance `z`. -/
noncomputable def paganinIntensity (z δ μ : ℝ) (A : 𝓢(R2, ℂ)) : 𝓢(R2, ℂ) :=
  A - ((z * δ / μ : ℝ) : ℂ) • Δ A

theorem fourier_paganinIntensity (z δ μ : ℝ) (A : 𝓢(R2, ℂ)) (ξ : R2) :
    𝓕 (paganinIntensity z δ μ A) ξ = (paganinMult z δ μ ξ : ℂ) * 𝓕 A ξ := by
  rw [paganinIntensity, FourierTransform.fourier_sub, FourierTransform.fourier_smul, sub_apply,
    smul_apply, fourier_laplacian, paganinMult]
  simp only [smul_eq_mul]
  push_cast; ring

/-- Exact Paganin retrieval of the contact attenuation image from one intensity image. -/
theorem paganinFilter_paganinIntensity {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (A : 𝓢(R2, ℂ)) (ξ : R2) :
    paganinFilter z δ μ (fun η => 𝓕 (paganinIntensity z δ μ A) η) ξ = 𝓕 A ξ := by
  have : (fun η => 𝓕 (paganinIntensity z δ μ A) η) =
      fun η => (paganinMult z δ μ η : ℂ) * 𝓕 A η := funext (fourier_paganinIntensity z δ μ A)
  rw [this, paganinFilter_mul hz hδ hμ]

theorem paganinIntensity_injective {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) :
    Function.Injective (paganinIntensity z δ μ) := by
  intro A₁ A₂ h
  have hF : 𝓕 A₁ = 𝓕 A₂ := by
    apply SchwartzMap.ext; intro ξ
    have e1 := paganinFilter_paganinIntensity hz hδ hμ A₁ ξ
    have e2 := paganinFilter_paganinIntensity hz hδ hμ A₂ ξ
    rw [h] at e1
    exact e1.symm.trans e2
  exact (FourierTransform.fourierEquiv ℂ 𝓢(R2, ℂ)).injective hF

/-- Thickness from the retrieved contact attenuation `A = I₀ e^{-μT}`. -/
theorem paganin_thickness {I₀ μ : ℝ} (hI : 0 < I₀) (hμ : μ ≠ 0) (T : ℝ) :
    -Real.log (I₀ * Real.exp (-μ * T) / I₀) / μ = T := by
  rw [mul_div_cancel_left₀ _ hI.ne', Real.log_exp]
  field_simp

end Paganin

/-! ## Transport of intensity -/

section TIE

/-- The standard basis of the transverse plane. -/
noncomputable abbrev eb (i : Fin 2) : R2 := EuclideanSpace.single i 1

/-- Coordinate Laplacian `∑ᵢ ∂ᵢ∂ᵢ φ`. -/
noncomputable def lap2 (φ : R2 → ℝ) (x : R2) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (eb i)) x (eb i)

/-- Coordinate divergence `∇·(I ∇φ) = ∑ᵢ ∂ᵢ(I ∂ᵢφ)`. -/
noncomputable def tieDiv (I φ : R2 → ℝ) (x : R2) : ℝ :=
  ∑ i, fderiv ℝ (fun y => I y * fderiv ℝ φ y (eb i)) x (eb i)

/-- Right side of the transport-of-intensity equation `∂_z I = -(1/k) ∇·(I ∇φ)`. -/
noncomputable def tieRHS (k : ℝ) (I φ : R2 → ℝ) (x : R2) : ℝ :=
  -(1 / k) * tieDiv I φ x

/-- Product rule: `∇·(I∇φ) = ⟪∇I, ∇φ⟫ + I Δφ`. -/
theorem tieDiv_eq (I φ : R2 → ℝ) (x : R2) (hI : DifferentiableAt ℝ I x)
    (hφ : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ φ y (eb i)) x) :
    tieDiv I φ x = ∑ i, fderiv ℝ I x (eb i) * fderiv ℝ φ x (eb i) + I x * lap2 φ x := by
  simp only [tieDiv, lap2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul hI (hφ i)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem tieDiv_const (I₀ : ℝ) (φ : R2 → ℝ) (x : R2)
    (hφ : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ φ y (eb i)) x) :
    tieDiv (fun _ => I₀) φ x = I₀ * lap2 φ x := by
  rw [tieDiv_eq _ _ _ (differentiableAt_const _) hφ]
  simp

/-- With constant intensity the TIE is the Poisson equation `∂_z I = -(I₀/k) Δφ`. -/
theorem tieRHS_const (k I₀ : ℝ) (φ : R2 → ℝ) (x : R2)
    (hφ : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ φ y (eb i)) x) :
    tieRHS k (fun _ => I₀) φ x = -(I₀ / k) * lap2 φ x := by
  rw [tieRHS, tieDiv_const I₀ φ x hφ]; ring

/-- Real-space Poisson inversion of constant-intensity TIE data. -/
theorem lap2_of_tie_const {k I₀ : ℝ} (hk : k ≠ 0) (hI : I₀ ≠ 0) (φ : R2 → ℝ) (x : R2)
    (hφ : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ φ y (eb i)) x) :
    lap2 φ x = -(k / I₀) * tieRHS k (fun _ => I₀) φ x := by
  rw [tieRHS_const k I₀ φ x hφ]; field_simp

/-- The coordinate Laplacian is Mathlib's Laplacian for `C²` phases. -/
theorem lap2_eq_laplacian (φ : R2 → ℝ) (hφ : ContDiff ℝ 2 φ) (x : R2) :
    lap2 φ x = Δ φ x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [lap2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp [eb]

/-- Adding a constant to the phase does not change its gradient. -/
theorem fderiv_phase_add_const (φ : R2 → ℝ) (c : ℝ) :
    fderiv ℝ (fun y => φ y + c) = fderiv ℝ φ := by
  funext y; exact fderiv_add_const c

theorem tieRHS_add_const (k : ℝ) (I φ : R2 → ℝ) (c : ℝ) :
    tieRHS k I (fun y => φ y + c) = tieRHS k I φ := by
  funext x; simp only [tieRHS, tieDiv, fderiv_phase_add_const]

theorem lap2_add_const (φ : R2 → ℝ) (c : ℝ) : lap2 (fun y => φ y + c) = lap2 φ := by
  funext x; simp only [lap2, fderiv_phase_add_const]

/-- **Obstruction.** TIE data determine the phase at most up to an additive constant. -/
theorem tie_phase_not_identifiable (φ : R2 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (fun y => φ y + c) ≠ φ ∧
      ∀ (k : ℝ) (I : R2 → ℝ), tieRHS k I (fun y => φ y + c) = tieRHS k I φ := by
  refine ⟨fun h => hc ?_, fun k I => tieRHS_add_const k I φ c⟩
  have := congrFun h 0
  linarith

/-- **Constant intensity is needed for the Poisson form.** With `I = e^{x₀} > 0` and the linear
phase `φ = x₀`, `Δφ = 0` (Poisson form predicts no signal) but `∇·(I∇φ) = I ≠ 0`. -/
theorem tie_poisson_fails_nonconstant :
    ∃ I φ : R2 → ℝ, (∀ x, 0 < I x) ∧ ∀ x, lap2 φ x = 0 ∧ tieDiv I φ x = I x := by
  let L : R2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  refine ⟨fun x => Real.exp (L x), fun x => L x, fun x => Real.exp_pos _, fun x => ?_⟩
  have hLd : ∀ y, fderiv ℝ (fun x => L x) y = L := fun y => L.fderiv
  have hI : ∀ y, HasFDerivAt (fun x => Real.exp (L x)) (Real.exp (L y) • L) y :=
    fun y => (L.hasFDerivAt).exp
  constructor
  · simp [lap2, hLd]
  · simp only [tieDiv, hLd]
    rw [Fin.sum_univ_two]
    rw [fderiv_mul_const (hI x).differentiableAt, fderiv_mul_const (hI x).differentiableAt,
      (hI x).fderiv]
    simp [L, eb]

/-- Fourier multiplier of constant-intensity TIE data: `𝓕 D = (I₀/k) 4π²‖ξ‖² 𝓕 φ`. -/
noncomputable def tieMult (k I₀ : ℝ) (ξ : R2) : ℝ :=
  I₀ / k * (4 * π ^ 2 * ‖ξ‖ ^ 2)

/-- Constant-intensity TIE data `D = -(I₀/k) Δφ` of a Schwartz phase, on the Fourier side. -/
theorem fourier_tieData (k I₀ : ℝ) (φ : 𝓢(R2, ℂ)) (ξ : R2) :
    𝓕 (((-(I₀ / k) : ℝ) : ℂ) • Δ φ) ξ = (tieMult k I₀ ξ : ℂ) * 𝓕 φ ξ := by
  rw [FourierTransform.fourier_smul, smul_apply, fourier_laplacian, tieMult, smul_eq_mul]
  push_cast; ring

/-- The zero frequency (the mean phase) is invisible to TIE data. -/
theorem tieMult_zero (k I₀ : ℝ) : tieMult k I₀ 0 = 0 := by
  simp [tieMult]

/-- Exact Fourier–Poisson recovery off the zero frequency. -/
theorem tie_fourier_recover {k I₀ : ℝ} (hk : k ≠ 0) (hI : I₀ ≠ 0) {ξ : R2} (hξ : ξ ≠ 0)
    (Φ : ℂ) :
    Φ = ((k / (I₀ * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * ((tieMult k I₀ ξ : ℂ) * Φ) := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hp : π ≠ 0 := Real.pi_ne_zero
  rw [← mul_assoc, ← Complex.ofReal_mul, tieMult]
  have : k / (I₀ * (4 * π ^ 2 * ‖ξ‖ ^ 2)) * (I₀ / k * (4 * π ^ 2 * ‖ξ‖ ^ 2)) = 1 := by
    field_simp
  rw [this]; simp

/-- Exact low-frequency error amplification of TIE phase retrieval. -/
theorem tie_fourier_error_eq {k I₀ : ℝ} (hk : k ≠ 0) (hI : I₀ ≠ 0) {ξ : R2} (hξ : ξ ≠ 0)
    (Φ₁ Φ₂ : ℂ) :
    ‖Φ₁ - Φ₂‖ = |k| / (|I₀| * (4 * π ^ 2 * ‖ξ‖ ^ 2)) *
      ‖(tieMult k I₀ ξ : ℂ) * Φ₁ - (tieMult k I₀ ξ : ℂ) * Φ₂‖ := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hp : 0 < π := Real.pi_pos
  rw [← mul_sub, norm_mul, Complex.norm_real, tieMult, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2 * ‖ξ‖ ^ 2), ← mul_assoc]
  have hk' : 0 < |k| := abs_pos.2 hk
  have hI' : 0 < |I₀| := abs_pos.2 hI
  have : |k| / (|I₀| * (4 * π ^ 2 * ‖ξ‖ ^ 2)) * (|I₀| / |k| * (4 * π ^ 2 * ‖ξ‖ ^ 2)) = 1 := by
    field_simp
  rw [this, one_mul]

/-- Stability of TIE phase retrieval on frequencies `‖ξ‖ ≥ ρ`. -/
theorem tie_fourier_stability {k I₀ ρ : ℝ} (hk : k ≠ 0) (hI : I₀ ≠ 0) (hρ : 0 < ρ) {ξ : R2}
    (hξ : ρ ≤ ‖ξ‖) (Φ₁ Φ₂ : ℂ) :
    ‖Φ₁ - Φ₂‖ ≤ |k| / (|I₀| * (4 * π ^ 2 * ρ ^ 2)) *
      ‖(tieMult k I₀ ξ : ℂ) * Φ₁ - (tieMult k I₀ ξ : ℂ) * Φ₂‖ := by
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (hρ.trans_le hξ)
  rw [tie_fourier_error_eq hk hI hξ0]
  gcongr

/-- Schwartz phases are determined by constant-intensity TIE data (constants are not Schwartz). -/
theorem tie_schwartz_phase_unique {k I₀ : ℝ} (hk : k ≠ 0) (hI : I₀ ≠ 0) (φ₁ φ₂ : 𝓢(R2, ℂ))
    (h : ((-(I₀ / k) : ℝ) : ℂ) • Δ φ₁ = ((-(I₀ / k) : ℝ) : ℂ) • Δ φ₂) : φ₁ = φ₂ := by
  have hoff : ∀ ξ ∈ ({0}ᶜ : Set R2), 𝓕 φ₁ ξ = 𝓕 φ₂ ξ := by
    intro ξ hξ
    have hξ' : ξ ≠ 0 := hξ
    rw [tie_fourier_recover hk hI hξ' (𝓕 φ₁ ξ), tie_fourier_recover hk hI hξ' (𝓕 φ₂ ξ),
      ← fourier_tieData, ← fourier_tieData, h]
  have hF : 𝓕 φ₁ = 𝓕 φ₂ := by
    apply SchwartzMap.ext
    exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : R2)) (𝓕 φ₁).continuous
      (𝓕 φ₂).continuous hoff)
  exact (FourierTransform.fourierEquiv ℂ 𝓢(R2, ℂ)).injective hF

end TIE

/-! ## Joint `(δ, β)` Radon–TIE recovery -/

section JointRadon

open MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform

/-- Phase projection `φ_θ(p) = -k ∫ δ` of one transverse slice (TIE output). -/
noncomputable def phaseProj (k : ℝ) (δ : ℝ × ℝ → ℂ) (pθ : ℝ × ℝ) : ℂ :=
  -(k : ℂ) * radon δ pθ

/-- Attenuation projection `μT = 2k ∫ β` of one transverse slice (`I = I₀ e^{-2k∫β}`). -/
noncomputable def absorbProj (k : ℝ) (β : ℝ × ℝ → ℂ) (pθ : ℝ × ℝ) : ℂ :=
  2 * (k : ℂ) * radon β pθ

theorem radon_injective :
    Function.Injective (fun f : 𝓢(ℝ × ℝ, ℂ) => radon (f : ℝ × ℝ → ℂ)) := by
  obtain ⟨Rinv, hR⟩ := radon_can_be_diagonalized_and_pseudo_inverted.2
  intro f g h
  apply SchwartzMap.ext; intro x
  have := congrArg Rinv h
  simp only [hR] at this
  exact congrFun this x

theorem fourier1_const_mul (c : ℂ) (g : ℝ → ℂ) (κ : ℝ) :
    fourier1 (fun p => c * g p) κ = c * fourier1 g κ := by
  simp only [fourier1, ← MeasureTheory.integral_const_mul]
  congr 1; funext p; ring

/-- Fourier slice for phase projections. -/
theorem fourier_phaseProj (k : ℝ) (δ : 𝓢(ℝ × ℝ, ℂ)) (θ κ : ℝ) :
    fourier1 (fun p => phaseProj k δ (p, θ)) κ =
      -(k : ℂ) * fourier2 δ (κ * Real.cos θ, κ * Real.sin θ) := by
  simp only [phaseProj]
  rw [fourier1_const_mul, radon_can_be_diagonalized_and_pseudo_inverted.1]

/-- Fourier slice for attenuation projections. -/
theorem fourier_absorbProj (k : ℝ) (β : 𝓢(ℝ × ℝ, ℂ)) (θ κ : ℝ) :
    fourier1 (fun p => absorbProj k β (p, θ)) κ =
      2 * (k : ℂ) * fourier2 β (κ * Real.cos θ, κ * Real.sin θ) := by
  simp only [absorbProj]
  rw [fourier1_const_mul, radon_can_be_diagonalized_and_pseudo_inverted.1]

/-- **Joint `(δ, β)` uniqueness**, slice by slice in height `s`: phase projections and attenuation
projections over all angles determine both parts of the refractive-index decrement. -/
theorem joint_radon_tie_unique {k : ℝ} (hk : k ≠ 0) (δ₁ δ₂ β₁ β₂ : ℝ → 𝓢(ℝ × ℝ, ℂ))
    (hφ : ∀ s, phaseProj k (δ₁ s) = phaseProj k (δ₂ s))
    (hμ : ∀ s, absorbProj k (β₁ s) = absorbProj k (β₂ s)) : δ₁ = δ₂ ∧ β₁ = β₂ := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  constructor
  · funext s; apply radon_injective
    funext pθ
    have := congrFun (hφ s) pθ
    simp only [phaseProj, neg_mul, neg_inj] at this
    exact mul_left_cancel₀ hk' this
  · funext s; apply radon_injective
    funext pθ
    have := congrFun (hμ s) pθ
    simp only [absorbProj] at this
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hk') this

/-- Phase projections separate `δ` (for `k ≠ 0`), whereas the attenuation projection
`absorbProj k β` does not involve `δ` at all: objects with equal `β` and different `δ` are
distinguished only by the phase channel. -/
theorem phaseProj_injective {k : ℝ} (hk : k ≠ 0) :
    Function.Injective (fun δ : 𝓢(ℝ × ℝ, ℂ) => phaseProj k δ) := by
  intro δ₁ δ₂ h
  have := (joint_radon_tie_unique hk (fun _ => δ₁) (fun _ => δ₂) (fun _ => 0) (fun _ => 0)
    (fun _ => h) (fun _ => rfl)).1
  exact congrFun this 0

/-- **Single material (Paganin).** If `δ = r β` the phase projection is read off the attenuation
projection: `φ = -(r/2) μT`. -/
theorem single_material_phase_from_absorption (k r : ℝ) (β : ℝ × ℝ → ℂ) :
    phaseProj k (fun x => (r : ℂ) * β x) = fun pθ => -((r : ℂ) / 2) * absorbProj k β pθ := by
  funext pθ
  simp only [phaseProj, absorbProj, radon, MeasureTheory.integral_const_mul]
  ring

end JointRadon

end MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D
