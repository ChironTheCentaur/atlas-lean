/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# Weak-Lensing Shear Tomography: Kaiser–Squires Inversion, Mass Sheet, E/B Modes, Multi-Plane

Weak gravitational lensing maps the convergence `κ` of a thin lens to the complex shear
`γ = γ₁ + i γ₂`. With the lensing potential `ψ` (`Δψ = 2κ`), `κ = (ψ₁₁ + ψ₂₂) / 2`,
`γ₁ = (ψ₁₁ − ψ₂₂) / 2`, `γ₂ = ψ₁₂`. On the Fourier side this is the Kaiser–Squires multiplier
`γ̂(ξ) = D(ξ) κ̂(ξ)`, `D(ξ) = ((ξ₁² − ξ₂²) + 2 i ξ₁ ξ₂) / |ξ|²`.

## Main results

1. **Unimodular multiplier and exact inversion.** `norm_ksMult` (`|D(ξ)| = 1` for `ξ ≠ 0`),
   `ksInv_shearHat` / `shearHat_ksInv` (`κ̂ = conj D · γ̂` off `ξ = 0`), the `L²` isometry
   `integral_norm_sq_shearHat`, and exact noise transfer `norm_ksInv_sub`,
   `integral_norm_sq_ksInv_sub`.
2. **Mass-sheet obstruction.** `shearHat_zero_freq`, `shearHat_update_zero` (the shear never sees
   `κ̂(0)`), `shearHat_ae_eq_iff` (recovery is exact up to null sets), the real-space uniform
   sheet `shear_massSheet` / `convergence_massSheet` (`κ ≡ κ₀`, `γ ≡ 0`), and the invariance of the
   observable reduced shear `g = γ / (1 − κ)` under `κ ↦ lκ + (1 − l)`, `γ ↦ lγ`
   (`reducedShear_massSheet`).
3. **Real-space check of the multiplier.** `shear_planeWave`: for the plane-wave potential
   `ψ = exp(2πi ξ·x)` the second-derivative shear equals `D(ξ)` times the convergence.
4. **E/B decomposition.** `eMode`, `bMode` (Hermitian-symmetric parts of `conj D · γ̂`):
   every shear field is `D (κ_E + i κ_B)` off `0` (`shearHat_eMode_add_bMode`), the
   decomposition into real fields is unique (`eMode_bMode_unique`), lensing shear of a real
   convergence is pure E-mode (`bMode_shearHat`, `eMode_shearHat`), pure B-modes exist
   (`bMode_I_shearHat`), and E- and B-shear are `L²`-orthogonal (`re_integral_EB_orthogonal`).
5. **Multi-plane tomography.** Lens planes at comoving distances `χ_j`, sources at `χ_s`,
   efficiency `W_{sj} = max 0 (1 − χ_j / χ_s)`; `tomoShear` is the source-plane shear.
   Recovery off `ξ = 0` is equivalent to injectivity of `W` (`tomo_identifiable_iff`),
   impossible with fewer source than lens planes (`tomo_not_identifiable_of_lt`), exact through
   any left inverse (`tomoRecon_tomoShear`) with explicit stability (`norm_tomoRecon_sub_le`),
   and guaranteed when each source plane lies between consecutive lens planes
   (`effMatrix_mulVec_injective`, lower-triangular efficiency matrix).

## Not attacked

The Schwartz/`L²` real-space Kaiser–Squires identity (Fourier transform of second derivatives),
reduced-shear (nonlinear) inversion, curved-sky (spin-2 spherical harmonic) E/B, and photometric
redshift errors. The physics constants (`4πG/c²`, cosmology) are absorbed into `κ`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D

open MeasureTheory Complex ComplexConjugate Finset

/-! ### The Kaiser–Squires multiplier -/

/-- The Kaiser–Squires multiplier `D(ξ) = ((ξ₁² − ξ₂²) + 2 i ξ₁ ξ₂) / |ξ|²`. -/
def ksMult (ξ : ℝ × ℝ) : ℂ :=
  (((ξ.1 ^ 2 - ξ.2 ^ 2 : ℝ) : ℂ) + ((2 * ξ.1 * ξ.2 : ℝ) : ℂ) * I) / ((ξ.1 ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ)

theorem sq_add_sq_pos {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) : 0 < ξ.1 ^ 2 + ξ.2 ^ 2 := by
  rcases ξ with ⟨a, b⟩
  by_contra hlt
  have hle := not_lt.1 hlt
  have ha : a ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg b]) (sq_nonneg a)
  have hb : b ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg a]) (sq_nonneg b)
  exact hξ (Prod.ext (by simpa using ha) (by simpa using hb))

theorem normSq_ksMult {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) : normSq (ksMult ξ) = 1 := by
  have h := sq_add_sq_pos hξ
  rw [ksMult, map_div₀, normSq_add_mul_I, normSq_ofReal, div_eq_one_iff_eq (mul_pos h h).ne']
  ring

/-- The Kaiser–Squires multiplier is unimodular off the origin. -/
theorem norm_ksMult {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) : ‖ksMult ξ‖ = 1 := by
  have h := normSq_ksMult hξ
  rw [normSq_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem ksMult_zero : ksMult 0 = 0 := by
  simp [ksMult]

theorem ksMult_neg (ξ : ℝ × ℝ) : ksMult (-ξ) = ksMult ξ := by
  simp [ksMult]

theorem conj_ksMult_mul {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) : conj (ksMult ξ) * ksMult ξ = 1 := by
  rw [conj_mul', norm_ksMult hξ]
  simp

theorem ksMult_ne_zero {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) : ksMult ξ ≠ 0 := by
  intro h0
  have h := norm_ksMult hξ
  rw [h0, norm_zero] at h
  exact zero_ne_one h

/-! ### Fourier-side shear map and its inverse -/

/-- Fourier-side shear of a convergence field: `γ̂ = D κ̂`. -/
def shearHat (κ : ℝ × ℝ → ℂ) (ξ : ℝ × ℝ) : ℂ :=
  ksMult ξ * κ ξ

/-- Kaiser–Squires inversion: `κ̂ = conj D · γ̂`. -/
def ksInv (γ : ℝ × ℝ → ℂ) (ξ : ℝ × ℝ) : ℂ :=
  conj (ksMult ξ) * γ ξ

theorem ksInv_shearHat (κ : ℝ × ℝ → ℂ) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    ksInv (shearHat κ) ξ = κ ξ := by
  simp only [ksInv, shearHat]
  rw [← mul_assoc, conj_ksMult_mul hξ, one_mul]

theorem shearHat_ksInv (γ : ℝ × ℝ → ℂ) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    shearHat (ksInv γ) ξ = γ ξ := by
  simp only [ksInv, shearHat]
  rw [← mul_assoc, mul_comm (ksMult ξ), conj_ksMult_mul hξ, one_mul]

/-- Mass-sheet obstruction, Fourier form: the shear never sees the zero frequency. -/
theorem shearHat_zero_freq (κ : ℝ × ℝ → ℂ) : shearHat κ 0 = 0 := by
  simp [shearHat, ksMult_zero]

/-- Changing `κ̂(0)` (adding a uniform mass sheet) does not change the shear. -/
theorem shearHat_update_zero (κ : ℝ × ℝ → ℂ) (c : ℂ) :
    shearHat (Function.update κ 0 c) = shearHat κ := by
  funext ξ
  by_cases h : ξ = 0
  · subst h
    simp [shearHat_zero_freq]
  · simp [shearHat, Function.update_of_ne h]

theorem shearHat_eq_iff (κ κ' : ℝ × ℝ → ℂ) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    shearHat κ ξ = shearHat κ' ξ ↔ κ ξ = κ' ξ := by
  constructor
  · intro h
    rw [← ksInv_shearHat κ hξ, ← ksInv_shearHat κ' hξ]
    unfold ksInv
    rw [h]
  · intro h
    simp [shearHat, h]

theorem ae_ne_zero : ∀ᵐ ξ : ℝ × ℝ, ξ ≠ 0 := by
  rw [ae_iff]
  simp

/-- Shear determines convergence exactly up to null sets (in particular up to `κ̂(0)`). -/
theorem shearHat_ae_eq_iff (κ κ' : ℝ × ℝ → ℂ) :
    shearHat κ =ᵐ[volume] shearHat κ' ↔ κ =ᵐ[volume] κ' := by
  constructor
  · intro h
    filter_upwards [h, ae_ne_zero] with ξ h1 h2
    exact (shearHat_eq_iff κ κ' h2).1 h1
  · intro h
    filter_upwards [h] with ξ h1
    simp [shearHat, h1]

/-- Kaiser–Squires is an `L²` isometry on the Fourier side. -/
theorem integral_norm_sq_shearHat (κ : ℝ × ℝ → ℂ) :
    ∫ ξ, ‖shearHat κ ξ‖ ^ 2 = ∫ ξ, ‖κ ξ‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero] with ξ hξ
  simp [shearHat, norm_ksMult hξ]

/-- Exact pointwise noise transfer: the reconstruction error equals the data error. -/
theorem norm_ksInv_sub (γ κ : ℝ × ℝ → ℂ) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    ‖ksInv γ ξ - κ ξ‖ = ‖γ ξ - shearHat κ ξ‖ := by
  have h : ksInv γ ξ - κ ξ = conj (ksMult ξ) * (γ ξ - shearHat κ ξ) := by
    rw [mul_sub]
    congr 1
    exact (ksInv_shearHat κ hξ).symm
  rw [h, norm_mul, Complex.norm_conj, norm_ksMult hξ, one_mul]

theorem integral_norm_sq_ksInv_sub (γ κ : ℝ × ℝ → ℂ) :
    ∫ ξ, ‖ksInv γ ξ - κ ξ‖ ^ 2 = ∫ ξ, ‖γ ξ - shearHat κ ξ‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero] with ξ hξ
  rw [norm_ksInv_sub γ κ hξ]

/-! ### Real-space shear from the lensing potential -/

/-- `∂₁∂₁ψ`. -/
def d11 (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun s => deriv (fun t => ψ (t, p.2)) s) p.1

/-- `∂₂∂₂ψ`. -/
def d22 (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun s => deriv (fun t => ψ (p.1, t)) s) p.2

/-- `∂₂∂₁ψ`. -/
def d12 (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun s => deriv (fun t => ψ (t, s)) p.1) p.2

/-- Convergence `κ = (ψ₁₁ + ψ₂₂) / 2 = Δψ / 2`. -/
def convergence (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (d11 ψ p + d22 ψ p) / 2

/-- Complex shear `γ = (ψ₁₁ − ψ₂₂) / 2 + i ψ₁₂`. -/
def shear (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (d11 ψ p - d22 ψ p) / 2 + I * d12 ψ p

theorem deriv_comp_ofReal {g g' : ℂ → ℂ} (h : ∀ z, HasDerivAt g (g' z) z) (s : ℝ) :
    deriv (fun t : ℝ => g t) s = g' s :=
  (h s).comp_ofReal.deriv

/-- The potential `ψ = κ₀ |x|² / 2` of a uniform mass sheet. -/
def massSheet (κ₀ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (κ₀ : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 2

theorem hasDerivAt_sheet (κ₀ : ℝ) (c z : ℂ) :
    HasDerivAt (fun z : ℂ => (κ₀ : ℂ) * (z ^ 2 + c) / 2) ((κ₀ : ℂ) * z) z := by
  have h := (((hasDerivAt_pow 2 z).add_const c).const_mul (κ₀ : ℂ)).div_const 2
  convert h using 1
  simp
  ring

theorem hasDerivAt_sheet' (κ₀ : ℝ) (c z : ℂ) :
    HasDerivAt (fun z : ℂ => (κ₀ : ℂ) * (c + z ^ 2) / 2) ((κ₀ : ℂ) * z) z := by
  have h := hasDerivAt_sheet κ₀ c z
  convert h using 2
  ring

theorem hasDerivAt_const_mul_id (a z : ℂ) : HasDerivAt (fun z : ℂ => a * z) a z := by
  simpa using (hasDerivAt_id z).const_mul a

theorem d11_massSheet (κ₀ : ℝ) (p : ℝ × ℝ) : d11 (massSheet κ₀) p = κ₀ := by
  have h1 : (fun s : ℝ => deriv (fun t : ℝ => massSheet κ₀ (t, p.2)) s) =
      fun s : ℝ => (κ₀ : ℂ) * s :=
    funext fun s => deriv_comp_ofReal (fun z => hasDerivAt_sheet κ₀ ((p.2 : ℂ) ^ 2) z) s
  rw [d11, h1]
  exact deriv_comp_ofReal (fun z => hasDerivAt_const_mul_id (κ₀ : ℂ) z) p.1

theorem d22_massSheet (κ₀ : ℝ) (p : ℝ × ℝ) : d22 (massSheet κ₀) p = κ₀ := by
  have h1 : (fun s : ℝ => deriv (fun t : ℝ => massSheet κ₀ (p.1, t)) s) =
      fun s : ℝ => (κ₀ : ℂ) * s :=
    funext fun s => deriv_comp_ofReal (fun z => hasDerivAt_sheet' κ₀ ((p.1 : ℂ) ^ 2) z) s
  rw [d22, h1]
  exact deriv_comp_ofReal (fun z => hasDerivAt_const_mul_id (κ₀ : ℂ) z) p.2

theorem d12_massSheet (κ₀ : ℝ) (p : ℝ × ℝ) : d12 (massSheet κ₀) p = 0 := by
  have h1 : (fun s : ℝ => deriv (fun t : ℝ => massSheet κ₀ (t, s)) p.1) =
      fun _ : ℝ => (κ₀ : ℂ) * p.1 :=
    funext fun s => deriv_comp_ofReal (fun z => hasDerivAt_sheet κ₀ ((s : ℂ) ^ 2) z) p.1
  rw [d12, h1, deriv_const]

/-- A uniform mass sheet has constant convergence `κ₀` ... -/
theorem convergence_massSheet (κ₀ : ℝ) (p : ℝ × ℝ) : convergence (massSheet κ₀) p = κ₀ := by
  rw [convergence, d11_massSheet, d22_massSheet]
  ring

/-- ... and identically zero shear: the mass-sheet degeneracy. -/
theorem shear_massSheet (κ₀ : ℝ) (p : ℝ × ℝ) : shear (massSheet κ₀) p = 0 := by
  rw [shear, d11_massSheet, d22_massSheet, d12_massSheet]
  ring

/-- Reduced shear `g = γ / (1 − κ)`, the quantity galaxy ellipticities measure. -/
def reducedShear (κ γ : ℂ) : ℂ :=
  γ / (1 - κ)

/-- Mass-sheet degeneracy of the observable: `κ ↦ lκ + (1 − l)`, `γ ↦ lγ` leaves `g` fixed. -/
theorem reducedShear_massSheet (κ γ : ℂ) {l : ℂ} (hl : l ≠ 0) :
    reducedShear (l * κ + (1 - l)) (l * γ) = reducedShear κ γ := by
  unfold reducedShear
  rw [show 1 - (l * κ + (1 - l)) = l * (1 - κ) by ring, mul_div_mul_left _ _ hl]

/-- The plane-wave potential `exp(2πi ξ·x)`. -/
def planeWave (ξ p : ℝ × ℝ) : ℂ :=
  cexp (2 * Real.pi * I * ((ξ.1 : ℂ) * p.1 + (ξ.2 : ℂ) * p.2))

theorem hasDerivAt_cexp_affine (c c₀ z : ℂ) :
    HasDerivAt (fun z : ℂ => cexp (c * z + c₀)) (c * cexp (c * z + c₀)) z := by
  have h := (((hasDerivAt_id' z).const_mul c).add_const c₀).cexp
  convert h using 1
  ring

theorem hasDerivAt_cexp_affine' (a c c₀ z : ℂ) :
    HasDerivAt (fun z : ℂ => a * cexp (c * z + c₀)) (a * (c * cexp (c * z + c₀))) z :=
  (hasDerivAt_cexp_affine c c₀ z).const_mul a

theorem d11_planeWave (ξ p : ℝ × ℝ) :
    d11 (planeWave ξ) p = (2 * Real.pi * I * ξ.1) ^ 2 * planeWave ξ p := by
  set c := 2 * Real.pi * I * (ξ.1 : ℂ)
  have hw : ∀ t s : ℝ, planeWave ξ (t, s) =
      cexp (c * t + 2 * Real.pi * I * ((ξ.2 : ℂ) * s)) := by
    intro t s
    simp only [planeWave, c]
    ring_nf
  have h1 : (fun s : ℝ => deriv (fun t : ℝ => planeWave ξ (t, p.2)) s) =
      fun s : ℝ => c * cexp (c * s + 2 * Real.pi * I * ((ξ.2 : ℂ) * p.2)) := by
    funext s
    simp only [hw]
    exact deriv_comp_ofReal (fun z => hasDerivAt_cexp_affine c _ z) s
  rw [d11, h1, deriv_comp_ofReal (fun z => hasDerivAt_cexp_affine' c c _ z) p.1, hw]
  ring

theorem d22_planeWave (ξ p : ℝ × ℝ) :
    d22 (planeWave ξ) p = (2 * Real.pi * I * ξ.2) ^ 2 * planeWave ξ p := by
  set c := 2 * Real.pi * I * (ξ.2 : ℂ)
  have hw : ∀ t s : ℝ, planeWave ξ (t, s) =
      cexp (c * s + 2 * Real.pi * I * ((ξ.1 : ℂ) * t)) := by
    intro t s
    simp only [planeWave, c]
    ring_nf
  have h1 : (fun s : ℝ => deriv (fun t : ℝ => planeWave ξ (p.1, t)) s) =
      fun s : ℝ => c * cexp (c * s + 2 * Real.pi * I * ((ξ.1 : ℂ) * p.1)) := by
    funext s
    simp only [hw]
    exact deriv_comp_ofReal (fun z => hasDerivAt_cexp_affine c _ z) s
  rw [d22, h1, deriv_comp_ofReal (fun z => hasDerivAt_cexp_affine' c c _ z) p.2, hw]
  ring

theorem d12_planeWave (ξ p : ℝ × ℝ) :
    d12 (planeWave ξ) p =
      (2 * Real.pi * I * ξ.1) * (2 * Real.pi * I * ξ.2) * planeWave ξ p := by
  set c₁ := 2 * Real.pi * I * (ξ.1 : ℂ)
  set c₂ := 2 * Real.pi * I * (ξ.2 : ℂ)
  have hw1 : ∀ t s : ℝ, planeWave ξ (t, s) = cexp (c₁ * t + c₂ * s) := by
    intro t s
    simp only [planeWave, c₁, c₂]
    ring_nf
  have hw2 : ∀ s : ℝ, c₁ * cexp (c₁ * p.1 + c₂ * s) = c₁ * cexp (c₂ * s + c₁ * p.1) := by
    intro s
    rw [add_comm]
  have h1 : (fun s : ℝ => deriv (fun t : ℝ => planeWave ξ (t, s)) p.1) =
      fun s : ℝ => c₁ * cexp (c₂ * s + c₁ * p.1) := by
    funext s
    simp only [hw1]
    rw [deriv_comp_ofReal (fun z => hasDerivAt_cexp_affine c₁ (c₂ * s) z) p.1, hw2]
  rw [d12, h1, deriv_comp_ofReal (fun z => hasDerivAt_cexp_affine' c₁ c₂ _ z) p.2, hw1]
  ring_nf

/-- Real-space check of the multiplier: for a plane-wave potential, shear `= D(ξ) ·`
convergence, computed from second derivatives. -/
theorem shear_planeWave {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) (p : ℝ × ℝ) :
    shear (planeWave ξ) p = ksMult ξ * convergence (planeWave ξ) p := by
  have h := sq_add_sq_pos hξ
  have h' : ((ξ.1 ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [shear, convergence, d11_planeWave, d22_planeWave, d12_planeWave, ksMult]
  field_simp
  push_cast
  ring_nf

/-! ### E/B decomposition -/

/-- A Fourier field is the transform of a real field: `F(−ξ) = conj F(ξ)`. -/
def IsRealField (F : ℝ × ℝ → ℂ) : Prop :=
  ∀ ξ, F (-ξ) = conj (F ξ)

/-- E-mode convergence: the Hermitian part of `conj D · γ̂`. -/
def eMode (γ : ℝ × ℝ → ℂ) (ξ : ℝ × ℝ) : ℂ :=
  (ksInv γ ξ + conj (ksInv γ (-ξ))) / 2

/-- B-mode convergence: the anti-Hermitian part of `conj D · γ̂`, divided by `i`. -/
def bMode (γ : ℝ × ℝ → ℂ) (ξ : ℝ × ℝ) : ℂ :=
  (ksInv γ ξ - conj (ksInv γ (-ξ))) / (2 * I)

theorem eMode_isRealField (γ : ℝ × ℝ → ℂ) : IsRealField (eMode γ) := by
  intro ξ
  simp only [eMode, neg_neg, map_div₀, map_add, conj_conj, map_ofNat]
  ring

theorem bMode_isRealField (γ : ℝ × ℝ → ℂ) : IsRealField (bMode γ) := by
  intro ξ
  simp only [bMode, neg_neg, map_div₀, map_sub, map_mul, conj_conj, map_ofNat, conj_I]
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero)
    (mul_ne_zero two_ne_zero (neg_ne_zero.2 I_ne_zero))]
  ring

theorem ksInv_eq_eMode_add_bMode (γ : ℝ × ℝ → ℂ) (ξ : ℝ × ℝ) :
    ksInv γ ξ = eMode γ ξ + I * bMode γ ξ := by
  simp only [eMode, bMode]
  field_simp
  ring

/-- Every shear field is `D (κ_E + i κ_B)` off the origin, with real `κ_E`, `κ_B`. -/
theorem shearHat_eMode_add_bMode (γ : ℝ × ℝ → ℂ) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    γ ξ = ksMult ξ * (eMode γ ξ + I * bMode γ ξ) := by
  rw [← ksInv_eq_eMode_add_bMode, ← shearHat_ksInv γ hξ]
  rfl

/-- Uniqueness of the E/B decomposition into real fields. -/
theorem eMode_bMode_unique (γ κE κB : ℝ × ℝ → ℂ) (hE : IsRealField κE) (hB : IsRealField κB)
    (h : ∀ ξ, ξ ≠ 0 → γ ξ = ksMult ξ * (κE ξ + I * κB ξ)) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    eMode γ ξ = κE ξ ∧ bMode γ ξ = κB ξ := by
  have hξ' : -ξ ≠ 0 := neg_ne_zero.2 hξ
  have k1 : ksInv γ ξ = κE ξ + I * κB ξ := by
    rw [ksInv, h ξ hξ, ← mul_assoc, conj_ksMult_mul hξ, one_mul]
  have k2 : conj (ksInv γ (-ξ)) = κE ξ - I * κB ξ := by
    rw [ksInv, h (-ξ) hξ', ← mul_assoc, conj_ksMult_mul hξ', one_mul, hE, hB]
    simp only [map_add, map_mul, conj_I, conj_conj]
    ring
  constructor
  · rw [eMode, k1, k2]
    ring
  · rw [bMode, k1, k2]
    field_simp
    ring

/-- Lensing shear of a real convergence has no B-mode, at every frequency. -/
theorem bMode_shearHat (κ : ℝ × ℝ → ℂ) (hκ : IsRealField κ) (ξ : ℝ × ℝ) :
    bMode (shearHat κ) ξ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [bMode, ksInv, shearHat_zero_freq]
  · have h1 := ksInv_shearHat κ hξ
    have h2 := ksInv_shearHat κ (neg_ne_zero.2 hξ)
    rw [bMode, h1, h2, hκ ξ, conj_conj, sub_self, zero_div]

/-- Lensing shear of a real convergence has E-mode equal to the convergence. -/
theorem eMode_shearHat (κ : ℝ × ℝ → ℂ) (hκ : IsRealField κ) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    eMode (shearHat κ) ξ = κ ξ := by
  rw [eMode, ksInv_shearHat κ hξ, ksInv_shearHat κ (neg_ne_zero.2 hξ), hκ ξ, conj_conj]
  ring

/-- Pure B-modes exist (so the B-mode null test is not vacuous): `i D κ̂` has B-mode `κ̂`. -/
theorem bMode_I_shearHat (κ : ℝ × ℝ → ℂ) (hκ : IsRealField κ) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    eMode (fun ζ => I * shearHat κ ζ) ξ = 0 ∧ bMode (fun ζ => I * shearHat κ ζ) ξ = κ ξ := by
  have h0 : IsRealField (fun _ : ℝ × ℝ => (0 : ℂ)) := fun _ => by simp
  refine eMode_bMode_unique _ (fun _ => 0) κ h0 hκ (fun ζ _ => ?_) hξ
  simp only [shearHat]
  ring

/-- E- and B-shear are orthogonal in `L²` (real inner product of shear fields, via
Plancherel on the Fourier side). -/
theorem re_integral_EB_orthogonal (κE κB : ℝ × ℝ → ℂ) (hE : IsRealField κE)
    (hB : IsRealField κB) :
    (∫ ξ, conj (shearHat κE ξ) * (I * shearHat κB ξ)).re = 0 := by
  have hae : (fun ξ => conj (shearHat κE ξ) * (I * shearHat κB ξ)) =ᵐ[volume]
      fun ξ => I * (conj (κE ξ) * κB ξ) := by
    filter_upwards [ae_ne_zero] with ξ hξ
    have h := conj_ksMult_mul hξ
    simp only [shearHat, map_mul]
    linear_combination (I * conj (κE ξ) * κB ξ) * h
  rw [integral_congr_ae hae, integral_const_mul]
  set J := ∫ ξ, conj (κE ξ) * κB ξ with hJdef
  have hJ : conj J = J := by
    calc conj J = ∫ ξ, conj (conj (κE ξ) * κB ξ) := integral_conj.symm
      _ = ∫ ξ, conj (κE (-ξ)) * κB (-ξ) := by
          congr 1
          funext ξ
          rw [hE, hB, map_mul, conj_conj]
      _ = J := integral_neg_eq_self (fun ξ => conj (κE ξ) * κB ξ) volume
  have him : J.im = 0 := by
    have h := congrArg Complex.im hJ
    rw [conj_im] at h
    linarith
  simp [him]

/-- A real Gaussian convergence (non-vacuity witness for the E/B statements). -/
def gaussField (ξ : ℝ × ℝ) : ℂ :=
  ((Real.exp (-(ξ.1 ^ 2 + ξ.2 ^ 2)) : ℝ) : ℂ)

theorem gaussField_isRealField : IsRealField gaussField := by
  intro ξ
  simp only [gaussField, Prod.fst_neg, Prod.snd_neg, neg_sq, conj_ofReal]

theorem gaussField_ne_zero (ξ : ℝ × ℝ) : gaussField ξ ≠ 0 := by
  simp [gaussField]

/-! ### Multi-plane (3D) tomography -/

/-- Flat-sky lensing efficiency `D_ls / D_s = max 0 (1 − χ_l / χ_s)` (comoving distances). -/
def efficiency (χl χs : ℝ) : ℝ :=
  max 0 (1 - χl / χs)

/-- Efficiency matrix: rows = source planes, columns = lens planes. -/
def effMatrix {S L : ℕ} (χsrc : Fin S → ℝ) (χlens : Fin L → ℝ) : Matrix (Fin S) (Fin L) ℝ :=
  fun s j => efficiency (χlens j) (χsrc s)

/-- Fourier-side shear on source plane `s`: `γ̂_s = D Σ_j W_{sj} κ̂_j`. -/
def tomoShear {S L : ℕ} (W : Matrix (Fin S) (Fin L) ℝ) (κs : Fin L → ℝ × ℝ → ℂ) (s : Fin S)
    (ξ : ℝ × ℝ) : ℂ :=
  ksMult ξ * ∑ j, (W s j : ℂ) * κs j ξ

/-- Reconstruction through a left inverse `M` of `W`: `κ̂_j = Σ_s M_{js} conj D γ̂_s`. -/
def tomoRecon {S L : ℕ} (M : Matrix (Fin L) (Fin S) ℝ) (γs : Fin S → ℝ × ℝ → ℂ) (j : Fin L)
    (ξ : ℝ × ℝ) : ℂ :=
  ∑ s, (M j s : ℂ) * ksInv (γs s) ξ

/-- Mass-sheet obstruction in every lens plane at once. -/
theorem tomoShear_zero_freq {S L : ℕ} (W : Matrix (Fin S) (Fin L) ℝ)
    (κs : Fin L → ℝ × ℝ → ℂ) (s : Fin S) : tomoShear W κs s 0 = 0 := by
  simp [tomoShear, ksMult_zero]

theorem ksInv_tomoShear {S L : ℕ} (W : Matrix (Fin S) (Fin L) ℝ) (κs : Fin L → ℝ × ℝ → ℂ)
    (s : Fin S) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    ksInv (tomoShear W κs s) ξ = ∑ k, (W s k : ℂ) * κs k ξ := by
  simp only [ksInv, tomoShear]
  rw [← mul_assoc, conj_ksMult_mul hξ, one_mul]

/-- Exact multi-plane recovery off `ξ = 0` from any left inverse of the efficiency matrix. -/
theorem tomoRecon_tomoShear {S L : ℕ} (M : Matrix (Fin L) (Fin S) ℝ)
    (W : Matrix (Fin S) (Fin L) ℝ) (hMW : M * W = 1) (κs : Fin L → ℝ × ℝ → ℂ) (j : Fin L)
    {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) : tomoRecon M (tomoShear W κs) j ξ = κs j ξ := by
  simp only [tomoRecon, ksInv_tomoShear W κs _ hξ, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ k, ∑ s, (M j s : ℂ) * ((W s k : ℂ) * κs k ξ) = ((M * W) j k : ℂ) * κs k ξ := by
    intro k
    rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  simp only [h2, hMW, Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Identifiability off `ξ = 0` holds exactly when the efficiency matrix is injective. -/
theorem tomo_identifiable_iff {S L : ℕ} (W : Matrix (Fin S) (Fin L) ℝ) :
    (∀ κs : Fin L → ℝ × ℝ → ℂ, (∀ s ξ, tomoShear W κs s ξ = 0) →
      ∀ j ξ, ξ ≠ 0 → κs j ξ = 0) ↔ Function.Injective W.mulVec := by
  constructor
  · intro h v w hvw
    have hu : W.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hz := h (fun j _ => ((v - w) j : ℂ)) (fun s ξ => by
      have hs := congrFun hu s
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hs
      simp only [tomoShear]
      have hc : ∑ j, (W s j : ℂ) * ((v - w) j : ℂ) = ((∑ j, W s j * (v - w) j : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, hs]
      simp)
    funext j
    have := hz j (1, 0) (by simp)
    have : (v - w) j = 0 := by exact_mod_cast this
    simpa [sub_eq_zero] using this
  · intro hinj κs h j ξ hξ
    have hs : ∀ s, ∑ k, (W s k : ℂ) * κs k ξ = 0 := fun s =>
      (mul_eq_zero.1 (h s ξ)).resolve_left (ksMult_ne_zero hξ)
    have hre : W.mulVec (fun k => (κs k ξ).re) = W.mulVec 0 := by
      funext s
      rw [Matrix.mulVec_zero]
      have h1 := congrArg Complex.re (hs s)
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using h1
    have him : W.mulVec (fun k => (κs k ξ).im) = W.mulVec 0 := by
      funext s
      rw [Matrix.mulVec_zero]
      have h1 := congrArg Complex.im (hs s)
      simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using h1
    exact Complex.ext (by simpa using congrFun (hinj hre) j)
      (by simpa using congrFun (hinj him) j)

/-- Fewer source planes than lens planes: the efficiency matrix cannot be injective. -/
theorem not_injective_of_lt {S L : ℕ} (W : Matrix (Fin S) (Fin L) ℝ) (h : S < L) :
    ¬ Function.Injective W.mulVec := by
  intro hinj
  have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin W) hinj
  simp at this
  omega

/-- With fewer source than lens planes, some nonzero lens-plane configuration is invisible. -/
theorem tomo_not_identifiable_of_lt {S L : ℕ} (W : Matrix (Fin S) (Fin L) ℝ) (h : S < L) :
    ∃ κs : Fin L → ℝ × ℝ → ℂ, (∀ s ξ, tomoShear W κs s ξ = 0) ∧
      ∃ j ξ, ξ ≠ 0 ∧ κs j ξ ≠ 0 := by
  have := mt (tomo_identifiable_iff W).1 (not_injective_of_lt W h)
  push Not at this
  exact this

/-- Explicit stability of multi-plane recovery: data error `≤ δ` per source plane gives
reconstruction error `≤ (Σ_s |M_{js}|) δ`. -/
theorem norm_tomoRecon_sub_le {S L : ℕ} (M : Matrix (Fin L) (Fin S) ℝ)
    (W : Matrix (Fin S) (Fin L) ℝ) (hMW : M * W = 1) (κs : Fin L → ℝ × ℝ → ℂ)
    (γδ : Fin S → ℝ × ℝ → ℂ) (δ : ℝ) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0)
    (hδ : ∀ s, ‖γδ s ξ - tomoShear W κs s ξ‖ ≤ δ) (j : Fin L) :
    ‖tomoRecon M γδ j ξ - κs j ξ‖ ≤ (∑ s, |M j s|) * δ := by
  rw [← tomoRecon_tomoShear M W hMW κs j hξ]
  simp only [tomoRecon, ← Finset.sum_sub_distrib, ← mul_sub]
  calc ‖∑ s, (M j s : ℂ) * (ksInv (γδ s) ξ - ksInv (tomoShear W κs s) ξ)‖
      ≤ ∑ s, ‖(M j s : ℂ) * (ksInv (γδ s) ξ - ksInv (tomoShear W κs s) ξ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ s, |M j s| * δ := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ksInv, ksInv, ← mul_sub, norm_mul,
          Complex.norm_conj, norm_ksMult hξ, one_mul]
        exact mul_le_mul_of_nonneg_left (hδ s) (abs_nonneg _)
    _ = (∑ s, |M j s|) * δ := by rw [Finset.sum_mul]

/-- Sources behind each lens plane and in front of the next: the efficiency matrix is lower
triangular. -/
theorem effMatrix_isLowerTriangular {L : ℕ} (χsrc χlens : Fin L → ℝ)
    (hsrc : ∀ s, 0 < χsrc s) (hbehind : ∀ s j, s < j → χsrc s ≤ χlens j) :
    (effMatrix χsrc χlens).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  simp only [effMatrix, efficiency]
  exact max_eq_left (sub_nonpos.2 ((one_le_div (hsrc i)).2 (hbehind i j hij')))

theorem effMatrix_det_pos {L : ℕ} (χsrc χlens : Fin L → ℝ)
    (hsrc : ∀ s, 0 < χsrc s) (hbehind : ∀ s j, s < j → χsrc s ≤ χlens j)
    (hdiag : ∀ s, χlens s < χsrc s) : 0 < (effMatrix χsrc χlens).det := by
  rw [Matrix.det_of_isLowerTriangular _ (effMatrix_isLowerTriangular χsrc χlens hsrc hbehind)]
  refine Finset.prod_pos fun s _ => ?_
  simp only [effMatrix, efficiency]
  exact lt_max_of_lt_right (sub_pos.2 ((div_lt_one (hsrc s)).2 (hdiag s)))

/-- Interleaved source and lens planes make the multi-plane problem identifiable. -/
theorem effMatrix_mulVec_injective {L : ℕ} (χsrc χlens : Fin L → ℝ)
    (hsrc : ∀ s, 0 < χsrc s) (hbehind : ∀ s j, s < j → χsrc s ≤ χlens j)
    (hdiag : ∀ s, χlens s < χsrc s) : Function.Injective (effMatrix χsrc χlens).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact (effMatrix_det_pos χsrc χlens hsrc hbehind hdiag).ne'.isUnit

/-- Concrete two-plane witness: lenses at `χ = 1, 2`, sources at `χ = 3/2, 3`. -/
theorem twoPlane_identifiable :
    Function.Injective (effMatrix ![3 / 2, 3] ![1, 2]).mulVec := by
  refine effMatrix_mulVec_injective _ _ (fun s => ?_) (fun s j hsj => ?_) (fun s => ?_)
  · fin_cases s <;> norm_num
  · fin_cases s <;> fin_cases j <;> first | (norm_num; done) | simp at hsj
  · fin_cases s <;> norm_num

end MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D
