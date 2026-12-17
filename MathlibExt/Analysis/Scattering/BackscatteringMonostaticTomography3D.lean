/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

/-!
# Monostatic Backscattering Tomography in 3D: Double Scattering, Symmetry and Half Aperture

Track T, rung T5. Monostatic (backscatter) data `f(k, -θ, θ)`: the receiver sits at the
transmitter, so the observation direction is `ω = -θ`. In Mathlib's Fourier convention the Born
monostatic datum is the Fourier sample `𝓕 (1_X η) (-(k / π) θ)`, and over the band `k ∈ [0, K]`
these samples fill the ball `‖ζ‖ ≤ K / π` (momentum transfers fill `closedBall 0 (2K)`).

The first-order theory (coverage of the `2K` ball, Born = Fourier, the `O(‖η‖²)` multiple-scattering
floor, bandlimited `L²` inversion and Hölder stability on the full sphere of directions, Born
uniqueness, smooth witness) is the content of the Track F rung F3,
`BackscatteringBornApproximation3D` (atlas-lean draft PR #569, not on `main`). This file is
self-contained on `main` and does NOT re-prove those statements; the few definitions it needs
(monostatic data, the frequency reparametrization) are restated here. What is new:

## Main results

1. **Monostatic data is `f(k, -θ, θ)`** (`farFieldAmplitude3D_monostatic`): the physical far-field
   amplitude at `ω = -θ` is `(k² / 4π)` times the normalized monostatic datum `monoData`.
2. **Explicit double-scattering term and cubic remainder**
   (`norm_monoData_sub_born_sub_double_le`, `norm_monoDouble_le`): with the double-scattering datum
   `monoDouble = ∫_X e_θ η (G_k η u₀)`, inside the Neumann radius `g ‖η‖ ≤ 1/2`
   (`g = k² √(R / 2π)`), `|data - Born - double| ≤ 2 √|X| g² ‖η‖³`, while `|double| ≤ √|X| g ‖η‖²`.
   `L^∞` forms with explicit constants (`norm_monoData_sub_fourier_sub_double_le`,
   `norm_monoDouble_le_dsConst`): `|data - 𝓕(1_X η)(-(k/π)θ) - double| ≤ (16π/9) K⁴ R⁷ ‖η‖³` and
   `|double| ≤ (4π/3) √(2/3) K² R⁵ ‖η‖²` for every `k ∈ [0, K]` and every direction.
3. **Conjugate symmetry for real contrasts** (`monoBorn_neg_eq_conj`): for a real contrast the Born
   datum at `-θ` is the complex conjugate of the datum at `θ`.
4. **Rotation-invariant contrasts carry one number per frequency**
   (`monoBorn_eq_of_isRadial`): if `1_X η` is a.e. invariant under every linear isometry of `ℝ³`,
   its Born monostatic datum does not depend on the direction `θ` at all.
5. **Half-aperture uniqueness and stability for real contrasts**
   (`eq_of_monoBorn_eq_hemisphere`, `hemi_recon_sub_spectralProj_le`): Born monostatic data on a
   closed hemisphere `{θ : 0 ≤ ⟪θ, e⟫}` of directions, at all `k ≥ 0`, determine a real contrast;
   and noisy NONLINEAR monostatic data on `[0, K] ×` hemisphere give the bandlimited `L²` recovery
   bound `√(4π/3) (δ + 2 dsConst K R ‖η‖²) ρ^{3/2}` for every cutoff `ρ ≤ K / π`.
6. **Non-radial witness** (`exists_nonradial_monostatic_witness`): for every band `K > 0` there is a
   ball `X` off the origin and a real, nonzero, constant contrast on it, inside the Neumann radius,
   whose Born data at `(K, θ)` and `(K, -θ)` differ; so it is not rotation invariant, and the
   direction dependence of monostatic data is genuine.

## Scope notes (NOT ATTACKED)

* Exact nonlinear monostatic inversion, and conjugate symmetry of the NONLINEAR data, are not
  claimed: the symmetry is proved for Born data; the hemisphere stability theorem pays the
  `O(‖η‖²)` multiple-scattering floor on each sample instead.
* The double-scattering term is controlled in size, not inverted (no second-order correction of the
  reconstruction).
* Data are normalized amplitudes `(4π / k²) A_∞(-θ, θ)`, as in F3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology ComplexConjugate
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

/-! ### Section 1: Monostatic data, double scattering and the cubic remainder -/

section MonostaticExpansion

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- The 3D Helmholtz Lippmann–Schwinger system at wavenumber `k` and incidence `θ`. -/
def monoSystem (k : ℝ) (θ : R3) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (L2R 3) :=
  helmholtz3DSystem k θ hX MeasurableSet.empty hR hXsub

/-- Monostatic pairing of a field `u` against the contrast: `∫_X e^{i k ⟨y, θ⟩} η(y) u(y) dy`.
The weight `e^{i k ⟨y, θ⟩} = e^{-i k ⟨y, -θ⟩}` is the far-field kernel at `ω = -θ`. -/
def monoPairing (k : ℝ) (θ : R3) (η : SupportedL2 X hX) (u : LInfR3 X) : ℂ :=
  ∫ y in X, planeWaveFun k θ y * ((η : L2R 3) y * u y)

/-- **Normalized nonlinear monostatic datum** `(4π / k²) f(k, -θ, θ)`. -/
def monoData (k : ℝ) (θ : R3) (η : SupportedL2 X hX) : ℂ :=
  monoPairing hX k θ η ((monoSystem hX hR hXsub k θ).totalField η)

/-- **Born monostatic datum**: the incident plane wave in place of the total field. -/
def monoBorn (k : ℝ) (θ : R3) (η : SupportedL2 X hX) : ℂ :=
  monoPairing hX k θ η (incidentPlaneWave k θ X)

/-- **Double-scattering monostatic datum**: the once-scattered field `G_k(η) u₀` in place of `u`. -/
def monoDouble (k : ℝ) (θ : R3) (η : SupportedL2 X hX) : ℂ :=
  monoPairing hX k θ η ((monoSystem hX hR hXsub k θ).G η (incidentPlaneWave k θ X))

theorem planeWaveFun_eq_farFieldKernel (k : ℝ) (θ y : R3) :
    planeWaveFun k θ y = Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, -θ⟫ : ℂ))) := by
  rw [planeWaveFun, inner_neg_right]
  congr 1
  push_cast
  ring

/-- **Monostatic data is `f(k, -θ, θ)`:** the far-field amplitude of the total field at the
backscatter direction `ω = -θ` equals `(k² / 4π)` times the normalized monostatic datum. -/
theorem farFieldAmplitude3D_monostatic (k : ℝ) (θ : R3) (η : SupportedL2 X hX) :
    farFieldAmplitude3D k η ((monoSystem hX hR hXsub k θ).totalField η) (-θ) =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * monoData hX hR hXsub k θ η := by
  rw [farFieldAmplitude3D, monoData, monoPairing]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [planeWaveFun_eq_farFieldKernel]

omit hX in
theorem volume_ne_top_of_subset_closedBall (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) : volume X ≠ ⊤ :=
  ((measure_mono hXsub).trans_lt (by
    rw [volume_closedBall_R3 0 hR.le]; exact ENNReal.ofReal_lt_top)).ne

/-- Linearity of the monostatic pairing in the field. -/
theorem monoPairing_sub (hXfin : volume X ≠ ⊤) (k : ℝ) (θ : R3) (η : SupportedL2 X hX)
    (u v : LInfR3 X) :
    monoPairing hX k θ η u - monoPairing hX k θ η v = monoPairing hX k θ η (u - v) := by
  have he_meas : AEStronglyMeasurable (planeWaveFun k θ) ((volume : Measure R3).restrict X) :=
    (continuous_planeWaveFun k θ).aestronglyMeasurable
  have he : ∀ y, ‖planeWaveFun k θ y‖ ≤ 1 := fun y => (norm_planeWaveFun k θ y).le
  obtain ⟨hu, -⟩ := integrable_eta_mul_u_X hXfin η u
  obtain ⟨hv, -⟩ := integrable_eta_mul_u_X hXfin η v
  have hi1 := hu.bdd_mul (c := 1) he_meas (Eventually.of_forall he)
  have hi2 := hv.bdd_mul (c := 1) he_meas (Eventually.of_forall he)
  rw [monoPairing, monoPairing, monoPairing, ← integral_sub hi1 hi2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v] with y hy
  rw [hy, Pi.sub_apply]
  ring

/-- Cauchy–Schwarz bound for the monostatic pairing: `|⟨η, u⟩_θ| ≤ √|X| ‖η‖₂ ‖u‖_∞`. -/
theorem norm_monoPairing_le (hXfin : volume X ≠ ⊤) (k : ℝ) (θ : R3) (η : SupportedL2 X hX)
    (u : LInfR3 X) :
    ‖monoPairing hX k θ η u‖ ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ := by
  obtain ⟨-, hbound⟩ := integrable_eta_mul_u_X hXfin η u
  calc ‖monoPairing hX k θ η u‖
      ≤ ∫ y in X, ‖planeWaveFun k θ y * ((η : L2R 3) y * u y)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y in X, ‖(η : L2R 3) y * u y‖ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [norm_mul, norm_planeWaveFun, one_mul]
    _ ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ := hbound

/-- Total-field bounds inside the Neumann radius `g ‖η‖ ≤ 1/2`, `g = k² √(R / 2π)`:
`‖u - u₀‖ ≤ 2 g ‖η‖`. -/
theorem norm_totalField_sub_le (k : ℝ) (θ : R3) (η : SupportedL2 X hX)
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ 1 / 2) :
    ‖(monoSystem hX hR hXsub k θ).totalField η - incidentPlaneWave k θ X‖ ≤
      2 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) := by
  set S := monoSystem hX hR hXsub k θ
  set g := k ^ 2 * Real.sqrt (R / (2 * Real.pi))
  have hG : ‖S.G‖ ≤ g := norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hGη : ‖S.G‖ * ‖η‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hG (norm_nonneg η)).trans hη
  have hLS : S.totalField η = S.u₀ + S.G η (S.totalField η) :=
    S.lippmannSchwinger_eq (by linarith)
  have hu0 : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hop : ∀ v : LInfR3 X, ‖S.G η v‖ ≤ ‖S.G‖ * ‖η‖ * ‖v‖ := fun v =>
    (S.G).le_opNorm₂ η v
  have hu : ‖S.totalField η‖ ≤ 2 := by
    have h1 : ‖S.totalField η‖ ≤ ‖S.u₀‖ + ‖S.G‖ * ‖η‖ * ‖S.totalField η‖ := by
      calc ‖S.totalField η‖ = ‖S.u₀ + S.G η (S.totalField η)‖ := by rw [← hLS]
        _ ≤ ‖S.u₀‖ + ‖S.G η (S.totalField η)‖ := norm_add_le _ _
        _ ≤ ‖S.u₀‖ + ‖S.G‖ * ‖η‖ * ‖S.totalField η‖ := by gcongr; exact hop _
    have h2 : ‖S.G‖ * ‖η‖ * ‖S.totalField η‖ ≤ 1 / 2 * ‖S.totalField η‖ :=
      mul_le_mul_of_nonneg_right hGη (norm_nonneg _)
    linarith
  have hdiff : S.totalField η - incidentPlaneWave k θ X = S.G η (S.totalField η) := by
    change S.totalField η - S.u₀ = _
    exact sub_eq_of_eq_add' hLS
  rw [hdiff]
  calc ‖S.G η (S.totalField η)‖ ≤ ‖S.G‖ * ‖η‖ * ‖S.totalField η‖ := hop _
    _ ≤ g * ‖η‖ * 2 := by gcongr
    _ = 2 * (g * ‖η‖) := by ring

/-- **Second-order field remainder:** `u - u₀ - G(η) u₀ = G(η)(u - u₀)`, so inside the Neumann
radius `‖u - u₀ - G(η) u₀‖ ≤ 2 g² ‖η‖²`. -/
theorem norm_totalField_sub_sub_le (k : ℝ) (θ : R3) (η : SupportedL2 X hX)
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ 1 / 2) :
    ‖(monoSystem hX hR hXsub k θ).totalField η - incidentPlaneWave k θ X -
        (monoSystem hX hR hXsub k θ).G η (incidentPlaneWave k θ X)‖ ≤
      2 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) ^ 2 * ‖η‖ ^ 2 := by
  set S := monoSystem hX hR hXsub k θ
  set g := k ^ 2 * Real.sqrt (R / (2 * Real.pi))
  have hG : ‖S.G‖ ≤ g := norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hGη : ‖S.G‖ * ‖η‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hG (norm_nonneg η)).trans hη
  have hLS : S.totalField η = S.u₀ + S.G η (S.totalField η) :=
    S.lippmannSchwinger_eq (by linarith)
  have hd : S.totalField η - S.u₀ = S.G η (S.totalField η) := sub_eq_of_eq_add' hLS
  have hrem : S.totalField η - S.u₀ - S.G η S.u₀ = S.G η (S.totalField η - S.u₀) :=
    (congrArg (fun x => x - S.G η S.u₀) hd).trans (map_sub (S.G η) (S.totalField η) S.u₀).symm
  have hd2 := norm_totalField_sub_le hX hR hXsub k θ η hη
  refine (congrArg norm hrem).trans_le ?_
  calc ‖S.G η (S.totalField η - S.u₀)‖
      ≤ ‖S.G‖ * ‖η‖ * ‖S.totalField η - S.u₀‖ := (S.G).le_opNorm₂ _ _
    _ ≤ g * ‖η‖ * (2 * (g * ‖η‖)) := by gcongr; exact hd2
    _ = 2 * g ^ 2 * ‖η‖ ^ 2 := by ring

/-- **Double-scattering datum is quadratic:** `|monoDouble| ≤ √|X| g ‖η‖²` (no smallness). -/
theorem norm_monoDouble_le (k : ℝ) (θ : R3) (η : SupportedL2 X hX) :
    ‖monoDouble hX hR hXsub k θ η‖ ≤
      Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖η‖ ^ 2 := by
  set S := monoSystem hX hR hXsub k θ
  have hG : ‖S.G‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hu0 : ‖incidentPlaneWave k θ X‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hGu : ‖S.G η (incidentPlaneWave k θ X)‖ ≤
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ := by
    calc ‖S.G η (incidentPlaneWave k θ X)‖ ≤ ‖S.G‖ * ‖η‖ * ‖incidentPlaneWave k θ X‖ :=
          (S.G).le_opNorm₂ _ _
      _ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * 1 := by gcongr
      _ = _ := mul_one _
  calc ‖monoDouble hX hR hXsub k θ η‖
      ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖S.G η (incidentPlaneWave k θ X)‖ :=
        norm_monoPairing_le hX (volume_ne_top_of_subset_closedBall hR hXsub) k θ η _
    _ ≤ Real.sqrt (volume X).toReal * ‖η‖ * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) := by
        gcongr
    _ = _ := by ring

/-- **Monostatic data = Born + double scattering + `O(‖η‖³)`:** inside the Neumann radius,
`|data - Born - double| ≤ 2 √|X| g² ‖η‖³` for every wavenumber `k` and direction `θ`. -/
theorem norm_monoData_sub_born_sub_double_le (k : ℝ) (θ : R3) (η : SupportedL2 X hX)
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ 1 / 2) :
    ‖monoData hX hR hXsub k θ η - monoBorn hX k θ η - monoDouble hX hR hXsub k θ η‖ ≤
      2 * Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) ^ 2 *
        ‖η‖ ^ 3 := by
  have hXfin := volume_ne_top_of_subset_closedBall hR hXsub
  set S := monoSystem hX hR hXsub k θ
  have hlin : monoData hX hR hXsub k θ η - monoBorn hX k θ η - monoDouble hX hR hXsub k θ η =
      monoPairing hX k θ η (S.totalField η - incidentPlaneWave k θ X -
        S.G η (incidentPlaneWave k θ X)) := by
    simp only [monoData, monoBorn, monoDouble]
    linear_combination
      monoPairing_sub hX hXfin k θ η (S.totalField η) (incidentPlaneWave k θ X) +
        monoPairing_sub hX hXfin k θ η (S.totalField η - incidentPlaneWave k θ X)
          (S.G η (incidentPlaneWave k θ X))
  rw [hlin]
  calc ‖monoPairing hX k θ η (S.totalField η - incidentPlaneWave k θ X -
          S.G η (incidentPlaneWave k θ X))‖
      ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖S.totalField η - incidentPlaneWave k θ X -
          S.G η (incidentPlaneWave k θ X)‖ := norm_monoPairing_le hX hXfin k θ η _
    _ ≤ Real.sqrt (volume X).toReal * ‖η‖ *
          (2 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) ^ 2 * ‖η‖ ^ 2) := by
        gcongr; exact norm_totalField_sub_sub_le hX hR hXsub k θ η hη
    _ = _ := by ring

/-- **Born error from the expansion:** `|data - Born| ≤ 2 √|X| g ‖η‖²` inside the Neumann radius
(double scattering plus the cubic remainder). -/
theorem norm_monoData_sub_born_le (k : ℝ) (θ : R3) (η : SupportedL2 X hX)
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ 1 / 2) :
    ‖monoData hX hR hXsub k θ η - monoBorn hX k θ η‖ ≤
      2 * Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖η‖ ^ 2 := by
  set g := k ^ 2 * Real.sqrt (R / (2 * Real.pi))
  set s := Real.sqrt (volume X).toReal
  have h3 := norm_monoData_sub_born_sub_double_le hX hR hXsub k θ η hη
  have h2 := norm_monoDouble_le hX hR hXsub k θ η
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hg : 0 ≤ g := by positivity
  have hcub : 2 * s * g ^ 2 * ‖η‖ ^ 3 ≤ s * g * ‖η‖ ^ 2 := by
    have : 2 * s * g ^ 2 * ‖η‖ ^ 3 = (s * g * ‖η‖ ^ 2) * (2 * (g * ‖η‖)) := by ring
    rw [this]
    have hle : 2 * (g * ‖η‖) ≤ 1 := by linarith
    calc (s * g * ‖η‖ ^ 2) * (2 * (g * ‖η‖)) ≤ (s * g * ‖η‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = s * g * ‖η‖ ^ 2 := mul_one _
  calc ‖monoData hX hR hXsub k θ η - monoBorn hX k θ η‖
      = ‖(monoData hX hR hXsub k θ η - monoBorn hX k θ η - monoDouble hX hR hXsub k θ η) +
          monoDouble hX hR hXsub k θ η‖ := by congr 1; abel
    _ ≤ 2 * s * g ^ 2 * ‖η‖ ^ 3 + s * g * ‖η‖ ^ 2 := (norm_add_le _ _).trans (add_le_add h3 h2)
    _ ≤ s * g * ‖η‖ ^ 2 + s * g * ‖η‖ ^ 2 := by linarith
    _ = 2 * s * g * ‖η‖ ^ 2 := by ring

end MonostaticExpansion

/-! ### Section 2: `L^∞` forms — Born = Fourier, explicit double/triple-scattering constants -/

section LInfForms

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- Monostatic Mathlib Fourier frequency: `(k / (2π)) • (-θ - θ) = -((k / π) • θ)`. -/
theorem mono_fourierFrequency (k : ℝ) (θ : R3) :
    (k / (2 * Real.pi)) • ((-θ) - θ) = -((k / Real.pi) • θ) := by
  rw [show (-θ) - θ = -((2 : ℝ) • θ) by rw [two_smul]; abel, smul_neg, smul_smul]
  congr 2
  field_simp

/-- **Born monostatic datum is a Fourier sample:**
`monoBorn k θ (1_X η) = 𝓕 (1_X η) (-(k / π) • θ)` (cf. F3 `backscatterBorn_eq_fourier`). -/
theorem monoBorn_eq_fourier (k : ℝ) (θ : R3) (η : LInfR3 X) :
    monoBorn hX k θ (lInfToSupportedL2 hX hR hXsub η) =
      𝓕 (contrastExt X η) (-((k / Real.pi) • θ)) := by
  rw [← mono_fourierFrequency, ← bornAmplitude, bornAmplitude_eq_integral, monoBorn, monoPairing,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X)
      (f := fun x => Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, -θ - θ⟫ : ℂ))) * contrastExt X η x)
      (fun x hx => by simp [contrastExt, Set.indicator_of_notMem hx])]
  refine setIntegral_congr_ae hX ?_
  filter_upwards [contrastExtL2_coeFn hX hR hXsub η,
    ae_imp_of_ae_restrict (incidentPlaneWave_coeFn k θ X)] with y hη hu hy
  rw [lInfToSupportedL2_coe, hη, hu hy, planeWaveFun, inner_sub_right, inner_neg_right,
    mul_comm (contrastExt X η y), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Double-scattering constant `dsConst K R = (4π/3) √(2/3) K² R⁵`. -/
def dsConst (K R : ℝ) : ℝ :=
  4 * Real.pi / 3 * Real.sqrt (2 / 3) * K ^ 2 * R ^ 5

/-- Triple-scattering (cubic remainder) constant `tsConst K R = (16π/9) K⁴ R⁷`. -/
def tsConst (K R : ℝ) : ℝ :=
  16 * Real.pi / 9 * K ^ 4 * R ^ 7

theorem dsConst_nonneg (K R : ℝ) (hR : 0 ≤ R) : 0 ≤ dsConst K R := by
  unfold dsConst; positivity

theorem tsConst_nonneg (K R : ℝ) (hR : 0 ≤ R) : 0 ≤ tsConst K R := by
  unfold tsConst; positivity

omit hX in
theorem sqrt_volume_le (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    Real.sqrt (volume X).toReal ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) := by
  apply Real.sqrt_le_sqrt
  have h := measure_mono (μ := (volume : Measure R3)) hXsub
  rw [volume_closedBall_R3 0 hR.le] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- `g ‖η_L²‖ ≤ k² √(2/3) R² ‖η‖_∞` for the canonical `L^∞ → L²` embedding. -/
theorem born_factor_le (k : ℝ) (η : LInfR3 X) :
    k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖lInfToSupportedL2 hX hR hXsub η‖ ≤
      k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by
  have hηL := norm_lInfToSupportedL2_apply_le hX hR hXsub η
  have hsq : Real.sqrt (R / (2 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) =
      Real.sqrt (2 / 3) * R ^ 2 := sqrt_born_mul_volBall hR
  calc k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖lInfToSupportedL2 hX hR hXsub η‖
      ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
          (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖) := by gcongr
    _ = k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3)) * ‖η‖ := by
        ring
    _ = k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by rw [hsq]; ring

/-- **`L^∞` double-scattering bound:** for `k ∈ [0, K]` and every `θ`,
`|monoDouble k θ (1_X η)| ≤ dsConst K R ‖η‖_∞²`. -/
theorem norm_monoDouble_le_dsConst {K : ℝ} (η : LInfR3 X) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) K)
    (θ : R3) :
    ‖monoDouble hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)‖ ≤ dsConst K R * ‖η‖ ^ 2 := by
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set V : ℝ := 4 * Real.pi / 3 * R ^ 3
  have hk2 : k ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hk.1 hk.2 2
  have hηL : ‖ηL‖ ≤ Real.sqrt V * ‖η‖ := norm_lInfToSupportedL2_apply_le hX hR hXsub η
  have hvol := sqrt_volume_le hR hXsub
  have hfac := born_factor_le hX hR hXsub k η
  have hfacK : k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤
      K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by gcongr
  have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt (by positivity)
  refine (norm_monoDouble_le hX hR hXsub k θ ηL).trans ?_
  calc Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖ηL‖ ^ 2
      = Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηL‖) * ‖ηL‖ := by
        ring
    _ ≤ Real.sqrt V * (K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖) * (Real.sqrt V * ‖η‖) := by
        have hb : 0 ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηL‖ := by positivity
        exact mul_le_mul (mul_le_mul hvol (hfac.trans hfacK) hb (by positivity)) hηL
          (norm_nonneg _) (by positivity)
    _ = (Real.sqrt V * Real.sqrt V) * Real.sqrt (2 / 3) * K ^ 2 * R ^ 2 * ‖η‖ ^ 2 := by ring
    _ = dsConst K R * ‖η‖ ^ 2 := by rw [hsqV]; simp only [dsConst, V]; ring

/-- **`L^∞` cubic remainder:** if `K² √(2/3) R² ‖η‖_∞ ≤ 1/2`, then for `k ∈ [0, K]` and every `θ`,
`|data - 𝓕 (1_X η)(-(k/π) θ) - double| ≤ tsConst K R ‖η‖_∞³`. -/
theorem norm_monoData_sub_fourier_sub_double_le {K : ℝ} (η : LInfR3 X)
    (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) K)
    (θ : R3) :
    ‖monoData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η) -
        𝓕 (contrastExt X η) (-((k / Real.pi) • θ)) -
        monoDouble hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)‖ ≤
      tsConst K R * ‖η‖ ^ 3 := by
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set V : ℝ := 4 * Real.pi / 3 * R ^ 3
  set g := k ^ 2 * Real.sqrt (R / (2 * Real.pi))
  have hk2 : k ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hk.1 hk.2 2
  have hηL : ‖ηL‖ ≤ Real.sqrt V * ‖η‖ := norm_lInfToSupportedL2_apply_le hX hR hXsub η
  have hvol := sqrt_volume_le hR hXsub
  have hfac : g * ‖ηL‖ ≤ k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := born_factor_le hX hR hXsub k η
  have hfacK : k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤
      K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by gcongr
  have hNeu : g * ‖ηL‖ ≤ 1 / 2 := hfac.trans (hfacK.trans hη)
  have h3 := norm_monoData_sub_born_sub_double_le hX hR hXsub k θ ηL hNeu
  rw [monoBorn_eq_fourier hX hR hXsub k θ η] at h3
  refine h3.trans ?_
  have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt (by positivity)
  have hs23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have hgη0 : 0 ≤ g * ‖ηL‖ := by positivity
  have hA : g * ‖ηL‖ ≤ K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := hfac.trans hfacK
  calc 2 * Real.sqrt (volume X).toReal * g ^ 2 * ‖ηL‖ ^ 3
      = 2 * Real.sqrt (volume X).toReal * (g * ‖ηL‖) * (g * ‖ηL‖) * ‖ηL‖ := by ring
    _ ≤ 2 * Real.sqrt V * (K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖) *
          (K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖) * (Real.sqrt V * ‖η‖) := by
        gcongr
    _ = 2 * (Real.sqrt V * Real.sqrt V) * (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) *
          K ^ 4 * R ^ 4 * ‖η‖ ^ 3 := by ring
    _ = tsConst K R * ‖η‖ ^ 3 := by rw [hsqV, hs23]; simp only [tsConst, V]; ring

/-- **`L^∞` Born error:** inside the Neumann radius,
`|data - 𝓕 (1_X η)(-(k/π) θ)| ≤ 2 dsConst K R ‖η‖_∞²` for `k ∈ [0, K]` and every `θ`
(the cubic remainder is absorbed: `tsConst K R ‖η‖ ≤ dsConst K R` there). -/
theorem norm_monoData_sub_fourier_le {K : ℝ} (η : LInfR3 X)
    (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) K)
    (θ : R3) :
    ‖monoData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η) -
        𝓕 (contrastExt X η) (-((k / Real.pi) • θ))‖ ≤ 2 * dsConst K R * ‖η‖ ^ 2 := by
  have h3 := norm_monoData_sub_fourier_sub_double_le hX hR hXsub η hη hk θ
  have h2 := norm_monoDouble_le_dsConst hX hR hXsub η hk θ
  have hts : tsConst K R * ‖η‖ ^ 3 ≤ dsConst K R * ‖η‖ ^ 2 := by
    have hs : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
    have hs23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    have heq : tsConst K R * ‖η‖ ^ 3 =
        dsConst K R * ‖η‖ ^ 2 * (2 * (K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖)) := by
      simp only [tsConst, dsConst]
      linear_combination (-(8 * Real.pi / 3) * K ^ 4 * R ^ 7 * ‖η‖ ^ 3) * hs23
    rw [heq]
    have hle : 2 * (K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖) ≤ 1 := by linarith
    have h0 : 0 ≤ dsConst K R * ‖η‖ ^ 2 :=
      mul_nonneg (dsConst_nonneg K R hR.le) (sq_nonneg _)
    calc dsConst K R * ‖η‖ ^ 2 * (2 * (K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖))
        ≤ dsConst K R * ‖η‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle h0
      _ = _ := mul_one _
  set d := monoData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)
  set F := 𝓕 (contrastExt X η) (-((k / Real.pi) • θ))
  set D2 := monoDouble hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)
  calc ‖d - F‖ = ‖(d - F - D2) + D2‖ := by congr 1; abel
    _ ≤ tsConst K R * ‖η‖ ^ 3 + dsConst K R * ‖η‖ ^ 2 := (norm_add_le _ _).trans (add_le_add h3 h2)
    _ ≤ dsConst K R * ‖η‖ ^ 2 + dsConst K R * ‖η‖ ^ 2 := by linarith
    _ = 2 * dsConst K R * ‖η‖ ^ 2 := by ring

end LInfForms

/-! ### Section 3: Symmetries of Born monostatic data -/

section Symmetry

/-- A contrast is **real** if its zero extension is a.e. real-valued. -/
def IsRealContrast (X : Set R3) (η : LInfR3 X) : Prop :=
  ∀ᵐ x ∂(volume : Measure R3), conj (contrastExt X η x) = contrastExt X η x

/-- A contrast is **rotation invariant** if its zero extension is a.e. invariant under every
linear isometry of `ℝ³`. -/
def IsRadialContrast (X : Set R3) (η : LInfR3 X) : Prop :=
  ∀ A : R3 ≃ₗᵢ[ℝ] R3, (contrastExt X η ∘ A) =ᵐ[volume] contrastExt X η

/-- Conjugate symmetry of the Fourier transform of an a.e. real function on `ℝ³`. -/
theorem fourier_neg_eq_conj {f : R3 → ℂ} (hf : ∀ᵐ x ∂(volume : Measure R3), conj (f x) = f x)
    (ξ : R3) : 𝓕 f (-ξ) = conj (𝓕 f ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [smul_eq_mul, smul_eq_mul, map_mul, hx, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right]
  congr 2
  push_cast
  ring

/-- **Born monostatic conjugate symmetry:** for a real contrast,
`monoBorn k (-θ) (1_X η) = conj (monoBorn k θ (1_X η))`. -/
theorem monoBorn_neg_eq_conj {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : LInfR3 X} (hreal : IsRealContrast X η)
    (k : ℝ) (θ : R3) :
    monoBorn hX k (-θ) (lInfToSupportedL2 hX hR hXsub η) =
      conj (monoBorn hX k θ (lInfToSupportedL2 hX hR hXsub η)) := by
  rw [monoBorn_eq_fourier hX hR hXsub, monoBorn_eq_fourier hX hR hXsub, smul_neg]
  exact fourier_neg_eq_conj hreal _

/-- Fourier transform of an a.e. isometry-invariant function is isometry invariant. -/
theorem fourier_apply_isometry_of_ae {f : R3 → ℂ} (A : R3 ≃ₗᵢ[ℝ] R3)
    (hA : (f ∘ A) =ᵐ[volume] f) (w : R3) : 𝓕 f (A w) = 𝓕 f w := by
  rw [← Real.fourier_comp_linearIsometry, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [hA] with v hv
  rw [hv]

/-- **Rotation-invariant contrasts carry one number per frequency:** the Born monostatic datum of a
rotation-invariant contrast is the same for every pair of unit directions. -/
theorem monoBorn_eq_of_isRadial {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : LInfR3 X} (hrad : IsRadialContrast X η)
    (k : ℝ) {θ θ' : R3} (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    monoBorn hX k θ (lInfToSupportedL2 hX hR hXsub η) =
      monoBorn hX k θ' (lInfToSupportedL2 hX hR hXsub η) := by
  rw [monoBorn_eq_fourier hX hR hXsub, monoBorn_eq_fourier hX hR hXsub]
  set A : R3 ≃ₗᵢ[ℝ] R3 := Submodule.reflection (ℝ ∙ (θ - θ'))ᗮ
  have hAθ : A θ = θ' := Submodule.reflection_sub (hθ.trans hθ'.symm)
  have hAw : A (-((k / Real.pi) • θ)) = -((k / Real.pi) • θ') := by
    rw [map_neg, map_smul, hAθ]
  rw [← hAw, fourier_apply_isometry_of_ae A (hrad A)]

/-- A contrast whose Born monostatic data differ at two unit directions is not rotation
invariant. -/
theorem not_isRadial_of_monoBorn_ne {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : LInfR3 X} (k : ℝ) {θ θ' : R3}
    (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1)
    (hne : monoBorn hX k θ (lInfToSupportedL2 hX hR hXsub η) ≠
      monoBorn hX k θ' (lInfToSupportedL2 hX hR hXsub η)) :
    ¬ IsRadialContrast X η := fun hrad =>
  hne (monoBorn_eq_of_isRadial hX hR hXsub hrad k hθ hθ')

end Symmetry

/-! ### Section 4: Half-aperture (hemisphere) uniqueness and stability for real contrasts -/

section Hemisphere

/-- Fixed unit vector `e₀` of `ℝ³`. -/
def unitE0 : R3 := EuclideanSpace.single 0 1

theorem norm_unitE0 : ‖unitE0‖ = 1 := by
  simp [unitE0]

/-- Monostatic direction realizing a Fourier frequency `ζ = -(k / π) θ`: `θ = -ζ / ‖ζ‖`. -/
def monoDir (ζ : R3) : R3 :=
  if ζ = 0 then unitE0 else -(‖ζ‖⁻¹ • ζ)

theorem norm_monoDir (ζ : R3) : ‖monoDir ζ‖ = 1 := by
  unfold monoDir
  split_ifs with h
  · exact norm_unitE0
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem measurable_monoDir : Measurable monoDir := by
  unfold monoDir
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_norm.inv.smul measurable_id).neg)

/-- Every frequency `ζ` is the monostatic frequency of `k = π ‖ζ‖` and direction `monoDir ζ`. -/
theorem mono_frequency_monoDir (ζ : R3) :
    -(((Real.pi * ‖ζ‖) / Real.pi) • monoDir ζ) = ζ := by
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]
  unfold monoDir
  split_ifs with h
  · simp [h]
  · rw [smul_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul, neg_neg]

/-- Either `θ` or `-θ` lies in the closed hemisphere `{θ : 0 ≤ ⟪θ, e⟫}`. -/
theorem hemisphere_or_neg (e θ : R3) : 0 ≤ ⟪θ, e⟫ ∨ 0 ≤ ⟪-θ, e⟫ := by
  rw [inner_neg_left]
  rcases le_total 0 ⟪θ, e⟫ with h | h
  · exact Or.inl h
  · exact Or.inr (neg_nonneg.mpr h)

/-- **Half-aperture Born uniqueness for real contrasts:** two real contrasts with equal Born
monostatic data at every `k ≥ 0` and every unit direction of the closed hemisphere
`{θ : 0 ≤ ⟪θ, e⟫}` are equal. -/
theorem eq_of_monoBorn_eq_hemisphere {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (e : R3) {η₁ η₂ : LInfR3 X}
    (hr₁ : IsRealContrast X η₁) (hr₂ : IsRealContrast X η₂)
    (hdata : ∀ k : ℝ, 0 ≤ k → ∀ θ : R3, ‖θ‖ = 1 → 0 ≤ ⟪θ, e⟫ →
      monoBorn hX k θ (lInfToSupportedL2 hX hR hXsub η₁) =
        monoBorn hX k θ (lInfToSupportedL2 hX hR hXsub η₂)) :
    η₁ = η₂ := by
  have hall : ∀ k : ℝ, 0 ≤ k → ∀ θ : R3, ‖θ‖ = 1 →
      monoBorn hX k θ (lInfToSupportedL2 hX hR hXsub η₁) =
        monoBorn hX k θ (lInfToSupportedL2 hX hR hXsub η₂) := by
    intro k hk θ hθ
    rcases hemisphere_or_neg e θ with h | h
    · exact hdata k hk θ hθ h
    · have hθn : ‖-θ‖ = 1 := by rw [norm_neg, hθ]
      have hn := hdata k hk (-θ) hθn h
      rw [monoBorn_neg_eq_conj hX hR hXsub hr₁, monoBorn_neg_eq_conj hX hR hXsub hr₂] at hn
      exact (RingHom.injective (starRingEnd ℂ)) hn
  have hF : ∀ ζ : R3, 𝓕 (contrastExt X η₁) ζ = 𝓕 (contrastExt X η₂) ζ := by
    intro ζ
    have h := hall (Real.pi * ‖ζ‖) (by positivity) (monoDir ζ) (norm_monoDir ζ)
    rw [monoBorn_eq_fourier hX hR hXsub, monoBorn_eq_fourier hX hR hXsub,
      mono_frequency_monoDir] at h
    exact h
  have hL2 : (𝓕 (contrastExtL2 hX hR hXsub η₁) : L2R 3) = 𝓕 (contrastExtL2 hX hR hXsub η₂) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_R3 (integrable_contrastExt hX hR hXsub η₁)
        (memLp_two_contrastExt hX hR hXsub η₁),
      fourier_ae_eq_L2_R3 (integrable_contrastExt hX hR hXsub η₂)
        (memLp_two_contrastExt hX hR hXsub η₂)] with ζ h1 h2
    change ((𝓕 ((memLp_two_contrastExt hX hR hXsub η₁).toLp (contrastExt X η₁)) : L2R 3) :
        R3 → ℂ) ζ = ((𝓕 ((memLp_two_contrastExt hX hR hXsub η₂).toLp (contrastExt X η₂)) :
        L2R 3) : R3 → ℂ) ζ
    rw [← h1, ← h2, hF]
  have hE : contrastExtL2 hX hR hXsub η₁ = contrastExtL2 hX hR hXsub η₂ :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective hL2
  exact lInfToSupportedL2_injective hX hR hXsub (Subtype.ext hE)

/-- Rearrangement of HEMISPHERE monostatic data `D(k, θ)` into a Fourier-side function: at `ζ`,
use the direct sample `D(π‖ζ‖, monoDir ζ)` when `monoDir ζ` is in the hemisphere, and the conjugate
of the antipodal sample `D(π‖ζ‖, -monoDir ζ)` otherwise. -/
def hemiToFourier (e : R3) (D : ℝ → R3 → ℂ) (ζ : R3) : ℂ :=
  if 0 ≤ ⟪monoDir ζ, e⟫ then D (Real.pi * ‖ζ‖) (monoDir ζ)
  else conj (D (Real.pi * ‖ζ‖) (-monoDir ζ))

theorem measurable_hemiToFourier (e : R3) {D : ℝ → R3 → ℂ}
    (hD : Measurable (Function.uncurry D)) : Measurable (hemiToFourier e D) := by
  unfold hemiToFourier
  refine Measurable.ite (measurableSet_le measurable_const
    (measurable_monoDir.inner measurable_const)) ?_ ?_
  · exact hD.comp ((measurable_const.mul measurable_norm).prodMk measurable_monoDir)
  · exact Complex.continuous_conj.measurable.comp
      (hD.comp ((measurable_const.mul measurable_norm).prodMk measurable_monoDir.neg))

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- Pointwise Fourier error of hemisphere data on the band `‖ζ‖ ≤ K / π`, for a real contrast:
each sample costs the noise `δ` plus the multiple-scattering floor `2 dsConst K R ‖η‖²`. -/
theorem norm_hemiToFourier_sub_le {K δ : ℝ} (e : R3) {η : LInfR3 X} (hreal : IsRealContrast X η)
    (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2) {D : ℝ → R3 → ℂ}
    (hnoise : ∀ k ∈ Set.Icc (0 : ℝ) K, ∀ θ : R3, ‖θ‖ = 1 → 0 ≤ ⟪θ, e⟫ →
      ‖D k θ - monoData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)‖ ≤ δ)
    {ζ : R3} (hζ : ‖ζ‖ ≤ K / Real.pi) :
    ‖hemiToFourier e D ζ - 𝓕 (contrastExt X η) ζ‖ ≤ δ + 2 * dsConst K R * ‖η‖ ^ 2 := by
  set k := Real.pi * ‖ζ‖
  set θ := monoDir ζ
  set f := contrastExt X η
  set ηL := lInfToSupportedL2 hX hR hXsub η
  have hk : k ∈ Set.Icc (0 : ℝ) K := by
    refine ⟨by positivity, ?_⟩
    have := (le_div_iff₀' Real.pi_pos).mp hζ
    linarith
  have hfreq : -((k / Real.pi) • θ) = ζ := mono_frequency_monoDir ζ
  unfold hemiToFourier
  split_ifs with hθe
  · have h1 := hnoise k hk θ (norm_monoDir ζ) hθe
    have h2 := norm_monoData_sub_fourier_le hX hR hXsub η hη hk θ
    rw [hfreq] at h2
    calc ‖D k θ - 𝓕 f ζ‖ = ‖(D k θ - monoData hX hR hXsub k θ ηL) +
          (monoData hX hR hXsub k θ ηL - 𝓕 f ζ)‖ := by congr 1; abel
      _ ≤ δ + 2 * dsConst K R * ‖η‖ ^ 2 := (norm_add_le _ _).trans (add_le_add h1 h2)
  · have hθn : ‖-θ‖ = 1 := by rw [norm_neg]; exact norm_monoDir ζ
    have hθe' : 0 ≤ ⟪-θ, e⟫ := by rw [inner_neg_left]; linarith [not_le.mp hθe]
    have h1 := hnoise k hk (-θ) hθn hθe'
    have h2 := norm_monoData_sub_fourier_le hX hR hXsub η hη hk (-θ)
    rw [smul_neg, neg_neg, show (k / Real.pi) • θ = -ζ by rw [← hfreq, neg_neg],
      fourier_neg_eq_conj hreal] at h2
    have hc : ‖conj (D k (-θ)) - 𝓕 f ζ‖ = ‖D k (-θ) - conj (𝓕 f ζ)‖ := by
      rw [← RCLike.norm_conj, map_sub, Complex.conj_conj]
    rw [hc]
    calc ‖D k (-θ) - conj (𝓕 f ζ)‖ = ‖(D k (-θ) - monoData hX hR hXsub k (-θ) ηL) +
          (monoData hX hR hXsub k (-θ) ηL - conj (𝓕 f ζ))‖ := by congr 1; abel
      _ ≤ δ + 2 * dsConst K R * ‖η‖ ^ 2 := (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Half-aperture bandlimited recovery for real contrasts:** from ANY measurable data `D` within
`δ ≥ 0` of the NONLINEAR normalized monostatic amplitude on `[0, K] ×` (closed hemisphere of unit
directions `0 ≤ ⟪θ, e⟫`), inside the Neumann radius, the explicit inverse-Fourier reconstruction
of the rearranged data at cutoff `0 < ρ ≤ K / π` satisfies
`‖recon - P_{B_ρ} η‖₂ ≤ √(4π/3) (δ + 2 dsConst K R ‖η‖²) ρ^{3/2}`. -/
theorem hemi_recon_sub_spectralProj_le {K δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hρK : ρ ≤ K / Real.pi) (e : R3) {η : LInfR3 X} (hreal : IsRealContrast X η)
    (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2) {D : ℝ → R3 → ℂ}
    (hD : Measurable (Function.uncurry D))
    (hnoise : ∀ k ∈ Set.Icc (0 : ℝ) K, ∀ θ : R3, ‖θ‖ = 1 → 0 ≤ ⟪θ, e⟫ →
      ‖D k θ - monoData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)‖ ≤ δ) :
    let hball := isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator (hemiToFourier e D)) 2
        (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ (hemiToFourier e D) hmem -
          spectralProj (Metric.closedBall (0 : R3) ρ) hball (contrastExtL2 hX hR hXsub η)‖ ≤
        Real.sqrt (4 * Real.pi / 3) * (δ + 2 * dsConst K R * ‖η‖ ^ 2) * ρ ^ ((3 : ℝ) / 2) := by
  dsimp only
  have hε : 0 ≤ δ + 2 * dsConst K R * ‖η‖ ^ 2 :=
    add_nonneg hδ (mul_nonneg (mul_nonneg two_pos.le (dsConst_nonneg K R hR.le)) (sq_nonneg _))
  have hF_meas : AEStronglyMeasurable (hemiToFourier e D) volume :=
    (measurable_hemiToFourier e hD).aestronglyMeasurable
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖hemiToFourier e D ζ - 𝓕 (contrastExt X η) ζ‖ ≤ δ + 2 * dsConst K R * ‖η‖ ^ 2 := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    exact norm_hemiToFourier_sub_le hX hR hXsub e hreal hη hnoise (hζ.trans hρK)
  exact ⟨memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hε hF_meas hF_err,
    norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hρ hε hF_meas hF_err⟩

end Hemisphere

/-! ### Section 5: A real, non-radial witness -/

section Witness

/-- `sin t ≥ 1/2` on `[π/6, 5π/6]`. -/
theorem half_le_sin_of_mem {t : ℝ} (h1 : Real.pi / 6 ≤ t) (h2 : t ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin t := by
  have hpi := Real.pi_pos
  rw [← Real.sin_pi_div_six]
  rcases le_total t (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- The Born monostatic datum of the zero contrast vanishes. -/
theorem monoBorn_zero {X : Set R3} (hX : MeasurableSet X) (k : ℝ) (θ : R3) :
    monoBorn hX k θ (0 : SupportedL2 X hX) = 0 := by
  rw [monoBorn, monoPairing]
  have h0 : ((0 : SupportedL2 X hX) : L2R 3) = 0 := rfl
  rw [← integral_zero R3 ℂ]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure R3))] with y hy
  rw [h0, hy]
  simp

/-- The constant contrast `a` on `X`, as an element of `L^∞(X)`. -/
def constContrast (X : Set R3) (a : ℝ) : LInfR3 X :=
  (memLp_top_const ((a : ℂ))).toLp (fun _ => (a : ℂ))

theorem contrastExt_constContrast_ae {X : Set R3} (hX : MeasurableSet X) (a : ℝ) :
    contrastExt X (constContrast X a) =ᵐ[volume] X.indicator (fun _ => (a : ℂ)) := by
  have hηae : ∀ᵐ x ∂(volume : Measure R3), x ∈ X → (constContrast X a : R3 → ℂ) x = a := by
    rw [← ae_restrict_iff' hX]
    exact (memLp_top_const ((a : ℂ))).coeFn_toLp
  filter_upwards [hηae] with x hx
  by_cases hxX : x ∈ X
  · rw [contrastExt, Set.indicator_of_mem hxX, Set.indicator_of_mem hxX, hx hxX]
  · rw [contrastExt, Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxX]

theorem isRealContrast_constContrast {X : Set R3} (hX : MeasurableSet X) (a : ℝ) :
    IsRealContrast X (constContrast X a) := by
  filter_upwards [contrastExt_constContrast_ae hX a] with x hx
  rw [hx]
  by_cases hxX : x ∈ X
  · rw [Set.indicator_of_mem hxX, Complex.conj_ofReal]
  · rw [Set.indicator_of_notMem hxX, map_zero]

theorem norm_constContrast_le (X : Set R3) {a : ℝ} (ha : 0 ≤ a) :
    ‖constContrast X a‖ ≤ a := by
  rw [constContrast, Lp.norm_toLp, eLpNorm_exponent_top aestronglyMeasurable_const]
  have hle := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure R3).restrict X)
    (f := fun _ : R3 => (a : ℂ)) (C := a) (Eventually.of_forall fun x => by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, le_refl])
  calc (eLpNormEssSup (fun _ : R3 => (a : ℂ)) ((volume : Measure R3).restrict X)).toReal
      ≤ (ENNReal.ofReal a).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = a := ENNReal.toReal_ofReal ha

/-- If `f = a · 1_X` a.e. with `a > 0`, `X` of finite positive volume, and the Fourier phase
`-2π ⟪v, w⟫` lies in `[π/6, 5π/6]` on `X`, then `Im 𝓕 f (w) ≥ (a/2) |X| > 0`. -/
theorem fourier_im_pos_of_indicator {X : Set R3} (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤)
    (hXpos : 0 < (volume : Measure R3).real X) {a : ℝ} (ha : 0 < a) {f : R3 → ℂ}
    (hfint : Integrable f volume) (hf : f =ᵐ[volume] X.indicator (fun _ => (a : ℂ))) {w : R3}
    (hw : ∀ v ∈ X, Real.pi / 6 ≤ -2 * Real.pi * ⟪v, w⟫ ∧ -2 * Real.pi * ⟪v, w⟫ ≤ 5 * Real.pi / 6) :
    0 < (𝓕 f w).im := by
  set g : R3 → ℂ := fun v => Complex.exp (((-2 * Real.pi * ⟪v, w⟫ : ℝ) : ℂ) * Complex.I) • f v
  have hgint : Integrable g volume := by
    have hm : AEStronglyMeasurable (fun v : R3 =>
        Complex.exp (((-2 * Real.pi * ⟪v, w⟫ : ℝ) : ℂ) * Complex.I)) volume :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
          continuous_const)).aestronglyMeasurable
    refine (hfint.bdd_mul (c := 1) hm (Eventually.of_forall fun v => ?_))
    rw [Complex.norm_exp_ofReal_mul_I]
  have him_ae : (fun v => (g v).im) =ᵐ[volume]
      X.indicator (fun v => a * Real.sin (-2 * Real.pi * ⟪v, w⟫)) := by
    filter_upwards [hf] with v hv
    simp only [g]
    rw [hv]
    by_cases hvX : v ∈ X
    · rw [Set.indicator_of_mem hvX, Set.indicator_of_mem hvX, smul_eq_mul, Complex.mul_im,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      ring
    · rw [Set.indicator_of_notMem hvX, Set.indicator_of_notMem hvX, smul_zero, Complex.zero_im]
  have him : ∫ v, (g v).im = (∫ v, g v).im := by
    have := integral_im hgint
    simpa only [RCLike.im_to_complex] using this
  have hcont : Continuous fun v : R3 => a * Real.sin (-2 * Real.pi * ⟪v, w⟫) := by fun_prop
  have hint : IntegrableOn (fun v : R3 => a * Real.sin (-2 * Real.pi * ⟪v, w⟫)) X volume :=
    Integrable.mono' (integrableOn_const (C := a) hXfin) hcont.aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha]
        exact mul_le_of_le_one_right ha.le (Real.abs_sin_le_one _))
  have hge := setIntegral_ge_of_const_le_real (μ := (volume : Measure R3))
    (f := fun v : R3 => a * Real.sin (-2 * Real.pi * ⟪v, w⟫)) (c := a / 2) hX hXfin
    (fun v hv => by
      have := half_le_sin_of_mem (hw v hv).1 (hw v hv).2
      nlinarith)
    hint
  rw [Real.fourier_eq']
  change 0 < (∫ v, g v).im
  rw [← him, integral_congr_ae him_ae, integral_indicator hX]
  have : 0 < a / 2 * (volume : Measure R3).real X := by positivity
  linarith

/-- Geometry of the witness ball: for `s > 0`, `X = closedBall ((1/(4s)) e₀) (1/(6s))` lies in
`closedBall 0 (5/(12s))`, and on `X` the phase `2π s v₀` lies in `[π/6, 5π/6]`. -/
theorem witness_ball_geometry {s : ℝ} (hs : 0 < s) :
    Metric.closedBall ((1 / (4 * s)) • unitE0) (1 / (6 * s)) ⊆
        Metric.closedBall (0 : R3) (5 / (12 * s)) ∧
      ∀ v ∈ Metric.closedBall ((1 / (4 * s)) • unitE0) (1 / (6 * s)),
        Real.pi / 6 ≤ -2 * Real.pi * ⟪v, -(s • unitE0)⟫ ∧
          -2 * Real.pi * ⟪v, -(s • unitE0)⟫ ≤ 5 * Real.pi / 6 := by
  have hpi := Real.pi_pos
  set c : R3 := (1 / (4 * s)) • unitE0
  set r : ℝ := 1 / (6 * s)
  have hc : ‖c‖ = 1 / (4 * s) := by
    rw [norm_smul, norm_unitE0, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨fun x hx => ?_, fun v hv => ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ r + 1 / (4 * s) := by rw [hc]; linarith
      _ = 5 / (12 * s) := by simp only [r]; field_simp; ring
  · rw [Metric.mem_closedBall, dist_eq_norm] at hv
    have hinner : -2 * Real.pi * ⟪v, -(s • unitE0)⟫ = 2 * Real.pi * (s * v 0) := by
      simp only [unitE0, inner_neg_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      ring
    rw [hinner]
    have h1 : |(v - c) 0| ≤ r := by
      have := PiLp.norm_apply_le (v - c) 0
      rw [Real.norm_eq_abs] at this
      linarith
    have hc0 : c 0 = 1 / (4 * s) := by simp [c, unitE0]
    have hv0 : (v - c) 0 = v 0 - 1 / (4 * s) := by rw [PiLp.sub_apply, hc0]
    rw [hv0, abs_le] at h1
    obtain ⟨hl, hu⟩ := h1
    have hsr : s * r = 1 / 6 := by simp only [r]; field_simp
    have hs4 : s * (1 / (4 * s)) = 1 / 4 := by field_simp
    have hlo : 1 / 12 ≤ s * v 0 := by nlinarith [mul_le_mul_of_nonneg_left hl hs.le]
    have hhi : s * v 0 ≤ 5 / 12 := by nlinarith [mul_le_mul_of_nonneg_left hu hs.le]
    constructor <;> nlinarith

/-- **A real, non-radial monostatic witness.** For every band `K > 0`, the constant contrast `1/4`
on the ball `X = closedBall ((π / (4K)) e₀) (π / (6K)) ⊆ closedBall 0 (5π / (12K))` is nonzero,
real, inside the Neumann radius at band `K`, and its Born monostatic data at `(K, e₀)` and
`(K, -e₀)` differ (the datum at `e₀` has strictly positive imaginary part). Consequently it is not
rotation invariant: monostatic data genuinely depend on the direction. -/
theorem exists_nonradial_monostatic_witness {K : ℝ} (hK : 0 < K) :
    ∃ (c : R3) (r R : ℝ) (hR : 0 < R)
      (hXsub : Metric.closedBall c r ⊆ Metric.closedBall (0 : R3) R)
      (η : LInfR3 (Metric.closedBall c r)),
      0 < r ∧ η ≠ 0 ∧ IsRealContrast (Metric.closedBall c r) η ∧
      K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2 ∧
      0 < (monoBorn isClosed_closedBall.measurableSet K unitE0
        (lInfToSupportedL2 isClosed_closedBall.measurableSet hR hXsub η)).im ∧
      monoBorn isClosed_closedBall.measurableSet K unitE0
          (lInfToSupportedL2 isClosed_closedBall.measurableSet hR hXsub η) ≠
        monoBorn isClosed_closedBall.measurableSet K (-unitE0)
          (lInfToSupportedL2 isClosed_closedBall.measurableSet hR hXsub η) ∧
      ¬ IsRadialContrast (Metric.closedBall c r) η := by
  have hpi := Real.pi_pos
  set s : ℝ := K / Real.pi
  have hs : 0 < s := div_pos hK hpi
  obtain ⟨hXsub, hphase⟩ := witness_ball_geometry hs
  have hr : 0 < 1 / (6 * s) := by positivity
  have hR : 0 < 5 / (12 * s) := by positivity
  have hX : MeasurableSet (Metric.closedBall ((1 / (4 * s)) • unitE0) (1 / (6 * s)) : Set R3) :=
    isClosed_closedBall.measurableSet
  set η := constContrast (Metric.closedBall ((1 / (4 * s)) • unitE0) (1 / (6 * s))) (1 / 4)
  have hreal : IsRealContrast _ η := isRealContrast_constContrast hX (1 / 4)
  have hηnorm : ‖η‖ ≤ 1 / 4 := norm_constContrast_le _ (by norm_num)
  have hNeu : K ^ 2 * Real.sqrt (2 / 3) * (5 / (12 * s)) ^ 2 * ‖η‖ ≤ 1 / 2 := by
    have hKR : K * (5 / (12 * s)) = 5 * Real.pi / 12 := by
      simp only [s]; field_simp
    have hsq : Real.sqrt (2 / 3) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    have hpi2 := Real.pi_lt_d2
    have hKR2 : (K * (5 / (12 * s))) ^ 2 ≤ 2 := by
      rw [hKR]; nlinarith
    calc K ^ 2 * Real.sqrt (2 / 3) * (5 / (12 * s)) ^ 2 * ‖η‖
        ≤ K ^ 2 * 1 * (5 / (12 * s)) ^ 2 * (1 / 4) := by gcongr
      _ = (K * (5 / (12 * s))) ^ 2 / 4 := by ring
      _ ≤ 1 / 2 := by linarith
  have hXfin := volume_ne_top_of_subset_closedBall hR hXsub
  have hvolpos : 0 < (volume : Measure R3).real
      (Metric.closedBall ((1 / (4 * s)) • unitE0) (1 / (6 * s))) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume _ hr).ne' hXfin
  have hFim := fourier_im_pos_of_indicator hX hXfin hvolpos (by norm_num : (0 : ℝ) < 1 / 4)
    (integrable_contrastExt hX hR hXsub η) (contrastExt_constContrast_ae hX (1 / 4)) hphase
  set ηL := lInfToSupportedL2 hX hR hXsub η
  have hBim : 0 < (monoBorn hX K unitE0 ηL).im := by
    rw [monoBorn_eq_fourier hX hR hXsub K unitE0 η]
    exact hFim
  have hne : monoBorn hX K unitE0 ηL ≠ monoBorn hX K (-unitE0) ηL := by
    rw [monoBorn_neg_eq_conj hX hR hXsub hreal]
    intro h
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    linarith
  have hθ : ‖unitE0‖ = 1 := norm_unitE0
  have hθn : ‖-unitE0‖ = 1 := by rw [norm_neg, norm_unitE0]
  refine ⟨_, _, _, hR, hXsub, η, hr, ?_, hreal, hNeu, hBim, hne,
    not_isRadial_of_monoBorn_ne hX hR hXsub K hθ hθn hne⟩
  intro h0
  have hz : ηL = 0 := by simp only [ηL, h0, map_zero]
  rw [hz, monoBorn_zero] at hBim
  simp at hBim

end Witness

end MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D
