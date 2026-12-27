/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

/-!
# Backscattering (Monostatic) Born Approximation for 3D Helmholtz Volume Scattering

Track F, rung F3. Monostatic data: the receiver sits at the transmitter, so the observation
direction is `ω = -θ` and the momentum transfer is `k (ω - θ) = -2 k θ` (angular convention),
i.e. Mathlib Fourier frequency `(k / (2π)) (ω - θ) = -(k / π) θ`.

## Main results

1. **Monostatic geometry and broadband coverage** (`backscatter_momentumTransfer`,
   `backscatterTransfers_fixed_eq_sphere`, `backscatterTransfers_eq_closedBall`): at one wavenumber
   `k ≥ 0` monostatic data sees only the sphere `‖ξ‖ = 2k`; over the band `k ∈ [0, K]` the transfers
   `-2kθ` fill exactly `closedBall 0 (2K)`.
2. **Monostatic Born data is the Fourier transform** (`backscatterBorn_eq_fourier`): replacing the
   total field by the incident plane wave, the normalized backscatter amplitude equals
   `𝓕 (1_X η) (-(k / π) θ)`.
3. **Nonlinear monostatic data within `O(‖η‖²)` of Born** (`norm_backscatterData_sub_born_le`,
   `norm_backscatterData_sub_fourier_le`): inside the Neumann radius
   `K² √(2/3) R² ‖η‖_∞ ≤ 1/2`, for every `k ∈ [0, K]` and EVERY direction `θ`, the exact nonlinear
   normalized backscatter amplitude differs from `𝓕 (1_X η) (-(k / π) θ)` by at most
   `msConst K R * ‖η‖_∞²`, `msConst K R = (8π/3) √(2/3) K² R⁵`.
4. **Bandlimited recovery from monostatic data only** (`backscatter_recon_sub_spectralProj_le`,
   `backscatter_noisy_L2_holder_stability`, `backscatter_noisy_L2_holder_stability_split`): from
   any measurable data `D(k, θ)` within `δ` of the nonlinear normalized backscatter amplitude on
   `[0, K] × S²`, the explicit inverse-Fourier reconstruction recovers `P_{B_ρ} η` up to
   `√(4π/3) (δ + msConst ‖η‖²) ρ^{3/2}`, and under an `H^α` bound recovers `η` in `L²(ℝ³)` at rate
   `(δ + msConst ‖η‖²)^{2α/(2α+3)}` whenever the optimal cutoff fits in the band `K / π`.
5. **Born backscatter uniqueness** (`eq_of_backscatterBorn_eq`): Born monostatic data at all
   `k ≥ 0` determines the contrast.
6. **Smooth witness** (`exists_smooth_backscatter_witness`): a nonzero `C_c^∞` bump contrast on a
   small ball meets every hypothesis of the stability theorem with measurable data.

## Scope notes

* Data are NORMALIZED amplitudes `(4π / k²) A_∞(-θ, θ)`; noise on the raw amplitude `A_∞` is
  amplified by `4π / k²` at low frequency, so noise is placed on the normalized data.
* The multiple-scattering term `msConst ‖η‖²` is a floor: monostatic data alone at finite band `K`
  give Born-level (not exact) recovery. Exact nonlinear backscatter inversion is not claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

/-! ### Section 1: Monostatic geometry and broadband coverage -/

section Geometry

/-- Monostatic momentum transfer: with `ω = -θ`, `k • (ω - θ) = -((2k) • θ)`. -/
theorem backscatter_momentumTransfer (k : ℝ) (θ : R3) :
    k • ((-θ) - θ) = -((2 * k) • θ) := by
  rw [show (-θ) - θ = -((2 : ℝ) • θ) by rw [two_smul]; abel, smul_neg, smul_smul, mul_comm]

/-- Monostatic Mathlib Fourier frequency: `(k / (2π)) • (-θ - θ) = -((k / π) • θ)`. -/
theorem backscatter_fourierFrequency (k : ℝ) (θ : R3) :
    (k / (2 * Real.pi)) • ((-θ) - θ) = -((k / Real.pi) • θ) := by
  rw [show (-θ) - θ = -((2 : ℝ) • θ) by rw [two_smul]; abel, smul_neg, smul_smul]
  congr 2
  field_simp

/-- Fixed unit vector of `ℝ³`. -/
def unitE0 : R3 := EuclideanSpace.single 0 1

theorem norm_unitE0 : ‖unitE0‖ = 1 := by
  simp [unitE0]

/-- Backscatter direction realizing a transfer `ξ`: `-ξ / ‖ξ‖`, and `unitE0` at `ξ = 0`. -/
def backscatterDir (ξ : R3) : R3 :=
  if ξ = 0 then unitE0 else -(‖ξ‖⁻¹ • ξ)

theorem norm_backscatterDir (ξ : R3) : ‖backscatterDir ξ‖ = 1 := by
  unfold backscatterDir
  split_ifs with h
  · exact norm_unitE0
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem norm_smul_backscatterDir (ξ : R3) : ‖ξ‖ • backscatterDir ξ = -ξ := by
  unfold backscatterDir
  split_ifs with h
  · simp [h]
  · rw [smul_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

theorem measurable_backscatterDir : Measurable backscatterDir := by
  unfold backscatterDir
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_norm.inv.smul measurable_id).neg)

/-- Every `ξ` with `‖ξ‖ = 2k` is the monostatic transfer of `backscatterDir ξ` at wavenumber `k`. -/
theorem backscatter_transfer_backscatterDir {k : ℝ} {ξ : R3} (hk : ‖ξ‖ = 2 * k) :
    k • ((-backscatterDir ξ) - backscatterDir ξ) = ξ := by
  rw [backscatter_momentumTransfer, ← hk, norm_smul_backscatterDir, neg_neg]

/-- The set of monostatic momentum transfers `k • (-θ - θ)` over `k ∈ [0, K]`, `‖θ‖ = 1`. -/
def backscatterTransfers (K : ℝ) : Set R3 :=
  {ξ | ∃ k ∈ Set.Icc (0 : ℝ) K, ∃ θ : R3, ‖θ‖ = 1 ∧ ξ = k • ((-θ) - θ)}

theorem norm_backscatter_transfer {k : ℝ} (hk : 0 ≤ k) {θ : R3} (hθ : ‖θ‖ = 1) :
    ‖k • ((-θ) - θ)‖ = 2 * k := by
  rw [backscatter_momentumTransfer, norm_neg, norm_smul, hθ, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- **Single-frequency monostatic data see only a sphere:** for `k ≥ 0`,
`{k • (-θ - θ) : ‖θ‖ = 1} = sphere 0 (2k)`. -/
theorem backscatterTransfers_fixed_eq_sphere {k : ℝ} (hk : 0 ≤ k) :
    {ξ : R3 | ∃ θ : R3, ‖θ‖ = 1 ∧ ξ = k • ((-θ) - θ)} = Metric.sphere (0 : R3) (2 * k) := by
  ext ξ
  simp only [Set.mem_ofPred_eq, mem_sphere_iff_norm, sub_zero]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact norm_backscatter_transfer hk hθ
  · intro hξ
    exact ⟨backscatterDir ξ, norm_backscatterDir ξ, (backscatter_transfer_backscatterDir hξ).symm⟩

/-- **Broadband monostatic coverage:** for `K ≥ 0`, the transfers `k • (-θ - θ)` with
`k ∈ [0, K]` and `‖θ‖ = 1` fill exactly `closedBall 0 (2K)`. -/
theorem backscatterTransfers_eq_closedBall (K : ℝ) :
    backscatterTransfers K = Metric.closedBall (0 : R3) (2 * K) := by
  ext ξ
  simp only [backscatterTransfers, Set.mem_ofPred_eq, mem_closedBall_iff_norm, sub_zero]
  constructor
  · rintro ⟨k, ⟨hk0, hkK⟩, θ, hθ, rfl⟩
    rw [norm_backscatter_transfer hk0 hθ]
    linarith
  · intro hξ
    refine ⟨‖ξ‖ / 2, ⟨by positivity, by linarith⟩, backscatterDir ξ, norm_backscatterDir ξ, ?_⟩
    exact (backscatter_transfer_backscatterDir (by ring)).symm

/-- **Monostatic Fourier coverage (Mathlib convention):** every `ζ` is the monostatic frequency
`-(k / π) • θ` of wavenumber `k = π ‖ζ‖` and unit direction `backscatterDir ζ`. -/
theorem backscatter_fourierFrequency_backscatterDir (ζ : R3) :
    -(((Real.pi * ‖ζ‖) / Real.pi) • backscatterDir ζ) = ζ := by
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero, norm_smul_backscatterDir, neg_neg]

end Geometry

/-! ### Section 2: Nonlinear monostatic data and its Born approximation -/

section MonostaticData

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- The 3D Helmholtz Lippmann–Schwinger system at wavenumber `k` and incidence `θ`. -/
def backscatterSystem (k : ℝ) (θ : R3) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (L2R 3) :=
  helmholtz3DSystem k θ hX MeasurableSet.empty hR hXsub

/-- Total field `u_{k,θ}(η)` solving `u = u₀ + k² ∫_X G_k(· - y) η(y) u(y) dy`. -/
def backscatterField (k : ℝ) (θ : R3) (η : SupportedL2 X hX) : LInfR3 X :=
  (backscatterSystem hX hR hXsub k θ).totalField η

/-- **Normalized nonlinear monostatic data:**
`∫_X exp(-i k ⟨y, -θ⟩) η(y) u_{k,θ}(y) dy = (4π / k²) A_∞(-θ, θ)`. -/
def backscatterData (k : ℝ) (θ : R3) (η : SupportedL2 X hX) : ℂ :=
  ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, -θ⟫ : ℂ))) *
    ((η : L2R 3) y * backscatterField hX hR hXsub k θ η y)

/-- **Born monostatic data:** the same integral with the incident plane wave in place of `u`. -/
def backscatterBorn (k : ℝ) (θ : R3) (η : SupportedL2 X hX) : ℂ :=
  ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, -θ⟫ : ℂ))) *
    ((η : L2R 3) y * incidentPlaneWave k θ X y)

/-- The physical far-field amplitude at the backscatter direction `ω = -θ` is `(k² / 4π)` times
the normalized monostatic data. -/
theorem farFieldAmplitude3D_backscatter (k : ℝ) (θ : R3) (η : SupportedL2 X hX) :
    farFieldAmplitude3D k η (backscatterField hX hR hXsub k θ η) (-θ) =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * backscatterData hX hR hXsub k θ η := rfl

/-- The backscatter weight `exp(-i k ⟨y, -θ⟩)` is the incident plane wave itself. -/
theorem backscatter_weight_eq_planeWave (k : ℝ) (θ y : R3) :
    Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, -θ⟫ : ℂ))) = planeWaveFun k θ y := by
  rw [planeWaveFun, inner_neg_right]
  congr 1
  push_cast
  ring

omit hX in
theorem volume_lt_top_of_subset_closedBall (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) : volume X < ⊤ :=
  (measure_mono hXsub).trans_lt (by
    rw [volume_closedBall_R3 0 hR.le]; exact ENNReal.ofReal_lt_top)

/-- **Monostatic Born data is a Fourier sample:**
`backscatterBorn k θ (1_X η) = 𝓕 (1_X η) (-(k / π) • θ)`. -/
theorem backscatterBorn_eq_fourier (k : ℝ) (θ : R3) (η : LInfR3 X) :
    backscatterBorn hX k θ (lInfToSupportedL2 hX hR hXsub η) =
      𝓕 (contrastExt X η) (-((k / Real.pi) • θ)) := by
  rw [← backscatter_fourierFrequency, ← bornAmplitude, bornAmplitude_eq_integral, backscatterBorn,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X)
      (f := fun x => Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, -θ - θ⟫ : ℂ))) * contrastExt X η x)
      (fun x hx => by simp [contrastExt, Set.indicator_of_notMem hx])]
  refine setIntegral_congr_ae hX ?_
  filter_upwards [contrastExtL2_coeFn hX hR hXsub η,
    ae_imp_of_ae_restrict (incidentPlaneWave_coeFn k θ X)] with y hη hu hy
  rw [lInfToSupportedL2_coe, hη, hu hy, planeWaveFun, inner_sub_right, inner_neg_right]
  rw [show Complex.exp (-(Complex.I * (k : ℂ) * (((-⟪y, θ⟫ : ℝ)) : ℂ))) *
      (contrastExt X η y * Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) =
      Complex.exp (-(Complex.I * (k : ℂ) * (((-⟪y, θ⟫ : ℝ)) : ℂ)) +
        Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * contrastExt X η y by
    rw [Complex.exp_add]; ring]
  congr 2
  push_cast
  ring

/-- Uniform bound on the total field inside the Neumann radius: `‖u‖ ≤ 2` and
`‖u - u₀‖ ≤ 2 k² √(R / 2π) ‖η‖`. -/
theorem norm_backscatterField_sub_le (k : ℝ) (θ : R3) (η : SupportedL2 X hX)
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ 1 / 2) :
    ‖backscatterField hX hR hXsub k θ η - incidentPlaneWave k θ X‖ ≤
      2 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) := by
  set S := backscatterSystem hX hR hXsub k θ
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
  have hdiff : backscatterField hX hR hXsub k θ η - incidentPlaneWave k θ X =
      S.G η (S.totalField η) := by
    change S.totalField η - S.u₀ = _
    exact sub_eq_of_eq_add' hLS
  rw [hdiff]
  calc ‖S.G η (S.totalField η)‖ ≤ ‖S.G‖ * ‖η‖ * ‖S.totalField η‖ := hop _
    _ ≤ g * ‖η‖ * 2 := by
        gcongr
    _ = 2 * (g * ‖η‖) := by ring

/-- **Nonlinear monostatic data within `O(‖η‖²)` of Born:** inside the Neumann radius,
`|data - Born| ≤ 2 √|X| (k² √(R / 2π)) ‖η‖²` for EVERY wavenumber `k` and direction `θ`. -/
theorem norm_backscatterData_sub_born_le (k : ℝ) (θ : R3) (η : SupportedL2 X hX)
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ 1 / 2) :
    ‖backscatterData hX hR hXsub k θ η - backscatterBorn hX k θ η‖ ≤
      2 * Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖η‖ ^ 2 := by
  have hXfin : volume X ≠ ⊤ := (volume_lt_top_of_subset_closedBall hR hXsub).ne
  set u := backscatterField hX hR hXsub k θ η
  set u₀ := incidentPlaneWave k θ X
  set e : R3 → ℂ := fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, -θ⟫ : ℂ)))
  have he : ∀ y, ‖e y‖ = 1 := fun y => by
    simp only [e]; rw [backscatter_weight_eq_planeWave, norm_planeWaveFun]
  have he_meas : AEStronglyMeasurable e ((volume : Measure R3).restrict X) := by
    have : e = planeWaveFun k θ := funext fun y => backscatter_weight_eq_planeWave k θ y
    rw [this]; exact (continuous_planeWaveFun k θ).aestronglyMeasurable
  obtain ⟨hint_u, -⟩ := integrable_eta_mul_u_X hXfin η u
  obtain ⟨hint_u₀, -⟩ := integrable_eta_mul_u_X hXfin η u₀
  obtain ⟨-, hbound⟩ := integrable_eta_mul_u_X hXfin η (u - u₀)
  have hi1 := hint_u.bdd_mul (c := 1) he_meas (Eventually.of_forall fun y => (he y).le)
  have hi2 := hint_u₀.bdd_mul (c := 1) he_meas (Eventually.of_forall fun y => (he y).le)
  have hsub : backscatterData hX hR hXsub k θ η - backscatterBorn hX k θ η =
      ∫ y in X, (e y * ((η : L2R 3) y * u y) - e y * ((η : L2R 3) y * u₀ y)) :=
    (integral_sub hi1 hi2).symm
  rw [hsub]
  have hpt : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖e y * ((η : L2R 3) y * u y) - e y * ((η : L2R 3) y * u₀ y)‖ =
        ‖(η : L2R 3) y * (u - u₀) y‖ := by
    filter_upwards [Lp.coeFn_sub u u₀] with y hy
    rw [hy, Pi.sub_apply, ← mul_sub, norm_mul, he, one_mul, mul_sub]
  calc ‖∫ y in X, (e y * ((η : L2R 3) y * u y) - e y * ((η : L2R 3) y * u₀ y))‖
      ≤ ∫ y in X, ‖e y * ((η : L2R 3) y * u y) - e y * ((η : L2R 3) y * u₀ y)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y in X, ‖(η : L2R 3) y * (u - u₀) y‖ := integral_congr_ae hpt
    _ ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖u - u₀‖ := hbound
    _ ≤ Real.sqrt (volume X).toReal * ‖η‖ *
          (2 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖)) := by
        gcongr; exact norm_backscatterField_sub_le hX hR hXsub k θ η hη
    _ = 2 * Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖η‖ ^ 2 := by
        ring

/-- Multiple-scattering constant `msConst K R = (8π/3) √(2/3) K² R⁵`. -/
def msConst (K R : ℝ) : ℝ :=
  8 * Real.pi / 3 * Real.sqrt (2 / 3) * K ^ 2 * R ^ 5

theorem msConst_nonneg (K R : ℝ) (hR : 0 ≤ R) : 0 ≤ msConst K R := by
  unfold msConst; positivity

/-- **`L^∞` Neumann-radius form of the monostatic Born error:** if `K² √(2/3) R² ‖η‖_∞ ≤ 1/2`,
then for every `k ∈ [0, K]` and EVERY direction `θ`,
`‖backscatterData k θ (1_X η) - 𝓕 (1_X η) (-(k / π) • θ)‖ ≤ msConst K R * ‖η‖_∞²`. -/
theorem norm_backscatterData_sub_fourier_le {K : ℝ} (η : LInfR3 X)
    (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) K)
    (θ : R3) :
    ‖backscatterData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η) -
        𝓕 (contrastExt X η) (-((k / Real.pi) • θ))‖ ≤ msConst K R * ‖η‖ ^ 2 := by
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set V : ℝ := 4 * Real.pi / 3 * R ^ 3
  have hk2 : k ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hk.1 hk.2 2
  have hηL : ‖ηL‖ ≤ Real.sqrt V * ‖η‖ := norm_lInfToSupportedL2_apply_le hX hR hXsub η
  have hsq : Real.sqrt (R / (2 * Real.pi)) * Real.sqrt V = Real.sqrt (2 / 3) * R ^ 2 :=
    sqrt_born_mul_volBall hR
  have hfac : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηL‖ ≤
      k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by
    calc k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηL‖
        ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * (Real.sqrt V * ‖η‖) := by gcongr
      _ = k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * Real.sqrt V) * ‖η‖ := by ring
      _ = k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by rw [hsq]; ring
  have hfacK : k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤
      K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by gcongr
  have hNeu : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηL‖ ≤ 1 / 2 :=
    hfac.trans (hfacK.trans hη)
  have hvol : Real.sqrt (volume X).toReal ≤ Real.sqrt V := by
    apply Real.sqrt_le_sqrt
    have h := measure_mono (μ := (volume : Measure R3)) hXsub
    rw [volume_closedBall_R3 0 hR.le] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hB := norm_backscatterData_sub_born_le hX hR hXsub k θ ηL hNeu
  rw [backscatterBorn_eq_fourier hX hR hXsub k θ η] at hB
  refine hB.trans ?_
  have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt (by positivity)
  calc 2 * Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖ηL‖ ^ 2
      = 2 * Real.sqrt (volume X).toReal * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηL‖) *
          ‖ηL‖ := by ring
    _ ≤ 2 * Real.sqrt V * (K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖) * (Real.sqrt V * ‖η‖) := by
        have hb : 0 ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηL‖ := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hvol two_pos.le)
          (hfac.trans hfacK) hb (by positivity)) hηL (norm_nonneg _) (by positivity)
    _ = 2 * (Real.sqrt V * Real.sqrt V) * Real.sqrt (2 / 3) * K ^ 2 * R ^ 2 * ‖η‖ ^ 2 := by ring
    _ = msConst K R * ‖η‖ ^ 2 := by
        rw [hsqV]; simp only [msConst, V]; ring

end MonostaticData

/-! ### Section 3: Bandlimited reconstruction from monostatic data only -/

section Reconstruction

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- Rearrangement of monostatic data `D(k, θ)` into a Fourier-side function:
`ζ ↦ D(π ‖ζ‖, backscatterDir ζ)`, the sample at frequency `ζ = -(k / π) θ`. -/
def backscatterToFourier (D : ℝ → R3 → ℂ) (ζ : R3) : ℂ :=
  D (Real.pi * ‖ζ‖) (backscatterDir ζ)

theorem measurable_backscatterToFourier {D : ℝ → R3 → ℂ} (hD : Measurable (Function.uncurry D)) :
    Measurable (backscatterToFourier D) :=
  hD.comp ((measurable_const.mul measurable_norm).prodMk measurable_backscatterDir)

/-- Pointwise Fourier error of the rearranged monostatic data on the band `‖ζ‖ ≤ K / π`. -/
theorem norm_backscatterToFourier_sub_le {K δ : ℝ} (η : LInfR3 X)
    (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2) {D : ℝ → R3 → ℂ}
    (hnoise : ∀ k ∈ Set.Icc (0 : ℝ) K, ∀ θ : R3, ‖θ‖ = 1 →
      ‖D k θ - backscatterData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)‖ ≤ δ)
    {ζ : R3} (hζ : ‖ζ‖ ≤ K / Real.pi) :
    ‖backscatterToFourier D ζ - 𝓕 (contrastExt X η) ζ‖ ≤ δ + msConst K R * ‖η‖ ^ 2 := by
  set k := Real.pi * ‖ζ‖
  have hk : k ∈ Set.Icc (0 : ℝ) K := by
    refine ⟨by positivity, ?_⟩
    have := (le_div_iff₀' Real.pi_pos).mp hζ
    linarith
  have hfreq : -((k / Real.pi) • backscatterDir ζ) = ζ :=
    backscatter_fourierFrequency_backscatterDir ζ
  have h1 := hnoise k hk (backscatterDir ζ) (norm_backscatterDir ζ)
  have h2 := norm_backscatterData_sub_fourier_le hX hR hXsub η hη hk (backscatterDir ζ)
  rw [hfreq] at h2
  calc ‖backscatterToFourier D ζ - 𝓕 (contrastExt X η) ζ‖
      = ‖(D k (backscatterDir ζ) -
            backscatterData hX hR hXsub k (backscatterDir ζ) (lInfToSupportedL2 hX hR hXsub η)) +
          (backscatterData hX hR hXsub k (backscatterDir ζ) (lInfToSupportedL2 hX hR hXsub η) -
            𝓕 (contrastExt X η) ζ)‖ := by
        rw [show backscatterToFourier D ζ = D k (backscatterDir ζ) from rfl]
        congr 1; abel
    _ ≤ δ + msConst K R * ‖η‖ ^ 2 := (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Bandlimited monostatic recovery (Born-level, multiple scattering `O(‖η‖²)`):**
from ANY measurable monostatic data `D` within `δ ≥ 0` of the nonlinear normalized backscatter
amplitude on `[0, K] × S²`, inside the Neumann radius, the explicit inverse-Fourier reconstruction
at cutoff `0 < ρ ≤ K / π` satisfies
`‖recon - P_{B_ρ} η‖₂ ≤ √(4π/3) (δ + msConst K R ‖η‖²) ρ^{3/2}`. -/
theorem backscatter_recon_sub_spectralProj_le {K δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hρK : ρ ≤ K / Real.pi) (η : LInfR3 X)
    (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2) {D : ℝ → R3 → ℂ}
    (hD : Measurable (Function.uncurry D))
    (hnoise : ∀ k ∈ Set.Icc (0 : ℝ) K, ∀ θ : R3, ‖θ‖ = 1 →
      ‖D k θ - backscatterData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)‖ ≤ δ) :
    let hball := isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator (backscatterToFourier D)) 2
        (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ (backscatterToFourier D) hmem -
          spectralProj (Metric.closedBall (0 : R3) ρ) hball (contrastExtL2 hX hR hXsub η)‖ ≤
        Real.sqrt (4 * Real.pi / 3) * (δ + msConst K R * ‖η‖ ^ 2) * ρ ^ ((3 : ℝ) / 2) := by
  dsimp only
  have hε : 0 ≤ δ + msConst K R * ‖η‖ ^ 2 :=
    add_nonneg hδ (mul_nonneg (msConst_nonneg K R hR.le) (sq_nonneg _))
  have hF_meas : AEStronglyMeasurable (backscatterToFourier D) volume :=
    (measurable_backscatterToFourier hD).aestronglyMeasurable
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖backscatterToFourier D ζ - 𝓕 (contrastExt X η) ζ‖ ≤ δ + msConst K R * ‖η‖ ^ 2 := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    exact norm_backscatterToFourier_sub_le hX hR hXsub η hη hnoise (hζ.trans hρK)
  exact ⟨memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hε hF_meas hF_err,
    norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hρ hε hF_meas hF_err⟩

/-- **Noisy monostatic `L²(ℝ³)` Hölder stability `O(ε^{2α/(2α+3)})`:**
with total data error `ε = δ + msConst K R ‖η‖² > 0` (noise plus multiple scattering), `H^α`
bound `S_H`, and optimal cutoff `ρ = ε^{-2/(2α+3)}` inside the monostatic band (`ρ ≤ K / π`),
the reconstruction from monostatic data only satisfies
`‖recon - η‖₂ ≤ (√(4π/3) + S_H) ε^{2α/(2α+3)}`. -/
theorem backscatter_noisy_L2_holder_stability {K δ α S_H : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (η : LInfR3 X) (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2)
    (hεpos : 0 < δ + msConst K R * ‖η‖ ^ 2)
    (hband : (δ + msConst K R * ‖η‖ ^ 2) ^ (-(2 / (2 * α + 3))) ≤ K / Real.pi)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {D : ℝ → R3 → ℂ} (hD : Measurable (Function.uncurry D))
    (hnoise : ∀ k ∈ Set.Icc (0 : ℝ) K, ∀ θ : R3, ‖θ‖ = 1 →
      ‖D k θ - backscatterData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)‖ ≤ δ) :
    let ρ := (δ + msConst K R * ‖η‖ ^ 2) ^ (-(2 / (2 * α + 3)))
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator (backscatterToFourier D)) 2
        (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ (backscatterToFourier D) hmem - contrastExtL2 hX hR hXsub η‖ ≤
        (Real.sqrt (4 * Real.pi / 3) + S_H) *
          (δ + msConst K R * ‖η‖ ^ 2) ^ (2 * α / (2 * α + 3)) := by
  dsimp only
  set ε := δ + msConst K R * ‖η‖ ^ 2
  set ρ : ℝ := ε ^ (-(2 / (2 * α + 3)))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hεpos _
  obtain ⟨hmem, hrec⟩ := backscatter_recon_sub_spectralProj_le hX hR hXsub hδ hρ hband η hη hD
    hnoise
  refine ⟨hmem, ?_⟩
  set hball := isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet
  set ηL : L2R 3 := contrastExtL2 hX hR hXsub η
  set Pη : L2R 3 := spectralProj (Metric.closedBall (0 : R3) ρ) hball ηL
  have htail : ‖ηL - Pη‖ ≤ S_H / ρ ^ α :=
    norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hρ hsob_int hsob_le
  have hbal := optimal_cutoff_balance (A := Real.sqrt (4 * Real.pi / 3)) (B := S_H) hα hεpos
  have hsplit : cgoBandlimitedRecon ρ (backscatterToFourier D) hmem - ηL =
      (cgoBandlimitedRecon ρ (backscatterToFourier D) hmem - Pη) - (ηL - Pη) := by abel
  rw [hsplit]
  calc ‖(cgoBandlimitedRecon ρ (backscatterToFourier D) hmem - Pη) - (ηL - Pη)‖
      ≤ ‖cgoBandlimitedRecon ρ (backscatterToFourier D) hmem - Pη‖ + ‖ηL - Pη‖ :=
        norm_sub_le _ _
    _ ≤ Real.sqrt (4 * Real.pi / 3) * ε * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hrec htail
    _ = (Real.sqrt (4 * Real.pi / 3) + S_H) * ε ^ (2 * α / (2 * α + 3)) := hbal

/-- **Noise / multiple-scattering split of the Hölder rate:**
`ε^{a} ≤ δ^{a} + (msConst ‖η‖²)^{a}` for `a = 2α/(2α+3) ∈ (0, 1)`, so the monostatic
reconstruction error is at most `(√(4π/3) + S_H) (δ^{a} + (msConst K R ‖η‖²)^{a})`. -/
theorem backscatter_noisy_L2_holder_stability_split {K δ α S_H : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (η : LInfR3 X) (hη : K ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ ≤ 1 / 2)
    (hεpos : 0 < δ + msConst K R * ‖η‖ ^ 2)
    (hband : (δ + msConst K R * ‖η‖ ^ 2) ^ (-(2 / (2 * α + 3))) ≤ K / Real.pi)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {D : ℝ → R3 → ℂ} (hD : Measurable (Function.uncurry D))
    (hnoise : ∀ k ∈ Set.Icc (0 : ℝ) K, ∀ θ : R3, ‖θ‖ = 1 →
      ‖D k θ - backscatterData hX hR hXsub k θ (lInfToSupportedL2 hX hR hXsub η)‖ ≤ δ) :
    let ρ := (δ + msConst K R * ‖η‖ ^ 2) ^ (-(2 / (2 * α + 3)))
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator (backscatterToFourier D)) 2
        (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ (backscatterToFourier D) hmem - contrastExtL2 hX hR hXsub η‖ ≤
        (Real.sqrt (4 * Real.pi / 3) + S_H) *
          (δ ^ (2 * α / (2 * α + 3)) + (msConst K R * ‖η‖ ^ 2) ^ (2 * α / (2 * α + 3))) := by
  obtain ⟨hmem, h⟩ := backscatter_noisy_L2_holder_stability hX hR hXsub hδ hα hSH η hη hεpos
    hband hsob_int hsob_le hD hnoise
  refine ⟨hmem, h.trans ?_⟩
  have hms : 0 ≤ msConst K R * ‖η‖ ^ 2 :=
    mul_nonneg (msConst_nonneg K R hR.le) (sq_nonneg _)
  have ha0 : 0 ≤ 2 * α / (2 * α + 3) := by positivity
  have ha1 : 2 * α / (2 * α + 3) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  gcongr
  exact Real.rpow_add_le_add_rpow hδ hms ha0 ha1

end Reconstruction

/-! ### Section 4: Born backscatter uniqueness and smooth witness -/

section UniquenessWitness

/-- **Broadband Born backscatter uniqueness:** if two bounded contrasts on `X` have equal Born
monostatic data `𝓕 (1_X η) (-(k / π) • θ)` for all `k ≥ 0` and all unit `θ`, they are equal. -/
theorem eq_of_backscatterBorn_eq {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η₁ η₂ : LInfR3 X}
    (hdata : ∀ k : ℝ, 0 ≤ k → ∀ θ : R3, ‖θ‖ = 1 →
      backscatterBorn hX k θ (lInfToSupportedL2 hX hR hXsub η₁) =
        backscatterBorn hX k θ (lInfToSupportedL2 hX hR hXsub η₂)) :
    η₁ = η₂ := by
  have hF : ∀ ζ : R3, 𝓕 (contrastExt X η₁) ζ = 𝓕 (contrastExt X η₂) ζ := by
    intro ζ
    have h := hdata (Real.pi * ‖ζ‖) (by positivity) (backscatterDir ζ) (norm_backscatterDir ζ)
    rw [backscatterBorn_eq_fourier hX hR hXsub, backscatterBorn_eq_fourier hX hR hXsub,
      backscatter_fourierFrequency_backscatterDir] at h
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

/-- **Smooth monostatic witness:** for every band `K > 0` and smoothness `α > 0` there is a ball
`X = closedBall 0 r` and a NONZERO bounded contrast on it (the smooth bump of
`exists_unit_smooth_ball_contrast`) inside the Neumann radius, with finite `H^α` seminorm, and
jointly measurable monostatic data (its Born data) within `msConst K r ‖η‖²` of the exact nonlinear
backscatter amplitude on `[0, K] × S²`; so every hypothesis of the stability theorems is met. -/
theorem exists_smooth_backscatter_witness {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ∃ r : ℝ, ∃ hr : 0 < r,
      ∃ (η : LInfR3 (Metric.closedBall (0 : R3) r)) (S_H : ℝ), η ≠ 0 ∧ 0 ≤ S_H ∧
        K ^ 2 * Real.sqrt (2 / 3) * r ^ 2 * ‖η‖ ≤ 1 / 2 ∧
        Integrable (fun ζ : R3 =>
          ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt (Metric.closedBall (0 : R3) r) η) ζ‖ ^ 2) volume ∧
        (∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
            ‖𝓕 (contrastExt (Metric.closedBall (0 : R3) r) η) ζ‖ ^ 2 ≤ S_H ^ 2) ∧
        ∃ D : ℝ → R3 → ℂ, Measurable (Function.uncurry D) ∧
          ∀ k ∈ Set.Icc (0 : ℝ) K, ∀ θ : R3, ‖θ‖ = 1 →
            ‖D k θ - backscatterData isClosed_closedBall.measurableSet hr Subset.rfl k θ
              (lInfToSupportedL2 isClosed_closedBall.measurableSet hr Subset.rfl η)‖ ≤
              msConst K r * ‖η‖ ^ 2 := by
  set r : ℝ := 1 / (2 * (K + 1))
  have hr : 0 < r := by positivity
  obtain ⟨η, S₀, hS₀, hη1, hηL, hint, hsob⟩ := exists_unit_smooth_ball_contrast hr hα
  have hX : MeasurableSet (Metric.closedBall (0 : R3) r) := isClosed_closedBall.measurableSet
  have hη_reg : K ^ 2 * Real.sqrt (2 / 3) * r ^ 2 * ‖η‖ ≤ 1 / 2 := by
    have hs : Real.sqrt (2 / 3) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    have hKr : K * r ≤ 1 / 2 := by
      simp only [r]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hKr2 : K ^ 2 * r ^ 2 ≤ 1 / 4 := by
      have := mul_le_mul hKr hKr (by positivity) (by norm_num)
      nlinarith
    calc K ^ 2 * Real.sqrt (2 / 3) * r ^ 2 * ‖η‖
        ≤ K ^ 2 * 1 * r ^ 2 * 1 := by gcongr
      _ ≤ 1 / 2 := by nlinarith
  refine ⟨r, hr, η, S₀, ?_, hS₀, hη_reg, hint, hsob, ?_⟩
  · intro h0
    have hpos : 0 < Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3) := Real.sqrt_pos.mpr (by positivity)
    rw [h0, map_zero, norm_zero] at hηL
    linarith
  · refine ⟨fun k θ => 𝓕 (contrastExt (Metric.closedBall (0 : R3) r) η) (-((k / Real.pi) • θ)),
      ?_, ?_⟩
    · have hcont : Continuous (𝓕 (contrastExt (Metric.closedBall (0 : R3) r) η)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) (integrable_contrastExt hX hr Subset.rfl η)
      exact (hcont.comp ((continuous_fst.div_const _).smul continuous_snd).neg).measurable
    · intro k hk θ _
      rw [norm_sub_rev]
      exact norm_backscatterData_sub_fourier_le hX hr Subset.rfl η hη_reg hk θ

end UniquenessWitness

end MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D
