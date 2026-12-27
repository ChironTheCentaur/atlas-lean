/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
# Compressible-flow Doppler tomography: the convected Helmholtz equation in `ℝ³`

Acoustic waves in a uniform subsonic mean flow with Mach vector `M` (`‖M‖ < 1`, sound speed `1`)
obey the convected wave equation `(∂ₜ + M·∇)² p - Δp = 0`. With the time convention `e^{-ikt}`
this becomes the **convected Helmholtz operator**

  `convOp k M u = Δu - (-ik + M·∇)² u`,

and a weak scatterer of contrast `η` is modelled by `convOp k M u = -k² η u`.

## Sign pin

`timeHarmonic_waveOp` proves, for every `C²` amplitude `u`, that
`p(t, x) = e^{-ikt} u(x)` satisfies `(∂ₜ + M·∇)² p - Δp = -e^{-ikt} · convOp k M u`, so the
operator with `-ik` is the one forced by `e^{-iωt}`. The `+ik` form `Δ - (ik + M·∇)²` of the
dispatch is the same operator for the reversed flow (`convOpPlus_eq_convOp_neg`) or for `-k`
(`convOpPlus_eq_convOp_neg_k`), i.e. it is the `e^{+iωt}` convention.

## Prandtl–Glauert and phase gauge

With `β = √(1 - ‖M‖²)`, the Prandtl–Glauert map `pgA M ξ = ξ - ⟪ξ, M⟫/(1+β) • M` (eigenvalue
`β` along `M`, `1` across it) and the phase-gauge shift `(k/β) • M` give the exact symbol identity
(`dispersion_eq_pgT`)

  `‖ξ‖² - (k - ⟪M, ξ⟫)² = ‖pgT k M ξ‖² - (k/β)²`,

so a plane wave `e^{i⟪ξ,x⟫}` solves the free convected equation iff `pgT k M ξ` solves the
ordinary Helmholtz equation at wavenumber `k/β` (`convOp_planeWave_eq_zero_iff_helmholtz`).
The propagating wavevectors form the ellipsoid `pgT⁻¹(sphere 0 (k/β))`; along a unit direction
`θ` the Doppler-shifted wavenumber is `k / (1 + ⟪M, θ⟫)` (`dispersion_dopplerVec`).

## Skewed Ewald region and recovery (first-Born model)

The normalized first-Born datum `convBornAmp η ξo ξi = 𝓕 η ((2π)⁻¹ • (ξo - ξi))` (incident and
outgoing wavevectors on the dispersion ellipsoid; the far-field prefactor is divided out — this
is a model-level datum, not derived from a convected Green function here) reduces to the main
library's `bornAmplitude` at `M = 0` (`convBornAmp_zero_flow`). The momentum transfers that occur
are exactly the skewed Ewald region (`mem_transfers_iff`)

  `‖q‖² - ⟪q, M⟫² ≤ (2k/β)²`,

an ellipsoid containing the ball of radius `2k/β > 2k` and contained in the ball of radius
`2k/β²`. Consequences: Fourier data on that region (`convBornAmp_recovers`), uniqueness for
Schwartz contrasts band-limited to it (`eq_of_convBornAmp_eq_of_bandlimited`), uniqueness from
all frequencies `k ≥ k₀` with no band limit (`eq_of_convBornAmp_eq_highFreq`), and the transfer
stability bound (`norm_fourier_sub_le_of_data`).

Not attacked: the gauge/stretch transform of the PDE for general (non-plane-wave) fields, the
convected outgoing Green function and the derivation of the Born prefactor from it, and the
non-linear (beyond-Born) problem.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D

open MathlibExt.Analysis.Scattering.InverseBornSeries
open Complex
open scoped RealInnerProductSpace FourierTransform SchwartzMap

/-- Physical space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Operators -/

/-- Convective derivative in the `e^{-ikt}` convention: `(-ik + M·∇) u`. -/
noncomputable def convD (k : ℝ) (M : E3) (u : E3 → ℂ) (x : E3) : ℂ :=
  -(I * k) * u x + fderiv ℝ u x M

/-- Coordinate Laplacian `Σᵢ ∂ᵢ² u`. -/
noncomputable def lap (u : E3 → ℂ) (x : E3) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

/-- Convected Helmholtz operator `Δu - (-ik + M·∇)² u` (`e^{-ikt}` convention). -/
noncomputable def convOp (k : ℝ) (M : E3) (u : E3 → ℂ) (x : E3) : ℂ :=
  lap u x - convD k M (convD k M u) x

/-- The dispatch's `+ik` convective derivative `(ik + M·∇) u`. -/
noncomputable def convDPlus (k : ℝ) (M : E3) (u : E3 → ℂ) (x : E3) : ℂ :=
  I * k * u x + fderiv ℝ u x M

/-- The dispatch's operator `Δu - (ik + M·∇)² u`. -/
noncomputable def convOpPlus (k : ℝ) (M : E3) (u : E3 → ℂ) (x : E3) : ℂ :=
  lap u x - convDPlus k M (convDPlus k M u) x

/-- Material derivative `(∂ₜ + M·∇) p` along the flow. -/
noncomputable def matDeriv (M : E3) (p : ℝ → E3 → ℂ) (t : ℝ) (x : E3) : ℂ :=
  deriv (fun s : ℝ => p (t + s) (x + s • M)) 0

/-- Convected wave operator `(∂ₜ + M·∇)² p - Δp`. -/
noncomputable def waveOp (M : E3) (p : ℝ → E3 → ℂ) (t : ℝ) (x : E3) : ℂ :=
  matDeriv M (matDeriv M p) t x - lap (p t) x

/-- Time-harmonic field `e^{-ikt} u(x)`. -/
noncomputable def timeHarmonic (k : ℝ) (u : E3 → ℂ) (t : ℝ) (x : E3) : ℂ :=
  exp (-(I * k * t)) * u x

/-- Ordinary Helmholtz operator `Δu + K² u`. -/
noncomputable def helmOp (K : ℝ) (u : E3 → ℂ) (x : E3) : ℂ :=
  lap u x + (K : ℂ) ^ 2 * u x

/-- Plane wave `e^{i⟪ξ, x⟫}`. -/
noncomputable def planeWave (ξ : E3) (x : E3) : ℂ :=
  exp (I * (⟪ξ, x⟫ : ℂ))

/-! ### Prandtl–Glauert geometry -/

/-- Convected dispersion symbol `‖ξ‖² - (k - ⟪M, ξ⟫)²`. -/
noncomputable def dispersion (k : ℝ) (M ξ : E3) : ℝ :=
  ‖ξ‖ ^ 2 - (k - ⟪M, ξ⟫) ^ 2

/-- Prandtl–Glauert factor `β = √(1 - ‖M‖²)`. -/
noncomputable def pgBeta (M : E3) : ℝ :=
  Real.sqrt (1 - ‖M‖ ^ 2)

/-- Prandtl–Glauert map: eigenvalue `β` along `M`, `1` across it. -/
noncomputable def pgA (M ξ : E3) : E3 :=
  ξ - (⟪ξ, M⟫ / (1 + pgBeta M)) • M

/-- Inverse Prandtl–Glauert map: eigenvalue `1/β` along `M`. -/
noncomputable def pgAinv (M ζ : E3) : E3 :=
  ζ + (⟪ζ, M⟫ / (pgBeta M * (1 + pgBeta M))) • M

/-- Prandtl–Glauert map followed by the phase-gauge shift `(k/β) • M`. -/
noncomputable def pgT (k : ℝ) (M ξ : E3) : E3 :=
  pgA M ξ + (k / pgBeta M) • M

/-- Inverse of `pgT`. -/
noncomputable def pgTinv (k : ℝ) (M ζ : E3) : E3 :=
  pgAinv M (ζ - (k / pgBeta M) • M)

/-- Doppler-shifted propagating wavevector along a unit direction `θ`. -/
noncomputable def dopplerVec (k : ℝ) (M θ : E3) : E3 :=
  (k / (1 + ⟪M, θ⟫)) • θ

/-- Skewed Ewald region `‖q‖² - ⟪q, M⟫² ≤ (2k/β)²`. -/
def skewedEwald (k : ℝ) (M : E3) : Set E3 :=
  {q | ‖q‖ ^ 2 - ⟪q, M⟫ ^ 2 ≤ (2 * (k / pgBeta M)) ^ 2}

/-- Frequencies `ζ` whose transfer `2π ζ` lies in the skewed Ewald region. -/
def bandRegion (k : ℝ) (M : E3) : Set E3 :=
  {ζ | (2 * Real.pi) • ζ ∈ skewedEwald k M}

/-- Normalized first-Born datum: `𝓕 η` at the transfer `(ξo - ξi)/(2π)`. -/
noncomputable def convBornAmp (η : E3 → ℂ) (ξo ξi : E3) : ℂ :=
  𝓕 η ((2 * Real.pi)⁻¹ • (ξo - ξi))

section Geometry

variable {M : E3}

theorem pgBeta_pos (hM : ‖M‖ < 1) : 0 < pgBeta M := by
  unfold pgBeta
  apply Real.sqrt_pos.mpr
  nlinarith [norm_nonneg M]

theorem pgBeta_sq (hM : ‖M‖ < 1) : pgBeta M ^ 2 = 1 - ‖M‖ ^ 2 := by
  unfold pgBeta
  rw [Real.sq_sqrt]
  nlinarith [norm_nonneg M]

theorem pgBeta_le_one : pgBeta M ≤ 1 := by
  unfold pgBeta
  rw [Real.sqrt_le_one]
  nlinarith [norm_nonneg M]

theorem pgBeta_zero : pgBeta 0 = 1 := by
  simp [pgBeta]

/-- `‖pgA q‖² = ‖q‖² - ⟪q, M⟫²`. -/
theorem norm_pgA_sq (hM : ‖M‖ < 1) (q : E3) :
    ‖pgA M q‖ ^ 2 = ‖q‖ ^ 2 - ⟪q, M⟫ ^ 2 := by
  have hb := pgBeta_pos hM
  have hb2 := pgBeta_sq hM
  unfold pgA
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : (1 + pgBeta M) ≠ 0 := by positivity
  field_simp
  have hM2 : ‖M‖ ^ 2 = 1 - pgBeta M ^ 2 := by linarith
  rw [hM2]
  ring

theorem pgA_sub (x y : E3) : pgA M (x - y) = pgA M x - pgA M y := by
  simp only [pgA, inner_sub_left, sub_div, sub_smul]
  abel

theorem pgAinv_sub (x y : E3) : pgAinv M (x - y) = pgAinv M x - pgAinv M y := by
  simp only [pgAinv, inner_sub_left, sub_div, sub_smul]
  abel

theorem pgA_pgAinv (hM : ‖M‖ < 1) (ζ : E3) : pgA M (pgAinv M ζ) = ζ := by
  have hb := pgBeta_pos hM
  have hb2 := pgBeta_sq hM
  have hMM : ⟪M, M⟫ = 1 - pgBeta M ^ 2 := by
    rw [real_inner_self_eq_norm_sq]; linarith
  unfold pgA pgAinv
  rw [inner_add_left, real_inner_smul_left, hMM, add_sub_assoc, ← sub_smul]
  have hc : ⟪ζ, M⟫ / (pgBeta M * (1 + pgBeta M)) -
      (⟪ζ, M⟫ + ⟪ζ, M⟫ / (pgBeta M * (1 + pgBeta M)) * (1 - pgBeta M ^ 2)) /
        (1 + pgBeta M) = 0 := by
    field_simp
    ring
  rw [hc, zero_smul, add_zero]

theorem pgAinv_pgA (hM : ‖M‖ < 1) (ξ : E3) : pgAinv M (pgA M ξ) = ξ := by
  have hb := pgBeta_pos hM
  have hb2 := pgBeta_sq hM
  have hMM : ⟪M, M⟫ = 1 - pgBeta M ^ 2 := by
    rw [real_inner_self_eq_norm_sq]; linarith
  unfold pgA pgAinv
  rw [inner_sub_left, real_inner_smul_left, hMM, sub_add, ← sub_smul]
  have hc : ⟪ξ, M⟫ / (1 + pgBeta M) -
      (⟪ξ, M⟫ - ⟪ξ, M⟫ / (1 + pgBeta M) * (1 - pgBeta M ^ 2)) /
        (pgBeta M * (1 + pgBeta M)) = 0 := by
    field_simp
    ring
  rw [hc, zero_smul, sub_zero]

theorem pgT_pgTinv (hM : ‖M‖ < 1) (k : ℝ) (ζ : E3) : pgT k M (pgTinv k M ζ) = ζ := by
  rw [pgT, pgTinv, pgA_pgAinv hM, sub_add_cancel]

theorem pgTinv_pgT (hM : ‖M‖ < 1) (k : ℝ) (ξ : E3) : pgTinv k M (pgT k M ξ) = ξ := by
  rw [pgT, pgTinv, add_sub_cancel_right, pgAinv_pgA hM]

theorem pgT_sub (k : ℝ) (x y : E3) : pgT k M x - pgT k M y = pgA M (x - y) := by
  rw [pgT, pgT, pgA_sub]
  abel

/-- **Prandtl–Glauert + phase gauge symbol identity:**
`‖ξ‖² - (k - ⟪M, ξ⟫)² = ‖pgT k M ξ‖² - (k/β)²`. -/
theorem dispersion_eq_pgT (hM : ‖M‖ < 1) (k : ℝ) (ξ : E3) :
    dispersion k M ξ = ‖pgT k M ξ‖ ^ 2 - (k / pgBeta M) ^ 2 := by
  have hb := pgBeta_pos hM
  have hb2 := pgBeta_sq hM
  have hT : pgT k M ξ = ξ + (k / pgBeta M - ⟪ξ, M⟫ / (1 + pgBeta M)) • M := by
    rw [pgT, pgA, sub_smul]
    abel
  rw [hT, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    dispersion, real_inner_comm M ξ]
  have hM2 : ‖M‖ ^ 2 = 1 - pgBeta M ^ 2 := by linarith
  rw [hM2]
  have h1 : (1 + pgBeta M) ≠ 0 := by positivity
  field_simp
  ring

/-- The propagating wavevectors are exactly `pgT⁻¹` of the sphere of radius `k/β`. -/
theorem dispersion_eq_zero_iff (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 ≤ k) (ξ : E3) :
    dispersion k M ξ = 0 ↔ ‖pgT k M ξ‖ = k / pgBeta M := by
  have hb := pgBeta_pos hM
  rw [dispersion_eq_pgT hM, sub_eq_zero]
  constructor
  · intro h
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h
  · intro h
    rw [h]

theorem abs_inner_lt_one (hM : ‖M‖ < 1) {θ : E3} (hθ : ‖θ‖ = 1) : |⟪M, θ⟫| < 1 := by
  calc |⟪M, θ⟫| ≤ ‖M‖ * ‖θ‖ := abs_real_inner_le_norm M θ
    _ < 1 := by rw [hθ, mul_one]; exact hM

/-- **Doppler shift:** along a unit direction `θ`, the propagating wavevector has wavenumber
`k / (1 + ⟪M, θ⟫)` (downstream `k/(1+‖M‖)`, upstream `k/(1-‖M‖)`). -/
theorem dispersion_dopplerVec (hM : ‖M‖ < 1) (k : ℝ) {θ : E3} (hθ : ‖θ‖ = 1) :
    dispersion k M (dopplerVec k M θ) = 0 ∧ ‖dopplerVec k M θ‖ = |k| / (1 + ⟪M, θ⟫) ∧
      k - ⟪M, dopplerVec k M θ⟫ = k / (1 + ⟪M, θ⟫) := by
  have h := abs_inner_lt_one hM hθ
  have hpos : 0 < 1 + ⟪M, θ⟫ := by linarith [neg_abs_le ⟪M, θ⟫]
  have hn : ‖dopplerVec k M θ‖ = |k| / (1 + ⟪M, θ⟫) := by
    rw [dopplerVec, norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  have hk : k - ⟪M, dopplerVec k M θ⟫ = k / (1 + ⟪M, θ⟫) := by
    rw [dopplerVec, real_inner_smul_right]
    field_simp
    ring
  refine ⟨?_, hn, hk⟩
  rw [dispersion, hn, hk, div_pow, div_pow, sq_abs, sub_self]

/-- The skewed Ewald region is the `pgA`-preimage of the ball of radius `2k/β`. -/
theorem mem_skewedEwald_iff (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 ≤ k) (q : E3) :
    q ∈ skewedEwald k M ↔ ‖pgA M q‖ ≤ 2 * (k / pgBeta M) := by
  have hb := pgBeta_pos hM
  rw [skewedEwald, Set.mem_ofPred_eq, ← norm_pgA_sq hM]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero

/-- **Skewed Ewald coverage (exact):** a vector `q` is a momentum transfer `ξo - ξi` between two
propagating wavevectors of the convected problem iff `‖q‖² - ⟪q, M⟫² ≤ (2k/β)²`. -/
theorem mem_transfers_iff (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 < k) (q : E3) :
    (∃ ξo ξi : E3, dispersion k M ξo = 0 ∧ dispersion k M ξi = 0 ∧ ξo - ξi = q) ↔
      q ∈ skewedEwald k M := by
  have hb := pgBeta_pos hM
  rw [mem_skewedEwald_iff hM hk.le]
  constructor
  · rintro ⟨ξo, ξi, ho, hi, rfl⟩
    rw [dispersion_eq_zero_iff hM hk.le] at ho hi
    rw [← pgT_sub k]
    calc ‖pgT k M ξo - pgT k M ξi‖ ≤ ‖pgT k M ξo‖ + ‖pgT k M ξi‖ := norm_sub_le _ _
      _ = 2 * (k / pgBeta M) := by rw [ho, hi]; ring
  · intro hq
    have hK : 0 < k / pgBeta M := by positivity
    obtain ⟨ω, θ, hω, hθ, hcov⟩ := ewald_ball_coverage (d := 3) (by norm_num) hK hq
    refine ⟨pgTinv k M ((k / pgBeta M) • ω), pgTinv k M ((k / pgBeta M) • θ), ?_, ?_, ?_⟩
    · rw [dispersion_eq_zero_iff hM hk.le, pgT_pgTinv hM, norm_smul, hω, mul_one,
        Real.norm_eq_abs, abs_of_pos hK]
    · rw [dispersion_eq_zero_iff hM hk.le, pgT_pgTinv hM, norm_smul, hθ, mul_one,
        Real.norm_eq_abs, abs_of_pos hK]
    · rw [pgTinv, pgTinv, ← pgAinv_sub, sub_sub_sub_cancel_right, ← smul_sub, hcov,
        pgAinv_pgA hM]

/-- The flow enlarges the Ewald ball: radius `2k/β ≥ 2k` is always covered. -/
theorem closedBall_subset_skewedEwald (hM : ‖M‖ < 1) (k : ℝ) :
    Metric.closedBall (0 : E3) (2 * (k / pgBeta M)) ⊆ skewedEwald k M := by
  have hb := pgBeta_pos hM
  intro q hq
  rw [mem_closedBall_zero_iff] at hq
  rw [skewedEwald, Set.mem_ofPred_eq]
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  nlinarith [sq_nonneg ⟪q, M⟫]

/-- The skewed Ewald region lies in the ball of radius `2k/β²`. -/
theorem skewedEwald_subset_closedBall (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 ≤ k) :
    skewedEwald k M ⊆ Metric.closedBall (0 : E3) (2 * (k / pgBeta M) / pgBeta M) := by
  have hb := pgBeta_pos hM
  have hb2 := pgBeta_sq hM
  intro q hq
  rw [skewedEwald, Set.mem_ofPred_eq] at hq
  rw [mem_closedBall_zero_iff, le_div_iff₀ hb]
  have hcs : ⟪q, M⟫ ^ 2 ≤ ‖q‖ ^ 2 * ‖M‖ ^ 2 := by
    rw [← mul_pow]
    have := abs_real_inner_le_norm q M
    calc ⟪q, M⟫ ^ 2 = |⟪q, M⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖q‖ * ‖M‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  have hsq : (‖q‖ * pgBeta M) ^ 2 ≤ (2 * (k / pgBeta M)) ^ 2 := by
    rw [mul_pow, hb2]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

theorem skewedEwald_zero_flow (k : ℝ) :
    skewedEwald k 0 = {q : E3 | ‖q‖ ^ 2 ≤ (2 * k) ^ 2} := by
  ext q
  simp [skewedEwald, pgBeta_zero]

end Geometry

section Born

variable {M : E3}

/-- At zero flow the datum is the main library's first-Born amplitude. -/
theorem convBornAmp_zero_flow (k : ℝ) (η : E3 → ℂ) (ω θ : E3) :
    convBornAmp η (k • ω) (k • θ) = bornAmplitude k η ω θ := by
  rw [convBornAmp, bornAmplitude, ← smul_sub, smul_smul,
    show (2 * Real.pi)⁻¹ * k = k / (2 * Real.pi) by ring]

theorem dispersion_zero_flow {k : ℝ} (hk : 0 ≤ k) {ω : E3} (hω : ‖ω‖ = 1) :
    dispersion k 0 (k • ω) = 0 := by
  rw [dispersion, inner_zero_left, norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_nonneg hk]
  ring

/-- **Recovery:** every Fourier sample `𝓕 η (q/2π)`, `q` in the skewed Ewald region, is a
first-Born datum for an explicit pair of propagating wavevectors. -/
theorem convBornAmp_recovers (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 < k) (η : E3 → ℂ) {q : E3}
    (hq : q ∈ skewedEwald k M) :
    ∃ ξo ξi : E3, dispersion k M ξo = 0 ∧ dispersion k M ξi = 0 ∧
      convBornAmp η ξo ξi = 𝓕 η ((2 * Real.pi)⁻¹ • q) := by
  obtain ⟨ξo, ξi, ho, hi, hq'⟩ := (mem_transfers_iff hM hk q).mpr hq
  exact ⟨ξo, ξi, ho, hi, by rw [convBornAmp, hq']⟩

/-- Equal data force equal Fourier transforms on the band region. -/
theorem fourier_eq_of_convBornAmp_eq (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 < k) {η₁ η₂ : E3 → ℂ}
    (hamp : ∀ ξo ξi : E3, dispersion k M ξo = 0 → dispersion k M ξi = 0 →
      convBornAmp η₁ ξo ξi = convBornAmp η₂ ξo ξi)
    {ζ : E3} (hζ : ζ ∈ bandRegion k M) : 𝓕 η₁ ζ = 𝓕 η₂ ζ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨ξo, ξi, ho, hi, hq⟩ := (mem_transfers_iff hM hk _).mpr hζ
  have h := hamp ξo ξi ho hi
  rwa [convBornAmp, convBornAmp, hq, smul_smul, inv_mul_cancel₀ hpi, one_smul] at h

/-- **Uniqueness (band-limited):** Schwartz contrasts whose spectra vanish off the band region
are determined by their first-Born data at one frequency `k`. -/
theorem eq_of_convBornAmp_eq_of_bandlimited (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 < k)
    {η₁ η₂ : 𝓢(E3, ℂ)}
    (hs₁ : ∀ ζ : E3, ζ ∉ bandRegion k M → 𝓕 (⇑η₁) ζ = 0)
    (hs₂ : ∀ ζ : E3, ζ ∉ bandRegion k M → 𝓕 (⇑η₂) ζ = 0)
    (hamp : ∀ ξo ξi : E3, dispersion k M ξo = 0 → dispersion k M ξi = 0 →
      convBornAmp (⇑η₁) ξo ξi = convBornAmp (⇑η₂) ξo ξi) :
    η₁ = η₂ := by
  have hF : (𝓕 η₁ : 𝓢(E3, ℂ)) = 𝓕 η₂ := by
    ext ζ
    change 𝓕 (⇑η₁) ζ = 𝓕 (⇑η₂) ζ
    by_cases hζ : ζ ∈ bandRegion k M
    · exact fourier_eq_of_convBornAmp_eq hM hk hamp hζ
    · rw [hs₁ ζ hζ, hs₂ ζ hζ]
  calc η₁ = 𝓕⁻ (𝓕 η₁) := (FourierTransform.fourierInv_fourier_eq η₁).symm
    _ = 𝓕⁻ (𝓕 η₂) := by rw [hF]
    _ = η₂ := FourierTransform.fourierInv_fourier_eq η₂

/-- **Uniqueness (multi-frequency, no band limit):** first-Born data at all frequencies
`k ≥ k₀` determine a Schwartz contrast. -/
theorem eq_of_convBornAmp_eq_highFreq (hM : ‖M‖ < 1) (k₀ : ℝ) {η₁ η₂ : 𝓢(E3, ℂ)}
    (hamp : ∀ k : ℝ, k₀ ≤ k → ∀ ξo ξi : E3, dispersion k M ξo = 0 → dispersion k M ξi = 0 →
      convBornAmp (⇑η₁) ξo ξi = convBornAmp (⇑η₂) ξo ξi) :
    η₁ = η₂ := by
  have hF : (𝓕 η₁ : 𝓢(E3, ℂ)) = 𝓕 η₂ := by
    ext ζ
    change 𝓕 (⇑η₁) ζ = 𝓕 (⇑η₂) ζ
    set k := max k₀ (Real.pi * ‖ζ‖ + 1) with hkdef
    have hk1 : Real.pi * ‖ζ‖ + 1 ≤ k := le_max_right _ _
    have hk : 0 < k := lt_of_lt_of_le (by positivity) hk1
    have hb := pgBeta_pos hM
    have hkb : k ≤ k / pgBeta M := le_div_self hk.le hb pgBeta_le_one
    have hζ : ζ ∈ bandRegion k M := by
      apply closedBall_subset_skewedEwald hM k
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos, norm_nonneg ζ]
    exact fourier_eq_of_convBornAmp_eq hM hk (hamp k (le_max_left _ _)) hζ
  calc η₁ = 𝓕⁻ (𝓕 η₁) := (FourierTransform.fourierInv_fourier_eq η₁).symm
    _ = 𝓕⁻ (𝓕 η₂) := by rw [hF]
    _ = η₂ := FourierTransform.fourierInv_fourier_eq η₂

/-- **Transfer stability:** `δ`-close data give `δ`-close Fourier samples on the band region. -/
theorem norm_fourier_sub_le_of_data (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 < k) {η₁ η₂ : E3 → ℂ}
    {δ : ℝ} (hδ : ∀ ξo ξi : E3, dispersion k M ξo = 0 → dispersion k M ξi = 0 →
      ‖convBornAmp η₁ ξo ξi - convBornAmp η₂ ξo ξi‖ ≤ δ)
    {ζ : E3} (hζ : ζ ∈ bandRegion k M) : ‖𝓕 η₁ ζ - 𝓕 η₂ ζ‖ ≤ δ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨ξo, ξi, ho, hi, hq⟩ := (mem_transfers_iff hM hk _).mpr hζ
  have h := hδ ξo ξi ho hi
  rwa [convBornAmp, convBornAmp, hq, smul_smul, inv_mul_cancel₀ hpi, one_smul] at h

theorem bandRegion_subset_closedBall (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 ≤ k) :
    bandRegion k M ⊆
      Metric.closedBall (0 : E3) (2 * (k / pgBeta M) / pgBeta M / (2 * Real.pi)) := by
  intro ζ hζ
  have h := skewedEwald_subset_closedBall hM hk hζ
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
  rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)]
  linarith

theorem volume_bandRegion_lt_top (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 ≤ k) :
    MeasureTheory.volume (bandRegion k M) < ⊤ :=
  (Metric.isBounded_closedBall.subset (bandRegion_subset_closedBall hM hk)).measure_lt_top

/-- **Sup-norm stability (band-limited):** if the data of two band-limited Schwartz contrasts
differ by at most `δ`, then `|η₁ x - η₂ x| ≤ δ · vol(bandRegion)` everywhere. -/
theorem norm_sub_le_of_data_bandlimited (hM : ‖M‖ < 1) {k : ℝ} (hk : 0 < k)
    {η₁ η₂ : 𝓢(E3, ℂ)}
    (hs₁ : ∀ ζ : E3, ζ ∉ bandRegion k M → 𝓕 (⇑η₁) ζ = 0)
    (hs₂ : ∀ ζ : E3, ζ ∉ bandRegion k M → 𝓕 (⇑η₂) ζ = 0)
    {δ : ℝ} (hδ : ∀ ξo ξi : E3, dispersion k M ξo = 0 → dispersion k M ξi = 0 →
      ‖convBornAmp (⇑η₁) ξo ξi - convBornAmp (⇑η₂) ξo ξi‖ ≤ δ) (x : E3) :
    ‖η₁ x - η₂ x‖ ≤ δ * MeasureTheory.volume.real (bandRegion k M) := by
  set g : 𝓢(E3, ℂ) := η₁ - η₂
  have hg : ∀ ζ, 𝓕 (⇑g) ζ = 𝓕 (⇑η₁) ζ - 𝓕 (⇑η₂) ζ := by
    intro ζ
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
    simp [g]
  have hx : η₁ x - η₂ x = 𝓕 (𝓕 (⇑g)) (-x) := by
    rw [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe,
      ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    simp [g]
  have hzero : ∀ ζ, ζ ∉ bandRegion k M → ‖𝓕 (⇑g) ζ‖ = 0 := by
    intro ζ hζ
    rw [hg, hs₁ ζ hζ, hs₂ ζ hζ, sub_self, norm_zero]
  rw [hx]
  calc ‖𝓕 (𝓕 (⇑g)) (-x)‖ ≤ ∫ ζ, ‖𝓕 (⇑g) ζ‖ := Real.norm_fourier_le_integral_norm _ _
    _ = ∫ ζ in bandRegion k M, ‖𝓕 (⇑g) ζ‖ :=
        (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ‖∫ ζ in bandRegion k M, ‖𝓕 (⇑g) ζ‖‖ := Real.le_norm_self _
    _ ≤ δ * MeasureTheory.volume.real (bandRegion k M) := by
        refine MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (volume_bandRegion_lt_top hM hk.le) fun ζ hζ => ?_
        rw [norm_norm, hg]
        exact norm_fourier_sub_le_of_data hM hk hδ hζ

end Born

section PDE

variable {M : E3}

/-! ### Sign pin: the `+ik` operator is the `-ik` operator for `-M`, or for `-k` -/

theorem convDPlus_eq_convD_neg_k (k : ℝ) (M : E3) (u : E3 → ℂ) (x : E3) :
    convDPlus k M u x = convD (-k) M u x := by
  rw [convDPlus, convD]
  push_cast
  ring

theorem convOpPlus_eq_convOp_neg_k (k : ℝ) (M : E3) (u : E3 → ℂ) (x : E3) :
    convOpPlus k M u x = convOp (-k) M u x := by
  have h : convDPlus k M u = convD (-k) M u := funext (convDPlus_eq_convD_neg_k k M u)
  rw [convOpPlus, convOp, h, convDPlus_eq_convD_neg_k]

theorem convDPlus_eq_neg_convD_neg (k : ℝ) (M : E3) (u : E3 → ℂ) (x : E3) :
    convDPlus k M u x = -convD k (-M) u x := by
  rw [convDPlus, convD, map_neg]
  ring

/-- The dispatch's `Δ - (ik + M·∇)²` is the `e^{-ikt}` convected operator of the reversed flow. -/
theorem convOpPlus_eq_convOp_neg (k : ℝ) (M : E3) (u : E3 → ℂ) (x : E3) :
    convOpPlus k M u x = convOp k (-M) u x := by
  have h : convDPlus k M u = -convD k (-M) u :=
    funext (convDPlus_eq_neg_convD_neg k M u)
  rw [convOpPlus, convOp, convDPlus_eq_neg_convD_neg, h]
  congr 1
  rw [convD, convD, fderiv_neg]
  simp only [neg_apply, Pi.neg_apply]
  ring

/-! ### Plane waves -/

theorem hasFDerivAt_planeWave (ξ x : E3) :
    HasFDerivAt (planeWave ξ)
      (planeWave ξ x • (I • (ofRealCLM.comp (innerSL ℝ ξ)))) x := by
  have h1 : HasFDerivAt (fun y : E3 => ((⟪ξ, y⟫ : ℝ) : ℂ)) (ofRealCLM.comp (innerSL ℝ ξ)) x :=
    (ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt
  exact (h1.const_mul I).cexp

theorem fderiv_planeWave_apply (ξ x v : E3) :
    fderiv ℝ (planeWave ξ) x v = I * (⟪ξ, v⟫ : ℂ) * planeWave ξ x := by
  rw [(hasFDerivAt_planeWave ξ x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ofRealCLM_apply, smul_eq_mul]
  ring

theorem fderiv_const_mul_planeWave (c : ℂ) (ξ x v : E3) :
    fderiv ℝ (fun y => c * planeWave ξ y) x v = c * (I * (⟪ξ, v⟫ : ℂ) * planeWave ξ x) := by
  rw [fderiv_const_mul (hasFDerivAt_planeWave ξ x).differentiableAt, smul_apply,
    fderiv_planeWave_apply, smul_eq_mul]

theorem convD_planeWave (k : ℝ) (M ξ : E3) :
    convD k M (planeWave ξ) = fun x => -(I * ((k : ℂ) - ⟪ξ, M⟫)) * planeWave ξ x := by
  funext x
  rw [convD, fderiv_planeWave_apply]
  ring

theorem convD_convD_planeWave (k : ℝ) (M ξ x : E3) :
    convD k M (convD k M (planeWave ξ)) x = -((k : ℂ) - ⟪ξ, M⟫) ^ 2 * planeWave ξ x := by
  rw [convD_planeWave, convD, fderiv_const_mul_planeWave]
  linear_combination (((k : ℂ) - ⟪ξ, M⟫) ^ 2 * planeWave ξ x) * I_sq

theorem sum_inner_single_sq (ξ : E3) :
    ∑ i : Fin 3, (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ : ℝ) ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.inner_single_right]

theorem lap_planeWave (ξ x : E3) :
    lap (planeWave ξ) x = -((‖ξ‖ ^ 2 : ℝ) : ℂ) * planeWave ξ x := by
  have h : ∀ i : Fin 3, (fun y => fderiv ℝ (planeWave ξ) y (EuclideanSpace.single i 1)) =
      fun y => (I * (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) * planeWave ξ y := by
    intro i
    funext y
    rw [fderiv_planeWave_apply]
  rw [lap, ← sum_inner_single_sq ξ]
  simp_rw [h, fderiv_const_mul_planeWave]
  push_cast
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ((⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ) ^ 2 * planeWave ξ x) * I_sq

/-- **Exact plane-wave action:** `convOp k M e_ξ = -(‖ξ‖² - (k - ⟪M, ξ⟫)²) e_ξ`. -/
theorem convOp_planeWave (k : ℝ) (M ξ x : E3) :
    convOp k M (planeWave ξ) x = -((dispersion k M ξ : ℝ) : ℂ) * planeWave ξ x := by
  rw [convOp, lap_planeWave, convD_convD_planeWave, dispersion, real_inner_comm M ξ]
  push_cast
  ring

theorem helmOp_planeWave (K : ℝ) (ζ x : E3) :
    helmOp K (planeWave ζ) x = -(((‖ζ‖ ^ 2 - K ^ 2 : ℝ)) : ℂ) * planeWave ζ x := by
  rw [helmOp, lap_planeWave]
  push_cast
  ring

theorem planeWave_ne_zero (ξ x : E3) : planeWave ξ x ≠ 0 := exp_ne_zero _

/-- A plane wave solves the free convected equation iff its dispersion symbol vanishes. -/
theorem convOp_planeWave_eq_zero_iff (k : ℝ) (M ξ : E3) :
    (∀ x, convOp k M (planeWave ξ) x = 0) ↔ dispersion k M ξ = 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [convOp_planeWave] at h0
    have := (mul_eq_zero.mp h0).resolve_right (planeWave_ne_zero ξ 0)
    exact_mod_cast neg_eq_zero.mp this
  · intro h x
    rw [convOp_planeWave, h]
    simp

/-- **Prandtl–Glauert + phase gauge, plane-wave level:** `e^{i⟪ξ,x⟫}` solves the free convected
Helmholtz equation iff `e^{i⟪pgT ξ, x⟫}` solves the ordinary Helmholtz equation at `k/β`. -/
theorem convOp_planeWave_eq_zero_iff_helmholtz (hM : ‖M‖ < 1) (k : ℝ) (ξ : E3) :
    (∀ x, convOp k M (planeWave ξ) x = 0) ↔
      ∀ x, helmOp (k / pgBeta M) (planeWave (pgT k M ξ)) x = 0 := by
  rw [convOp_planeWave_eq_zero_iff, dispersion_eq_pgT hM]
  constructor
  · intro h x
    rw [helmOp_planeWave, h]
    simp
  · intro h
    have h0 := h 0
    rw [helmOp_planeWave] at h0
    have := (mul_eq_zero.mp h0).resolve_right (planeWave_ne_zero _ 0)
    exact_mod_cast neg_eq_zero.mp this

/-- Homogeneous medium: `convOp k M e_ξ = -k² η₀ e_ξ` iff `‖ξ‖² - (k - ⟪M, ξ⟫)² = k² η₀`. -/
theorem convOp_planeWave_contrast_iff (k η₀ : ℝ) (M ξ : E3) :
    (∀ x, convOp k M (planeWave ξ) x = -((k : ℂ) ^ 2 * η₀) * planeWave ξ x) ↔
      dispersion k M ξ = k ^ 2 * η₀ := by
  constructor
  · intro h
    have h0 := h 0
    rw [convOp_planeWave] at h0
    have := mul_right_cancel₀ (planeWave_ne_zero ξ 0) h0
    have h2 : ((dispersion k M ξ : ℝ) : ℂ) = ((k ^ 2 * η₀ : ℝ) : ℂ) := by
      push_cast
      linear_combination -this
    exact_mod_cast h2
  · intro h x
    rw [convOp_planeWave, h]
    push_cast
    ring

/-! ### Time-domain derivation of the sign -/

theorem matDeriv_timeHarmonic (k : ℝ) (M : E3) {u : E3 → ℂ} (t : ℝ) {x : E3}
    (hu : DifferentiableAt ℝ u x) :
    matDeriv M (timeHarmonic k u) t x = exp (-(I * k * t)) * convD k M u x := by
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hg : HasDerivAt (fun s : ℝ => -(I * k * ((t : ℂ) + s))) (-(I * k)) 0 := by
    have h := ((hs.const_add (t : ℂ)).const_mul (I * (k : ℂ))).neg
    rw [mul_one] at h
    exact h
  have hline : HasDerivAt (fun s : ℝ => x + s • M) M 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const M).const_add x
  have hcomp : HasDerivAt (fun s : ℝ => u (x + s • M)) (fderiv ℝ u x M) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hu.hasFDerivAt hline (by simp)
  have hprod : HasDerivAt (fun s : ℝ => exp (-(I * k * ((t : ℂ) + s))) * u (x + s • M))
      (exp (-(I * k * ((t : ℂ) + (0 : ℝ)))) * (-(I * k)) * u (x + (0 : ℝ) • M) +
        exp (-(I * k * ((t : ℂ) + (0 : ℝ)))) * fderiv ℝ u x M) 0 :=
    hg.cexp.mul hcomp
  have hfun : (fun s : ℝ => timeHarmonic k u (t + s) (x + s • M)) =
      fun s : ℝ => exp (-(I * k * ((t : ℂ) + s))) * u (x + s • M) := by
    funext s
    simp [timeHarmonic]
  rw [matDeriv, hfun, hprod.deriv, convD]
  simp only [ofReal_zero, add_zero, zero_smul]
  ring

theorem differentiableAt_convD {k : ℝ} {u : E3 → ℂ} (hu : ContDiff ℝ 2 u) (x : E3) :
    DifferentiableAt ℝ (convD k M u) x := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact ((hd x).const_mul _).add ((hf x).clm_apply (differentiableAt_const M))

theorem matDeriv_matDeriv_timeHarmonic (k : ℝ) (M : E3) {u : E3 → ℂ} (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : E3) :
    matDeriv M (matDeriv M (timeHarmonic k u)) t x =
      exp (-(I * k * t)) * convD k M (convD k M u) x := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h1 : matDeriv M (timeHarmonic k u) = timeHarmonic k (convD k M u) := by
    funext t' x'
    rw [matDeriv_timeHarmonic k M t' (hd x')]
    rfl
  rw [h1, matDeriv_timeHarmonic k M t (differentiableAt_convD hu x)]

theorem lap_const_mul (c : ℂ) {u : E3 → ℂ} (hu : ContDiff ℝ 2 u) (x : E3) :
    lap (fun y => c * u y) x = c * lap u x := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [lap, lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y => fderiv ℝ (fun z => c * u z) y (EuclideanSpace.single i 1)) =
      fun y => c * fderiv ℝ u y (EuclideanSpace.single i 1) := by
    funext y
    rw [fderiv_const_mul (hd y), smul_apply, smul_eq_mul]
  rw [h, fderiv_const_mul ((hf x).clm_apply (differentiableAt_const _)),
    smul_apply, smul_eq_mul]

/-- **Sign pin (time domain):** for every `C²` amplitude `u`, the time-harmonic field
`e^{-ikt} u` satisfies `(∂ₜ + M·∇)² p - Δp = -e^{-ikt} · (Δu - (-ik + M·∇)² u)`. -/
theorem timeHarmonic_waveOp (k : ℝ) (M : E3) {u : E3 → ℂ} (hu : ContDiff ℝ 2 u) (t : ℝ)
    (x : E3) :
    waveOp M (timeHarmonic k u) t x = -(exp (-(I * k * t)) * convOp k M u x) := by
  rw [waveOp, matDeriv_matDeriv_timeHarmonic k M hu,
    show timeHarmonic k u t = fun y => exp (-(I * k * t)) * u y from rfl, lap_const_mul _ hu,
    convOp]
  ring

/-- `e^{-ikt} u` solves the convected wave equation iff `u` solves `convOp k M u = 0`. -/
theorem waveOp_timeHarmonic_eq_zero_iff (k : ℝ) (M : E3) {u : E3 → ℂ} (hu : ContDiff ℝ 2 u) :
    (∀ t x, waveOp M (timeHarmonic k u) t x = 0) ↔ ∀ x, convOp k M u x = 0 := by
  simp only [timeHarmonic_waveOp k M hu, neg_eq_zero, mul_eq_zero, exp_ne_zero, false_or]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- The dispatch's `+ik` operator is what `e^{+ikt} u` produces. -/
theorem timeHarmonic_neg_waveOp (k : ℝ) (M : E3) {u : E3 → ℂ} (hu : ContDiff ℝ 2 u) (t : ℝ)
    (x : E3) :
    waveOp M (timeHarmonic (-k) u) t x = -(exp (I * k * t) * convOpPlus k M u x) := by
  rw [timeHarmonic_waveOp (-k) M hu, convOpPlus_eq_convOp_neg_k]
  push_cast
  ring_nf

end PDE

/-- **Capstone (compressible-flow Doppler tomography, convected Helmholtz, first-Born model).**
For a subsonic flow `‖M‖ < 1` and `k > 0`: (1) `e^{-ikt} u` turns the convected wave operator
into `-e^{-ikt}·convOp k M u` (sign pin); (2) the dispatch's `+ik` operator is `convOp` for `-M`;
(3) the Prandtl–Glauert/phase-gauge symbol identity; (4) plane-wave equivalence with Helmholtz
at `k/β`; (5) the exact skewed Ewald transfer region; (6) band-limited uniqueness. -/
theorem compressibleFlowDopplerConvectedHelmholtz3D {M : E3} (hM : ‖M‖ < 1) {k : ℝ}
    (hk : 0 < k) :
    (∀ u : E3 → ℂ, ContDiff ℝ 2 u → ∀ t x,
      waveOp M (timeHarmonic k u) t x = -(exp (-(I * k * t)) * convOp k M u x)) ∧
    (∀ (u : E3 → ℂ) x, convOpPlus k M u x = convOp k (-M) u x) ∧
    (∀ ξ, dispersion k M ξ = ‖pgT k M ξ‖ ^ 2 - (k / pgBeta M) ^ 2) ∧
    (∀ ξ, (∀ x, convOp k M (planeWave ξ) x = 0) ↔
      ∀ x, helmOp (k / pgBeta M) (planeWave (pgT k M ξ)) x = 0) ∧
    (∀ q, (∃ ξo ξi : E3, dispersion k M ξo = 0 ∧ dispersion k M ξi = 0 ∧ ξo - ξi = q) ↔
      q ∈ skewedEwald k M) ∧
    (∀ η₁ η₂ : 𝓢(E3, ℂ), (∀ ζ, ζ ∉ bandRegion k M → 𝓕 (⇑η₁) ζ = 0) →
      (∀ ζ, ζ ∉ bandRegion k M → 𝓕 (⇑η₂) ζ = 0) →
      (∀ ξo ξi, dispersion k M ξo = 0 → dispersion k M ξi = 0 →
        convBornAmp (⇑η₁) ξo ξi = convBornAmp (⇑η₂) ξo ξi) → η₁ = η₂) :=
  ⟨fun _ hu t x => timeHarmonic_waveOp k M hu t x, convOpPlus_eq_convOp_neg k M,
    dispersion_eq_pgT hM k, convOp_planeWave_eq_zero_iff_helmholtz hM k,
    mem_transfers_iff hM hk,
    fun _ _ h₁ h₂ h => eq_of_convBornAmp_eq_of_bandlimited hM hk h₁ h₂ h⟩

end MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D
