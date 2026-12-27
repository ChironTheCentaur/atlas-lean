/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Limited-Angle Cone 3D Diffraction Tomography

Track D, rung D1. Incident directions are restricted to the cone aperture
`Θ_α = {θ ∈ S² : ⟨θ, e₃⟩ ≥ cos α}`.

In the Fourier convention of `farFieldAmplitude3D_eq_fourier` (`𝓕 f ξ = ∫ e^{-2πi⟨x,ξ⟩} f x dx`),
the far field for incidence `θ` and observation `ω` reads the source spectrum at
`(k / (2π)) • (ω - θ)`. So the limited-angle Ewald coverage is
`ewaldCoverage k Θ = {(k / (2π)) • (ω - θ) : ω ∈ S², θ ∈ Θ}` (the poster's `⋃ k (S² - θ)` in this
normalization), and the missing cone is its complement inside the Ewald ball
`closedBall 0 (|k| / π)`:
`missingConeMask k α = closedBall 0 (|k| / π) ∩ (ewaldCoverage k (coneAperture α))ᶜ`.

## Fidelity note on (a)

The complement of the coverage in all of `ℝ³` contains every `‖ξ‖ > |k| / π`. It is unbounded,
so it never lies in the FUP cube `[-h⁻¹, h⁻¹]³`, and it contains whole segments far from the
origin, so it is not line-porous at any scale: the poster's hypothesis taken literally can never
hold and the theorem would be vacuous. We therefore take the missing cone inside the Ewald ball,
as in the rest of this development (`superEwaldMask3D`, `twoViewBlindMask`), where the unobserved
mask `Y` of `helmholtz3DSystem` is bounded and everything outside it counts as observed.

## Main results

* (a) `limitedAngleCone_fup_noisy_recovery`: if `missingConeMask k α` is `ν`-line-porous at scales
  `(1, h⁻¹)` and `|k| / π ≤ h⁻¹`, the doubly-truncated Papoulis–Gerchberg + Inverse Born estimator
  obeys `‖η_{N,N}(ϕ_δ) - η‖ ≤ C_noise δ + C_geo q^N` (`q = max (C h^β) ρ < 1`), plus the
  optimal `O(δ)` schedule.
* `missingConeMask_eq_empty_of_cos_eq_neg_one`, `mem_missingConeMask_pole`,
  `missingConeMask_subset_closedBall_pole`, `limitedAngleCone_nearFull_witness`: the full aperture
  has no missing cone; for every `α` with `cos α > -1` the missing cone is nonempty; and when
  `1 + cos α ≤ π² / (128 k²)` it lies in a ball of radius `1/8`, hence is `1/4`-line-porous, so (a)
  applies with a genuinely nonempty missing cone.
* (b) `fourier_eq_zero_of_ewaldCoverage_cap`, `limitedAngleCone_born_uniqueness`: an integrable `f`
  vanishing outside `closedBall 0 R` whose Fourier transform vanishes on the Ewald coverage of any
  open cap of incidences is `0` a.e.; hence first-Born far-field data on any open cap determine
  `η ∈ SupportedL2 X hX` (`X ⊆ closedBall 0 R`). The coverage of an open cap has nonempty interior
  (`exists_isOpen_subset_ewaldCoverage`), and `ξ ↦ 𝓕 f ξ` is entire along every complex line
  (`differentiable_fourierLine`), so the identity theorem applies.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-! ### Section 1: cone aperture, Ewald coverage and missing cone -/

section Geometry

/-- The polar axis `e₃` of `ℝ³`. -/
def e3 : R3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem norm_e3 : ‖e3‖ = 1 := by simp [e3]

/-- Cone aperture `Θ_α = {θ ∈ S² : ⟨θ, e₃⟩ ≥ cos α}`. -/
def coneAperture (α : ℝ) : Set R3 :=
  {θ | ‖θ‖ = 1 ∧ Real.cos α ≤ ⟪θ, e3⟫}

/-- Ewald coverage `{(k / (2π)) • (ω - θ) : ω ∈ S², θ ∈ Θ}` of a set `Θ` of incidences. -/
def ewaldCoverage (k : ℝ) (Θ : Set R3) : Set R3 :=
  {ξ | ∃ ω θ : R3, ‖ω‖ = 1 ∧ θ ∈ Θ ∧ ξ = (k / (2 * Real.pi)) • (ω - θ)}

/-- Missing cone: the part of the Ewald ball `closedBall 0 (|k| / π)` not covered by `Θ_α`. -/
def missingConeMask (k α : ℝ) : Set R3 :=
  closedBall (0 : R3) (|k| / Real.pi) ∩ (ewaldCoverage k (coneAperture α))ᶜ

theorem isCompact_coneAperture (α : ℝ) : IsCompact (coneAperture α) := by
  have h : coneAperture α = sphere (0 : R3) 1 ∩ {θ | Real.cos α ≤ ⟪θ, e3⟫} := by
    ext θ; simp [coneAperture]
  rw [h]
  exact (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const (continuous_id.inner continuous_const))

theorem ewaldCoverage_eq_image (k : ℝ) (Θ : Set R3) :
    ewaldCoverage k Θ =
      (fun p : R3 × R3 => (k / (2 * Real.pi)) • (p.1 - p.2)) '' (sphere (0 : R3) 1 ×ˢ Θ) := by
  ext ξ
  simp only [ewaldCoverage, mem_ofPred_eq, mem_image, mem_prod, mem_sphere_zero_iff_norm,
    Prod.exists]
  constructor
  · rintro ⟨ω, θ, hω, hθ, rfl⟩; exact ⟨ω, θ, ⟨hω, hθ⟩, rfl⟩
  · rintro ⟨ω, θ, ⟨hω, hθ⟩, rfl⟩; exact ⟨ω, θ, hω, hθ, rfl⟩

theorem isCompact_ewaldCoverage (k : ℝ) {Θ : Set R3} (hΘ : IsCompact Θ) :
    IsCompact (ewaldCoverage k Θ) := by
  rw [ewaldCoverage_eq_image]
  exact ((isCompact_sphere _ _).prod hΘ).image (by fun_prop)

theorem measurableSet_missingConeMask (k α : ℝ) : MeasurableSet (missingConeMask k α) :=
  measurableSet_closedBall.inter
    (isCompact_ewaldCoverage k (isCompact_coneAperture α)).isClosed.measurableSet.compl

theorem missingConeMask_subset_closedBall (k α : ℝ) :
    missingConeMask k α ⊆ closedBall (0 : R3) (|k| / Real.pi) :=
  inter_subset_left

/-- A closed ball about `0` of radius `r ≤ h⁻¹` lies in the FUP cube `[-h⁻¹, h⁻¹]³`. -/
theorem closedBall_subset_cube {r h : ℝ} (hr : r ≤ h⁻¹) :
    closedBall (0 : R3) r ⊆ cube (-h⁻¹) h⁻¹ := by
  intro ζ hζ i _
  have hn : ‖ζ‖ ≤ r := by simpa using hζ
  have hi : |ζ i| ≤ ‖ζ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
  exact abs_le.mp (hi.trans (hn.trans hr))

theorem missingConeMask_subset_cube {k α h : ℝ} (hk : |k| / Real.pi ≤ h⁻¹) :
    missingConeMask k α ⊆ cube (-h⁻¹) h⁻¹ :=
  (missingConeMask_subset_closedBall k α).trans (closedBall_subset_cube hk)

/-- Every vector of `ℝ³` has a unit vector orthogonal to it. -/
theorem exists_unit_orthogonal (ζ : R3) : ∃ u : R3, ‖u‖ = 1 ∧ ⟪u, ζ⟫ = 0 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ζ)
  have hspan : Module.finrank ℝ (ℝ ∙ ζ) ≤ 1 := by
    simpa using finrank_span_le_card ({ζ} : Set R3)
  have hE : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hK : (ℝ ∙ ζ)ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hw : ⟪ζ, w⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hwK
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  · rw [real_inner_smul_left, real_inner_comm, hw, mul_zero]

/-- Unit-vector representation of a short vector: if `‖ζ‖ ≤ 2` and `u ⊥ ζ` is a unit vector, then
`ω = ζ/2 + s u` and `θ = -ζ/2 + s u` (`s = √(1 - ‖ζ‖²/4)`) are unit vectors with `ω - θ = ζ`. -/
theorem norm_half_add_sqrt_smul {ζ u : R3} (hζ : ‖ζ‖ ≤ 2) (hu : ‖u‖ = 1) (huζ : ⟪u, ζ⟫ = 0)
    (a : ℝ) (ha : a ^ 2 = 1 / 4) :
    ‖a • ζ + Real.sqrt (1 - ‖ζ‖ ^ 2 / 4) • u‖ = 1 := by
  have hs : Real.sqrt (1 - ‖ζ‖ ^ 2 / 4) ^ 2 = 1 - ‖ζ‖ ^ 2 / 4 := by
    apply Real.sq_sqrt
    nlinarith [norm_nonneg ζ]
  have hsq : ‖a • ζ + Real.sqrt (1 - ‖ζ‖ ^ 2 / 4) • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, huζ, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs, ha, hs]
    ring
  have h0 := norm_nonneg (a • ζ + Real.sqrt (1 - ‖ζ‖ ^ 2 / 4) • u)
  nlinarith [sq_nonneg (‖a • ζ + Real.sqrt (1 - ‖ζ‖ ^ 2 / 4) • u‖ - 1)]

theorem inner_e3_le_one {θ : R3} (hθ : ‖θ‖ = 1) : |⟪θ, e3⟫| ≤ 1 := by
  have := abs_real_inner_le_norm θ e3
  rwa [hθ, norm_e3, one_mul] at this

/-- **Short-vector coverage:** if `ξ = (k / (2π)) • ζ` with `‖ζ‖ ≤ 2`, and the unit vector
`u ⊥ ζ` gives `θ = -ζ/2 + s u ∈ Θ`, then `ξ` is covered. -/
theorem mem_ewaldCoverage_of_rep {k : ℝ} {Θ : Set R3} {ξ ζ u : R3}
    (hξζ : ξ = (k / (2 * Real.pi)) • ζ) (hζ : ‖ζ‖ ≤ 2) (hu : ‖u‖ = 1) (huζ : ⟪u, ζ⟫ = 0)
    (hθ : (-(1 / 2 : ℝ)) • ζ + Real.sqrt (1 - ‖ζ‖ ^ 2 / 4) • u ∈ Θ) :
    ξ ∈ ewaldCoverage k Θ := by
  refine ⟨(1 / 2 : ℝ) • ζ + Real.sqrt (1 - ‖ζ‖ ^ 2 / 4) • u,
    (-(1 / 2 : ℝ)) • ζ + Real.sqrt (1 - ‖ζ‖ ^ 2 / 4) • u,
    norm_half_add_sqrt_smul hζ hu huζ _ (by norm_num), hθ, ?_⟩
  rw [add_sub_add_right_eq_sub, ← sub_smul]
  norm_num
  exact hξζ

theorem smul_scaled {k : ℝ} (hk : k ≠ 0) (ξ : R3) :
    ξ = (k / (2 * Real.pi)) • (((2 * Real.pi) / k) • ξ) := by
  rw [smul_smul]
  have hpi := Real.pi_pos
  have : k / (2 * Real.pi) * (2 * Real.pi / k) = 1 := by field_simp
  rw [this, one_smul]

/-- Rescaling the Ewald ball to radius `2`: `‖ξ‖ ≤ |k| / π → ‖(2π / k) • ξ‖ ≤ 2`. -/
theorem norm_scaled_le_two {k : ℝ} (hk : k ≠ 0) {ξ : R3} (hξ : ‖ξ‖ ≤ |k| / Real.pi) :
    ‖((2 * Real.pi) / k) • ξ‖ ≤ 2 := by
  have hpi := Real.pi_pos
  have hkpos : 0 < |k| := abs_pos.mpr hk
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  calc 2 * Real.pi / |k| * ‖ξ‖ ≤ 2 * Real.pi / |k| * (|k| / Real.pi) := by gcongr
    _ = 2 := by field_simp

/-- The full aperture `cos α = -1` (i.e. `Θ_α = S²`) has **no** missing cone. -/
theorem missingConeMask_eq_empty_of_cos_eq_neg_one (k : ℝ) {α : ℝ} (hα : Real.cos α = -1) :
    missingConeMask k α = ∅ := by
  ext ξ
  simp only [missingConeMask, mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false,
    not_and, not_not, mem_closedBall, dist_zero_right]
  intro hξ
  have hmem : ∀ θ : R3, ‖θ‖ = 1 → θ ∈ coneAperture α := fun θ hθ =>
    ⟨hθ, by rw [hα]; exact (abs_le.mp (inner_e3_le_one hθ)).1⟩
  by_cases hk : k = 0
  · subst hk
    have : ξ = 0 := by simpa using hξ
    exact ⟨e3, e3, norm_e3, hmem e3 norm_e3, by simp [this]⟩
  · have hζ := norm_scaled_le_two hk hξ
    obtain ⟨u, hu, huζ⟩ := exists_unit_orthogonal (((2 * Real.pi) / k) • ξ)
    exact mem_ewaldCoverage_of_rep (smul_scaled hk ξ) hζ hu huζ
      (hmem _ (norm_half_add_sqrt_smul hζ hu huζ _ (by norm_num)))

/-- The north-pole frequency `(k / π) • e₃` on the boundary of the Ewald ball. -/
def pole (k : ℝ) : R3 := (k / Real.pi) • e3

/-- For every aperture with `cos α > -1` (`α ∈ (-π, π)` mod `2π`) and `k ≠ 0`, the missing cone
is **nonempty**: it contains the pole `(k / π) • e₃`, reachable only from `θ = -e₃`. -/
theorem mem_missingConeMask_pole {k α : ℝ} (hk : k ≠ 0) (hα : -1 < Real.cos α) :
    pole k ∈ missingConeMask k α := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, pole, norm_smul, norm_e3, mul_one, Real.norm_eq_abs,
      abs_div, abs_of_pos hpi]
  · rintro ⟨ω, θ, hω, ⟨hθ, hθα⟩, heq⟩
    have hc : k / (2 * Real.pi) ≠ 0 := div_ne_zero hk (by positivity)
    have h2 : (k / (2 * Real.pi)) • ((2 : ℝ) • e3) = pole k := by
      rw [pole, smul_smul]; congr 1; field_simp
    have hdiff : ω - θ = (2 : ℝ) • e3 := smul_right_injective R3 hc (h2.trans heq).symm
    have hωθ : ω = θ + (2 : ℝ) • e3 := by rw [← hdiff]; abel
    have hsq : ‖θ + (2 : ℝ) • e3‖ ^ 2 = 1 := by rw [← hωθ, hω, one_pow]
    rw [norm_add_sq_real, norm_smul, norm_e3, hθ, real_inner_smul_right] at hsq
    norm_num at hsq
    linarith

/-- Porosity on lines passes to subsets. -/
theorem porousOnLines_mono {ν a b : ℝ} {Y Y' : Set R3} (hYY : Y ⊆ Y')
    (hp : PorousOnLines ν a b Y') : PorousOnLines ν a b Y := fun R hR y₁ y₂ hd => by
  obtain ⟨x, hx, he⟩ := hp R hR y₁ y₂ hd
  exact ⟨x, hx, subset_empty_iff.mp ((inter_subset_inter_right _ hYY).trans he.subset)⟩

/-- **Near-full apertures:** if `1 + cos α ≤ π² / (128 k²)`, the missing cone lies in the ball of
radius `1/8` about the pole. (For `ξ` missing, every `θ = -ζ/2 + s u` with `u₃ ≥ 0` must fail the
cone test, forcing `⟨ζ, e₃⟩ > -2 cos α` with `ζ = (2π/k) ξ`, so `‖ζ - 2 e₃‖² ≤ 8 (1 + cos α)`.) -/
theorem missingConeMask_subset_closedBall_pole {k α : ℝ} (hk : k ≠ 0)
    (hα : 1 + Real.cos α ≤ Real.pi ^ 2 / (128 * k ^ 2)) :
    missingConeMask k α ⊆ closedBall (pole k) (1 / 8) := by
  have hpi := Real.pi_pos
  rintro ξ ⟨hξball, hξcov⟩
  have hξ : ‖ξ‖ ≤ |k| / Real.pi := by simpa using hξball
  have hζ : ‖((2 * Real.pi) / k) • ξ‖ ≤ 2 := norm_scaled_le_two hk hξ
  have hξζ := smul_scaled hk ξ
  generalize ((2 * Real.pi) / k) • ξ = ζ at hζ hξζ
  -- Step 1: `⟨ζ, e₃⟩ > -2 cos α`.
  have hζ3 : -2 * Real.cos α < ⟪ζ, e3⟫ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u₀, hu₀, hu₀ζ⟩ := exists_unit_orthogonal ζ
    obtain ⟨u, hu, huζ, hue⟩ : ∃ u : R3, ‖u‖ = 1 ∧ ⟪u, ζ⟫ = 0 ∧ 0 ≤ ⟪u, e3⟫ := by
      by_cases h0 : 0 ≤ ⟪u₀, e3⟫
      · exact ⟨u₀, hu₀, hu₀ζ, h0⟩
      · refine ⟨-u₀, by rw [norm_neg, hu₀], by rw [inner_neg_left, hu₀ζ, neg_zero], ?_⟩
        rw [inner_neg_left]; linarith
    apply hξcov
    refine mem_ewaldCoverage_of_rep hξζ hζ hu huζ ⟨norm_half_add_sqrt_smul hζ hu huζ _
      (by norm_num), ?_⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hs := Real.sqrt_nonneg (1 - ‖ζ‖ ^ 2 / 4)
    nlinarith [mul_nonneg hs hue]
  -- Step 2: `‖ζ - 2 e₃‖² ≤ 8 (1 + cos α)`.
  have hsq : ‖ζ - (2 : ℝ) • e3‖ ^ 2 ≤ 8 * (1 + Real.cos α) := by
    rw [norm_sub_sq_real, norm_smul, norm_e3, real_inner_smul_right]
    norm_num
    nlinarith [norm_nonneg ζ]
  -- Step 3: rescale back.
  have hξeq : ξ - pole k = (k / (2 * Real.pi)) • (ζ - (2 : ℝ) • e3) := by
    rw [smul_sub, ← hξζ, pole, smul_smul]
    congr 2
    field_simp
  rw [mem_closedBall, dist_eq_norm, hξeq, norm_smul, Real.norm_eq_abs]
  have hk2 : 0 < k ^ 2 := by positivity
  have hfin : (|k / (2 * Real.pi)| * ‖ζ - (2 : ℝ) • e3‖) ^ 2 ≤ (1 / 8) ^ 2 := by
    rw [mul_pow, sq_abs]
    calc (k / (2 * Real.pi)) ^ 2 * ‖ζ - (2 : ℝ) • e3‖ ^ 2
        ≤ (k / (2 * Real.pi)) ^ 2 * (8 * (Real.pi ^ 2 / (128 * k ^ 2))) := by
          gcongr; linarith
      _ = (1 / 8) ^ 2 := by field_simp; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp hfin

theorem porousOnLines_missingConeMask_nearFull {k α : ℝ} (hk : k ≠ 0)
    (hα : 1 + Real.cos α ≤ Real.pi ^ 2 / (128 * k ^ 2)) (h : ℝ) :
    PorousOnLines (1 / 4) 1 h⁻¹ (missingConeMask k α) :=
  porousOnLines_mono (missingConeMask_subset_closedBall_pole hk hα)
    (porousOnLines_closedBall zero_le_one (by norm_num) _)

/-- Near-full apertures exist strictly inside `(0, π)` for every `k ≠ 0`. -/
theorem exists_nearFull_aperture {k : ℝ} (hk : k ≠ 0) :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi ∧ -1 < Real.cos α ∧
      1 + Real.cos α ≤ Real.pi ^ 2 / (128 * k ^ 2) := by
  set ε := min 1 (Real.pi ^ 2 / (128 * k ^ 2))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  refine ⟨Real.arccos (-1 + ε), Real.arccos_pos.mpr (by linarith),
    Real.arccos_lt_pi.mpr (by linarith), ?_, ?_⟩ <;>
    rw [Real.cos_arccos (by linarith) (by linarith)]
  · linarith
  · linarith [min_le_right 1 (Real.pi ^ 2 / (128 * k ^ 2))]

end Geometry

/-! ### Section 2: (a) closed-form noisy recovery under a porous missing cone -/

section NoisyRecovery

/-- **`O(δ) + O(q^N)` law for the single-view 3D Helmholtz system.** With `‖P_X P_Y‖ ≤ a < 1`, the
estimator with `N` Papoulis–Gerchberg steps inside `N` Inverse Born terms satisfies
`‖η_{N,N}(ϕ_δ) - η‖ ≤ C_noise δ + C_geo (max a ρ)^N` for all `δ < δ₀`, `N ≥ N₀`. -/
theorem helmholtz3D_noisy_qN_law (k : ℝ) (θ : R3) {X Y : Set R3} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {a ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ a) (ha0 : 0 < a) (ha1 : a < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : SupportedL2 X hX}
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius ((1 - a)⁻¹)) :
    ∃ (δ₀ : ℝ) (N₀ : ℕ) (C_noise C_geo : ℝ), 0 < δ₀ ∧ 1 ≤ N₀ ∧ 0 ≤ C_noise ∧ 0 ≤ C_geo ∧
      ∀ (δ : ℝ) (N : ℕ) (ϕ : L2R 3), 0 ≤ δ → δ < δ₀ → N₀ ≤ N →
        ‖ϕ - (helmholtz3DSystem k θ hX hY hR hXsub).forwardMap η‖ ≤ δ →
        ‖invBornPartialSum (helmholtz3DSystem k θ hX hY hR hXsub)
            (papoulisGerchbergTruncCLM X Y hX hY N) ϕ N - η‖ ≤
          C_noise * δ + C_geo * max a ρ ^ N := by
  set S := helmholtz3DSystem k θ hX hY hR hXsub
  have hT := hnorm.trans_lt ha1
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  set κ := (1 - a)⁻¹ with hκdef
  have hκ : 0 ≤ κ := inv_nonneg.mpr h1a.le
  set K := papoulisGerchbergCLM X Y hX hY hT
  have hleft : ∀ x : SupportedL2 X hX, K (S.firstBorn x) = x := fun x => by
    change papoulisGerchbergCLM X Y hX hY hT
      (helmholtzMaskedMeasBilin k θ hX hY x (incidentPlaneWave k θ X)) = x
    rw [helmholtzMaskedMeasBilin_incidentPlaneWave]
    exact papoulisGerchbergCLM_leftInverse X Y hX hY hT x
  have hK : ‖K‖ ≤ κ := norm_papoulisGerchbergCLM_le X Y hX hY hnorm ha1
  have hKM : ∀ M, ‖papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ κ :=
    norm_papoulisGerchbergTruncCLM_le X Y hX hY hnorm ha1
  have hKerr : ∀ M, ‖papoulisGerchbergTruncCLM X Y hX hY M - K‖ ≤ κ * a ^ M := fun M => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
    rw [sub_apply, norm_sub_rev, ← sub_apply]
    have hsub : ‖K - papoulisGerchbergTruncCLM X Y hX hY M‖ ≤ κ * a ^ M :=
      (norm_papoulisGerchbergCLM_sub_trunc_le X Y hX hY hnorm ha1 M).trans
        (le_of_eq (by rw [hκdef]; ring))
    exact ((K - papoulisGerchbergTruncCLM X Y hX hY M).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right hsub (norm_nonneg ψ))
  have hG_le : ‖S.G‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_helmholtzMaskedMeasBilin_le_one k θ hX hY
  have hu_le : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hr_le : κ * ‖S.M‖ * ‖S.u₀‖ ≤ κ := by
    have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 := mul_le_mul hM_le hu_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc κ * ‖S.M‖ * ‖S.u₀‖ = κ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hMu hκ
      _ = κ := mul_one _
  have hη_sys : ‖S.G‖ * ‖η‖ < (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) := by
    calc ‖S.G‖ * ‖η‖
        ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)
      _ < (ρ / 4) * sharpDataRadius κ := hη
      _ ≤ (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) :=
          mul_le_mul_of_nonneg_left (sharpDataRadius_anti (by positivity) hr_le) (by positivity)
  obtain ⟨C_noise, C_PG, C_IBS, hCn, hCp, hCi, hlaw⟩ :=
    exists_uniform_doublyTruncated_error_law S hκ ha0.le hκ hρ0 hρ1 K
      (papoulisGerchbergTruncCLM X Y hX hY) hleft hK hKM hKerr hη_sys
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) :=
    ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBdef]; exact mul_pos (by positivity) (sharpDataRadius_pos (by positivity))
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ‖S.G‖ * κ * ‖S.forwardMap η‖ := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hB (by positivity : (0 : ℝ) < 2 * (D + 1)))
    ha1
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = B / (2 * (‖S.G‖ * κ + 1)) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by rw [hδ₀def]; exact div_pos hB (by positivity)
  refine ⟨δ₀, max 1 n, C_noise, C_PG + C_IBS, hδ₀, le_max_left _ _, hCn, by positivity,
    fun δ N ϕ hδ hδlt hN hϕ => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have haN : a ^ N ≤ a ^ n := pow_le_pow_of_le_one ha0.le ha1.le ((le_max_right _ _).trans hN)
  have hmargin : ‖S.G‖ * (κ * δ + κ * a ^ N * ‖S.forwardMap η‖) ≤ B := by
    have h1 : ‖S.G‖ * κ * δ ≤ B / 2 := by
      have : (‖S.G‖ * κ) * δ ≤ (‖S.G‖ * κ + 1) * δ₀ := by
        apply mul_le_mul (by linarith) hδlt.le hδ (by positivity)
      calc ‖S.G‖ * κ * δ ≤ (‖S.G‖ * κ + 1) * δ₀ := this
        _ = B / 2 := by rw [hδ₀def]; field_simp
    have h2 : D * a ^ N ≤ B / 2 := by
      calc D * a ^ N ≤ (D + 1) * a ^ n :=
            mul_le_mul (by linarith) haN (by positivity) (by positivity)
        _ ≤ (D + 1) * (B / (2 * (D + 1))) := mul_le_mul_of_nonneg_left hn.le (by positivity)
        _ = B / 2 := by field_simp
    have : ‖S.G‖ * (κ * δ + κ * a ^ N * ‖S.forwardMap η‖) = ‖S.G‖ * κ * δ + D * a ^ N := by
      rw [hDdef]; ring
    linarith
  have hbd := hlaw δ N N ϕ hδ hN1 hϕ (by rw [← hBdef]; exact hmargin)
  have hq1 : a ^ N ≤ max a ρ ^ N := pow_le_pow_left₀ ha0.le (le_max_left _ _) N
  have hq2 : ρ ^ (N + 1) ≤ max a ρ ^ N :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ N)).trans
      (pow_le_pow_left₀ hρ0.le (le_max_right _ _) N)
  calc ‖invBornPartialSum S (papoulisGerchbergTruncCLM X Y hX hY N) ϕ N - η‖
      ≤ C_noise * δ + C_PG * a ^ N + C_IBS * ρ ^ (N + 1) := hbd
    _ ≤ C_noise * δ + C_PG * max a ρ ^ N + C_IBS * max a ρ ^ N := by gcongr
    _ = C_noise * δ + (C_PG + C_IBS) * max a ρ ^ N := by ring

/-- The single-view limited-angle 3D Helmholtz system, with unobserved mask the missing cone. -/
def limitedAngleSystem (k α : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (hXcube : X ⊆ cube (-1) 1) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (L2R 3) :=
  helmholtz3DSystem k θ hX (measurableSet_missingConeMask k α)
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (cube_subset_closedBall_sqrt3 hXcube)

/-- The first-Born data of the limited-angle system is the source spectrum on the observed set
(the complement of the missing cone). -/
theorem limitedAngleSystem_firstBorn (k α : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (hXcube : X ⊆ cube (-1) 1) (η : SupportedL2 X hX) :
    (limitedAngleSystem k α θ hX hXcube).firstBorn η =
      spectralProj (missingConeMask k α)ᶜ (measurableSet_missingConeMask k α).compl
        (η : L2R 3) :=
  helmholtzMaskedMeasBilin_incidentPlaneWave k θ hX (measurableSet_missingConeMask k α) η

/-- **(a) Limited-angle cone closed-form noisy recovery.** For every porosity `ν > 0` there are
FUP constants `β, C, h₀` such that, whenever the missing cone is `ν`-line-porous at scales
`(1, h⁻¹)` with `h < h₀` and `|k| / π ≤ h⁻¹`, and `X ⊆ [-1,1]³` is `ν`-ball-porous at scale `h`,
the finite Papoulis–Gerchberg + Inverse Born estimator obeys the `O(δ) + O(q^N)` law with
`q = max (C h^β) ρ < 1`, and the logarithmic-depth schedule gives the optimal `O(δ)` rate. -/
theorem limitedAngleCone_fup_noisy_recovery (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (k α h : ℝ) (θ : R3) (X : Set R3) (hX : MeasurableSet X),
        h ∈ Ioo 0 h₀ → |k| / Real.pi ≤ h⁻¹ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        PorousOnLines ν 1 h⁻¹ (missingConeMask k α) →
        0 < C * h ^ β ∧ C * h ^ β < 1 ∧
        ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → ∀ η : SupportedL2 X hX,
          k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖η‖ <
            (ρ / 4) * sharpDataRadius ((1 - C * h ^ β)⁻¹) →
          (∃ (δ₀ : ℝ) (N₀ : ℕ) (C_noise C_geo : ℝ), 0 < δ₀ ∧ 1 ≤ N₀ ∧ 0 ≤ C_noise ∧
            0 ≤ C_geo ∧
            ∀ (δ : ℝ) (N : ℕ) (ϕ : L2R 3), 0 ≤ δ → δ < δ₀ → N₀ ≤ N →
              ‖ϕ - (limitedAngleSystem k α θ hX hXcube).forwardMap η‖ ≤ δ →
              ‖invBornPartialSum (limitedAngleSystem k α θ hX hXcube)
                  (papoulisGerchbergTruncCLM X (missingConeMask k α) hX
                    (measurableSet_missingConeMask k α) N) ϕ N - η‖ ≤
                C_noise * δ + C_geo * max (C * h ^ β) ρ ^ N) ∧
          (∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
            ∀ (δ : ℝ) (ϕ : L2R 3), 0 < δ → δ < δ₀ →
              ‖ϕ - (limitedAngleSystem k α θ hX hXcube).forwardMap η‖ ≤ δ →
              ‖invBornPartialSum (limitedAngleSystem k α θ hX hXcube)
                  (papoulisGerchbergTruncCLM X (missingConeMask k α) hX
                    (measurableSet_missingConeMask k α) (optimalTruncOrder (C * h ^ β) δ))
                  ϕ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun k α h θ X hX hh hkh hXcube hXpor hYpor => ?_⟩
  obtain ⟨hnorm, hCh_lt⟩ := hFUP h X (missingConeMask k α) hX
    (measurableSet_missingConeMask k α) hh hXcube hXpor (missingConeMask_subset_cube hkh) hYpor
  have hCh_pos : 0 < C * h ^ β := mul_pos hC (Real.rpow_pos_of_pos hh.1 β)
  refine ⟨hCh_pos, hCh_lt, fun {ρ} hρ0 hρ1 η hη => ⟨?_, ?_⟩⟩
  · exact helmholtz3D_noisy_qN_law k θ hX (measurableSet_missingConeMask k α)
      (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube)
      hnorm hCh_pos hCh_lt hρ0 hρ1 hη
  · exact helmholtz3D_doublyTruncated_noisy_optimal_rate k θ hX
      (measurableSet_missingConeMask k α) (Real.sqrt_pos.mpr (by norm_num))
      (cube_subset_closedBall_sqrt3 hXcube) hnorm hCh_pos hCh_lt hρ0 hρ1 hη

/-- **Non-vacuity of (a) with a genuinely missing cone.** For `k ≠ 0` there is an aperture
`α ∈ (0, π)` whose missing cone is nonempty, lies in `[-h⁻¹, h⁻¹]³` whenever `|k| / π ≤ h⁻¹`, and
is `1/4`-line-porous at every scale, so every hypothesis of `limitedAngleCone_fup_noisy_recovery`
(with `ν = 1/4`) on the missing cone holds. -/
theorem limitedAngleCone_nearFull_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi ∧ (missingConeMask k α).Nonempty ∧
      (∀ h : ℝ, |k| / Real.pi ≤ h⁻¹ → missingConeMask k α ⊆ cube (-h⁻¹) h⁻¹) ∧
      ∀ h : ℝ, PorousOnLines (1 / 4) 1 h⁻¹ (missingConeMask k α) := by
  obtain ⟨α, hα0, hαπ, hcos, hnear⟩ := exists_nearFull_aperture hk
  exact ⟨α, hα0, hαπ, ⟨pole k, mem_missingConeMask_pole hk hcos⟩,
    fun _ hkh => missingConeMask_subset_cube hkh,
    porousOnLines_missingConeMask_nearFull hk hnear⟩

end NoisyRecovery

/-! ### Section 3: (b) uniqueness from any open cap of incidences -/

section CapUniqueness

/-- `‖a • v + b • w‖² = a² + b²` for orthonormal `v, w`. -/
theorem norm_sq_orth_comb {v w : R3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (a b : ℝ) : ‖a • v + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hvw,
    hv, hw, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- **The Ewald coverage of an open cap has nonempty interior.** If `Θ` contains the relatively
open cap `{θ ∈ S² : ‖θ - θ₀‖ < r}` (`r > 0`) and `k ≠ 0`, then `ewaldCoverage k Θ` contains a
nonempty open subset of `ℝ³`. (Path `θ(s) = s v + √(1 - s²) θ₀` with `v ⊥ θ₀` and the
intermediate value theorem in `s` around `ζ₀ = v - θ₀`.) -/
theorem exists_isOpen_subset_ewaldCoverage {k : ℝ} (hk : k ≠ 0) {Θ : Set R3} {θ₀ : R3}
    (hθ₀ : ‖θ₀‖ = 1) {r : ℝ} (hr : 0 < r)
    (hcap : ∀ θ : R3, ‖θ‖ = 1 → ‖θ - θ₀‖ < r → θ ∈ Θ) :
    ∃ U : Set R3, IsOpen U ∧ U.Nonempty ∧ U ⊆ ewaldCoverage k Θ := by
  obtain ⟨v, hv, hvθ⟩ := exists_unit_orthogonal θ₀
  set lam := min (1 / 2) (r / 2) with hlamdef
  have hlam0 : 0 < lam := lt_min (by norm_num) (by linarith)
  have hlam1 : lam ≤ 1 / 2 := min_le_left _ _
  have hlamr : lam ≤ r / 2 := min_le_right _ _
  set path : ℝ → R3 := fun s => s • v + Real.sqrt (1 - s ^ 2) • θ₀ with hpath
  have hpc : Continuous path := by
    simp only [hpath]; fun_prop
  have hsq1 : ∀ s : ℝ, |s| ≤ 1 → Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := fun s hs =>
    Real.sq_sqrt (by nlinarith [abs_nonneg s, sq_abs s])
  have hunit : ∀ s : ℝ, |s| ≤ 1 → ‖path s‖ = 1 := fun s hs => by
    have h := norm_sq_orth_comb hv hθ₀ hvθ s (Real.sqrt (1 - s ^ 2))
    rw [hsq1 s hs] at h
    have h0 := norm_nonneg (path s)
    have : ‖path s‖ ^ 2 = 1 := by simp only [hpath]; rw [h]; ring
    nlinarith
  set ζ₀ : R3 := v - θ₀
  have hshift : ∀ (ζ : R3) (s : ℝ), ζ + path s = (ζ - ζ₀) + ((1 + s) • v +
      (Real.sqrt (1 - s ^ 2) - 1) • θ₀) := fun ζ s => by
    simp only [hpath, ζ₀, add_smul, sub_smul, one_smul]; abel
  have hnormζ₀ : ∀ s : ℝ, |s| ≤ 1 →
      ‖ζ₀ + path s‖ ^ 2 = (1 + s) ^ 2 + (Real.sqrt (1 - s ^ 2) - 1) ^ 2 := fun s _ => by
    rw [hshift, sub_self, zero_add, norm_sq_orth_comb hv hθ₀ hvθ]
  set V : Set R3 := {ζ | 1 < ‖ζ + path lam‖} ∩ {ζ | ‖ζ + path (-lam)‖ < 1}
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  have habs : |lam| ≤ 1 := by rw [abs_of_pos hlam0]; linarith
  have habs' : |-lam| ≤ 1 := by rw [abs_neg]; exact habs
  have hζ₀V : ζ₀ ∈ V := by
    refine ⟨?_, ?_⟩
    · have h := hnormζ₀ lam habs
      have h0 := norm_nonneg (ζ₀ + path lam)
      change 1 < ‖ζ₀ + path lam‖
      nlinarith [sq_nonneg (Real.sqrt (1 - lam ^ 2) - 1)]
    · have h := hnormζ₀ (-lam) habs'
      have h0 := norm_nonneg (ζ₀ + path (-lam))
      change ‖ζ₀ + path (-lam)‖ < 1
      have hs : 1 - lam < Real.sqrt (1 - (-lam) ^ 2) := by
        rw [Real.lt_sqrt (by linarith)]; nlinarith
      have hsq := hsq1 (-lam) habs'
      nlinarith
  -- every `ζ ∈ V` is `ω - θ` with `θ` in the cap
  have hVcov : ∀ ζ ∈ V, ∃ ω θ : R3, ‖ω‖ = 1 ∧ θ ∈ Θ ∧ ζ = ω - θ := by
    rintro ζ ⟨hζ1, hζ2⟩
    have hg : ContinuousOn (fun s => ‖ζ + path s‖) (Icc (-lam) lam) := by fun_prop
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (by linarith) hg
      ⟨(le_of_lt hζ2 : ‖ζ + path (-lam)‖ ≤ 1), (le_of_lt hζ1 : 1 ≤ ‖ζ + path lam‖)⟩
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨ζ + path s, path s, hgs, hcap _ (hunit s hs1) ?_, by abel⟩
    have hd : path s - θ₀ = s • v + (Real.sqrt (1 - s ^ 2) - 1) • θ₀ := by
      simp only [hpath, sub_smul, one_smul]; abel
    have hsq : ‖path s - θ₀‖ ^ 2 ≤ 2 * s ^ 2 := by
      rw [hd, norm_sq_orth_comb hv hθ₀ hvθ, sub_sq, hsq1 s hs1]
      have hle : 1 - s ^ 2 ≤ Real.sqrt (1 - s ^ 2) := by
        have h01 : 0 ≤ 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
        have h11 : 1 - s ^ 2 ≤ 1 := by nlinarith
        calc 1 - s ^ 2 = Real.sqrt ((1 - s ^ 2) ^ 2) := (Real.sqrt_sq h01).symm
          _ ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith
    have hs2 : s ^ 2 ≤ lam ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s)
        (abs_le.mpr ⟨hs.1, hs.2⟩) 2
    have h0 := norm_nonneg (path s - θ₀)
    nlinarith
  have hc : k / (2 * Real.pi) ≠ 0 := div_ne_zero hk (by positivity)
  refine ⟨(k / (2 * Real.pi)) • V, hVopen.smul₀ hc, ⟨_, smul_mem_smul_set hζ₀V⟩, ?_⟩
  rintro ξ ⟨ζ, hζ, rfl⟩
  obtain ⟨ω, θ, hω, hθ, rfl⟩ := hVcov ζ hζ
  exact ⟨ω, θ, hω, hθ, rfl⟩

/-- Complexified Fourier transform along the line `ξ₀ + z v`:
`fourierLine f ξ₀ v z = ∫ exp(-2πi (⟨x, ξ₀⟩ + z ⟨x, v⟩)) f(x) dx`. -/
def fourierLine (f : R3 → ℂ) (ξ₀ v : R3) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ((⟪x, ξ₀⟫ : ℂ) + z * (⟪x, v⟫ : ℂ))) * f x

theorem norm_cexp_line (a b : ℝ) (z : ℂ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I) * ((a : ℂ) + z * (b : ℂ)))‖ =
      Real.exp (2 * Real.pi * z.im * b) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem fourierLine_ofReal (f : R3 → ℂ) (ξ₀ v : R3) (t : ℝ) :
    fourierLine f ξ₀ v t = 𝓕 f (ξ₀ + t • v) := by
  rw [fourierLine, Real.fourier_eq']
  congr 1; ext x
  rw [smul_eq_mul, inner_add_right, real_inner_smul_right]
  congr 2
  push_cast
  ring

/-- **The Fourier transform of a compactly supported integrable function is entire along every
complex line** (differentiation under the integral sign). -/
theorem differentiable_fourierLine {f : R3 → ℂ} (hf : Integrable f) {R : ℝ}
    (hsupp : ∀ x : R3, R < ‖x‖ → f x = 0) (ξ₀ v : R3) :
    Differentiable ℂ (fourierLine f ξ₀ v) := by
  intro z₀
  set E : ℝ := Real.exp (2 * Real.pi * (|z₀.im| + 1) * (|R| * ‖v‖))
  set F : ℂ → R3 → ℂ := fun z x =>
    Complex.exp (-(2 * Real.pi * Complex.I) * ((⟪x, ξ₀⟫ : ℂ) + z * (⟪x, v⟫ : ℂ))) * f x
  set F' : ℂ → R3 → ℂ := fun z x => (-(2 * Real.pi * Complex.I) * (⟪x, v⟫ : ℂ)) * F z x
  have hin : ∀ x : R3, f x ≠ 0 → |⟪x, v⟫| ≤ |R| * ‖v‖ := fun x hx => by
    have hxR : ‖x‖ ≤ R := by by_contra h; exact hx (hsupp x (lt_of_not_ge h))
    calc |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
      _ ≤ |R| * ‖v‖ := by gcongr; exact hxR.trans (le_abs_self R)
  have hFbd : ∀ z ∈ ball z₀ 1, ∀ x, ‖F z x‖ ≤ E * ‖f x‖ := fun z hz x => by
    by_cases hx : f x = 0
    · simp [F, hx]
    simp only [F, norm_mul, norm_cexp_line, E]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.exp_le_exp]
    have hzi : |z.im| ≤ |z₀.im| + 1 := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      have h2 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      have := abs_sub_abs_le_abs_sub z.im z₀.im
      linarith
    calc 2 * Real.pi * z.im * ⟪x, v⟫ ≤ 2 * Real.pi * (|z.im| * |⟪x, v⟫|) := by
          have h1 : z.im * ⟪x, v⟫ ≤ |z.im| * |⟪x, v⟫| := by
            rw [← abs_mul]; exact le_abs_self _
          have := Real.pi_pos
          nlinarith
      _ ≤ 2 * Real.pi * ((|z₀.im| + 1) * (|R| * ‖v‖)) := by
          gcongr; exact hin x hx
      _ = 2 * Real.pi * (|z₀.im| + 1) * (|R| * ‖v‖) := by ring
  have hmeas : ∀ z, AEStronglyMeasurable (F z) volume := fun z =>
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  have hFint : Integrable (F z₀) volume :=
    Integrable.mono' (hf.norm.const_mul E) (hmeas z₀)
      (Eventually.of_forall (hFbd z₀ (mem_ball_self one_pos)))
  set bound : R3 → ℝ := fun x => (2 * Real.pi * (|R| * ‖v‖)) * (E * ‖f x‖)
  have hbound : ∀ᵐ x ∂(volume : Measure R3), ∀ z ∈ ball z₀ 1, ‖F' z x‖ ≤ bound x :=
    Eventually.of_forall fun x z hz => by
      by_cases hx : f x = 0
      · simp [F', F, bound, hx]
      simp only [F', bound, norm_mul]
      gcongr
      · rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact hin x hx
      · have := hFbd z hz x; simpa [F, norm_mul] using this
  have hderiv : ∀ᵐ x ∂(volume : Measure R3), ∀ z ∈ ball z₀ 1,
      HasDerivAt (fun w => F w x) (F' z x) z := Eventually.of_forall fun x z _ => by
    have h1 : HasDerivAt (fun w : ℂ => -(2 * Real.pi * Complex.I) *
        ((⟪x, ξ₀⟫ : ℂ) + w * (⟪x, v⟫ : ℂ))) (-(2 * Real.pi * Complex.I) * (⟪x, v⟫ : ℂ)) z := by
      have := ((hasDerivAt_id z).mul_const (⟪x, v⟫ : ℂ)).const_add (⟪x, ξ₀⟫ : ℂ)
        |>.const_mul (-(2 * Real.pi * Complex.I))
      simpa using this
    have h2 := h1.cexp.mul_const (f x)
    convert h2 using 1
    simp only [F', F]; ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall hmeas) hFint
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul (hmeas z₀)) hbound
    ((hf.norm.const_mul E).const_mul _) hderiv
  exact key.2.differentiableAt

/-- **Identity theorem for the Fourier transform:** if a compactly supported integrable `f` has
`𝓕 f` vanishing on a nonempty open set, then `𝓕 f ≡ 0`. -/
theorem fourier_eq_zero_of_eq_zero_on_open {f : R3 → ℂ} (hf : Integrable f) {R : ℝ}
    (hsupp : ∀ x : R3, R < ‖x‖ → f x = 0) {U : Set R3} (hU : IsOpen U) (hUne : U.Nonempty)
    (hzero : ∀ ξ ∈ U, 𝓕 f ξ = 0) (ξ : R3) : 𝓕 f ξ = 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := hUne
  set v := ξ - ξ₀
  set g := fourierLine f ξ₀ v
  have hg : AnalyticOnNhd ℂ g univ := fun z _ =>
    (differentiable_fourierLine hf hsupp ξ₀ v).analyticAt z
  have hreal : ∀ᶠ t : ℝ in 𝓝 0, g t = 0 := by
    have hcont : Continuous fun t : ℝ => ξ₀ + t • v := by fun_prop
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, ξ₀ + t • v ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hξ₀)
    filter_upwards [hmem] with t ht
    change fourierLine f ξ₀ v t = 0
    rw [fourierLine_ofReal]; exact hzero _ ht
  have hev : g =ᶠ[𝓝 0] 0 := by
    rcases (hg 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have hmap : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
        Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
          (fun t ht => by simpa using ht)
      have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, g t ≠ 0 := hmap.eventually h
      have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, g t = 0 := nhdsWithin_le_nhds hreal
      exact (h1.and h2).exists.elim fun t ht => ht.1 ht.2
  have heq := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ 0) hev (mem_univ 1)
  have h1 := fourierLine_ofReal f ξ₀ v 1
  simp only [Complex.ofReal_one, one_smul, v, add_sub_cancel] at h1
  rw [← h1]; exact heq

/-- **Fourier injectivity on `L¹`:** `𝓕 f ≡ 0` forces `f = 0` a.e. -/
theorem ae_eq_zero_of_fourier_eq_zero {f : R3 → ℂ} (hf : Integrable f)
    (h : ∀ ξ, 𝓕 f ξ = 0) : f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun g hg hgc => ?_
  set gc : R3 → ℂ := fun x => (g x : ℂ)
  have hgc' : HasCompactSupport gc := hgc.comp_left Complex.ofReal_zero
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gc := Complex.ofRealCLM.contDiff.comp hg
  set s := hgc'.toSchwartzMap hgs
  set ψ := 𝓕⁻ s
  have hψ : 𝓕 (ψ : R3 → ℂ) = gc := by
    have h1 : 𝓕 ψ = s := FourierTransform.fourier_fourierInv_eq s
    have h2 := SchwartzMap.fourier_coe ψ
    rw [h1] at h2
    rw [← h2]; rfl
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume)
    (ν := volume) (L := innerₗ R3) (e := Real.fourierChar) Real.continuous_fourierChar
    continuous_inner hf ψ.integrable
  rw [flip_innerₗ] at hflip
  have hlhs : ∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ R3) f ξ • ψ ξ
      = 0 := by
    have : ∀ ξ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ R3) f ξ = 0 := h
    simp [this]
  have hrhs : ∫ x, f x • VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ R3) ψ x =
      ∫ x, g x • f x := by
    congr 1; ext x
    have : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ R3) ψ x = gc x := by
      rw [← hψ]; rfl
    rw [this, smul_eq_mul, Complex.real_smul, mul_comm]
  rw [← hrhs, ← hflip, hlhs]

/-- **(b) Uniqueness from any open cap.** Let `f` be integrable with `f = 0` outside
`closedBall 0 R`, `k ≠ 0`, and let `Θ` contain an open cap of `S²`. If `𝓕 f` vanishes on the Ewald
coverage of `Θ`, i.e. `𝓕 f ((k / (2π)) • (ω - θ)) = 0` for all `ω ∈ S²`, `θ ∈ Θ`, then
`f = 0` a.e. -/
theorem fourier_eq_zero_of_ewaldCoverage_cap {f : R3 → ℂ} (hf : Integrable f) {R : ℝ}
    (hsupp : ∀ x : R3, R < ‖x‖ → f x = 0) {k : ℝ} (hk : k ≠ 0) {Θ : Set R3} {θ₀ : R3}
    (hθ₀ : ‖θ₀‖ = 1) {r : ℝ} (hr : 0 < r)
    (hcap : ∀ θ : R3, ‖θ‖ = 1 → ‖θ - θ₀‖ < r → θ ∈ Θ)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → θ ∈ Θ → 𝓕 f ((k / (2 * Real.pi)) • (ω - θ)) = 0) :
    f =ᵐ[volume] 0 := by
  obtain ⟨U, hU, hUne, hUsub⟩ := exists_isOpen_subset_ewaldCoverage hk hθ₀ hr hcap
  refine ae_eq_zero_of_fourier_eq_zero hf
    (fourier_eq_zero_of_eq_zero_on_open hf hsupp hU hUne fun ξ hξ => ?_)
  obtain ⟨ω, θ, hω, hθ, rfl⟩ := hUsub hξ
  exact hdata ω θ hω hθ

/-- Every cone aperture with `0 < α ≤ π` contains the open cap about `e₃` of radius
`√(2 - 2 cos α)`. -/
theorem coneAperture_contains_cap {α : ℝ} (hα0 : 0 < α) (hαπ : α ≤ Real.pi) :
    0 < Real.sqrt (2 - 2 * Real.cos α) ∧
      ∀ θ : R3, ‖θ‖ = 1 → ‖θ - e3‖ < Real.sqrt (2 - 2 * Real.cos α) → θ ∈ coneAperture α := by
  have hcos : Real.cos α < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ hα0
    simpa using this
  refine ⟨Real.sqrt_pos.mpr (by linarith), fun θ hθ hd => ⟨hθ, ?_⟩⟩
  have hd2 : ‖θ - e3‖ ^ 2 < 2 - 2 * Real.cos α := by
    have h0 := norm_nonneg (θ - e3)
    calc ‖θ - e3‖ ^ 2 < Real.sqrt (2 - 2 * Real.cos α) ^ 2 := by gcongr
      _ = 2 - 2 * Real.cos α := Real.sq_sqrt (by linarith)
  rw [norm_sub_sq_real, hθ, norm_e3] at hd2
  linarith

/-- The first-Born demodulated source of an incident plane wave is the contrast itself:
`scatteredSourceFun k θ η u₀ = 1_X η` a.e. -/
theorem scatteredSourceFun_incidentPlaneWave_ae (k : ℝ) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) (η : SupportedL2 X hX) :
    scatteredSourceFun k θ η (incidentPlaneWave k θ X) =ᵐ[volume]
      X.indicator fun x => (η : L2R 3) x := by
  have h := (ae_restrict_iff' hX).mp (incidentPlaneWave_coeFn k θ X)
  filter_upwards [h] with x hx
  by_cases hxX : x ∈ X
  · simp only [scatteredSourceFun, indicator_of_mem hxX, hx hxX, planeWaveFun]
    rw [mul_assoc, ← Complex.exp_add]
    have : Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ) + Complex.I * ((-k : ℝ) : ℂ) * (⟪x, θ⟫ : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  · simp [scatteredSourceFun, indicator_of_notMem hxX]

theorem integrable_indicator_supportedL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    Integrable (X.indicator fun x => (η : L2R 3) x) volume := by
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset hXsub measure_closedBall_lt_top.ne)
  exact (integrable_indicator_iff hX).mpr
    (((Lp.memLp (η : L2R 3)).restrict X).integrable (by norm_num))

/-- **(b) for scatterers: first-Born limited-angle far-field data on any open cap determine the
contrast.** If `X ⊆ closedBall 0 R`, `k ≠ 0`, `Θ` contains an open cap of `S²`, and the Born far
fields `farFieldAmplitude3D k ηᵢ (incidentPlaneWave k θ X) ω` of `η₁, η₂ ∈ SupportedL2 X hX`
agree for all `ω ∈ S²`, `θ ∈ Θ`, then `η₁ = η₂`. -/
theorem limitedAngleCone_born_uniqueness {k : ℝ} (hk : k ≠ 0) {Θ : Set R3} {θ₀ : R3}
    (hθ₀ : ‖θ₀‖ = 1) {r : ℝ} (hr : 0 < r)
    (hcap : ∀ θ : R3, ‖θ‖ = 1 → ‖θ - θ₀‖ < r → θ ∈ Θ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → θ ∈ Θ →
      farFieldAmplitude3D k η₁ (incidentPlaneWave k θ X) ω =
        farFieldAmplitude3D k η₂ (incidentPlaneWave k θ X) ω) :
    η₁ = η₂ := by
  set g₁ : R3 → ℂ := X.indicator fun x => (η₁ : L2R 3) x
  set g₂ : R3 → ℂ := X.indicator fun x => (η₂ : L2R 3) x
  have hg₁ := integrable_indicator_supportedL2 hX hXsub η₁
  have hg₂ := integrable_indicator_supportedL2 hX hXsub η₂
  have hfour : ∀ (θ : R3) (η : SupportedL2 X hX) (ξ : R3),
      𝓕 (scatteredSourceFun k θ η (incidentPlaneWave k θ X)) ξ =
        𝓕 (X.indicator fun x => (η : L2R 3) x) ξ := fun θ η ξ =>
    Real.fourier_congr_ae (scatteredSourceFun_incidentPlaneWave_ae k θ hX η) ξ
  have hsub : ∀ ξ, 𝓕 (g₁ - g₂) ξ = 𝓕 g₁ ξ - 𝓕 g₂ ξ := fun ξ => by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
      ← integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hg₁)
        ((Real.fourierIntegral_convergent_iff ξ).2 hg₂)]
    congr 1; ext x; simp only [Pi.sub_apply, smul_sub]; rfl
  have hck : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    have hpi := Real.pi_pos
    exact_mod_cast (by positivity : (0 : ℝ) < k ^ 2 / (4 * Real.pi)).ne'
  have hsuppd : ∀ x : R3, R < ‖x‖ → (g₁ - g₂) x = 0 := fun x hx => by
    have hxX : x ∉ X := fun hm => by
      have := hXsub hm; rw [mem_closedBall, dist_zero_right] at this; linarith
    simp [g₁, g₂, indicator_of_notMem hxX]
  have hz := fourier_eq_zero_of_ewaldCoverage_cap (hg₁.sub hg₂) hsuppd hk hθ₀ hr hcap
    fun ω θ hω hθ => by
      have h := hdata ω θ hω hθ
      rw [farFieldAmplitude3D_eq_fourier k θ, farFieldAmplitude3D_eq_fourier k θ, hfour, hfour]
        at h
      rw [hsub, sub_eq_zero]
      exact mul_left_cancel₀ hck h
  have hae : (η₁ : L2R 3) =ᵐ[volume] (η₂ : L2R 3) := by
    have e₁ : ((η₁ : L2R 3) : R3 → ℂ) =ᵐ[volume] g₁ := by
      have := spatialProj_coeFn X hX (η₁ : L2R 3)
      rw [spatialProj_apply_of_mem_supportedL2] at this; exact this
    have e₂ : ((η₂ : L2R 3) : R3 → ℂ) =ᵐ[volume] g₂ := by
      have := spatialProj_coeFn X hX (η₂ : L2R 3)
      rw [spatialProj_apply_of_mem_supportedL2] at this; exact this
    filter_upwards [e₁, e₂, hz] with x h1 h2 h3
    rw [h1, h2]; simpa [sub_eq_zero] using h3
  exact Subtype.ext (Lp.ext hae)

/-- **(b) for the cone aperture:** for every `0 < α ≤ π`, first-Born far-field data from the
incidence cone `Θ_α` determine every `L²` contrast supported in a bounded `X`. -/
theorem limitedAngleCone_aperture_born_uniqueness {k α : ℝ} (hk : k ≠ 0) (hα0 : 0 < α)
    (hαπ : α ≤ Real.pi) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → θ ∈ coneAperture α →
      farFieldAmplitude3D k η₁ (incidentPlaneWave k θ X) ω =
        farFieldAmplitude3D k η₂ (incidentPlaneWave k θ X) ω) :
    η₁ = η₂ := by
  obtain ⟨hr, hcap⟩ := coneAperture_contains_cap hα0 hαπ
  exact limitedAngleCone_born_uniqueness hk norm_e3 hr hcap hX hXsub η₁ η₂ hdata

end CapUniqueness

end MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D
