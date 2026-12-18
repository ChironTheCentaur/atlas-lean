/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
# Ewald-Sphere Coverage Geometry in `ℝ³`: Full Union, Axis Obstruction, One-Axis Horn Tori,
and the Failure of Two-Axis Coverage

For a wavenumber `k` and a unit incident direction `θ`, the first-Born data of a 3D diffraction
experiment sample the Fourier transform of the contrast on the **Ewald sphere**
`EwaldSphere3D k θ = {ξ | ‖ξ + k • θ‖ = |k|}` (the sphere of radius `|k|` through the origin,
centred at `-k • θ`). This file records exactly which frequencies a set of incident directions
reaches.

## Main results

* `mem_ewaldSphere3D_iff`, `mem_ewaldSphere3D_iff_exists`: the sphere as `ξ = k • (ω - θ)`.
* `ewaldCoverage3D_sphere`: the union of the Ewald spheres over **all** unit `θ` is exactly
  `closedBall 0 (2 * |k|)` (every `k`, including `k = 0`); the covering direction is taken from
  the incumbent `InverseBornSeries.ewald_ball_coverage`, which is not re-proved.
* `smul_axis_not_mem_ewaldCoverage3D`, `equatorial_axis_obstruction`: when every incident
  direction is orthogonal to a unit axis `a` (rotation of the sample about `a`), no nonzero point
  `t • a` of the axis is reached: `‖t • a + k • θ‖² = t² + k² > k²`.
* `ewaldCoverage3D_tiltDirections`: the **exact** region reached by rotation about a unit axis
  `a` (incident directions `θ ⊥ a`, `k > 0`) is the horn torus
  `‖ξ‖² ≤ 2k √(‖ξ‖² - ⟪ξ, a⟫²)`; coordinate forms `ewaldCoverage3D_equatorial` (axis `e₂`,
  `θ 2 = 0`) and `ewaldCoverage3D_xAxis` (axis `e₀`, `θ 0 = 0`).
* `twoAxisCoverage3D_eq`: the exact union region of the two orthogonal rotation axes.
* **The two-orthogonal-axis "complete coverage" claim is false.** `diagonal_not_mem_twoAxis`:
  every `(t, 0, t)` with `k < t` and `t² ≤ 2k²` lies in the Ewald ball but on neither tilt
  torus; `twoAxisWitness_mem_ball` / `twoAxisWitness_not_mem_twoAxisCoverage3D` specialise to
  `ξ = (13k/10, 0, 13k/10)`, and `twoAxisCoverage3D_ne_closedBall`,
  `twoAxisCoverage3D_ssubset_closedBall` state the failure for every `k > 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D

open Metric Set
open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The Ewald sphere of wavenumber `k` and incident direction `θ`:
`{ξ | ‖ξ + k • θ‖ = |k|}`. -/
def EwaldSphere3D (k : ℝ) (θ : R3) : Set R3 :=
  {ξ | ‖ξ + k • θ‖ = |k|}

/-- The frequencies reached by the Ewald spheres of all incident directions in `Θ`. -/
def ewaldCoverage3D (k : ℝ) (Θ : Set R3) : Set R3 :=
  ⋃ θ ∈ Θ, EwaldSphere3D k θ

/-- Incident directions available when the sample is rotated about the axis `a`: unit vectors
orthogonal to `a`. -/
def tiltDirections (a : R3) : Set R3 :=
  {θ | ‖θ‖ = 1 ∧ ⟪θ, a⟫ = 0}

/-- The horn-torus region `‖ξ‖² ≤ 2k √(‖ξ‖² - ⟪ξ, a⟫²)` for the rotation axis `a`. -/
def axisCoveredRegion (k : ℝ) (a : R3) : Set R3 :=
  {ξ | ‖ξ‖ ^ 2 ≤ 2 * k * Real.sqrt (‖ξ‖ ^ 2 - ⟪ξ, a⟫ ^ 2)}

/-- Equatorial incident directions (rotation about the `e₂` axis): `θ 2 = 0`. -/
def equatorialDirections : Set R3 :=
  {θ | ‖θ‖ = 1 ∧ θ 2 = 0}

/-- Incident directions for rotation about the `e₀` axis: `θ 0 = 0`. -/
def xAxisDirections : Set R3 :=
  {θ | ‖θ‖ = 1 ∧ θ 0 = 0}

/-- The frequencies reached by the two orthogonal rotation axes `e₂` and `e₀` together. -/
def twoAxisCoverage3D (k : ℝ) : Set R3 :=
  ewaldCoverage3D k equatorialDirections ∪ ewaldCoverage3D k xAxisDirections

/-- The explicit uncovered frequency `(13k/10, 0, 13k/10)`. -/
noncomputable def twoAxisWitness (k : ℝ) : R3 :=
  !₂[13 * k / 10, 0, 13 * k / 10]

/-! ### Basic algebra of the Ewald sphere -/

theorem norm_add_smul_sq (k : ℝ) (ξ θ : R3) (hθ : ‖θ‖ = 1) :
    ‖ξ + k • θ‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * k * ⟪ξ, θ⟫ + k ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
  ring

/-- Membership in the Ewald sphere is the quadratic equation `‖ξ‖² + 2k⟪ξ, θ⟫ = 0`. -/
theorem mem_ewaldSphere3D_iff {k : ℝ} {θ ξ : R3} (hθ : ‖θ‖ = 1) :
    ξ ∈ EwaldSphere3D k θ ↔ ‖ξ‖ ^ 2 + 2 * k * ⟪ξ, θ⟫ = 0 := by
  simp only [EwaldSphere3D, mem_ofPred_eq]
  have hsq := norm_add_smul_sq k ξ θ hθ
  constructor
  · intro h
    rw [h, sq_abs] at hsq
    linarith
  · intro h
    have h2 : ‖ξ + k • θ‖ ^ 2 = |k| ^ 2 := by
      rw [hsq, sq_abs]
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).mp h2

/-- For `k > 0` the Ewald sphere is `{k • (ω - θ) | ‖ω‖ = 1}`. -/
theorem mem_ewaldSphere3D_iff_exists {k : ℝ} (hk : 0 < k) {θ ξ : R3} :
    ξ ∈ EwaldSphere3D k θ ↔ ∃ ω : R3, ‖ω‖ = 1 ∧ ξ = k • (ω - θ) := by
  simp only [EwaldSphere3D, mem_ofPred_eq, abs_of_pos hk]
  constructor
  · intro h
    refine ⟨k⁻¹ • (ξ + k • θ), ?_, ?_⟩
    · rw [norm_smul, h, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk), inv_mul_cancel₀ hk.ne']
    · rw [smul_sub, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
      abel
  · rintro ⟨ω, hω, rfl⟩
    rw [smul_sub, sub_add_cancel, norm_smul, hω, Real.norm_eq_abs, abs_of_pos hk, mul_one]

/-- Every Ewald sphere of a unit direction lies in the Ewald ball `closedBall 0 (2|k|)`. -/
theorem ewaldSphere3D_subset_closedBall (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) :
    EwaldSphere3D k θ ⊆ closedBall 0 (2 * |k|) := by
  intro ξ hξ
  simp only [EwaldSphere3D, mem_ofPred_eq] at hξ
  rw [mem_closedBall, dist_zero_right]
  have h1 : ξ = (ξ + k • θ) - k • θ := by abel
  have h2 : ‖k • θ‖ = |k| := by rw [norm_smul, hθ, Real.norm_eq_abs, mul_one]
  calc ‖ξ‖ = ‖(ξ + k • θ) - k • θ‖ := by rw [← h1]
    _ ≤ ‖ξ + k • θ‖ + ‖k • θ‖ := norm_sub_le _ _
    _ = 2 * |k| := by rw [hξ, h2]; ring

theorem ewaldCoverage3D_subset_closedBall (k : ℝ) {Θ : Set R3} (hΘ : ∀ θ ∈ Θ, ‖θ‖ = 1) :
    ewaldCoverage3D k Θ ⊆ closedBall 0 (2 * |k|) := by
  intro ξ hξ
  simp only [ewaldCoverage3D, mem_iUnion] at hξ
  obtain ⟨θ, hθ, hξθ⟩ := hξ
  exact ewaldSphere3D_subset_closedBall k (hΘ θ hθ) hξθ

/-- The origin lies on every Ewald sphere. -/
theorem zero_mem_ewaldSphere3D (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) : (0 : R3) ∈ EwaldSphere3D k θ := by
  rw [mem_ewaldSphere3D_iff hθ]
  simp

/-! ### All incident directions: the full Ewald ball -/

/-- **Union theorem.** The Ewald spheres over all unit incident directions cover exactly the
Ewald ball `closedBall 0 (2|k|)`. -/
theorem ewaldCoverage3D_sphere (k : ℝ) :
    ewaldCoverage3D k (sphere (0 : R3) 1) = closedBall 0 (2 * |k|) := by
  apply Subset.antisymm
  · exact ewaldCoverage3D_subset_closedBall k fun θ hθ => by simpa using hθ
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right] at hξ
  simp only [ewaldCoverage3D, mem_iUnion, mem_sphere_zero_iff_norm]
  rcases eq_or_ne k 0 with rfl | hk
  · have hξ0 : ξ = 0 := norm_le_zero_iff.mp (by simpa using hξ)
    refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    simp [EwaldSphere3D, hξ0]
  · have hka : 0 < |k| := abs_pos.mpr hk
    obtain ⟨ω, θ', hω, hθ', hcov⟩ :=
      InverseBornSeries.ewald_ball_coverage (d := 3) (by norm_num) hka hξ
    have hc : k * (|k| / k) = |k| := by field_simp
    refine ⟨(|k| / k) • θ', ?_, ?_⟩
    · rw [norm_smul, hθ', mul_one, Real.norm_eq_abs, abs_div, abs_abs, div_self hka.ne']
    · simp only [EwaldSphere3D, mem_ofPred_eq]
      rw [smul_smul, hc, ← hcov, smul_sub, sub_add_cancel, norm_smul, hω, mul_one,
        Real.norm_eq_abs, abs_abs]

/-! ### Rotation about one axis -/

/-- An auxiliary unit vector orthogonal to two given vectors of `ℝ³`. -/
theorem exists_unit_orthogonal_pair (u v : R3) :
    ∃ e : R3, ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧ ⟪v, e⟫ = 0 := by
  classical
  set S : Submodule ℝ R3 := Submodule.span ℝ (({u, v} : Finset R3) : Set R3)
  have hfin : Module.finrank ℝ S ≤ 2 :=
    (finrank_span_finset_le_card _).trans Finset.card_le_two
  have htot : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = 3 := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using
      Submodule.finrank_add_finrank_orthogonal S
  have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
  have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : Sᗮ)
  have hw_ne : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hu : u ∈ S := Submodule.subset_span (by simp)
  have hv : v ∈ S := Submodule.subset_span (by simp)
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  · rw [real_inner_smul_right, (Submodule.mem_orthogonal S w).mp hw u hu, mul_zero]
  · rw [real_inner_smul_right, (Submodule.mem_orthogonal S w).mp hw v hv, mul_zero]

/-- **Axis obstruction.** If every incident direction is orthogonal to the unit axis `a`, no
nonzero point `t • a` of the axis lies on any of their Ewald spheres (any `k`). -/
theorem smul_axis_not_mem_ewaldSphere3D (k : ℝ) {a θ : R3} (ha : ‖a‖ = 1)
    (hθ : θ ∈ tiltDirections a) {t : ℝ} (ht : t ≠ 0) : t • a ∉ EwaldSphere3D k θ := by
  obtain ⟨hθ1, hθa⟩ := hθ
  rw [mem_ewaldSphere3D_iff hθ1, norm_smul, ha, inner_smul_left, real_inner_comm, hθa]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, RCLike.conj_to_real, mul_zero]
  exact by positivity

theorem smul_axis_not_mem_ewaldCoverage3D (k : ℝ) {a : R3} (ha : ‖a‖ = 1) {t : ℝ}
    (ht : t ≠ 0) : t • a ∉ ewaldCoverage3D k (tiltDirections a) := by
  simp only [ewaldCoverage3D, mem_iUnion, not_exists]
  exact fun θ hθ => smul_axis_not_mem_ewaldSphere3D k ha hθ ht

theorem norm_sub_inner_smul_sq {a : R3} (ha : ‖a‖ = 1) (ξ : R3) :
    ‖ξ - ⟪ξ, a⟫ • a‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, a⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, ha, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- **Exact one-axis coverage (horn torus).** For `k > 0` and a unit rotation axis `a`, the Ewald
spheres of the directions orthogonal to `a` cover exactly `‖ξ‖² ≤ 2k √(‖ξ‖² - ⟪ξ, a⟫²)`. -/
theorem ewaldCoverage3D_tiltDirections {k : ℝ} (hk : 0 < k) {a : R3} (ha : ‖a‖ = 1) :
    ewaldCoverage3D k (tiltDirections a) = axisCoveredRegion k a := by
  ext ξ
  simp only [ewaldCoverage3D, mem_iUnion, axisCoveredRegion, mem_ofPred_eq]
  set p : R3 := ξ - ⟪ξ, a⟫ • a with hp
  have hpn : Real.sqrt (‖ξ‖ ^ 2 - ⟪ξ, a⟫ ^ 2) = ‖p‖ := by
    rw [← norm_sub_inner_smul_sq ha ξ, Real.sqrt_sq (norm_nonneg _)]
  rw [hpn]
  constructor
  · rintro ⟨θ, ⟨hθ1, hθa⟩, hξθ⟩
    rw [mem_ewaldSphere3D_iff hθ1] at hξθ
    have hpθ : ⟪p, θ⟫ = ⟪ξ, θ⟫ := by
      rw [hp, inner_sub_left, real_inner_smul_left, real_inner_comm θ a, hθa, mul_zero, sub_zero]
    have hcs : -⟪p, θ⟫ ≤ ‖p‖ := by
      have := abs_real_inner_le_norm p θ
      rw [hθ1, mul_one] at this
      linarith [neg_abs_le ⟪p, θ⟫]
    nlinarith
  · intro hreg
    obtain ⟨e, he1, hξe, hae⟩ := exists_unit_orthogonal_pair ξ a
    have hpe : ⟪p, e⟫ = 0 := by
      rw [hp, inner_sub_left, real_inner_smul_left, hξe, hae, mul_zero, sub_zero]
    have hpa : ⟪p, a⟫ = 0 := by
      rw [hp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ha]
      ring
    have hξp : ⟪ξ, p⟫ = ‖p‖ ^ 2 := by
      have : ξ = p + ⟪ξ, a⟫ • a := by rw [hp]; abel
      rw [this, inner_add_left, real_inner_smul_left, real_inner_comm p a, hpa, mul_zero,
        add_zero, real_inner_self_eq_norm_sq]
    rcases (norm_nonneg p).eq_or_lt with hp0 | hppos
    · -- `p = 0` forces `ξ = 0`
      have hξ0 : ‖ξ‖ ^ 2 ≤ 0 := by rw [← hp0] at hreg; simpa using hreg
      have hξ : ξ = 0 := by
        have : ‖ξ‖ = 0 := by nlinarith [norm_nonneg ξ]
        exact norm_eq_zero.mp this
      refine ⟨e, ⟨he1, by rw [real_inner_comm]; exact hae⟩, ?_⟩
      rw [hξ]
      exact zero_mem_ewaldSphere3D k he1
    · set ρ := ‖p‖ with hρ
      set α := ‖ξ‖ ^ 2 / (2 * k) with hα
      have hα0 : 0 ≤ α := by positivity
      have hαρ : α ≤ ρ := by
        rw [hα, div_le_iff₀ (by positivity)]
        linarith
      set β := Real.sqrt (ρ ^ 2 - α ^ 2) with hβ
      have hβsq : β ^ 2 = ρ ^ 2 - α ^ 2 := Real.sq_sqrt (by nlinarith)
      set θ : R3 := (-α / ρ ^ 2) • p + (β / ρ) • e with hθ
      have hρ0 : ρ ≠ 0 := hppos.ne'
      have hθ1 : ‖θ‖ = 1 := by
        have hsq : ‖θ‖ ^ 2 = 1 := by
          rw [hθ, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hpe, norm_smul,
            norm_smul, he1, Real.norm_eq_abs, Real.norm_eq_abs, ← hρ]
          simp only [mul_zero, add_zero, mul_one, sq_abs]
          rw [mul_pow, sq_abs, div_pow, div_pow, hβsq]
          field_simp
          ring
        nlinarith [norm_nonneg θ]
      refine ⟨θ, ⟨hθ1, ?_⟩, ?_⟩
      · rw [hθ, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpa,
          real_inner_comm a e, hae]
        ring
      · rw [mem_ewaldSphere3D_iff hθ1, hθ, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, hξp, hξe, hα]
        field_simp
        ring

/-! ### Coordinate forms: the `e₂` (equatorial) and `e₀` rotation axes -/

theorem norm_sq_eq_three (ξ : R3) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_single_one (ξ : R3) (i : Fin 3) : ⟪ξ, EuclideanSpace.single i 1⟫ = ξ i := by
  simp [EuclideanSpace.inner_single_right]

theorem norm_single_one (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : R3)‖ = 1 := by
  simp

theorem equatorialDirections_eq :
    equatorialDirections = tiltDirections (EuclideanSpace.single 2 1) := by
  ext θ
  simp [equatorialDirections, tiltDirections, inner_single_one]

theorem xAxisDirections_eq : xAxisDirections = tiltDirections (EuclideanSpace.single 0 1) := by
  ext θ
  simp [xAxisDirections, tiltDirections, inner_single_one]

/-- **Equatorial axis obstruction.** With equatorial incident directions (`θ 2 = 0`), no nonzero
point `(0, 0, t)` of the rotation axis is reached, for any `k`. -/
theorem equatorial_axis_obstruction (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t • (EuclideanSpace.single 2 1 : R3) ∉ ewaldCoverage3D k equatorialDirections := by
  rw [equatorialDirections_eq]
  exact smul_axis_not_mem_ewaldCoverage3D k (norm_single_one 2) ht

/-- **Exact equatorial coverage.** For `k > 0`, the equatorial directions reach exactly the horn
torus `‖ξ‖² ≤ 2k √(ξ₀² + ξ₁²)`. -/
theorem ewaldCoverage3D_equatorial {k : ℝ} (hk : 0 < k) :
    ewaldCoverage3D k equatorialDirections =
      {ξ | ‖ξ‖ ^ 2 ≤ 2 * k * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)} := by
  rw [equatorialDirections_eq, ewaldCoverage3D_tiltDirections hk (norm_single_one 2)]
  ext ξ
  simp only [axisCoveredRegion, mem_ofPred_eq, inner_single_one]
  rw [norm_sq_eq_three]
  ring_nf

/-- **Exact `e₀`-axis coverage.** For `k > 0`, the directions with `θ 0 = 0` reach exactly
`‖ξ‖² ≤ 2k √(ξ₁² + ξ₂²)`. -/
theorem ewaldCoverage3D_xAxis {k : ℝ} (hk : 0 < k) :
    ewaldCoverage3D k xAxisDirections =
      {ξ | ‖ξ‖ ^ 2 ≤ 2 * k * Real.sqrt (ξ 1 ^ 2 + ξ 2 ^ 2)} := by
  rw [xAxisDirections_eq, ewaldCoverage3D_tiltDirections hk (norm_single_one 0)]
  ext ξ
  simp only [axisCoveredRegion, mem_ofPred_eq, inner_single_one]
  rw [norm_sq_eq_three]
  ring_nf

/-! ### Two orthogonal axes do not cover the Ewald ball -/

/-- **Exact two-axis region.** For `k > 0` the two orthogonal rotation axes reach exactly the
union of the two horn tori. -/
theorem twoAxisCoverage3D_eq {k : ℝ} (hk : 0 < k) :
    twoAxisCoverage3D k =
      {ξ | ‖ξ‖ ^ 2 ≤ 2 * k * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) ∨
        ‖ξ‖ ^ 2 ≤ 2 * k * Real.sqrt (ξ 1 ^ 2 + ξ 2 ^ 2)} := by
  rw [twoAxisCoverage3D, ewaldCoverage3D_equatorial hk, ewaldCoverage3D_xAxis hk]
  rfl

theorem twoAxisCoverage3D_subset_closedBall (k : ℝ) :
    twoAxisCoverage3D k ⊆ closedBall 0 (2 * |k|) :=
  union_subset (ewaldCoverage3D_subset_closedBall k fun _ h => h.1)
    (ewaldCoverage3D_subset_closedBall k fun _ h => h.1)

/-- **Diagonal gap.** For `k > 0`, every `(t, 0, t)` with `k < t` and `t² ≤ 2k²` lies in the Ewald
ball `closedBall 0 (2k)` but is reached by neither rotation axis. -/
theorem diagonal_not_mem_twoAxis {k t : ℝ} (hk : 0 < k) (hkt : k < t) (ht : t ^ 2 ≤ 2 * k ^ 2) :
    (!₂[t, 0, t] : R3) ∈ closedBall 0 (2 * |k|) ∧ (!₂[t, 0, t] : R3) ∉ twoAxisCoverage3D k := by
  have ht0 : 0 < t := hk.trans hkt
  have hn : ‖(!₂[t, 0, t] : R3)‖ ^ 2 = 2 * t ^ 2 := by
    rw [norm_sq_eq_three]
    simp
    ring
  have hs : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht0.le
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, abs_of_pos hk]
    have h4 : ‖(!₂[t, 0, t] : R3)‖ ^ 2 ≤ (2 * k) ^ 2 := by rw [hn]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  · rw [twoAxisCoverage3D_eq hk]
    simp only [mem_ofPred_eq, not_or, not_le]
    rw [hn]
    norm_num
    rw [hs]
    nlinarith

/-- The witness `(13k/10, 0, 13k/10)` lies in the Ewald ball (`‖ξ‖ = (13√2/10) k ≈ 1.84k`). -/
theorem twoAxisWitness_mem_ball {k : ℝ} (hk : 0 < k) :
    twoAxisWitness k ∈ closedBall 0 (2 * |k|) :=
  (diagonal_not_mem_twoAxis hk (by linarith) (by nlinarith)).1

/-- **Counterexample.** `(13k/10, 0, 13k/10)` is reached by neither orthogonal rotation axis:
`ξ₀² + ξ₁² = ξ₁² + ξ₂² = (13k/10)²`, so `2k √(·) = 2.6k² < ‖ξ‖² = 3.38k²`. -/
theorem twoAxisWitness_not_mem_twoAxisCoverage3D {k : ℝ} (hk : 0 < k) :
    twoAxisWitness k ∉ twoAxisCoverage3D k :=
  (diagonal_not_mem_twoAxis hk (by linarith) (by nlinarith)).2

/-- **The two-orthogonal-axis "complete coverage" claim is false**, for every `k > 0`. -/
theorem twoAxisCoverage3D_ne_closedBall {k : ℝ} (hk : 0 < k) :
    twoAxisCoverage3D k ≠ closedBall 0 (2 * |k|) := fun h =>
  twoAxisWitness_not_mem_twoAxisCoverage3D hk (h ▸ twoAxisWitness_mem_ball hk)

theorem twoAxisCoverage3D_ssubset_closedBall {k : ℝ} (hk : 0 < k) :
    twoAxisCoverage3D k ⊂ closedBall 0 (2 * |k|) :=
  ssubset_iff_subset_ne.mpr
    ⟨twoAxisCoverage3D_subset_closedBall k, twoAxisCoverage3D_ne_closedBall hk⟩

/-- In contrast, the full sphere of incident directions covers the whole Ewald ball, so the gap
is caused by restricting to two tilt planes. -/
theorem twoAxisCoverage3D_ssubset_ewaldCoverage3D_sphere {k : ℝ} (hk : 0 < k) :
    twoAxisCoverage3D k ⊂ ewaldCoverage3D k (sphere 0 1) := by
  rw [ewaldCoverage3D_sphere]
  exact twoAxisCoverage3D_ssubset_closedBall hk

end MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D
