/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
public import MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
public import MathlibExt.Analysis.Fourier.CKMRVInterpolation
public import MathlibExt.Geometry.SpherePackingEightTwentyFour
public import MathlibExt.Geometry.D4PackingLowerBound
public import MathlibExt.Geometry.SpherePackingDensityFourThreePointCert

/-!
# Packing-limited multi-sphere tomography and CKMRV radial-shell reconstruction

Track B, rung S1. Two families of statements, both assembled from results already on `main`.

**(a) Multi-sphere super-resolved tomography in `d = 4, 8, 24`.** A scatterer made of `N`
spheres of radius `r ≤ h / (8 (N + 1))` with centres in `[-1/2, 1/2]^d` is ball-porous with
porosity `ν_N = 1 / (4 (N + 1))` across scales `(h, 1)`
(`SuperEwaldWitnesses.porousOnBalls_biUnion_closedBall`), so Cohen's fractal uncertainty
principle applies to it, and `nonlinear_diffraction_tomography_closedForm_superResolution` gives
closed-form super-resolved Inverse Born recovery for every Lippmann–Schwinger system on it.
`multiSphere_closedForm_superResolution` states this in every dimension `d ≥ 1`;
`superEwaldMask` is a `d`-dimensional unobserved frequency ball lying strictly outside the Ewald
ball, and `multiSphere_superEwald_nonvacuous` shows the hypotheses are met by a nonzero contrast.
The dimension-specific theorems pair this with the known packing values:
`π² / 16 ≤ Δ₄ ≤ (π² / 2) · 0.13029`, `Δ₈ = π⁴ / 384`, `Δ₂₄ = π¹² / 12!`.

The coupling of (a) is a conjunction. No statement here bounds the volume fraction of the finite
scatterer by `Δ_d`: `Δ_d` is an asymptotic density and the finite-window bound needs boundary
terms that are not on `main`.

**(b) CKMRV radial-shell reconstruction in `ℝ⁸` and `ℝ²⁴`.** Under `CKMRV n k₀` (proved for
`(8, 1)` and `(24, 2)` in `CKMRVInterpolation.ckmrv_interpolation`), a radial Schwartz function is
determined by the values and radial derivatives of itself and its Fourier transform along one
ray at the radii `r_k = √(2k)`, `k ≥ k₀` (`radialShell_uniqueness`), and every rapidly
decreasing sample quadruple is the shell data of exactly one radial Schwartz function, which then
takes the prescribed values on the whole sphere `‖x‖ = r_k` (`radialShell_reconstruction`).

## Main results

* `multiSphere_closedForm_superResolution`, `multiSphere_superEwald_nonvacuous`
* `packingLimitedTomography_four`, `packingLimitedTomography_eight`,
  `packingLimitedTomography_twentyFour`
* `radialShell_uniqueness`, `radialShell_reconstruction`, `radialShell_eight`,
  `radialShell_twentyFour`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PackingLimitedTomography

open MeasureTheory Metric Set
open scoped ENNReal SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVInterpolation
open MathlibExt.Geometry.CohnElkiesBound
open MathlibExt.Geometry.SpherePackingEightTwentyFour
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.SpherePackingDensityFourThreePointCert
open MathlibExt.Geometry.D4PackingLowerBound

/-! ### Section 1: multi-sphere scatterers in `ℝᵈ` -/

section MultiSphere

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Porosity on balls is monotone in the porosity constant (for nonnegative scales). -/
theorem porousOnBalls_mono {ν ν' α₀ α₁ : ℝ} {X : Set ℝᵈ} (hα₀ : 0 ≤ α₀) (hν : ν' ≤ ν)
    (hX : PorousOnBalls ν α₀ α₁ X) : PorousOnBalls ν' α₀ α₁ X := by
  intro y R hR
  obtain ⟨x, hx, hxX⟩ := hX y R hR
  refine ⟨x, hx, Set.eq_empty_of_subset_empty ?_⟩
  rw [← hxX]
  exact Set.inter_subset_inter_left _
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hν (hα₀.trans hR.1.le)))

/-- Porosity on lines is monotone in the porosity constant (for nonnegative scales). -/
theorem porousOnLines_mono {ν ν' α₀ α₁ : ℝ} {X : Set ℝᵈ} (hα₀ : 0 ≤ α₀) (hν : ν' ≤ ν)
    (hX : PorousOnLines ν α₀ α₁ X) : PorousOnLines ν' α₀ α₁ X := by
  intro R hR y₁ y₂ hy
  obtain ⟨x, hx, hxX⟩ := hX R hR y₁ y₂ hy
  refine ⟨x, hx, Set.eq_empty_of_subset_empty ?_⟩
  rw [← hxX]
  exact Set.inter_subset_inter_left _
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hν (hα₀.trans hR.1.le)))

/-- The multi-sphere scatterer: the union of the closed balls of radius `r` about the `N`
centres `c i`. -/
def multiSphere {N : ℕ} (c : Fin N → ℝᵈ) (r : ℝ) : Set ℝᵈ :=
  ⋃ i ∈ (Finset.univ : Finset (Fin N)), closedBall (c i) r

theorem measurableSet_multiSphere {N : ℕ} (c : Fin N → ℝᵈ) (r : ℝ) :
    MeasurableSet (multiSphere c r) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall

/-- The porosity constant of an `N`-sphere scatterer. -/
def multiSphereNu (N : ℕ) : ℝ := 1 / (4 * (N + 1 : ℝ))

theorem multiSphereNu_pos (N : ℕ) : 0 < multiSphereNu N := by
  unfold multiSphereNu; positivity

theorem multiSphereNu_le_quarter (N : ℕ) : multiSphereNu N ≤ 1 / 4 := by
  unfold multiSphereNu
  apply one_div_le_one_div_of_le (by norm_num)
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- A closed ball of radius at most `1/2` about a point of `[-1/2, 1/2]^d` lies in `[-1, 1]^d`. -/
theorem closedBall_subset_cube_of_mem {c : ℝᵈ} (hc : c ∈ cube (-1 / 2) (1 / 2)) {r : ℝ}
    (hr : r ≤ 1 / 2) : closedBall c r ⊆ cube (-1) 1 := by
  intro x hx i _
  have hci := hc i (Set.mem_univ i)
  have hxi : |x i - c i| ≤ r := by
    have h1 : |(x - c) i| ≤ ‖x - c‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i
    have h2 : ‖x - c‖ ≤ r := by simpa [dist_eq_norm] using hx
    simpa using h1.trans h2
  simp only [EuclideanSpace.equiv, Set.mem_Icc] at hci ⊢
  change -1 ≤ x i ∧ x i ≤ 1
  obtain ⟨hci1, hci2⟩ := hci
  change -1 / 2 ≤ c i at hci1
  change c i ≤ 1 / 2 at hci2
  constructor <;> linarith [abs_le.mp hxi]

theorem multiSphere_subset_cube {N : ℕ} {c : Fin N → ℝᵈ}
    (hc : ∀ i, c i ∈ cube (-1 / 2) (1 / 2)) {r : ℝ} (hr : r ≤ 1 / 2) :
    multiSphere c r ⊆ cube (-1) 1 :=
  Set.iUnion₂_subset fun i _ => closedBall_subset_cube_of_mem (hc i) hr

theorem porousOnBalls_multiSphere (hd : 1 ≤ d) {N : ℕ} (c : Fin N → ℝᵈ) {h r : ℝ}
    (hh : 0 ≤ h) (hr : r ≤ h / (8 * (N + 1 : ℝ))) :
    PorousOnBalls (multiSphereNu N) h 1 (multiSphere c r) := by
  have := porousOnBalls_biUnion_closedBall (α₁ := 1) hd (Finset.univ : Finset (Fin N)) c hh
    (by simpa using hr)
  simpa [multiSphereNu, multiSphere] using this

/-- **Closed-form super-resolved tomography of multi-sphere scatterers.** For every `d ≥ 1` and
every number `N` of spheres there are `β, C > 0` and `h₀ ∈ (0, 1/100]` such that for every scale
`h ∈ (0, h₀)`, every choice of `N` centres in `[-1/2, 1/2]^d`, every radius
`0 ≤ r ≤ h / (8 (N + 1))`, and every measurable `ν_N`-line-porous unobserved frequency set
`Y ⊆ [-h⁻¹, h⁻¹]^d`, we have `C h^β < 1` and every Lippmann–Schwinger system on the
multi-sphere scatterer with frequency-masked first-Born data has the closed-form
super-resolution certificate with constant `C h^β`. -/
theorem multiSphere_closedForm_superResolution (hd : 1 ≤ d) (N : ℕ) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ), h ∈ Set.Ioo 0 h₀ →
      ∀ (c : Fin N → ℝᵈ), (∀ i, c i ∈ cube (-1 / 2) (1 / 2)) →
      ∀ (r : ℝ), r ≤ h / (8 * (N + 1 : ℝ)) →
      ∀ (Y : Set ℝᵈ) (hY : MeasurableSet Y),
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines (multiSphereNu N) 1 h⁻¹ Y →
        C * h ^ β < 1 ∧
        ∀ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
          (S : LippmannSchwingerSystem ℂ
            (SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r)) U (L2R d)),
          (∀ η : SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r),
            S.firstBorn η = spectralProj Yᶜ hY.compl (η : L2R d)) →
          HasClosedFormSuperResolution S (C * h ^ β) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀le, hSR⟩ :=
    nonlinear_diffraction_tomography_closedForm_superResolution (d := d) (multiSphereNu N)
      (multiSphereNu_pos N)
  refine ⟨β, C, h₀, hβ, hC, hh₀, hh₀le, fun h hh c hc r hr Y hY hYcube hYpor => ?_⟩
  have hh0 : 0 ≤ h := hh.1.le
  have hr2 : r ≤ 1 / 2 := by
    have hN : (8 : ℝ) ≤ 8 * (N + 1 : ℝ) := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have hh1 : h < 1 / 100 := hh.2.trans_le hh₀le
    have : h / (8 * (N + 1 : ℝ)) ≤ h / 8 := div_le_div_of_nonneg_left hh0 (by norm_num) hN
    linarith
  exact hSR h (multiSphere c r) Y (measurableSet_multiSphere c r) hY hh
    (multiSphere_subset_cube hc hr2) (porousOnBalls_multiSphere hd c hh0 hr) hYcube hYpor

/-- The multi-sphere scatterer has positive volume when `N ≥ 1` and `r > 0`. -/
theorem volume_multiSphere_pos {N : ℕ} (hN : 0 < N) (c : Fin N → ℝᵈ) {r : ℝ} (hr : 0 < r) :
    0 < volume (multiSphere c r) := by
  have hsub : closedBall (c ⟨0, hN⟩) r ⊆ multiSphere c r :=
    Set.subset_biUnion_of_mem (u := fun i => closedBall (c i) r) (Finset.mem_univ _)
  exact (measure_closedBall_pos volume _ hr).trans_le (measure_mono hsub)

theorem volume_multiSphere_ne_top {N : ℕ} (c : Fin N → ℝᵈ) (r : ℝ) :
    volume (multiSphere c r) ≠ ⊤ := by
  refine (measure_biUnion_finset_le _ _).trans_lt ?_ |>.ne
  exact ENNReal.sum_lt_top.mpr fun i _ => measure_closedBall_lt_top

end MultiSphere

/-! ### Section 2: a `d`-dimensional super-Ewald frequency mask -/

section SuperEwaldMask

variable {d : ℕ} [NeZero d]

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- The unobserved frequency ball `closedBall ζ₀ (1/8)`, `ζ₀ = (|k| / π + 2) e₀`, in `ℝᵈ`. -/
def superEwaldMask (d : ℕ) [NeZero d] (k : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  closedBall ((|k| / Real.pi + 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) (1 / 8)

theorem measurableSet_superEwaldMask (k : ℝ) : MeasurableSet (superEwaldMask d k) :=
  measurableSet_closedBall

theorem norm_superEwaldCentre (k : ℝ) :
    ‖(|k| / Real.pi + 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = |k| / Real.pi + 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp

/-- Every frequency of `superEwaldMask d k` lies strictly outside the Ewald ball of radius
`|k| / π`. -/
theorem superEwaldMask_outside_ewaldBall (k : ℝ) {ζ : ℝᵈ} (hζ : ζ ∈ superEwaldMask d k) :
    |k| / Real.pi < ‖ζ‖ := by
  set ζ₀ : ℝᵈ := (|k| / Real.pi + 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hζ₀ : ‖ζ₀‖ = |k| / Real.pi + 2 := norm_superEwaldCentre k
  have hdist : ‖ζ - ζ₀‖ ≤ 1 / 8 := by
    simpa [superEwaldMask, Metric.mem_closedBall, dist_eq_norm, ζ₀] using hζ
  have htri : ‖ζ₀‖ ≤ ‖ζ‖ + ‖ζ - ζ₀‖ := by
    calc ‖ζ₀‖ = ‖ζ - (ζ - ζ₀)‖ := by abel_nf
      _ ≤ ‖ζ‖ + ‖ζ - ζ₀‖ := norm_sub_le _ _
  linarith

theorem superEwaldMask_subset_cube (k : ℝ) {h : ℝ} (hh : 0 < h)
    (hhk : h < (|k| / Real.pi + 3)⁻¹) : superEwaldMask d k ⊆ cube (-h⁻¹) h⁻¹ := by
  intro ζ hζ
  set ζ₀ : ℝᵈ := (|k| / Real.pi + 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hζ₀ : ‖ζ₀‖ = |k| / Real.pi + 2 := norm_superEwaldCentre k
  have hdist : ‖ζ - ζ₀‖ ≤ 1 / 8 := by
    simpa [superEwaldMask, Metric.mem_closedBall, dist_eq_norm, ζ₀] using hζ
  have hnorm_le : ‖ζ‖ ≤ |k| / Real.pi + 3 := by
    calc ‖ζ‖ = ‖ζ₀ + (ζ - ζ₀)‖ := by abel_nf
      _ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := norm_add_le _ _
      _ ≤ (|k| / Real.pi + 2) + 1 / 8 := add_le_add hζ₀.le hdist
      _ ≤ |k| / Real.pi + 3 := by linarith
  have hinv : |k| / Real.pi + 3 < h⁻¹ :=
    (lt_inv_comm₀ (by positivity : 0 < |k| / Real.pi + 3) hh).mpr hhk
  intro i _
  have hi : |ζ i| ≤ ‖ζ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
  exact abs_le.mp (hi.trans (hnorm_le.trans hinv.le))

theorem porousOnLines_superEwaldMask (N : ℕ) (k h : ℝ) :
    PorousOnLines (multiSphereNu N) 1 h⁻¹ (superEwaldMask d k) :=
  porousOnLines_mono zero_le_one (multiSphereNu_le_quarter N)
    (porousOnLines_closedBall zero_le_one (by norm_num) _)

/-- **Non-vacuity of the multi-sphere statement.** For every `d ≥ 1`, wavenumber `k` and
`N ≥ 1`, the constants of `multiSphere_closedForm_superResolution` admit a scale `h`, a choice
of `N` centres, a positive radius, an unobserved frequency set lying strictly outside the Ewald
ball of radius `|k| / π`, and a nonzero contrast on the scatterer, all meeting its hypotheses. -/
theorem multiSphere_superEwald_nonvacuous (k : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∃ h ∈ Set.Ioo 0 h₀, ∃ r : ℝ, 0 < r ∧ r ≤ h / (8 * (N + 1 : ℝ)) ∧
        superEwaldMask d k ⊆ cube (-h⁻¹) h⁻¹ ∧
        PorousOnLines (multiSphereNu N) 1 h⁻¹ (superEwaldMask d k) ∧
        (∀ ζ ∈ superEwaldMask d k, |k| / Real.pi < ‖ζ‖) ∧
        C * h ^ β < 1 ∧
        ∃ c : Fin N → ℝᵈ, (∀ i, c i ∈ cube (-1 / 2) (1 / 2)) ∧
          ∃ η₀ : SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r), η₀ ≠ 0 := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀le, hSR⟩ :=
    multiSphere_closedForm_superResolution.{0} (d := d) hd N
  set h : ℝ := min (h₀ / 2) ((|k| / Real.pi + 3)⁻¹ / 2)
  have hk3 : 0 < (|k| / Real.pi + 3)⁻¹ := by positivity
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  have hh_lt : h < h₀ := (min_le_left _ _).trans_lt (by linarith)
  have hh_k : h < (|k| / Real.pi + 3)⁻¹ := (min_le_right _ _).trans_lt (by linarith)
  set r : ℝ := h / (8 * (N + 1 : ℝ))
  have hr_pos : 0 < r := by positivity
  have hc : ∀ i : Fin N, (fun _ : Fin N => (0 : ℝᵈ)) i ∈ cube (-1 / 2) (1 / 2) := by
    intro i j _
    change -1 / 2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 / 2
    norm_num
  obtain ⟨hlt, -⟩ := hSR h ⟨hh_pos, hh_lt⟩ (fun _ => 0) hc r le_rfl (superEwaldMask d k)
    (measurableSet_superEwaldMask k) (superEwaldMask_subset_cube k hh_pos hh_k)
    (porousOnLines_superEwaldMask N k h)
  refine ⟨β, C, h₀, hβ, hC, hh₀, hh₀le, h, ⟨hh_pos, hh_lt⟩, r, hr_pos, le_rfl,
    superEwaldMask_subset_cube k hh_pos hh_k, porousOnLines_superEwaldMask N k h,
    fun ζ hζ => superEwaldMask_outside_ewaldBall k hζ, hlt, fun _ => 0, hc, ?_⟩
  exact ⟨supportedIndicator _ _ (volume_multiSphere_ne_top _ r),
    supportedIndicator_ne_zero _ _ (volume_multiSphere_pos hN _ hr_pos)
      (volume_multiSphere_ne_top _ r)⟩

end SuperEwaldMask

/-! ### Section 3: packing values in dimensions 4, 8, 24 with multi-sphere tomography -/

section PackingValues

/-- **Dimension 4.** `π² / 16 ≤ Δ₄ ≤ (π² / 2) · 0.13029` (D₄ lattice and the three-point
certificate), together with closed-form super-resolved tomography of multi-sphere scatterers in
`ℝ⁴`. -/
theorem packingLimitedTomography_four :
    (ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ spherePackingDensity4 ∧
      spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13029 : ℝ) / 100000))) ∧
    ∀ N : ℕ, ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ), h ∈ Set.Ioo 0 h₀ →
      ∀ (c : Fin N → EuclideanSpace ℝ (Fin 4)), (∀ i, c i ∈ cube (-1 / 2) (1 / 2)) →
      ∀ (r : ℝ), r ≤ h / (8 * (N + 1 : ℝ)) →
      ∀ (Y : Set (EuclideanSpace ℝ (Fin 4))) (hY : MeasurableSet Y),
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines (multiSphereNu N) 1 h⁻¹ Y →
        C * h ^ β < 1 ∧
        ∀ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
          (S : LippmannSchwingerSystem ℂ
            (SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r)) U (L2R 4)),
          (∀ η : SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r),
            S.firstBorn η = spectralProj Yᶜ hY.compl (η : L2R 4)) →
          HasClosedFormSuperResolution S (C * h ^ β) :=
  ⟨⟨pi_sq_div_sixteen_le_spherePackingDensity4, spherePackingDensity4_le_threePoint⟩,
    fun N => multiSphere_closedForm_superResolution (by norm_num) N⟩

/-- **Dimension 8.** `Δ₈ = π⁴ / 384` (Viazovska), together with closed-form super-resolved
tomography of multi-sphere scatterers in `ℝ⁸`. -/
theorem packingLimitedTomography_eight :
    optimalPackingDensity 8 = Real.pi ^ 4 / 384 ∧
    ∀ N : ℕ, ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ), h ∈ Set.Ioo 0 h₀ →
      ∀ (c : Fin N → EuclideanSpace ℝ (Fin 8)), (∀ i, c i ∈ cube (-1 / 2) (1 / 2)) →
      ∀ (r : ℝ), r ≤ h / (8 * (N + 1 : ℝ)) →
      ∀ (Y : Set (EuclideanSpace ℝ (Fin 8))) (hY : MeasurableSet Y),
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines (multiSphereNu N) 1 h⁻¹ Y →
        C * h ^ β < 1 ∧
        ∀ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
          (S : LippmannSchwingerSystem ℂ
            (SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r)) U (L2R 8)),
          (∀ η : SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r),
            S.firstBorn η = spectralProj Yᶜ hY.compl (η : L2R 8)) →
          HasClosedFormSuperResolution S (C * h ^ β) :=
  ⟨optimalPackingDensity_eight, fun N => multiSphere_closedForm_superResolution (by norm_num) N⟩

/-- **Dimension 24.** `Δ₂₄ = π¹² / 12!` (Cohn–Kumar–Miller–Radchenko–Viazovska), together with
closed-form super-resolved tomography of multi-sphere scatterers in `ℝ²⁴`. -/
theorem packingLimitedTomography_twentyFour :
    optimalPackingDensity 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ∧
    ∀ N : ℕ, ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ), h ∈ Set.Ioo 0 h₀ →
      ∀ (c : Fin N → EuclideanSpace ℝ (Fin 24)), (∀ i, c i ∈ cube (-1 / 2) (1 / 2)) →
      ∀ (r : ℝ), r ≤ h / (8 * (N + 1 : ℝ)) →
      ∀ (Y : Set (EuclideanSpace ℝ (Fin 24))) (hY : MeasurableSet Y),
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines (multiSphereNu N) 1 h⁻¹ Y →
        C * h ^ β < 1 ∧
        ∀ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
          (S : LippmannSchwingerSystem ℂ
            (SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r)) U (L2R 24)),
          (∀ η : SupportedL2 (multiSphere c r) (measurableSet_multiSphere c r),
            S.firstBorn η = spectralProj Yᶜ hY.compl (η : L2R 24)) →
          HasClosedFormSuperResolution S (C * h ^ β) :=
  ⟨optimalPackingDensity_twentyFour,
    fun N => multiSphere_closedForm_superResolution (by norm_num) N⟩

end PackingValues

/-! ### Section 4: CKMRV radial-shell reconstruction -/

section RadialShell

variable {n k₀ : ℕ} [NeZero n]

/-- The Fourier transform on Schwartz space used by `coeffs`. -/
abbrev fhat (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f

/-- A unit vector `u` gives the same ray samples as the first axis for a radial function. -/
theorem radial_comp_ray {F : Type*} {g : EuclideanSpace ℝ (Fin n) → F} (hg : Radial g)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (fun t : ℝ => g (t • u)) = g ∘ realIncl := by
  funext t
  change g (t • u) = g (realIncl t)
  exact hg _ _ (by rw [norm_smul, hu, mul_one, norm_realIncl, Real.norm_eq_abs])

/-- **Radial-shell uniqueness.** Under `CKMRV n k₀`, two radial Schwartz functions whose values,
Fourier values and radial derivatives (of both) agree along one unit ray at every radius
`√(2k)`, `k ≥ k₀`, are equal. -/
theorem radialShell_uniqueness (hC : CKMRV n k₀) {f g : RadialSchwartz n}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (h0 : ∀ k : ℕ, k₀ ≤ k → f.1 (Real.sqrt (2 * k) • u) = g.1 (Real.sqrt (2 * k) • u))
    (h1 : ∀ k : ℕ, k₀ ≤ k →
      fhat f.1 (Real.sqrt (2 * k) • u) = fhat g.1 (Real.sqrt (2 * k) • u))
    (h2 : ∀ k : ℕ, k₀ ≤ k →
      deriv (fun t : ℝ => f.1 (t • u)) (Real.sqrt (2 * k)) =
        deriv (fun t : ℝ => g.1 (t • u)) (Real.sqrt (2 * k)))
    (h3 : ∀ k : ℕ, k₀ ≤ k →
      deriv (fun t : ℝ => fhat f.1 (t • u)) (Real.sqrt (2 * k)) =
        deriv (fun t : ℝ => fhat g.1 (t • u)) (Real.sqrt (2 * k))) :
    f = g := by
  have hf := f.2
  have hg := g.2
  have hfh : Radial (fhat f.1) := Radial.fourier hf
  have hgh : Radial (fhat g.1) := Radial.fourier hg
  refine eq_of_coeffs_eq hC ?_
  funext ⟨⟨k, hk⟩, j⟩
  have hk' : k₀ ≤ k := hk
  have e0 := h0 k hk'
  have e1 := h1 k hk'
  have e2 := h2 k hk'
  have e3 := h3 k hk'
  rw [radial_comp_ray hf hu, radial_comp_ray hg hu] at e2
  rw [radial_comp_ray hfh hu, radial_comp_ray hgh hu] at e3
  have hnorm : ‖Real.sqrt (2 * k) • u‖ = ‖(realIncl (Real.sqrt (2 * k)) :
      EuclideanSpace ℝ (Fin n))‖ := by
    rw [norm_smul, hu, mul_one, norm_realIncl, Real.norm_eq_abs]
  rw [hf _ _ hnorm, hg _ _ hnorm] at e0
  rw [hfh _ _ hnorm, hgh _ _ hnorm] at e1
  fin_cases j
  exacts [e0, e1, e2, e3]

/-- **Radial-shell reconstruction.** Under `CKMRV n k₀`, every rapidly decreasing sample
quadruple `a` is the shell data of exactly one radial Schwartz function `f`; this `f` takes the
value `a (k, 0)` and its Fourier transform the value `a (k, 1)` at every point of the sphere
`‖x‖ = √(2k)`, `k ≥ k₀`. -/
theorem radialShell_reconstruction (hC : CKMRV n k₀) (a : RapidSampleData k₀) :
    ∃! f : RadialSchwartz n, coeffs n k₀ f.1 = a.1 ∧
      ∀ (k : Set.Ici k₀) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ = Real.sqrt (2 * (k : ℕ)) →
        f.1 x = a.1 (k, 0) ∧ fhat f.1 x = a.1 (k, 1) := by
  obtain ⟨f, hf⟩ := exists_coeffs_eq hC a
  refine ⟨f, ⟨hf, fun k x hx => ?_⟩, fun g hg => eq_of_coeffs_eq hC (hg.1.trans hf.symm)⟩
  have hnorm : ‖x‖ = ‖(realIncl (Real.sqrt (2 * (k : ℕ))) : EuclideanSpace ℝ (Fin n))‖ := by
    rw [norm_realIncl, hx, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h0 := congrFun hf (k, 0)
  have h1 := congrFun hf (k, 1)
  simp only [coeffs, Function.uncurry_apply_pair] at h0 h1
  exact ⟨(f.2 _ _ hnorm).trans h0, ((Radial.fourier f.2) _ _ hnorm).trans h1⟩

/-- **`ℝ⁸`, shells `√(2k)`, `k ≥ 1`.** -/
theorem radialShell_eight :
    (∀ a : RapidSampleData 1, ∃! f : RadialSchwartz 8, coeffs 8 1 f.1 = a.1 ∧
      ∀ (k : Set.Ici 1) (x : EuclideanSpace ℝ (Fin 8)), ‖x‖ = Real.sqrt (2 * (k : ℕ)) →
        f.1 x = a.1 (k, 0) ∧ fhat f.1 x = a.1 (k, 1)) ∧
    ∀ f g : RadialSchwartz 8, coeffs 8 1 f.1 = coeffs 8 1 g.1 → f = g :=
  ⟨radialShell_reconstruction ckmrv_interpolation.1,
    fun _ _ h => eq_of_coeffs_eq ckmrv_interpolation.1 h⟩

/-- **`ℝ²⁴`, shells `√(2k)`, `k ≥ 2`.** -/
theorem radialShell_twentyFour :
    (∀ a : RapidSampleData 2, ∃! f : RadialSchwartz 24, coeffs 24 2 f.1 = a.1 ∧
      ∀ (k : Set.Ici 2) (x : EuclideanSpace ℝ (Fin 24)), ‖x‖ = Real.sqrt (2 * (k : ℕ)) →
        f.1 x = a.1 (k, 0) ∧ fhat f.1 x = a.1 (k, 1)) ∧
    ∀ f g : RadialSchwartz 24, coeffs 24 2 f.1 = coeffs 24 2 g.1 → f = g :=
  ⟨radialShell_reconstruction ckmrv_interpolation.2,
    fun _ _ h => eq_of_coeffs_eq ckmrv_interpolation.2 h⟩

end RadialShell

end MathlibExt.Analysis.Scattering.PackingLimitedTomography
