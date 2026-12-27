/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# High-Frequency Eikonal Travel-Time Tomography in `ℝ³`

Track J, rung J3. Contrast `η : ℝ³ → ℝ`, refractive index (slowness) `n = √(1 + η)`, eikonal
`‖∇φ‖² = 1 + η`, travel time `T(γ) = ∫_γ n ds` along a path.

## Main results

1. **Eikonal and Fermat** (`phase_sub_le_travelTime`, `phase_sub_eq_travelTime`,
   `norm_deriv_of_isCharacteristic`): for a global `C¹` solution `φ` of the eikonal equation
   (existence, i.e. no caustics, is a HYPOTHESIS), the phase increment along any `C¹` path of speed
   `≤ 1` is at most its travel time, with equality along characteristics `γ' = ∇φ/‖∇φ‖` (which
   have unit speed when `η > -1`). So characteristics minimise travel time.
2. **Exact eikonal witness** (`stratPhase_eikonal`, `isCharacteristic_ray_strat`,
   `strat_travelTime_minimal`): in a medium stratified along a unit `θ`, the explicit phase
   `φ(x) = ∫₀^{⟪θ,x⟫} √(1 + η₁)` solves the eikonal globally, straight rays along `θ` are
   characteristics, and their travel time is the least among all competitor paths.
3. **Linearised travel time** (`abs_travelTime_ray_sub_le`, `hasDerivAt_travelTime_smul`,
   `phase_sub_le_lin`): along a straight ray `ℓ` of length `L`,
   `|T(ℓ) - L - ½ ∫_ℓ η| ≤ ½ ∫_ℓ η²` (`η ≥ -1`), the Gâteaux derivative of `ε ↦ T(εη)` at `0`
   is `δT_lin = ½ ∫_ℓ η`, and the true eikonal phase never exceeds `L + δT_lin`.
4. **Fourier slice and closed-form inversion** (`fourier_xray`, `xray_inversion`,
   `xray_injective`, `xray_eq_two_mul_linTravelTime`): for every linear-isometry frame `Q`, the
   2D Fourier transform of the line integrals of direction `θ = Q e₀` is `𝓕 η` on `θ⊥`; choosing
   for each frequency `ξ` the reflection frame `sliceFrame ξ` whose slice plane contains `ξ`
   gives `η = 𝓕⁻¹[ξ ↦ 𝓕₂(X_{Q_ξ} η)(‖ξ‖ e₂)]` for continuous integrable `η` with integrable
   `𝓕 η`; for `η` supported in `closedBall 0 R` each line integral is `2 δT_lin` on a chord
   of length `2R`, so linearised travel times determine `η` in closed form.
5. **WKB → Born** (`norm_wkbField_sub_bornField_le`, `wkb_residual`, `norm_wkb_residual`): the
   Born field `e^{ikL}(1 + ik δT_lin)` is the WKB field `e^{ikT}` up to
   `k² (∫_ℓ|η|)² + |k| · ½ ∫_ℓ η²`; along a ray `u = e^{ikφ}` with `φ' = n`, `n² = 1 + η`
   satisfies `u'' + k²(1 + η) u = ik n' u`, a residual of size `|k| |n'|`, i.e. `O(1/|k|)`
   relative to the `k²` terms.

## Scope (stated plainly)

* Existence of a global eikonal solution (no caustics) is assumed, not proved, except for the
  stratified witness. Ray bending is not analysed: `δT_lin` is the derivative of the
  straight-ray travel time functional, and the true first-arrival phase is bounded ABOVE by
  `L + δT_lin` with no remainder; a matching lower bound needs ray-perturbation theory and is
  NOT ATTACKED.
* The inversion is the Fourier-slice / direct Fourier inversion form; the classical filtered
  back-projection over `S²` (polar coordinates on the sphere of directions) is NOT ATTACKED.
* The WKB residual identity is one-dimensional (along the ray); the 3D WKB transport equation
  and a stationary-phase derivation of the Born/Rytov phase from the Helmholtz Green function
  are NOT ATTACKED.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set intervalIntegral FourierTransform
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D

/-- `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Slowness: `n(x) = √(1 + η(x))`. -/
def slowness (η : R3 → ℝ) (x : R3) : ℝ := Real.sqrt (1 + η x)

/-- Travel time along a path `γ` on `[0, L]` (unit speed assumed in theorems). -/
def travelTime (η : R3 → ℝ) (γ : ℝ → R3) (L : ℝ) : ℝ := ∫ s in (0 : ℝ)..L, slowness η (γ s)

/-- Straight ray from `a` in direction `θ`. -/
def ray (a θ : R3) (s : ℝ) : R3 := a + s • θ

/-- `√(1 + x) ≤ 1 + x/2` for `x ≥ -1`. -/
theorem sqrt_one_add_le {x : ℝ} (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg x]

/-- Second-order Taylor bound `|√(1 + x) - 1 - x/2| ≤ x²/2` for `x ≥ -1`. -/
theorem abs_sqrt_one_add_sub_le {x : ℝ} (hx : -1 ≤ x) :
    |Real.sqrt (1 + x) - 1 - x / 2| ≤ x ^ 2 / 2 := by
  have h0 : 0 ≤ 1 + x := by linarith
  set r := Real.sqrt (1 + x) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = 1 + x := Real.sq_sqrt h0
  have hle := sqrt_one_add_le hx
  rw [abs_of_nonpos (by linarith)]
  -- 1 + x/2 - r = (r - 1)^2 / 2 and |r - 1| ≤ |x|
  have hx' : x = r ^ 2 - 1 := by linarith
  have h1 : (r - 1) ^ 2 ≤ x ^ 2 := by
    rw [hx']
    have : (r ^ 2 - 1) ^ 2 = (r - 1) ^ 2 * (r + 1) ^ 2 := by ring
    rw [this]
    have : 1 ≤ (r + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (r - 1)]
  nlinarith

/-- First-order bound `|√(1 + x) - 1| ≤ |x|` for `x ≥ -1`. -/
theorem abs_sqrt_one_add_sub_one_le {x : ℝ} (hx : -1 ≤ x) :
    |Real.sqrt (1 + x) - 1| ≤ |x| := by
  have h0 : 0 ≤ 1 + x := by linarith
  have hrr : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt h0
  have hr0 := Real.sqrt_nonneg (1 + x)
  have hx' : |x| = |Real.sqrt (1 + x) - 1| * (Real.sqrt (1 + x) + 1) := by
    rw [← abs_of_pos (by linarith : (0:ℝ) < Real.sqrt (1 + x) + 1), ← abs_mul]
    congr 1; nlinarith
  rw [hx']
  nlinarith [abs_nonneg (Real.sqrt (1 + x) - 1)]


/-- Under the eikonal equation `‖Dφ‖² = 1 + η`, the slowness is `‖Dφ‖`. -/
theorem slowness_eq_norm_fderiv {φ η : R3 → ℝ} (hEik : ∀ x, ‖fderiv ℝ φ x‖ ^ 2 = 1 + η x)
    (x : R3) : slowness η x = ‖fderiv ℝ φ x‖ := by
  rw [slowness, ← hEik x, Real.sqrt_sq (norm_nonneg _)]

/-- Under a `C¹` eikonal solution the slowness is continuous along continuous paths. -/
theorem continuous_slowness_comp {φ η : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hEik : ∀ x, ‖fderiv ℝ φ x‖ ^ 2 = 1 + η x) {γ : ℝ → R3} (hγ : Continuous γ) :
    Continuous fun s => slowness η (γ s) := by
  simp_rw [slowness_eq_norm_fderiv hEik]
  exact ((hφ.continuous_fderiv one_ne_zero).comp hγ).norm

/-- Phase increment along a `C¹` path is the integral of `Dφ(γ) γ'`. -/
theorem phase_sub_eq_integral {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) {γ : ℝ → R3}
    (hγ : ContDiff ℝ 1 γ) (L : ℝ) :
    φ (γ L) - φ (γ 0) = ∫ s in (0 : ℝ)..L, fderiv ℝ φ (γ s) (deriv γ s) := by
  have hd : ∀ s, HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ s) (deriv γ s)) s := fun s =>
    ((hφ.differentiable one_ne_zero) (γ s)).hasFDerivAt.comp_hasDerivAt s
      ((hγ.differentiable one_ne_zero) s).hasDerivAt
  have hc : Continuous fun s => fderiv ℝ φ (γ s) (deriv γ s) :=
    ((hφ.continuous_fderiv one_ne_zero).comp hγ.continuous).clm_apply (hγ.continuous_deriv le_rfl)
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]

/-- **Fermat's principle (eikonal form).** If `φ` is a global `C¹` solution of the eikonal
equation `‖∇φ‖² = 1 + η` (existence without caustics is a hypothesis), then along every `C¹` path
of speed `≤ 1` the phase increment is at most the travel time. -/
theorem phase_sub_le_travelTime {φ η : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hEik : ∀ x, ‖fderiv ℝ φ x‖ ^ 2 = 1 + η x) {γ : ℝ → R3} (hγ : ContDiff ℝ 1 γ)
    (hspeed : ∀ s, ‖deriv γ s‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    φ (γ L) - φ (γ 0) ≤ travelTime η γ L := by
  rw [phase_sub_eq_integral hφ hγ, travelTime]
  have hc : Continuous fun s => fderiv ℝ φ (γ s) (deriv γ s) :=
    ((hφ.continuous_fderiv one_ne_zero).comp hγ.continuous).clm_apply (hγ.continuous_deriv le_rfl)
  refine integral_mono_on hL (hc.intervalIntegrable _ _)
    ((continuous_slowness_comp hφ hEik hγ.continuous).intervalIntegrable _ _) fun s _ => ?_
  rw [slowness_eq_norm_fderiv hEik]
  calc fderiv ℝ φ (γ s) (deriv γ s) ≤ ‖fderiv ℝ φ (γ s) (deriv γ s)‖ := Real.le_norm_self _
    _ ≤ ‖fderiv ℝ φ (γ s)‖ * ‖deriv γ s‖ := (fderiv ℝ φ (γ s)).le_opNorm _
    _ ≤ ‖fderiv ℝ φ (γ s)‖ * 1 := by gcongr; exact hspeed s
    _ = _ := mul_one _

/-- A ray of the eikonal: `γ' = ∇φ / ‖∇φ‖` (unit speed, along the gradient). -/
def IsCharacteristic (φ : R3 → ℝ) (γ : ℝ → R3) : Prop :=
  ∀ s, deriv γ s = ‖gradient φ (γ s)‖⁻¹ • gradient φ (γ s)

/-- **Travel time = phase along characteristics.** On a ray of the eikonal the phase increment
equals the travel time; with `phase_sub_le_travelTime`, rays minimise travel time. -/
theorem phase_sub_eq_travelTime {φ η : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hEik : ∀ x, ‖fderiv ℝ φ x‖ ^ 2 = 1 + η x) {γ : ℝ → R3} (hγ : ContDiff ℝ 1 γ)
    (hchar : IsCharacteristic φ γ) (L : ℝ) :
    φ (γ L) - φ (γ 0) = travelTime η γ L := by
  rw [phase_sub_eq_integral hφ hγ, travelTime]
  refine integral_congr fun s _ => ?_
  rw [hchar s, slowness_eq_norm_fderiv hEik, map_smul, smul_eq_mul]
  have hg : fderiv ℝ φ (γ s) (gradient φ (γ s)) = ‖gradient φ (γ s)‖ ^ 2 := by
    rw [gradient, InnerProductSpace.toDual_symm_apply.symm, real_inner_self_eq_norm_sq]
  have hn : ‖gradient φ (γ s)‖ = ‖fderiv ℝ φ (γ s)‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  rw [hg, hn]
  rcases eq_or_ne ‖fderiv ℝ φ (γ s)‖ 0 with h | h
  · rw [h]; simp
  · field_simp

/-- Characteristics have unit speed where `η > -1`. -/
theorem norm_deriv_of_isCharacteristic {φ η : R3 → ℝ}
    (hEik : ∀ x, ‖fderiv ℝ φ x‖ ^ 2 = 1 + η x) (hpos : ∀ x, -1 < η x) {γ : ℝ → R3}
    (hchar : IsCharacteristic φ γ) (s : ℝ) : ‖deriv γ s‖ = 1 := by
  have hn : ‖gradient φ (γ s)‖ = ‖fderiv ℝ φ (γ s)‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  have h0 : ‖fderiv ℝ φ (γ s)‖ ≠ 0 := by
    intro h; have := hEik (γ s); rw [h] at this; linarith [hpos (γ s)]
  rw [hchar s, norm_smul, norm_inv, norm_norm, hn, inv_mul_cancel₀ h0]


/-- The straight ray has velocity `θ`. -/
theorem deriv_ray (a θ : R3) (s : ℝ) : deriv (ray a θ) s = θ := by
  have : HasDerivAt (ray a θ) θ s := by
    have := ((hasDerivAt_id s).smul_const θ).const_add a
    simp only [id, one_smul] at this
    exact this
  exact this.deriv

/-- The straight ray is `C¹`. -/
theorem contDiff_ray (a θ : R3) : ContDiff ℝ 1 (ray a θ) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- The straight ray is continuous. -/
theorem continuous_ray (a θ : R3) : Continuous (ray a θ) := (contDiff_ray a θ).continuous

/-- Linearised travel time `δT_lin = ½ ∫_ℓ η ds` along the straight ray. -/
def linTravelTime (η : R3 → ℝ) (a θ : R3) (L : ℝ) : ℝ :=
  (1 / 2) * ∫ s in (0 : ℝ)..L, η (ray a θ s)

/-- **Linearised travel time, with quadratic remainder.** For a continuous contrast `η ≥ -1`,
the straight-ray travel time `T = ∫_ℓ √(1 + η)` satisfies
`|T - L - ½ ∫_ℓ η| ≤ ½ ∫_ℓ η²`. -/
theorem abs_travelTime_ray_sub_le {η : R3 → ℝ} (hη : Continuous η) (hη1 : ∀ x, -1 ≤ η x)
    (a θ : R3) {L : ℝ} (hL : 0 ≤ L) :
    |travelTime η (ray a θ) L - L - linTravelTime η a θ L| ≤
      (1 / 2) * ∫ s in (0 : ℝ)..L, η (ray a θ s) ^ 2 := by
  have hc : Continuous fun s => η (ray a θ s) := hη.comp (continuous_ray a θ)
  have hcs : Continuous fun s => slowness η (ray a θ s) :=
    Real.continuous_sqrt.comp (continuous_const.add hc)
  have heq : travelTime η (ray a θ) L - L - linTravelTime η a θ L =
      ∫ s in (0 : ℝ)..L, (slowness η (ray a θ s) - 1 - η (ray a θ s) / 2) := by
    rw [travelTime, linTravelTime, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_const, intervalIntegral.integral_div]
    · simp; ring
    all_goals first
      | exact hcs.intervalIntegrable _ _
      | exact intervalIntegrable_const
      | exact (hc.div_const _).intervalIntegrable _ _
      | exact (hcs.sub continuous_const).intervalIntegrable _ _
  rw [heq, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hL).trans
    (integral_mono_on hL ?_ ?_ fun s _ => ?_)
  · exact (((hcs.sub continuous_const).sub (hc.div_const _)).abs).intervalIntegrable _ _
  · exact (continuous_const.mul (hc.pow 2)).intervalIntegrable _ _
  · have := abs_sqrt_one_add_sub_le (hη1 (ray a θ s))
    rw [slowness]; linarith

/-- **`δT_lin` is the derivative of the travel time.** For a bounded continuous contrast, the
Gâteaux derivative of `ε ↦ T(εη)` at `ε = 0` along the straight ray is `½ ∫_ℓ η`. -/
theorem hasDerivAt_travelTime_smul {η : R3 → ℝ} (hη : Continuous η) {B : ℝ}
    (hB : ∀ x, |η x| ≤ B) (a θ : R3) {L : ℝ} (hL : 0 ≤ L) :
    HasDerivAt (fun ε : ℝ => travelTime (fun x => ε * η x) (ray a θ) L)
      (linTravelTime η a θ L) 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hF0 : travelTime (fun x => (0 : ℝ) * η x) (ray a θ) L = L := by
    simp [travelTime, slowness]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound ((1 / 2) * ∫ s in (0 : ℝ)..L, η (ray a θ s) ^ 2) ?_
  have hnb : ∀ᶠ h : ℝ in nhds 0, |h| < 1 / (B + 1) :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hnb] with h hh
  have hεη : ∀ x, -1 ≤ (0 + h) * η x := fun x => by
    have h1 : |h * η x| ≤ |h| * B := by rw [abs_mul]; gcongr; exact hB x
    have h2 : |h| * B ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hh; nlinarith [abs_nonneg h]
    rw [zero_add]; linarith [neg_abs_le (h * η x)]
  have hc : Continuous fun x => (0 + h) * η x := continuous_const.mul hη
  have key := abs_travelTime_ray_sub_le hc hεη a θ hL
  have hlin : linTravelTime (fun x => (0 + h) * η x) a θ L = h * linTravelTime η a θ L := by
    simp only [linTravelTime, zero_add, intervalIntegral.integral_const_mul]; ring
  have hsq : (∫ s in (0 : ℝ)..L, ((0 + h) * η (ray a θ s)) ^ 2) =
      h ^ 2 * ∫ s in (0 : ℝ)..L, η (ray a θ s) ^ 2 := by
    simp only [zero_add, mul_pow, intervalIntegral.integral_const_mul]
  rw [hlin, hsq] at key
  rw [hF0, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (sq_nonneg h)]
  calc |travelTime (fun x => (0 + h) * η x) (ray a θ) L - L - h * linTravelTime η a θ L|
      ≤ 1 / 2 * (h ^ 2 * ∫ s in (0 : ℝ)..L, η (ray a θ s) ^ 2) := key
    _ = _ := by ring

/-- The true eikonal phase never exceeds the linearised straight-ray travel time (no remainder):
`φ(a + Lθ) - φ(a) ≤ L + ½ ∫_ℓ η` for every unit (or shorter) direction `θ`. -/
theorem phase_sub_le_lin {φ η : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hEik : ∀ x, ‖fderiv ℝ φ x‖ ^ 2 = 1 + η x) (a θ : R3) (hθ : ‖θ‖ ≤ 1) {L : ℝ}
    (hL : 0 ≤ L) : φ (a + L • θ) - φ a ≤ L + linTravelTime η a θ L := by
  have hη1 : ∀ x, -1 ≤ η x := fun x => by nlinarith [hEik x, sq_nonneg ‖fderiv ℝ φ x‖]
  have hc : Continuous fun s => η (ray a θ s) := by
    have : η = fun x => ‖fderiv ℝ φ x‖ ^ 2 - 1 := funext fun x => by linarith [hEik x]
    rw [this]; exact (((hφ.continuous_fderiv one_ne_zero).norm.pow 2).sub
      continuous_const).comp (continuous_ray a θ)
  have h1 := phase_sub_le_travelTime hφ hEik (contDiff_ray a θ)
    (fun s => by rw [deriv_ray]; exact hθ) hL
  have h2 : travelTime η (ray a θ) L ≤ L + linTravelTime η a θ L := by
    rw [travelTime, linTravelTime, ← intervalIntegral.integral_const_mul]
    have : L + ∫ s in (0 : ℝ)..L, (1 / 2) * η (ray a θ s) =
        ∫ s in (0 : ℝ)..L, (1 + (1 / 2) * η (ray a θ s)) := by
      rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ))
        (g := fun s => (1 / 2) * η (ray a θ s)) intervalIntegrable_const
        ((continuous_const.mul hc).intervalIntegrable _ _)]
      simp
    rw [this]
    refine integral_mono_on hL
      ((Real.continuous_sqrt.comp (continuous_const.add hc)).intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul hc)).intervalIntegrable _ _) fun s _ => ?_
    have := sqrt_one_add_le (hη1 (ray a θ s))
    rw [slowness]; linarith
  simpa [ray] using h1.trans h2


/-! ### Stratified media: an exact global eikonal solution (non-vacuity) -/

/-- Phase of a medium stratified along the unit vector `θ`: `φ(x) = ∫₀^{⟪θ,x⟫} √(1 + η₁ t) dt`. -/
def stratPhase (η₁ : ℝ → ℝ) (θ : R3) (x : R3) : ℝ :=
  ∫ t in (0 : ℝ)..⟪θ, x⟫, Real.sqrt (1 + η₁ t)

/-- The stratified contrast `η(x) = η₁ ⟪θ, x⟫`. -/
def stratContrast (η₁ : ℝ → ℝ) (θ : R3) (x : R3) : ℝ := η₁ ⟪θ, x⟫

/-- Derivative of the stratified phase: `Dφ(x) = √(1 + η₁⟪θ,x⟫) ⟪θ, ·⟫`. -/
theorem hasFDerivAt_stratPhase {η₁ : ℝ → ℝ} (hη₁ : Continuous η₁) (θ x : R3) :
    HasFDerivAt (stratPhase η₁ θ) (Real.sqrt (1 + η₁ ⟪θ, x⟫) • innerSL ℝ θ) x := by
  have hc : Continuous fun t => Real.sqrt (1 + η₁ t) :=
    Real.continuous_sqrt.comp (continuous_const.add hη₁)
  have hF := (hc.integral_hasStrictDerivAt 0 ⟪θ, x⟫).hasDerivAt
  have hL : HasFDerivAt (fun y : R3 => ⟪θ, y⟫) (innerSL ℝ θ) x := (innerSL ℝ θ).hasFDerivAt
  exact hF.comp_hasFDerivAt x hL

/-- `fderiv` of the stratified phase. -/
theorem fderiv_stratPhase {η₁ : ℝ → ℝ} (hη₁ : Continuous η₁) (θ : R3) :
    fderiv ℝ (stratPhase η₁ θ) = fun x => Real.sqrt (1 + η₁ ⟪θ, x⟫) • innerSL ℝ θ :=
  funext fun x => (hasFDerivAt_stratPhase hη₁ θ x).fderiv

/-- The stratified phase is `C¹`. -/
theorem contDiff_stratPhase {η₁ : ℝ → ℝ} (hη₁ : Continuous η₁) (θ : R3) :
    ContDiff ℝ 1 (stratPhase η₁ θ) := by
  rw [contDiff_one_iff_fderiv, fderiv_stratPhase hη₁]
  refine ⟨fun x => (hasFDerivAt_stratPhase hη₁ θ x).differentiableAt, ?_⟩
  exact ((Real.continuous_sqrt.comp (continuous_const.add hη₁)).comp
    (continuous_const.inner continuous_id)).smul continuous_const

/-- **Exact eikonal witness.** In a medium stratified along a unit `θ` with `η₁ ≥ -1`
continuous, `stratPhase` is a global `C¹` solution of `‖∇φ‖² = 1 + η` (no caustics). -/
theorem stratPhase_eikonal {η₁ : ℝ → ℝ} (hη₁ : Continuous η₁) (hη1 : ∀ t, -1 ≤ η₁ t)
    {θ : R3} (hθ : ‖θ‖ = 1) (x : R3) :
    ‖fderiv ℝ (stratPhase η₁ θ) x‖ ^ 2 = 1 + stratContrast η₁ θ x := by
  rw [fderiv_stratPhase hη₁, norm_smul, innerSL_apply_norm, hθ, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith [hη1 ⟪θ, x⟫]),
    stratContrast]

/-- Gradient of the stratified phase: `∇φ(x) = √(1 + η₁⟪θ,x⟫) θ`. -/
theorem gradient_stratPhase {η₁ : ℝ → ℝ} (hη₁ : Continuous η₁) (θ x : R3) :
    gradient (stratPhase η₁ θ) x = Real.sqrt (1 + η₁ ⟪θ, x⟫) • θ := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have : InnerProductSpace.toDual ℝ R3 θ = innerSL ℝ θ := by ext; rfl
  rw [this]; exact hasFDerivAt_stratPhase hη₁ θ x

/-- In a stratified medium with `η₁ > -1`, the straight rays along `θ` are characteristics,
so their travel time equals the phase increment and is the least among all `C¹` paths of speed
`≤ 1` between the same points (Fermat). -/
theorem isCharacteristic_ray_strat {η₁ : ℝ → ℝ} (hη₁ : Continuous η₁) (hpos : ∀ t, -1 < η₁ t)
    {θ : R3} (hθ : ‖θ‖ = 1) (a : R3) : IsCharacteristic (stratPhase η₁ θ) (ray a θ) := by
  intro s
  rw [deriv_ray, gradient_stratPhase hη₁, norm_smul, hθ, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith [hpos ⟪θ, ray a θ s⟫])).ne', one_smul]

/-- Stratified travel time: exact, equal to the phase, and below every competitor path. -/
theorem strat_travelTime_minimal {η₁ : ℝ → ℝ} (hη₁ : Continuous η₁) (hpos : ∀ t, -1 < η₁ t)
    {θ : R3} (hθ : ‖θ‖ = 1) (a : R3) {L : ℝ} (hL : 0 ≤ L) {γ : ℝ → R3} (hγ : ContDiff ℝ 1 γ)
    (hspeed : ∀ s, ‖deriv γ s‖ ≤ 1) (h0 : γ 0 = a) (hLγ : γ L = a + L • θ) :
    travelTime (stratContrast η₁ θ) (ray a θ) L ≤ travelTime (stratContrast η₁ θ) γ L := by
  have hE := stratPhase_eikonal hη₁ (fun t => (hpos t).le) hθ
  have h1 := phase_sub_eq_travelTime (contDiff_stratPhase hη₁ θ) hE (contDiff_ray a θ)
    (isCharacteristic_ray_strat hη₁ hpos hθ a) L
  have h2 := phase_sub_le_travelTime (contDiff_stratPhase hη₁ θ) hE hγ hspeed hL
  rw [h0, hLγ] at h2
  simp only [ray, zero_smul, add_zero] at h1
  linarith

/-! ### Fourier slice -/

/-- The transverse plane `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Slicing `ℝ³ ≃ ℝ × ℝ²`, `x ↦ (x₀, (x₁, x₂))`. -/
def sliceEquiv : R3 ≃ᵐ ℝ × R2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

/-- The slicing equivalence is volume preserving. -/
theorem measurePreserving_sliceEquiv : MeasurePreserving sliceEquiv volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact (h3.comp h2).comp h1

/-- Inner product in slice coordinates. -/
theorem inner_sliceEquiv_symm (p q : ℝ × R2) :
    ⟪sliceEquiv.symm p, sliceEquiv.symm q⟫ = p.1 * q.1 + ⟪p.2, q.2⟫ := by
  obtain ⟨t, y⟩ := p
  obtain ⟨s, z⟩ := q
  simp only [sliceEquiv, Nat.reduceAdd, MeasurableEquiv.piFinSuccAbove, Fin.isValue,
    Fin.zero_succAbove, Fin.insertNthEquiv_zero, MeasurableEquiv.trans_symm,
    MeasurableEquiv.symm_mk, Equiv.symm_symm, MeasurableEquiv.symm_symm,
    MeasurableEquiv.trans_apply, MeasurableEquiv.coe_mk, Fin.consEquiv_apply,
    MeasurableEquiv.toLp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fin.succ_zero_eq_one]
  change s * t + (z.ofLp 0 * y.ofLp 0 + z.ofLp 1 * y.ofLp 1) = _
  ring


/-- `‖(t, y)‖² = t² + ‖y‖²` in slice coordinates. -/
theorem norm_sliceEquiv_symm (p : ℝ × R2) : ‖sliceEquiv.symm p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sliceEquiv_symm, real_inner_self_eq_norm_sq]; ring

/-- **X-ray (line-integral) transform in a frame.** For a linear isometry `Q` of `ℝ³`, the lines
of direction `θ = Q e₀` are `t ↦ Q(t, y)`, parametrised by the transverse coordinate `y ∈ ℝ²`. -/
def xray (Q : R3 ≃ₗᵢ[ℝ] R3) (f : R3 → ℂ) (y : R2) : ℂ :=
  ∫ t : ℝ, f (Q (sliceEquiv.symm (t, y)))

/-- The direction of the lines of `xray Q`. -/
def frameDir (Q : R3 ≃ₗᵢ[ℝ] R3) : R3 := Q (sliceEquiv.symm (1, 0))

/-- An integrable `f` stays integrable on `ℝ × ℝ²` in any frame. -/
theorem integrable_comp_frame (Q : R3 ≃ₗᵢ[ℝ] R3) {f : R3 → ℂ} (hf : Integrable f) :
    Integrable (fun p : ℝ × R2 => f (Q (sliceEquiv.symm p))) := by
  have hQ : Integrable (f ∘ Q) :=
    (Q.measurePreserving.integrable_comp_emb Q.toHomeomorph.measurableEmbedding).mpr hf
  exact (measurePreserving_sliceEquiv.symm.integrable_comp_emb
    sliceEquiv.symm.measurableEmbedding).mpr hQ

/-- **Fourier slice theorem in `ℝ³`.** The 2D Fourier transform of the X-ray data of an integrable
`f` in the frame `Q` is the 3D Fourier transform of `f` on the plane `θ⊥`, `θ = Q e₀`. -/
theorem fourier_xray (Q : R3 ≃ₗᵢ[ℝ] R3) {f : R3 → ℂ} (hf : Integrable f) (ζ : R2) :
    𝓕 (xray Q f) ζ = 𝓕 f (Q (sliceEquiv.symm (0, ζ))) := by
  rw [← Real.fourier_comp_linearIsometry, Real.fourier_eq, Real.fourier_eq]
  have hg := integrable_comp_frame Q hf
  rw [← (measurePreserving_sliceEquiv.symm).integral_comp sliceEquiv.symm.measurableEmbedding]
  simp_rw [inner_sliceEquiv_symm, Function.comp_apply, mul_zero, zero_add]
  rw [Measure.volume_eq_prod, integral_prod_symm]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [xray]
    simp only [Circle.smul_def]
    rw [MeasureTheory.integral_smul]
  · rw [← Measure.volume_eq_prod]
    refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc : Continuous fun p : ℝ × R2 => 𝐞 (-⟪p.2, ζ⟫) :=
        Real.continuous_fourierChar.comp (continuous_snd.inner continuous_const).neg
      exact hc.aestronglyMeasurable.smul hg.aestronglyMeasurable
    · simp [Circle.norm_smul]


/-- The first transverse unit vector of the slice plane. -/
def e2 : R2 := EuclideanSpace.single 0 1

/-- `‖(0, ζ)‖ = ‖ζ‖`. -/
theorem norm_sliceEquiv_symm_zero (ζ : R2) : ‖sliceEquiv.symm (0, ζ)‖ = ‖ζ‖ := by
  have h := norm_sliceEquiv_symm (0, ζ)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- For every frequency `ξ`, a reflection frame whose slice plane contains `ξ`: it sends
`(0, ‖ξ‖ e₂)` to `ξ`. -/
def sliceFrame (ξ : R3) : R3 ≃ₗᵢ[ℝ] R3 :=
  Submodule.reflection (ℝ ∙ (sliceEquiv.symm (0, ‖ξ‖ • e2) - ξ))ᗮ

/-- `sliceFrame ξ` sends `(0, ‖ξ‖ e₂)` to `ξ`. -/
theorem sliceFrame_apply (ξ : R3) : sliceFrame ξ (sliceEquiv.symm (0, ‖ξ‖ • e2)) = ξ := by
  refine Submodule.reflection_sub ?_
  rw [norm_sliceEquiv_symm_zero, norm_smul, norm_norm, e2, EuclideanSpace.single,
    PiLp.norm_single, norm_one, mul_one]

/-- The lines of every frame are orthogonal to its slice plane: `θ ⊥ Q(0, ζ)`. -/
theorem inner_frameDir (Q : R3 ≃ₗᵢ[ℝ] R3) (ζ : R2) :
    ⟪frameDir Q, Q (sliceEquiv.symm (0, ζ))⟫ = 0 := by
  rw [frameDir, LinearIsometryEquiv.inner_map_map, inner_sliceEquiv_symm]; simp

/-- **Closed-form Fourier-slice inversion of X-ray data in `ℝ³`.** A continuous integrable `f`
with integrable Fourier transform is recovered from its line integrals: at each frequency `ξ`
take the 2D Fourier transform of the X-ray data in the frame `sliceFrame ξ` at `‖ξ‖ e₂`, then
apply the inverse 3D Fourier transform. -/
theorem xray_inversion {f : R3 → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hF : Integrable (𝓕 f)) :
    f = 𝓕⁻ (fun ξ => 𝓕 (xray (sliceFrame ξ) f) (‖ξ‖ • e2)) := by
  have : (fun ξ => 𝓕 (xray (sliceFrame ξ) f) (‖ξ‖ • e2)) = 𝓕 f :=
    funext fun ξ => by rw [fourier_xray _ hf, sliceFrame_apply]
  rw [this, hc.fourierInv_fourier_eq hf hF]

/-- **Uniqueness.** Equal X-ray data in every frame force equality. -/
theorem xray_injective {f g : R3 → ℂ} (hf : Integrable f) (hfc : Continuous f)
    (hF : Integrable (𝓕 f)) (hg : Integrable g) (hgc : Continuous g) (hG : Integrable (𝓕 g))
    (h : ∀ Q, xray Q f = xray Q g) : f = g := by
  rw [xray_inversion hf hfc hF, xray_inversion hg hgc hG]; simp_rw [h]

/-- Points of the frame line through `y` have norm at least `|t|`. -/
theorem abs_le_norm_frame (Q : R3 ≃ₗᵢ[ℝ] R3) (t : ℝ) (y : R2) :
    |t| ≤ ‖Q (sliceEquiv.symm (t, y))‖ := by
  rw [LinearIsometryEquiv.norm_map]
  refine (sq_le_sq₀ (abs_nonneg t) (norm_nonneg _)).mp ?_
  rw [sq_abs, norm_sliceEquiv_symm]; nlinarith [sq_nonneg ‖y‖]


/-- The axial coordinate of `(t, y)`. -/
theorem sliceEquiv_symm_apply_zero (p : ℝ × R2) : sliceEquiv.symm p 0 = p.1 := rfl

/-- The transverse coordinates of `(t, y)`. -/
theorem sliceEquiv_symm_apply_succ (p : ℝ × R2) (j : Fin 2) :
    sliceEquiv.symm p j.succ = p.2 j := rfl

/-- Lines in slice coordinates are affine: `(t, y) = (r, y) + (t - r) e₀`. -/
theorem sliceEquiv_symm_line (t r : ℝ) (y : R2) :
    sliceEquiv.symm (t, y) = sliceEquiv.symm (r, y) + (t - r) • sliceEquiv.symm (1, 0) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [PiLp.add_apply, PiLp.smul_apply, sliceEquiv_symm_apply_zero, smul_eq_mul]; ring
  · simp [sliceEquiv_symm_apply_succ]

/-- The frame line through `y` is the straight ray from `Q(-R, y)` in direction `θ = Q e₀`. -/
theorem frame_line_eq_ray (Q : R3 ≃ₗᵢ[ℝ] R3) (t R : ℝ) (y : R2) :
    Q (sliceEquiv.symm (t, y)) = ray (Q (sliceEquiv.symm (-R, y))) (frameDir Q) (t + R) := by
  rw [sliceEquiv_symm_line t (-R) y, ray, frameDir, map_add, map_smul, sub_neg_eq_add]

/-- **X-ray data = twice the linearised travel time.** For a continuous contrast supported in
`closedBall 0 R`, every line integral of the frame `Q` equals `2 δT_lin` on the chord from
`Q(-R, y)` of length `2R` in direction `θ = Q e₀`. -/
theorem xray_eq_two_mul_linTravelTime {η : R3 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x, R < ‖x‖ → η x = 0) (Q : R3 ≃ₗᵢ[ℝ] R3) (y : R2) :
    xray Q (fun x => (η x : ℂ)) y =
      ((2 * linTravelTime η (Q (sliceEquiv.symm (-R, y))) (frameDir Q) (2 * R) : ℝ) : ℂ) := by
  rw [xray, integral_complex_ofReal]
  congr 1
  have h0 : ∀ t ∉ Icc (-R) R, η (Q (sliceEquiv.symm (t, y))) = 0 := fun t ht => by
    refine hsupp _ (lt_of_lt_of_le ?_ (abs_le_norm_frame Q t y))
    by_contra h; exact ht (abs_le.mp (not_lt.mp h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), linTravelTime]
  have := intervalIntegral.integral_comp_sub_right
    (fun t => η (Q (sliceEquiv.symm (t, y)))) (a := 0) (b := 2 * R) R
  simp only [zero_sub, show 2 * R - R = R by ring] at this
  rw [← this, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show η (Q (sliceEquiv.symm (s - R, y))) = η (ray _ _ s)
  rw [frame_line_eq_ray Q (s - R) R y, sub_add_cancel]

/-! ### WKB → Born at high frequency -/

/-- `‖e^{ia} - 1 - ia‖ ≤ a²` for real `a`. -/
theorem norm_exp_I_mul_sub_one_sub_le (a : ℝ) :
    ‖Complex.exp (Complex.I * a) - 1 - Complex.I * a‖ ≤ a ^ 2 := by
  let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * t) - 1 - Complex.I * t
  have hF : ∀ t : ℝ, HasDerivAt F (Complex.I * (Complex.exp (Complex.I * t) - 1)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
    have h2 := h1.cexp
    have := (h2.sub_const 1).sub h1
    convert this using 1; ring
  have hb : ∀ t : ℝ, t ∈ Set.uIcc 0 a → ‖Complex.I * (Complex.exp (Complex.I * t) - 1)‖ ≤ |a| := by
    intro t ht
    rw [norm_mul, Complex.norm_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs]; simpa using Set.abs_sub_left_of_mem_uIcc ht
  have := (convex_uIcc 0 a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hF t).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [F, Real.norm_eq_abs, sq_abs, sq] using this

/-- WKB phase factor of the wave received after the straight ray: `e^{ik T}`. -/
def wkbField (k : ℝ) (η : R3 → ℝ) (a θ : R3) (L : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k * travelTime η (ray a θ) L))

/-- Born (first-order) field: `e^{ikL} (1 + ik δT_lin)`. -/
def bornField (k : ℝ) (η : R3 → ℝ) (a θ : R3) (L : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k * L)) * (1 + Complex.I * (k * linTravelTime η a θ L))

/-- `|δT| ≤ ∫_ℓ |η|` for `η ≥ -1`. -/
theorem abs_travelTime_ray_sub_L_le {η : R3 → ℝ} (hη : Continuous η) (hη1 : ∀ x, -1 ≤ η x)
    (a θ : R3) {L : ℝ} (hL : 0 ≤ L) :
    |travelTime η (ray a θ) L - L| ≤ ∫ s in (0 : ℝ)..L, |η (ray a θ s)| := by
  have hc : Continuous fun s => η (ray a θ s) := hη.comp (continuous_ray a θ)
  have hcs : Continuous fun s => slowness η (ray a θ s) :=
    Real.continuous_sqrt.comp (continuous_const.add hc)
  have heq : travelTime η (ray a θ) L - L = ∫ s in (0 : ℝ)..L, (slowness η (ray a θ s) - 1) := by
    rw [travelTime, intervalIntegral.integral_sub (hcs.intervalIntegrable _ _)
      intervalIntegrable_const]
    simp
  rw [heq]
  refine (intervalIntegral.abs_integral_le_integral_abs hL).trans
    (integral_mono_on hL ((hcs.sub continuous_const).abs.intervalIntegrable _ _)
      (hc.abs.intervalIntegrable _ _) fun s _ => ?_)
  exact abs_sqrt_one_add_sub_one_le (hη1 (ray a θ s))

/-- **WKB-to-Born bridge.** The Born linearisation of the WKB field `e^{ikT}` is
`e^{ikL}(1 + ik δT_lin)`, with error at most `k² (∫_ℓ|η|)² + |k| · ½ ∫_ℓ η²`: the Born field is
the WKB field to first order in `η`, uniformly valid only while `|k| ∫_ℓ |η| ≪ 1`, whereas the
travel time `δT` itself is frequency independent (the high-`k` datum). -/
theorem norm_wkbField_sub_bornField_le {η : R3 → ℝ} (hη : Continuous η)
    (hη1 : ∀ x, -1 ≤ η x) (k : ℝ) (a θ : R3) {L : ℝ} (hL : 0 ≤ L) :
    ‖wkbField k η a θ L - bornField k η a θ L‖ ≤
      k ^ 2 * (∫ s in (0 : ℝ)..L, |η (ray a θ s)|) ^ 2 +
        |k| * ((1 / 2) * ∫ s in (0 : ℝ)..L, η (ray a θ s) ^ 2) := by
  set T := travelTime η (ray a θ) L
  set D := linTravelTime η a θ L
  have h1 := abs_travelTime_ray_sub_L_le hη hη1 a θ hL
  have h2 := abs_travelTime_ray_sub_le hη hη1 a θ hL
  have hdecomp : wkbField k η a θ L - bornField k η a θ L =
      Complex.exp (Complex.I * (k * L)) *
        ((Complex.exp (Complex.I * ((k * (T - L) : ℝ) : ℂ)) - 1 -
          Complex.I * ((k * (T - L) : ℝ) : ℂ)) + Complex.I * ((k * (T - L - D) : ℝ) : ℂ)) := by
    rw [wkbField, bornField, show (k : ℂ) * (T : ℂ) = (k : ℂ) * L + ((k * (T - L) : ℝ) : ℂ) by
      push_cast; ring, mul_add, Complex.exp_add]
    push_cast; ring
  rw [hdecomp, norm_mul, show Complex.I * ((k : ℂ) * (L : ℂ)) = ((k * L : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_exp_I_mul_sub_one_sub_le _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by
      rw [← sq_abs (T - L)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg k)
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg k)

/-- **WKB residual along a ray (1D).** If `φ' = n`, `n' = n₁` and `n² = 1 + η`, then
`u = e^{ikφ}` has `u' = ik n u` and `u'' + k²(1 + η) u = ik n' u`: the eikonal equation is
exactly the vanishing of the `k²` term, and the residual is `|k| |n'|`, i.e. `O(1/|k|)`
relative to the `k²` terms as `k → ∞`. -/
theorem wkb_residual {φ n n₁ η : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (n s) s)
    (hn : ∀ s, HasDerivAt n (n₁ s) s) (hEik : ∀ s, n s ^ 2 = 1 + η s) (k s : ℝ) :
    HasDerivAt (fun s => Complex.exp (Complex.I * (k * φ s)))
        (Complex.I * k * n s * Complex.exp (Complex.I * (k * φ s))) s ∧
      HasDerivAt (fun s => Complex.I * k * n s * Complex.exp (Complex.I * (k * φ s)))
        (Complex.I * k * n₁ s * Complex.exp (Complex.I * (k * φ s)) -
          k ^ 2 * (1 + η s) * Complex.exp (Complex.I * (k * φ s))) s := by
  have hu : ∀ s, HasDerivAt (fun s => Complex.exp (Complex.I * (k * φ s)))
      (Complex.I * k * n s * Complex.exp (Complex.I * (k * φ s))) s := by
    intro s
    have h1 : HasDerivAt (fun s => Complex.I * ((k : ℂ) * (φ s : ℂ))) (Complex.I * (k * n s)) s :=
      ((hφ s).ofReal_comp.const_mul (k : ℂ)).const_mul Complex.I
    convert h1.cexp using 1; ring
  refine ⟨hu s, ?_⟩
  have hn' : HasDerivAt (fun s => ((n s : ℝ) : ℂ)) (n₁ s) s := (hn s).ofReal_comp
  have := (hn'.const_mul (Complex.I * k)).mul (hu s)
  convert this using 1
  have h2 : ((1 + η s : ℝ) : ℂ) = (n s : ℂ) ^ 2 := by rw [← hEik s]; push_cast; ring
  push_cast at h2
  rw [h2]
  ring_nf
  rw [Complex.I_sq]; ring

/-- The WKB residual has size exactly `|k| |n'|`. -/
theorem norm_wkb_residual (k n₁s ηs : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖(Complex.I * k * n₁s * u - k ^ 2 * (1 + ηs) * u) + k ^ 2 * (1 + ηs) * u‖ = |k| * |n₁s| := by
  rw [sub_add_cancel, norm_mul, hu, mul_one, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

end MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D
