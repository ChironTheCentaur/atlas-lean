/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

/-! # Conformal slice-area inequality on a curved Herglotz ball, and `c ≡ 1` under an
equal-area hypothesis

The background is the simple radial metric `g₀ = n(‖x‖)² |dx|²` on the ball of radius `R`
(`IsSimpleHerglotzRadial`), and `g₁ = c² g₀` is a conformal perturbation by a continuous `c ≥ 0`.
Write `d₀ = radialBdryDist` and `d_c = confBdryDist` (the infimum of `∫ c(γ) n(‖γ‖) ‖γ'‖` over
admissible curves) for the two boundary distances. Everything is stated on one central slice, the
disc of radius `R` in the plane of an orthonormal pair `(u₁, u₂)`; `sliceArea n R f u₁ u₂` is the
`g₀`-area integral of `f` over that disc in polar coordinates, so `sliceArea 1` is its `g₀`-area
and `sliceArea c²` its `g₁`-area.

## Main results

* `fan_santalo_weighted`, `fan_santalo` (rung 1): an in-plane Santaló identity for `g₀`. The
  X-ray of `f ≥ 0` along the minimizing geodesic with Clairaut parameter `p`, rotated by `θ`
  (`fanXRay`, D6's `exists_minimizing_clairaut_xray` in the rotated frame), integrates over
  `p ∈ (0, ρ(R))`, `θ ∈ (0, 2π]` to `π · sliceArea f`; with a weight `m(p)` the inner kernel is
  `2 ∫₀^{ρ(r)} m(p) / √(ρ(r)² - p²) dp`.
* `conformal_slice_mean_ge`, `conformal_slice_area_ge` (rung 2): if `d_c ≥ d₀` on boundary pairs,
  then on every central slice `∫ c dA₀ ≥ A₀` and `area_{g₁} ≥ area_{g₀}`.
* `conformal_slice_eq_one_of_area_le`: if in addition the slice's `g₁`-area is NOT LARGER than its
  `g₀`-area, then `c ≡ 1` on the slice; `conformal_ball_eq_one_of_slice_area_le`: with that
  hypothesis on every central slice (dimension `≥ 2`), `c ≡ 1` on the closed ball.
* `area_hypothesis_needed`: `c ≡ 2` has `d_c ≥ d₀` and is not `1`, so the area hypothesis can't
  be dropped from the equality statements.

## What it does not claim

This is NOT boundary rigidity: `d_c = d₀` alone is not shown to force `c ≡ 1`. The equality case
assumes the area comparison. The areas are those of 2D central slices, not the 3D volume (the
volume form needs a second weight and is not built). The background `g₀` is radial; Santaló's
formula for a general (non-radial) `g₁` is not formalized.

The hypothesis `d_c ≥ d₀` holds trivially for `c ≥ 1`, where the conclusions are immediate; the
inequality has content only when `c < 1` somewhere, and no such example is formalized here. The
results hold in any real inner product space (dimension `≥ 2` for the ball corollary); the name
follows the 3D curved Herglotz series.

Known on paper: Croke, J. Differential Geom. 33 (1991) 445–464 (conformal volume inequality via
Santaló's formula, and with it conformal rigidity; statement not re-read against the source);
Mukhometov, Dokl. Akad. Nauk SSSR 232 (1977) and Sibirsk. Mat. Zh. 22 (1981) (2D);
Mukhometov–Romanov, Dokl. Akad. Nauk SSSR 243 (1978) and Beylkin, Zap. Nauchn. Sem. LOMI 84
(1979) (conformal uniqueness in dimension n). This file formalizes the slice inequality for radial
simple `g₀`; conformal rigidity itself is not formalized.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The unit direction at angle `a` in the plane spanned by the orthonormal pair `(u₁, u₂)`. -/
def planeDir (u₁ u₂ : V) (a : ℝ) : V := Real.cos a • u₁ + Real.sin a • u₂

/-- The turning angle of the Clairaut ray with parameter `p` at radius `r`. -/
def clairautPhase (n : ℝ → ℝ) (R p r : ℝ) : ℝ :=
  ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))

/-- The fan-beam form of the geodesic X-ray of `f` along the Clairaut ray with parameter `p`
in the plane of `(u₁, u₂)`, rotated by the angle `θ`. -/
def fanXRay (n : ℝ → ℝ) (R : ℝ) (f : V → ℝ) (u₁ u₂ : V) (p θ : ℝ) : ℝ :=
  ∫ r in Ioo (turn n R p) R,
    (f (r • planeDir u₁ u₂ (θ + clairautPhase n R p r)) +
      f (r • planeDir u₁ u₂ (θ - clairautPhase n R p r))) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))

/-- The `g₀`-area integral of `f` over the central disc of radius `R` in the plane of
`(u₁, u₂)`, in polar coordinates: `∫₀^R (∫₀^{2π} f(r e(θ)) dθ) n(r)² r dr`. -/
def sliceArea (n : ℝ → ℝ) (R : ℝ) (f : V → ℝ) (u₁ u₂ : V) : ℝ :=
  ∫ r in (0 : ℝ)..R, (∫ θ in (0 : ℝ)..(2 * π), f (r • planeDir u₁ u₂ θ)) * (n r ^ 2 * r)

omit [CompleteSpace V] in
theorem planeDir_rotate (u₁ u₂ : V) (θ a : ℝ) :
    Real.cos a • planeDir u₁ u₂ θ + Real.sin a • planeDir u₁ u₂ (θ + π / 2) =
      planeDir u₁ u₂ (θ + a) := by
  simp only [planeDir, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_zero, mul_one, zero_sub, smul_add, smul_smul, sub_smul, add_smul, neg_smul]
  module

omit [CompleteSpace V] in
theorem planeDir_orthonormal {u₁ u₂ : V} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hu₁₂ : inner ℝ u₁ u₂ = 0) (θ : ℝ) :
    ‖planeDir u₁ u₂ θ‖ = 1 ∧ ‖planeDir u₁ u₂ (θ + π / 2)‖ = 1 ∧
      inner ℝ (planeDir u₁ u₂ θ) (planeDir u₁ u₂ (θ + π / 2)) = 0 := by
  have h21 : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact hu₁₂
  have h11 : inner ℝ u₁ u₁ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁]; norm_num
  have h22 : inner ℝ u₂ u₂ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂]; norm_num
  have hn : ∀ a, ‖planeDir u₁ u₂ a‖ = 1 := fun a => by
    have hsq : ‖planeDir u₁ u₂ a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [planeDir, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, h11, h22, hu₁₂, h21]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  refine ⟨hn θ, hn _, ?_⟩
  simp only [planeDir, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h11, h22, hu₁₂, h21, Real.cos_add, Real.sin_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

omit [CompleteSpace V] in
theorem continuous_planeDir (u₁ u₂ : V) : Continuous (planeDir u₁ u₂) := by
  unfold planeDir; fun_prop

omit [CompleteSpace V] in
/-- A continuous function is bounded on the central disc of radius `R`, uniformly in the angle. -/
theorem exists_bound_planeDisc {f : V → ℝ} (hf : Continuous f) (u₁ u₂ : V) (R : ℝ) :
    ∃ M, ∀ r ∈ Icc 0 R, ∀ a : ℝ, |f (r • planeDir u₁ u₂ a)| ≤ M := by
  have hK : IsCompact (Icc 0 R ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous fun q : ℝ × ℝ × ℝ => f (q.1 • (q.2.1 • u₁ + q.2.2 • u₂)) := by fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun r hr a => ?_⟩
  have := hM (r, Real.cos a, Real.sin a)
    ⟨hr, ⟨Real.neg_one_le_cos a, Real.cos_le_one a⟩, ⟨Real.neg_one_le_sin a, Real.sin_le_one a⟩⟩
  simpa [planeDir, Real.norm_eq_abs] using this

omit [CompleteSpace V] in
/-- Rotation average: shifting the angle does not change the full-circle integral. -/
theorem circle_integral_shift (f : V → ℝ) (u₁ u₂ : V) (r φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), f (r • planeDir u₁ u₂ (θ + φ))) =
        ∫ θ in (0 : ℝ)..(2 * π), f (r • planeDir u₁ u₂ θ) ∧
      (∫ θ in (0 : ℝ)..(2 * π), f (r • planeDir u₁ u₂ (θ - φ))) =
        ∫ θ in (0 : ℝ)..(2 * π), f (r • planeDir u₁ u₂ θ) := by
  set g : ℝ → ℝ := fun θ => f (r • planeDir u₁ u₂ θ)
  have hg : Function.Periodic g (2 * π) := fun θ => by
    simp only [g, planeDir, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h1 := hg.intervalIntegral_add_eq φ 0
  have h2 := hg.intervalIntegral_add_eq (-φ) 0
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_comp_add_right g φ]; simpa [add_comm] using h1
  · rw [intervalIntegral.integral_comp_sub_right g φ]
    simpa [sub_eq_add_neg, add_comm] using h2

/-- `∫₀^ρ dp / √(ρ² - p²) = π / 2`, as a lower Lebesgue integral. -/
theorem lintegral_inv_sqrt_sq_sub_sq {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ p in Ioo 0 ρ, ENNReal.ofReal (1 / √(ρ ^ 2 - p ^ 2)) = ENNReal.ofReal (π / 2) := by
  set g : ℝ → ℝ := fun p => arcsin (p / ρ)
  have hcont : ContinuousOn g (Icc 0 ρ) := by
    exact (Real.continuous_arcsin.comp (continuous_id.div_const ρ)).continuousOn
  have hderiv : ∀ p ∈ Ioo 0 ρ, HasDerivAt g (1 / √(ρ ^ 2 - p ^ 2)) p := by
    intro p hp
    have h1 : -1 < p / ρ := by
      have : 0 < p / ρ := div_pos hp.1 hρ
      linarith
    have h2 : p / ρ < 1 := (div_lt_one hρ).2 hp.2
    have h := (Real.hasDerivAt_arcsin h1.ne' h2.ne).comp p ((hasDerivAt_id p).div_const ρ)
    have hg : g = arcsin ∘ fun x => id x / ρ := rfl
    rw [hg]
    convert h using 1
    have hpos : 0 < ρ ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hs : √(ρ ^ 2 - p ^ 2) = ρ * √(1 - (p / ρ) ^ 2) := by
      rw [show ρ ^ 2 - p ^ 2 = ρ ^ 2 * (1 - (p / ρ) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hρ.le]
    rw [hs]; field_simp
  have hnn : ∀ p ∈ Ioo 0 ρ, 0 ≤ 1 / √(ρ ^ 2 - p ^ 2) := fun p _ => by positivity
  have hint : IntegrableOn (fun p => 1 / √(ρ ^ 2 - p ^ 2)) (Ioc 0 ρ) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn
  have hval : ∫ p in (0 : ℝ)..ρ, 1 / √(ρ ^ 2 - p ^ 2) = π / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.le hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).2 hint)]
    simp [g, hρ.ne', arcsin_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hnn)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le, hval]


/-- The Clairaut fan weight `n(r)² r / √(ρ(r)² - p²)`. -/
def fanWeight (n : ℝ → ℝ) (p r : ℝ) : ℝ := n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)

/-- Analytic facts about one Clairaut ray: the turning radius, integrability and continuity of
the fan weight, and continuity of the turning angle. -/
theorem fan_ray_facts {n ρ' : ℝ → ℝ} {R p : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) :
    turn n R p ∈ Ioo 0 R ∧ rho n (turn n R p) = p ∧
      (∀ r ∈ Ioo 0 R, turn n R p < r ↔ p < rho n r) ∧
      IntegrableOn (fanWeight n p) (Ioo (turn n R p) R) ∧
      ContinuousOn (fanWeight n p) (Ioo (turn n R p) R) ∧
      (∀ r ∈ Ioo (turn n R p) R, 0 < fanWeight n p r) ∧
      ContinuousOn (clairautPhase n R p) (Icc (turn n R p) R) := by
  obtain ⟨hm, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, hBi, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  have hiff : ∀ r ∈ Ioo 0 R, r_p < r ↔ p < rho n r := by
    intro r hr
    constructor
    · intro h; rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ h
    · intro h; by_contra hle; replace hle := not_lt.1 hle
      have := hm.monotoneOn ⟨hr.1.le, hr.2.le⟩ ⟨hrp.1.le, hrp.2.le⟩ hle
      linarith
  have hgt : ∀ r ∈ Ioo r_p R, p < rho n r := fun r hr =>
    (hiff r ⟨hrp.1.trans hr.1, hr.2⟩).1 hr.1
  have hsq : ∀ r ∈ Ioo r_p R, 0 < √(rho n r ^ 2 - p ^ 2) := fun r hr =>
    Real.sqrt_pos.2 (by nlinarith [hgt r hr, hp.1])
  have hmem : ∀ r ∈ Ioo r_p R, r ∈ Icc 0 R := fun r hr => ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
  have hρc : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  refine ⟨hrp, hρrp, hiff, ?_, ?_, ?_, ?_⟩
  · refine IntegrableOn.congr_fun (((hBi.mono_set Ioo_subset_Ioc_self).const_mul (1 / 2) :))
      (fun r hr => ?_) measurableSet_Ioo
    have hr0 : 0 < r := hrp.1.trans hr.1
    rw [rhoE_eq (hmem r hr), fanWeight, rho]
    field_simp
  · refine (((hn.mono fun r hr => hmem r hr).pow 2).mul continuousOn_id).div
      ((((hρc.mono fun r hr => hmem r hr).pow 2).sub continuousOn_const).sqrt) fun r hr =>
        (hsq r hr).ne'
  · intro r hr
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hn0 : 0 < n r := by
      have := hgt r hr; rw [rho] at this
      exact pos_of_mul_pos_right (hp.1.trans this) hr0.le
    exact div_pos (by positivity) (hsq r hr)
  · have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1

omit [CompleteSpace V] in
/-- The integrand of `fanXRay` is integrable for a continuous `f`. -/
theorem fan_integrable {n ρ' : ℝ → ℝ} {R p : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) {f : V → ℝ} (hf : Continuous f) (u₁ u₂ : V) (θ : ℝ) :
    IntegrableOn (fun r => (f (r • planeDir u₁ u₂ (θ + clairautPhase n R p r)) +
      f (r • planeDir u₁ u₂ (θ - clairautPhase n R p r))) * fanWeight n p r)
      (Ioo (turn n R p) R) := by
  obtain ⟨hrp, -, -, hwi, -, -, hΦc⟩ := fan_ray_facts hR hn hρd hρ'c hρ'pos hp
  obtain ⟨M, hM⟩ := exists_bound_planeDisc hf u₁ u₂ R
  have hΦ : ContinuousOn (clairautPhase n R p) (Ioo (turn n R p) R) :=
    hΦc.mono Ioo_subset_Icc_self
  have hc : ContinuousOn (fun r => f (r • planeDir u₁ u₂ (θ + clairautPhase n R p r)) +
      f (r • planeDir u₁ u₂ (θ - clairautPhase n R p r))) (Ioo (turn n R p) R) := by
    have hP := continuous_planeDir u₁ u₂
    refine ContinuousOn.add ?_ ?_
    · exact hf.comp_continuousOn (continuousOn_id.smul
        (hP.comp_continuousOn (continuousOn_const.add hΦ)))
    · exact hf.comp_continuousOn (continuousOn_id.smul
        (hP.comp_continuousOn (continuousOn_const.sub hΦ)))
  refine hwi.bdd_mul (c := 2 * M) (hc.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
  have hr : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
  rw [Real.norm_eq_abs]
  calc _ ≤ |f (r • planeDir u₁ u₂ (θ + clairautPhase n R p r))| +
        |f (r • planeDir u₁ u₂ (θ - clairautPhase n R p r))| := abs_add_le _ _
    _ ≤ M + M := add_le_add (hM r hr _) (hM r hr _)
    _ = 2 * M := by ring

omit [CompleteSpace V] in
theorem fanXRay_eq (n : ℝ → ℝ) (R : ℝ) (f : V → ℝ) (u₁ u₂ : V) (p θ : ℝ) :
    fanXRay n R f u₁ u₂ p θ = ∫ r in Ioo (turn n R p) R,
      (f (r • planeDir u₁ u₂ (θ + clairautPhase n R p r)) +
        f (r • planeDir u₁ u₂ (θ - clairautPhase n R p r))) * fanWeight n p r := rfl

omit [CompleteSpace V] in
/-- `fanXRay` is additive in the source. -/
theorem fanXRay_sub {n ρ' : ℝ → ℝ} {R p : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) {f g : V → ℝ} (hf : Continuous f) (hg : Continuous g)
    (u₁ u₂ : V) (θ : ℝ) :
    fanXRay n R (fun x => f x - g x) u₁ u₂ p θ =
      fanXRay n R f u₁ u₂ p θ - fanXRay n R g u₁ u₂ p θ := by
  rw [fanXRay_eq, fanXRay_eq, fanXRay_eq, ← integral_sub
    (fan_integrable hR hn hρd hρ'c hρ'pos hp hf u₁ u₂ θ)
    (fan_integrable hR hn hρd hρ'c hρ'pos hp hg u₁ u₂ θ)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring

/-- The fan-beam formula is the X-ray of `f` along an actual minimizing geodesic of `g₀`. -/
theorem exists_minimizer_fanXRay {n ρ' : ℝ → ℝ} {R p θ : ℝ} {u₁ u₂ : V} {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) (hf : Continuous f) :
    ∃ (x y : V) (c : AdmissibleRadialCurve R x y),
      x ∈ Metric.sphere (0 : V) R ∧ y ∈ Metric.sphere (0 : V) R ∧
      radialLen n c.γ c.γ' = radialBdryDist n R x y ∧
      geodesicXRayIntegral n f c.γ c.γ' = fanXRay n R f u₁ u₂ p θ := by
  obtain ⟨e₁, e₂, e₁₂⟩ := planeDir_orthonormal hu₁ hu₂ hu₁₂ θ
  obtain ⟨x, y, c, hx, hy, hmin, hI⟩ :=
    exists_minimizing_clairaut_xray hR hn hρd hρ'c hρ'pos hanti hp hπ e₁ e₂ e₁₂ hf.continuousOn
  refine ⟨x, y, c, hx, hy, hmin, hI.trans ?_⟩
  simp only [fanXRay, clairautPhase, planeDir_rotate, ← sub_eq_add_neg]


/-- The full-circle integral of `f` at radius `r` in the plane of `(u₁, u₂)`. -/
def circleInt (f : V → ℝ) (u₁ u₂ : V) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), f (r • planeDir u₁ u₂ θ)

omit [CompleteSpace V] in
theorem continuous_circleInt {f : V → ℝ} (hf : Continuous f) (u₁ u₂ : V) :
    Continuous (circleInt f u₁ u₂) := by
  have hP := continuous_planeDir u₁ u₂
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r θ => f (r • planeDir u₁ u₂ θ)) (by fun_prop) _ _

omit [CompleteSpace V] in
theorem circleInt_nonneg {f : V → ℝ} (hf0 : ∀ x, 0 ≤ f x) (u₁ u₂ : V) (r : ℝ) :
    0 ≤ circleInt f u₁ u₂ r :=
  intervalIntegral.integral_nonneg (by positivity) fun θ _ => hf0 _

omit [CompleteSpace V] in
/-- **Rotation average of one ray.** Averaging the fan-beam X-ray over the rotation angle
removes the turning angle: `∫₀^{2π} I(p, θ) dθ = ∫_{r_p}^R 2 f̄(r) w_p(r) dr`. -/
theorem lintegral_fanXRay_rotation {n ρ' : ℝ → ℝ} {R p : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) {f : V → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (u₁ u₂ : V) :
    ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (fanXRay n R f u₁ u₂ p θ) =
      ∫⁻ r in Ioo (turn n R p) R,
        ENNReal.ofReal (2 * circleInt f u₁ u₂ r * fanWeight n p r) := by
  obtain ⟨hrp, -, -, -, hwc, hwpos, hΦc⟩ := fan_ray_facts hR hn hρd hρ'c hρ'pos hp
  set G : ℝ → ℝ → ℝ := fun θ r => (f (r • planeDir u₁ u₂ (θ + clairautPhase n R p r)) +
      f (r • planeDir u₁ u₂ (θ - clairautPhase n R p r))) * fanWeight n p r with hG
  have hGnn : ∀ θ, ∀ r ∈ Ioo (turn n R p) R, 0 ≤ G θ r := fun θ r hr =>
    mul_nonneg (add_nonneg (hf0 _) (hf0 _)) (hwpos r hr).le
  have hP := continuous_planeDir u₁ u₂
  have hΦ : ContinuousOn (clairautPhase n R p) (Ioo (turn n R p) R) :=
    hΦc.mono Ioo_subset_Icc_self
  -- step 1: each ray integral as a lower integral
  have h1 : ∀ θ, ENNReal.ofReal (fanXRay n R f u₁ u₂ p θ) =
      ∫⁻ r in Ioo (turn n R p) R, ENNReal.ofReal (G θ r) := fun θ =>
    ofReal_integral_eq_lintegral_ofReal (fan_integrable hR hn hρd hρ'c hρ'pos hp hf u₁ u₂ θ)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (hGnn θ)))
  simp_rw [h1]
  -- step 2: swap the angle and radius integrals
  have hGc : ContinuousOn (Function.uncurry G) (univ ×ˢ Ioo (turn n R p) R) := by
    have hΦ2 : ContinuousOn (fun q : ℝ × ℝ => clairautPhase n R p q.2)
        (univ ×ˢ Ioo (turn n R p) R) := hΦ.comp continuous_snd.continuousOn fun q hq => hq.2
    have hw2 : ContinuousOn (fun q : ℝ × ℝ => fanWeight n p q.2)
        (univ ×ˢ Ioo (turn n R p) R) := hwc.comp continuous_snd.continuousOn fun q hq => hq.2
    refine ContinuousOn.mul (ContinuousOn.add ?_ ?_) hw2
    · exact hf.comp_continuousOn (continuous_snd.continuousOn.smul
        (hP.comp_continuousOn (continuous_fst.continuousOn.add hΦ2)))
    · exact hf.comp_continuousOn (continuous_snd.continuousOn.smul
        (hP.comp_continuousOn (continuous_fst.continuousOn.sub hΦ2)))
  have hmeas : AEMeasurable (Function.uncurry fun θ r => ENNReal.ofReal (G θ r))
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (Ioo (turn n R p) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have := (hGc.mono (prod_mono (subset_univ _) subset_rfl :
      Ioc 0 (2 * π) ×ˢ Ioo (turn n R p) R ⊆ _)).aemeasurable (μ := volume)
      (measurableSet_Ioc.prod measurableSet_Ioo)
    exact ENNReal.measurable_ofReal.comp_aemeasurable this
  rw [lintegral_lintegral_swap hmeas]
  -- step 3: for each radius, the rotation average
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hint : IntegrableOn (fun θ => G θ r) (Ioc 0 (2 * π)) := by
    have hc : Continuous fun θ => G θ r := by
      simp only [hG]; fun_prop
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun θ _ => hGnn θ r hr)),
    ← intervalIntegral.integral_of_le (by positivity)]
  congr 1
  have hci : ∀ s : ℝ → ℝ, Continuous s →
      IntervalIntegrable (fun θ => f (r • planeDir u₁ u₂ (s θ))) volume 0 (2 * π) :=
    fun s hs => (by fun_prop : Continuous fun θ => f (r • planeDir u₁ u₂ (s θ))).intervalIntegrable
      _ _
  simp only [hG]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (hci _ (by fun_prop)) (hci _ (by fun_prop)), (circle_integral_shift f u₁ u₂ r _).1,
    (circle_integral_shift f u₁ u₂ r _).2, circleInt]
  ring


/-- The fan weight with `ρ` clamped to `[0, R]`, a globally measurable version. -/
def fanWeightE (n : ℝ → ℝ) (R p r : ℝ) : ℝ := rhoE n R r ^ 2 / r / √(rhoE n R r ^ 2 - p ^ 2)

/-- The integrand of the Santaló swap in the variables `(p, r)`. -/
def santaloKernel (n : ℝ → ℝ) (R : ℝ) (f : V → ℝ) (u₁ u₂ : V) (m : ℝ → ENNReal) (p r : ℝ) :
    ENNReal :=
  m p * (if p < rhoE n R r then
    ENNReal.ofReal (2 * circleInt f u₁ u₂ r * fanWeightE n R p r) else 0)

theorem measurable_fanWeightE {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R)) :
    Measurable (Function.uncurry (fanWeightE n R)) := by
  have h1 : Measurable fun q : ℝ × ℝ => rhoE n R q.2 :=
    (rhoE_continuous hR.le hn).measurable.comp measurable_snd
  exact ((h1.pow_const 2).div measurable_snd).div
    (((h1.pow_const 2).sub (measurable_fst.pow_const 2)).sqrt)

omit [CompleteSpace V] in
theorem measurable_santaloKernel {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) {f : V → ℝ} (hf : Continuous f) (u₁ u₂ : V)
    {m : ℝ → ENNReal} (hm : Measurable m) :
    Measurable (Function.uncurry (santaloKernel n R f u₁ u₂ m)) := by
  have hρE := (rhoE_continuous hR.le hn).measurable
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < rhoE n R q.2} :=
    measurableSet_lt measurable_fst (hρE.comp measurable_snd)
  have hX : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (2 * circleInt f u₁ u₂ q.2 * fanWeightE n R q.1 q.2) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      ((continuous_circleInt hf u₁ u₂).measurable.comp measurable_snd)).mul
        (measurable_fanWeightE hR hn))
  exact (hm.comp measurable_fst).mul (Measurable.ite hS hX measurable_const)

theorem fanWeightE_eq {n : ℝ → ℝ} {R : ℝ} (p : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    fanWeightE n R p r = (n r ^ 2 * r) * (1 / √(rho n r ^ 2 - p ^ 2)) := by
  simp only [fanWeightE, rhoE_eq ⟨hr.1.le, hr.2.le⟩, rho]
  have hr0 := hr.1.ne'
  field_simp

omit [CompleteSpace V] in
/-- **In-plane weighted Santaló identity for a simple radial metric.** For a continuous
`f ≥ 0` on `V` and a measurable weight `m ≥ 0` in the ray parameter,
`∫_p m(p) ∫_θ I_f(p, θ) = ∫₀^R 2 f̄(r) n(r)² r (∫₀^{ρ(r)} m(p) / √(ρ(r)² - p²) dp) dr`,
where `I_f(p, θ)` is the X-ray of `f` along the minimizing geodesic with Clairaut parameter `p`
rotated by `θ` in the plane of `(u₁, u₂)`, and `f̄(r)` is the circle integral at radius `r`. -/
theorem fan_santalo_weighted {n ρ' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    {f : V → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (u₁ u₂ : V)
    {m : ℝ → ENNReal} (hm : Measurable m) :
    ∫⁻ p in Ioo 0 (rho n R), m p * ∫⁻ θ in Ioc 0 (2 * π),
        ENNReal.ofReal (fanXRay n R f u₁ u₂ p θ) =
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (2 * circleInt f u₁ u₂ r * (n r ^ 2 * r)) *
        ∫⁻ p in Ioo 0 (rho n r), m p * ENNReal.ofReal (1 / √(rho n r ^ 2 - p ^ 2)) := by
  obtain ⟨hmono, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hρE : Continuous (rhoE n R) := rhoE_continuous hR.le hn
  have hHm := measurable_santaloKernel hR hn hf u₁ u₂ hm
  -- step a: each ray parameter
  have ha : ∀ p ∈ Ioo 0 (rho n R), m p * ∫⁻ θ in Ioc 0 (2 * π),
      ENNReal.ofReal (fanXRay n R f u₁ u₂ p θ) =
        ∫⁻ r in Ioo 0 R, santaloKernel n R f u₁ u₂ m p r := by
    intro p hp
    obtain ⟨hrp, -, hiff, -, -, -, -⟩ := fan_ray_facts hR hn hρd hρ'c hρ'pos hp
    rw [lintegral_fanXRay_rotation hR hn hρd hρ'c hρ'pos hp hf hf0 u₁ u₂]
    have hind : ∀ r, santaloKernel n R f u₁ u₂ m p r = m p * {r | p < rhoE n R r}.indicator
          (fun r => ENNReal.ofReal (2 * circleInt f u₁ u₂ r * fanWeightE n R p r)) r :=
      fun r => by simp [santaloKernel, Set.indicator_apply]
    have hXm : Measurable fun r => {r | p < rhoE n R r}.indicator
        (fun r => ENNReal.ofReal (2 * circleInt f u₁ u₂ r * fanWeightE n R p r)) r :=
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul
        (continuous_circleInt hf u₁ u₂).measurable).mul ((measurable_fanWeightE hR hn).comp
          (measurable_const.prodMk measurable_id : Measurable fun r : ℝ => (p, r))))).indicator
        (measurableSet_lt measurable_const hρE.measurable)
    simp_rw [hind]
    rw [lintegral_const_mul _ hXm]
    congr 1
    rw [setLIntegral_indicator (measurableSet_lt measurable_const hρE.measurable)]
    have hset : {r | p < rhoE n R r} ∩ Ioo 0 R = Ioo (turn n R p) R := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rw [rhoE_eq ⟨h2.le, h3.le⟩] at h1
        exact ⟨(hiff r ⟨h2, h3⟩).2 h1, h3⟩
      · rintro ⟨h1, h3⟩
        have h2 : 0 < r := hrp.1.trans h1
        refine ⟨?_, h2, h3⟩
        rw [rhoE_eq ⟨h2.le, h3.le⟩]
        exact (hiff r ⟨h2, h3⟩).1 h1
    rw [hset]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).symm
    have hr' : r ∈ Ioo 0 R := ⟨hrp.1.trans hr.1, hr.2⟩
    rw [fanWeightE_eq p hr', fanWeight]
    ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioo ha, lintegral_lintegral_swap hHm.aemeasurable]
  -- step c: each radius
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hrI : r ∈ Icc 0 R := ⟨hr.1.le, hr.2.le⟩
  have hρr : rhoE n R r = rho n r := rhoE_eq hrI
  have hlt : rho n r < rho n R := hmono hrI ⟨hR.le, le_rfl⟩ hr.2
  have hA0 : 0 ≤ 2 * circleInt f u₁ u₂ r * (n r ^ 2 * r) :=
    mul_nonneg (mul_nonneg zero_le_two (circleInt_nonneg hf0 u₁ u₂ r))
      (mul_nonneg (sq_nonneg _) hr.1.le)
  have hind : ∀ p, santaloKernel n R f u₁ u₂ m p r = (Iio (rho n r)).indicator (fun p =>
      ENNReal.ofReal (2 * circleInt f u₁ u₂ r * (n r ^ 2 * r)) *
        (m p * ENNReal.ofReal (1 / √(rho n r ^ 2 - p ^ 2)))) p := by
    intro p
    simp only [santaloKernel, hρr, Set.indicator_apply, mem_Iio]
    split_ifs with h
    · rw [fanWeightE_eq p hr, show 2 * circleInt f u₁ u₂ r *
          (n r ^ 2 * r * (1 / √(rho n r ^ 2 - p ^ 2))) =
          (2 * circleInt f u₁ u₂ r * (n r ^ 2 * r)) * (1 / √(rho n r ^ 2 - p ^ 2)) by ring,
        ENNReal.ofReal_mul hA0]
      ring
    · simp
  have hset : Iio (rho n r) ∩ Ioo 0 (rho n R) = Ioo 0 (rho n r) := by
    ext p; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans hlt⟩
  simp_rw [hind]
  rw [setLIntegral_indicator measurableSet_Iio, hset,
    lintegral_const_mul _ (f := fun p => m p * ENNReal.ofReal (1 / √(rho n r ^ 2 - p ^ 2)))
      (hm.mul (ENNReal.measurable_ofReal.comp (measurable_const.div
        ((measurable_const.sub (measurable_id.pow_const 2)).sqrt))))]


theorem rho_pos_of_mem {n ρ' : ℝ → ℝ} {R r : ℝ} (hR : 0 < R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r) (hr : r ∈ Ioc 0 R) :
    0 < rho n r := by
  obtain ⟨hm, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1
  rwa [rho_zero] at this

theorem index_pos_of_mem {n ρ' : ℝ → ℝ} {R r : ℝ} (hR : 0 < R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r) (hr : r ∈ Ioc 0 R) :
    0 < n r := by
  have := rho_pos_of_mem hR hρd hρ'c hρ'pos hr
  rw [rho] at this
  exact pos_of_mul_pos_right this hr.1.le

omit [CompleteSpace V] in
theorem sliceArea_eq (n : ℝ → ℝ) (R : ℝ) (f : V → ℝ) (u₁ u₂ : V) :
    sliceArea n R f u₁ u₂ = ∫ r in (0 : ℝ)..R, circleInt f u₁ u₂ r * (n r ^ 2 * r) := rfl

omit [CompleteSpace V] in
theorem sliceArea_integrand_continuousOn {n : ℝ → ℝ} {R : ℝ} (hn : ContinuousOn n (Icc 0 R))
    {f : V → ℝ} (hf : Continuous f) (u₁ u₂ : V) :
    ContinuousOn (fun r => circleInt f u₁ u₂ r * (n r ^ 2 * r)) (Icc 0 R) :=
  (continuous_circleInt hf u₁ u₂).continuousOn.mul ((hn.pow 2).mul continuousOn_id)

omit [CompleteSpace V] in
/-- **The Santaló identity with unit weight.** The integral of the X-rays of `f ≥ 0` over all
in-plane minimizing geodesics (ray parameter `p`, rotation `θ`) is `π` times the `g₀`-area
integral of `f` over the central slice. -/
theorem fan_santalo {n ρ' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    {f : V → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (u₁ u₂ : V) :
    ∫⁻ p in Ioo 0 (rho n R), ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (fanXRay n R f u₁ u₂ p θ) =
      ENNReal.ofReal (π * sliceArea n R f u₁ u₂) := by
  have h := fan_santalo_weighted hR hn hρd hρ'c hρ'pos hf hf0 u₁ u₂ (m := fun _ => 1)
    measurable_const
  simp only [one_mul] at h
  rw [h]
  have hnn : ∀ r ∈ Ioo 0 R, 0 ≤ circleInt f u₁ u₂ r * (n r ^ 2 * r) := fun r hr =>
    mul_nonneg (circleInt_nonneg hf0 u₁ u₂ r) (mul_nonneg (sq_nonneg _) hr.1.le)
  have hstep : ∀ r ∈ Ioo 0 R,
      ENNReal.ofReal (2 * circleInt f u₁ u₂ r * (n r ^ 2 * r)) *
        ∫⁻ p in Ioo 0 (rho n r), ENNReal.ofReal (1 / √(rho n r ^ 2 - p ^ 2)) =
      ENNReal.ofReal (π * (circleInt f u₁ u₂ r * (n r ^ 2 * r))) := by
    intro r hr
    rw [lintegral_inv_sqrt_sq_sub_sq (rho_pos_of_mem hR hρd hρ'c hρ'pos ⟨hr.1, hr.2.le⟩),
      ← ENNReal.ofReal_mul (by nlinarith [hnn r hr])]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hstep]
  have hint : IntegrableOn (fun r => π * (circleInt f u₁ u₂ r * (n r ^ 2 * r))) (Ioo 0 R) :=
    (((sliceArea_integrand_continuousOn hn hf u₁ u₂).const_smul π).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun r hr => mul_nonneg pi_pos.le (hnn r hr))), integral_const_mul,
    sliceArea_eq, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]

omit [CompleteSpace V] in
theorem circleInt_add {f g : V → ℝ} (hf : Continuous f) (hg : Continuous g) (u₁ u₂ : V)
    (r : ℝ) :
    circleInt (fun x => f x + g x) u₁ u₂ r = circleInt f u₁ u₂ r + circleInt g u₁ u₂ r := by
  have hP := continuous_planeDir u₁ u₂
  exact intervalIntegral.integral_add ((by fun_prop : Continuous fun θ =>
    f (r • planeDir u₁ u₂ θ)).intervalIntegrable _ _) ((by fun_prop : Continuous fun θ =>
    g (r • planeDir u₁ u₂ θ)).intervalIntegrable _ _)

omit [CompleteSpace V] in
theorem circleInt_const_mul (a : ℝ) (f : V → ℝ) (u₁ u₂ : V) (r : ℝ) :
    circleInt (fun x => a * f x) u₁ u₂ r = a * circleInt f u₁ u₂ r :=
  intervalIntegral.integral_const_mul _ _

omit [CompleteSpace V] in
theorem sliceArea_add {n : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R))
    {f g : V → ℝ} (hf : Continuous f) (hg : Continuous g) (u₁ u₂ : V) :
    sliceArea n R (fun x => f x + g x) u₁ u₂ = sliceArea n R f u₁ u₂ + sliceArea n R g u₁ u₂ := by
  simp only [sliceArea_eq, circleInt_add hf hg, add_mul]
  have hi : ∀ h : V → ℝ, Continuous h → IntervalIntegrable
      (fun r => circleInt h u₁ u₂ r * (n r ^ 2 * r)) volume 0 R := fun h hh =>
    (sliceArea_integrand_continuousOn hn hh u₁ u₂).intervalIntegrable_of_Icc hR
  exact intervalIntegral.integral_add (hi f hf) (hi g hg)

omit [CompleteSpace V] in
theorem sliceArea_const_mul (n : ℝ → ℝ) (R a : ℝ) (f : V → ℝ) (u₁ u₂ : V) :
    sliceArea n R (fun x => a * f x) u₁ u₂ = a * sliceArea n R f u₁ u₂ := by
  simp only [sliceArea_eq, circleInt_const_mul, mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

omit [CompleteSpace V] in
theorem sliceArea_nonneg (n : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {f : V → ℝ} (hf0 : ∀ x, 0 ≤ f x) (u₁ u₂ : V) : 0 ≤ sliceArea n R f u₁ u₂ :=
  intervalIntegral.integral_nonneg hR fun r hr =>
    mul_nonneg (circleInt_nonneg hf0 u₁ u₂ r) (mul_nonneg (sq_nonneg _) hr.1)


/-! ## Rung 2: the conformal slice inequality -/

/-- The boundary distance of the conformal metric `c² g₀ = c(x)² n(‖x‖)² |dx|²`: the infimum of
the `c`-weighted `g₀`-lengths `∫ c(γ) n(‖γ‖) ‖γ'‖` of admissible curves from `x` to `y`. -/
def confBdryDist (n : ℝ → ℝ) (R : ℝ) (c : V → ℝ) (x y : V) : ℝ :=
  sInf {L : ℝ | ∃ κ : AdmissibleRadialCurve R x y, geodesicXRayIntegral n c κ.γ κ.γ' = L}

omit [CompleteSpace V] in
theorem geodesicXRayIntegral_nonneg {n : ℝ → ℝ} {R : ℝ} {x y : V} {c : V → ℝ}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (hc0 : ∀ x, 0 ≤ c x) (κ : AdmissibleRadialCurve R x y) :
    0 ≤ geodesicXRayIntegral n c κ.γ κ.γ' :=
  intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg (mul_nonneg (hc0 _) (hnn ‖κ.γ t‖ ⟨norm_nonneg _, κ.in_ball t ht⟩)) (norm_nonneg _)

omit [CompleteSpace V] in
theorem confBdryDist_le {n : ℝ → ℝ} {R : ℝ} {x y : V} {c : V → ℝ}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (hc0 : ∀ x, 0 ≤ c x) (κ : AdmissibleRadialCurve R x y) :
    confBdryDist n R c x y ≤ geodesicXRayIntegral n c κ.γ κ.γ' :=
  csInf_le ⟨0, by rintro _ ⟨κ', rfl⟩; exact geodesicXRayIntegral_nonneg hnn hc0 κ'⟩ ⟨κ, rfl⟩

omit [CompleteSpace V] in
theorem geodesicXRayIntegral_sub_one {n : ℝ → ℝ} {R : ℝ} {x y : V} {c : V → ℝ}
    (hn : ContinuousOn n (Icc 0 R)) (hc : Continuous c) (κ : AdmissibleRadialCurve R x y) :
    geodesicXRayIntegral n (fun z => c z - 1) κ.γ κ.γ' =
      geodesicXRayIntegral n c κ.γ κ.γ' - radialLen n κ.γ κ.γ' := by
  have hγ : ContinuousOn κ.γ (Icc 0 1) := fun t ht => (κ.hasDeriv t ht).continuousWithinAt
  have hnγ : ContinuousOn (fun t => n ‖κ.γ t‖) (Icc 0 1) :=
    hn.comp (continuous_norm.comp_continuousOn hγ) fun t ht => ⟨norm_nonneg _, κ.in_ball t ht⟩
  have hγ' : ContinuousOn (fun t => ‖κ.γ' t‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn κ.cont_deriv
  have h1 : IntervalIntegrable (fun t => c (κ.γ t) * n ‖κ.γ t‖ * ‖κ.γ' t‖) volume 0 1 :=
    ((hc.comp_continuousOn hγ).mul hnγ |>.mul hγ').intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun t => n ‖κ.γ t‖ * ‖κ.γ' t‖) volume 0 1 :=
    (hnγ.mul hγ').intervalIntegrable_of_Icc zero_le_one
  unfold geodesicXRayIntegral radialLen
  rw [← intervalIntegral.integral_sub h1 h2]
  congr 1; ext t; ring

/-- **Pointwise ray comparison.** If `d_c ≥ d_{g₀}` on boundary pairs, then along every in-plane
minimizing geodesic of `g₀` the `c`-weighted length is at least the `g₀`-length. -/
theorem fanXRay_one_le {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    {c : V → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y)
    {u₁ u₂ : V} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    {p : ℝ} (hp : p ∈ Ioo 0 (rho n R)) (θ : ℝ) :
    fanXRay n R (fun _ => 1) u₁ u₂ p θ ≤ fanXRay n R c u₁ u₂ p θ := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  have hπ : rayAngle n R p < π := ((h.exists_angle_inv hR).1 p hp).2
  have hsub : Continuous fun z => c z - 1 := hc.sub continuous_const
  obtain ⟨x, y, κ, hx, hy, hmin, hI⟩ := exists_minimizer_fanXRay (θ := θ) hR h.cont hρd hρ'c
    hρ'pos h.angle_strictAnti.antitoneOn hp hπ hu₁ hu₂ hu₁₂ hsub
  have hge : 0 ≤ geodesicXRayIntegral n (fun z => c z - 1) κ.γ κ.γ' := by
    rw [geodesicXRayIntegral_sub_one h.cont hc κ, hmin]
    linarith [hd x hx y hy, confBdryDist_le hnn hc0 κ]
  have hlin := fanXRay_sub (g := fun _ : V => (1 : ℝ)) hR h.cont hρd hρ'c hρ'pos hp hc
    continuous_const u₁ u₂ θ
  rw [hI] at hge
  linarith

/-- **Conformal slice mean inequality (Croke–Mukhometov type, one central slice).** If the
conformal metric `c² g₀` has boundary distance at least that of the simple radial metric `g₀`,
then on every central slice the `g₀`-area integral of `c` is at least the `g₀`-area. -/
theorem conformal_slice_mean_ge {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    {c : V → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y)
    {u₁ u₂ : V} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    sliceArea n R (fun _ => 1) u₁ u₂ ≤ sliceArea n R c u₁ u₂ := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  have hle : ∫⁻ p in Ioo 0 (rho n R), ∫⁻ θ in Ioc 0 (2 * π),
      ENNReal.ofReal (fanXRay n R (fun _ => 1) u₁ u₂ p θ) ≤
      ∫⁻ p in Ioo 0 (rho n R), ∫⁻ θ in Ioc 0 (2 * π),
        ENNReal.ofReal (fanXRay n R c u₁ u₂ p θ) :=
    setLIntegral_mono' measurableSet_Ioo fun p hp => lintegral_mono fun θ =>
      ENNReal.ofReal_le_ofReal (fanXRay_one_le hR h hc hc0 hd hu₁ hu₂ hu₁₂ hp θ)
  rw [fan_santalo hR h.cont hρd hρ'c hρ'pos continuous_const (fun _ => zero_le_one) u₁ u₂,
    fan_santalo hR h.cont hρd hρ'c hρ'pos hc hc0 u₁ u₂,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg pi_pos.le (sliceArea_nonneg n hR.le hc0 u₁ u₂))]
    at hle
  exact le_of_mul_le_mul_left hle pi_pos

omit [CompleteSpace V] in
theorem sliceArea_sq_identity {n : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R))
    {c : V → ℝ} (hc : Continuous c) (u₁ u₂ : V) :
    sliceArea n R (fun x => (c x - 1) ^ 2) u₁ u₂ =
      sliceArea n R (fun x => c x ^ 2) u₁ u₂ - 2 * sliceArea n R c u₁ u₂ +
        sliceArea n R (fun _ => 1) u₁ u₂ := by
  have e : (fun x => (c x - 1) ^ 2) =
      fun x => (c x ^ 2 + (-2) * c x) + 1 := by ext x; ring
  rw [e, sliceArea_add hR hn (by fun_prop) continuous_const,
    sliceArea_add hR hn (by fun_prop) (by fun_prop), sliceArea_const_mul]
  ring

/-- **Conformal slice area inequality.** Under `d_c ≥ d_{g₀}`, every central slice has
`c² g₀`-area at least its `g₀`-area. -/
theorem conformal_slice_area_ge {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    {c : V → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y)
    {u₁ u₂ : V} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    sliceArea n R (fun _ => 1) u₁ u₂ ≤ sliceArea n R (fun x => c x ^ 2) u₁ u₂ := by
  have hmean := conformal_slice_mean_ge hR h hc hc0 hd hu₁ hu₂ hu₁₂
  have hsq := sliceArea_sq_identity hR.le h.cont hc u₁ u₂
  have h0 := sliceArea_nonneg n hR.le (fun x => sq_nonneg (c x - 1)) u₁ u₂
  linarith


/-- A continuous nonnegative function with zero integral vanishes on the closed interval. -/
theorem eqOn_zero_of_intervalIntegral_eq_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (h0 : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hI : ∫ x in a..b, g x = 0) : ∀ x ∈ Icc a b, g x = 0 := by
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun x hx => h0 x (Ioc_subset_Icc_self hx)))
    (hg.intervalIntegrable_of_Icc hab.le)).1 hI
  have hae' : g =ᵐ[volume.restrict (Ioo a b)] 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae
  have hEq : EqOn g 0 (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo (hg.mono Ioo_subset_Icc_self) continuousOn_const
  have := hEq.of_subset_closure hg continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])
  exact fun x hx => this hx

omit [CompleteSpace V] in
theorem planeDir_periodic (u₁ u₂ : V) : Function.Periodic (planeDir u₁ u₂) (2 * π) := fun θ => by
  simp only [planeDir, Real.cos_add_two_pi, Real.sin_add_two_pi]

omit [CompleteSpace V] in
/-- A continuous `q ≥ 0` with zero slice area integral vanishes on the whole central disc. -/
theorem slice_eq_zero_of_sliceArea_eq_zero {n ρ' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    {q : V → ℝ} (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x) {u₁ u₂ : V}
    (hS : sliceArea n R q u₁ u₂ = 0) : ∀ r ∈ Icc 0 R, ∀ θ, q (r • planeDir u₁ u₂ θ) = 0 := by
  have hP := continuous_planeDir u₁ u₂
  have hout := eqOn_zero_of_intervalIntegral_eq_zero hR
    (sliceArea_integrand_continuousOn hn hq u₁ u₂)
    (fun r hr => mul_nonneg (circleInt_nonneg hq0 u₁ u₂ r) (mul_nonneg (sq_nonneg _) hr.1)) hS
  have hin : ∀ r ∈ Ioo 0 R, ∀ θ, q (r • planeDir u₁ u₂ θ) = 0 := by
    intro r hr θ
    have hc0 : circleInt q u₁ u₂ r = 0 := by
      have h1 := hout r ⟨hr.1.le, hr.2.le⟩
      have h2 : 0 < n r ^ 2 * r :=
        mul_pos (pow_pos (index_pos_of_mem hR hρd hρ'c hρ'pos ⟨hr.1, hr.2.le⟩) 2) hr.1
      exact (mul_eq_zero.1 h1).resolve_right h2.ne'
    have hθ := eqOn_zero_of_intervalIntegral_eq_zero (g := fun θ => q (r • planeDir u₁ u₂ θ))
      (by positivity) (by fun_prop : Continuous fun θ => q (r • planeDir u₁ u₂ θ)).continuousOn
      (fun θ _ => hq0 _) hc0
    have hmem := toIcoMod_mem_Ico two_pi_pos 0 θ
    have hθ' := hθ (toIcoMod two_pi_pos 0 θ) ⟨hmem.1, by simpa using hmem.2.le⟩
    have hper := (planeDir_periodic u₁ u₂).zsmul (toIcoDiv two_pi_pos 0 θ)
      (toIcoMod two_pi_pos 0 θ)
    rw [toIcoMod_add_toIcoDiv_zsmul] at hper
    simpa only [hper] using hθ'
  intro r hr θ
  have hcont : ContinuousOn (fun r => q (r • planeDir u₁ u₂ θ)) (Icc 0 R) :=
    (by fun_prop : Continuous fun r : ℝ => q (r • planeDir u₁ u₂ θ)).continuousOn
  have hEq : EqOn (fun r => q (r • planeDir u₁ u₂ θ)) 0 (Ioo 0 R) := fun r hr => hin r hr θ
  exact (hEq.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hR.ne])) hr

/-- **Equality case on a slice (needs the equal-area hypothesis).** If `d_c ≥ d_{g₀}` on
boundary pairs and the central slice has `c² g₀`-area not larger than its `g₀`-area, then
`c ≡ 1` on that slice. This is not boundary rigidity: the area comparison is a hypothesis. -/
theorem conformal_slice_eq_one_of_area_le {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) {c : V → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y)
    {u₁ u₂ : V} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (harea : sliceArea n R (fun x => c x ^ 2) u₁ u₂ ≤ sliceArea n R (fun _ => 1) u₁ u₂) :
    ∀ r ∈ Icc 0 R, ∀ θ, c (r • planeDir u₁ u₂ θ) = 1 := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  have hmean := conformal_slice_mean_ge hR h hc hc0 hd hu₁ hu₂ hu₁₂
  have hsq := sliceArea_sq_identity hR.le h.cont hc u₁ u₂
  have h0 := sliceArea_nonneg n hR.le (fun x => sq_nonneg (c x - 1)) u₁ u₂
  have hS : sliceArea n R (fun x => (c x - 1) ^ 2) u₁ u₂ = 0 := by linarith
  intro r hr θ
  have := slice_eq_zero_of_sliceArea_eq_zero hR h.cont hρd hρ'c hρ'pos (q := fun x => (c x - 1) ^ 2)
    (by fun_prop) (fun x => sq_nonneg _) hS r hr θ
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
  linarith

omit [CompleteSpace V] in
theorem exists_orthonormal_partner [FiniteDimensional ℝ V] (hV : 2 ≤ Module.finrank ℝ V)
    {u₁ : V} (hu₁ : ‖u₁‖ = 1) : ∃ u₂ : V, ‖u₂‖ = 1 ∧ inner ℝ u₁ u₂ = 0 := by
  have hu0 : u₁ ≠ 0 := by rintro rfl; simp at hu₁
  set K : Submodule ℝ V := (ℝ ∙ u₁)ᗮ
  have hK : K ≠ ⊥ := by
    intro hbot
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₁)
    rw [finrank_span_singleton hu0] at h1
    have : Module.finrank ℝ K = 0 := by rw [hbot, finrank_bot]
    simp only [K] at this
    omega
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  refine ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm hw0, ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hwK, mul_zero]

/-- **Whole-ball corollary (equal slice-area hypothesis).** In dimension at least `2`, if
`d_c ≥ d_{g₀}` on boundary pairs and every central slice has `c² g₀`-area not larger than its
`g₀`-area, then `c ≡ 1` on the closed ball. The slice-area comparison is a hypothesis; this is
not a boundary rigidity theorem. -/
theorem conformal_ball_eq_one_of_slice_area_le [FiniteDimensional ℝ V]
    (hV : 2 ≤ Module.finrank ℝ V) {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) {c : V → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y)
    (harea : ∀ u₁ u₂ : V, ‖u₁‖ = 1 → ‖u₂‖ = 1 → inner ℝ u₁ u₂ = 0 →
      sliceArea n R (fun x => c x ^ 2) u₁ u₂ ≤ sliceArea n R (fun _ => 1) u₁ u₂) :
    ∀ x ∈ Metric.closedBall (0 : V) R, c x = 1 := by
  intro x hx
  have hxR : ‖x‖ ≤ R := by simpa using hx
  have key : ∀ u₁ : V, ‖u₁‖ = 1 → ∀ r ∈ Icc 0 R, c (r • u₁) = 1 := by
    intro u₁ hu₁ r hr
    obtain ⟨u₂, hu₂, hu₁₂⟩ := exists_orthonormal_partner hV hu₁
    have := conformal_slice_eq_one_of_area_le hR h hc hc0 hd hu₁ hu₂ hu₁₂
      (harea u₁ u₂ hu₁ hu₂ hu₁₂) r hr 0
    simpa [planeDir] using this
  by_cases hx0 : x = 0
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have := key _ (norm_smul_inv_norm (𝕜 := ℝ) hv) 0 ⟨le_rfl, hR.le⟩
    simpa [hx0] using this
  · have := key _ (norm_smul_inv_norm (𝕜 := ℝ) hx0) ‖x‖ ⟨norm_nonneg _, hxR⟩
    rw [smul_smul] at this; simpa [hx0] using this

omit [CompleteSpace V] in
/-- The `g₀`-area of a central slice is positive. -/
theorem sliceArea_one_pos {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    (u₁ u₂ : V) : 0 < sliceArea n R (fun _ => 1) u₁ u₂ := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((sliceArea_integrand_continuousOn h.cont continuous_const u₁ u₂).intervalIntegrable_of_Icc
      hR.le) (fun r hr => ?_) hR
  have hc : circleInt (fun _ : V => (1 : ℝ)) u₁ u₂ r = 2 * π := by simp [circleInt]
  change 0 < circleInt (fun _ : V => (1 : ℝ)) u₁ u₂ r * (n r ^ 2 * r)
  rw [hc]
  exact mul_pos (by positivity)
    (mul_pos (pow_pos (index_pos_of_mem hR hρd hρ'c hρ'pos ⟨hr.1, hr.2.le⟩) 2) hr.1)

omit [CompleteSpace V] in
/-- **The area hypothesis can't be dropped.** The constant factor `c ≡ 2` satisfies
`d_c ≥ d₀` on all boundary pairs, yet `c ≠ 1`; its slices have four times the `g₀`-area. -/
theorem area_hypothesis_needed {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    (u₁ u₂ : V) :
    (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      radialBdryDist n R x y ≤ confBdryDist n R (fun _ => 2) x y) ∧
      sliceArea n R (fun _ => (2 : ℝ) ^ 2) u₁ u₂ = 4 * sliceArea n R (fun _ => 1) u₁ u₂ ∧
      sliceArea n R (fun _ => 1) u₁ u₂ < sliceArea n R (fun _ => (2 : ℝ) ^ 2) u₁ u₂ := by
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  have h4 : sliceArea n R (fun _ => (2 : ℝ) ^ 2) u₁ u₂ = 4 * sliceArea n R (fun _ => 1) u₁ u₂ := by
    rw [← sliceArea_const_mul]; norm_num
  refine ⟨fun x hx y hy => ?_, h4, by rw [h4]; linarith [sliceArea_one_pos hR h u₁ u₂]⟩
  have hxR : ‖x‖ ≤ R := by simp at hx; linarith
  have hyR : ‖y‖ ≤ R := by simp at hy; linarith
  refine le_csInf ⟨_, segmentAdmissible hxR hyR, rfl⟩ ?_
  rintro _ ⟨κ, rfl⟩
  have h2 : geodesicXRayIntegral n (fun _ => 2) κ.γ κ.γ' = 2 * radialLen n κ.γ κ.γ' := by
    unfold geodesicXRayIntegral radialLen
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  rw [h2]
  linarith [radialBdryDist_le hnn κ, radialLen_nonneg hnn κ]

end MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D
