/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzSlopeStability

set_option autoImplicit false

open Set Real Filter Topology MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzSlopeStability

/-! Test twin of `HerglotzSlopeStability`: statements re-applied, controls, and axioms. -/

/-- Control: the Hölder exponent is attained at `v = 1`: `arcosh (1 + t) ≤ √(2 t)`. -/
example {t : ℝ} (ht : 0 ≤ t) : arcosh (1 + t) ≤ √(2 * t) := by
  have := arcosh_sub_le_sqrt (u := 1 + t) (v := 1) le_rfl (by linarith)
  rwa [arcosh_zero, sub_zero, add_sub_cancel_left] at this

/-- Control: equal slopes give equal radii (`ε = 0`). -/
example {n₁ n₂ pθ₁ pθ₂ : ℝ → ℝ} {R r₁ r₂ : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hg₁ : IsAngleSlope n₁ R pθ₁) (hg₂ : IsAngleSlope n₂ R pθ₂)
    (hA₁ : ∀ q ∈ Ioo 0 (rho n₁ R), rayAngle n₁ R q ≤ π)
    (hA₂ : ∀ q ∈ Ioo 0 (rho n₂ R), rayAngle n₂ R q ≤ π)
    (hε : ∀ θ ∈ Ioo 0 π, pθ₁ θ = pθ₂ θ) : r₁ = r₂ := by
  have h := abs_log_le_of_slope (ε := 0) hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP hg₁ hg₂ hA₁ hA₂
    fun θ hθ => by rw [hε θ hθ, sub_self, abs_zero]
  rw [mul_zero, zero_div, sqrt_zero] at h
  have := Real.eq_one_of_pos_of_log_eq_zero (div_pos hr₂.1 hr₁.1) (abs_nonpos_iff.1 h)
  rw [div_eq_one_iff_eq hr₁.1.ne'] at this
  exact this.symm

/-! Witness: the homogeneous ball `n ≡ 1`, `R = 1`, meets every hypothesis set. -/

/-- Benndorf's law holds for `n ≡ 1`, with all hypotheses discharged. -/
example {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (h21 : p₂ < p₁) (hp₁ : p₁ < 1) :
    p₂ * (rayAngle (fun _ => (1 : ℝ)) 1 p₂ - rayAngle (fun _ => (1 : ℝ)) 1 p₁) ≤
      rayTime (fun _ => (1 : ℝ)) 1 p₂ - rayTime (fun _ => (1 : ℝ)) 1 p₁ := by
  have h1 : rho (fun _ => (1 : ℝ)) 1 = 1 := rho_one 1
  exact (benndorf_law one_pos (continuousOn_one 1) (strictMonoOn_rho_one 1)
    (antitoneOn_rayAngle_one 1) hp₂ h21 (by rwa [h1])
    (timeL_one_ne_top ⟨hp₂.trans h21, hp₁⟩) (timeL_one_ne_top ⟨hp₂, h21.trans hp₁⟩)).1

/-- The boundary limit holds for `n ≡ 1`, with all hypotheses discharged. -/
example : Tendsto (fun p => rayTime (fun _ => (1 : ℝ)) 1 p / rayAngle (fun _ => (1 : ℝ)) 1 p)
    (𝓝[<] (rho (fun _ => (1 : ℝ)) 1)) (𝓝 (rho (fun _ => (1 : ℝ)) 1)) := by
  have h1 : rho (fun _ => (1 : ℝ)) 1 = 1 := rho_one 1
  exact tendsto_rayTime_div_rayAngle one_pos (continuousOn_one 1) (strictMonoOn_rho_one 1)
    (by rw [h1]; exact one_pos) (fun p hp => timeL_one_ne_top (by rwa [h1] at hp))
    (fun p hp => rayAngle_one_pos (by rwa [h1] at hp))

/-- The slope bound applies to `n₁ = n₂ ≡ 1`, with all hypotheses discharged (`ε = 0`). -/
example {r : ℝ} (hr : r ∈ Ioo 0 1) : |Real.log (r / r)| ≤ √(2 * 0 / rho (fun _ => (1 : ℝ)) r) :=
  abs_log_le_of_slope (continuousOn_one 1) (continuousOn_one 1) (strictMonoOn_rho_one 1)
    (strictMonoOn_rho_one 1) hr hr rfl rfl (isAngleSlope_one one_pos) (isAngleSlope_one one_pos)
    (fun q hq => rayAngle_one_le_pi (by rwa [rho_one] at hq))
    (fun q hq => rayAngle_one_le_pi (by rwa [rho_one] at hq)) (fun θ _ => by simp)

/-- The travel-time bound applies to `n ≡ 1` with `D(θ) = 2 sin (θ / 2)`, `M = 1`, `δ = 1/100`. -/
example {r : ℝ} (hr : r ∈ Ioo 0 1) :
    |Real.log (r / r)| ≤ √(2 * (2 * √(1 * (1 / 100))) / rho (fun _ => (1 : ℝ)) r) := by
  have hD : ∀ t ∈ Ioo 0 π, HasDerivAt (fun θ => 2 * sin (θ / 2)) (1 * cos (t / 2)) t := by
    intro t _
    have := ((hasDerivAt_id t).div_const 2).sin.const_mul 2
    refine this.congr_deriv ?_
    simp only [id]; ring
  have ha : AntitoneOn (fun θ => (1 : ℝ) * cos (θ / 2)) (Ioo 0 π) := by
    intro x hx y hy hxy
    simp only [one_mul]
    exact strictAntiOn_cos.antitoneOn ⟨by linarith [hx.1], by linarith [hx.2, pi_pos]⟩
      ⟨by linarith [hy.1], by linarith [hy.2, pi_pos]⟩ (by linarith)
  have hL : ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π,
      |(1 : ℝ) * cos (x / 2) - 1 * cos (y / 2)| ≤ 1 * |x - y| := by
    intro x _ y _
    simp only [one_mul]
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [← sub_div, abs_div, abs_two]; linarith [abs_nonneg (x - y)]
  exact abs_log_le_of_travelTime (continuousOn_one 1) (continuousOn_one 1)
    (strictMonoOn_rho_one 1) (strictMonoOn_rho_one 1) hr hr rfl rfl
    (isAngleSlope_one one_pos) (isAngleSlope_one one_pos)
    (fun q hq => rayAngle_one_le_pi (by rwa [rho_one] at hq))
    (fun q hq => rayAngle_one_le_pi (by rwa [rho_one] at hq))
    one_pos (by norm_num) (by nlinarith [pi_gt_three]) hD hD ha ha hL hL (fun t _ => by simp)

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzSlopeStability.pi_mul_log_eq_integral_arcosh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pi_mul_log_eq_integral_arcosh

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzSlopeStability.abs_log_le_of_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_le_of_slope

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzSlopeStability.abs_index_sub_le_of_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_index_sub_le_of_slope

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzSlopeStability.abs_log_le_of_travelTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_le_of_travelTime

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzSlopeStability.arcosh_sub_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arcosh_sub_le_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzSlopeStability.isAngleSlope_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isAngleSlope_one

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzSlopeStability.timeL_one_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeL_one_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzSlopeStability.rayAngle_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayAngle_one
