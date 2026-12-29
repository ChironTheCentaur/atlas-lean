/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzWiechertStability

set_option autoImplicit false

open Set Real MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzWiechertStability

/-! Test twin of `HerglotzWiechertStability`: the statements re-applied, controls, and their
axioms. -/

example {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ δ : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hδ : ∀ q ∈ Ioo 0 (rho n₁ R), |rayTime n₁ R q - rayTime n₂ R q| ≤ δ) :
    |Real.log (r₂ / r₁)| ≤ 2 * arccos (rho n₁ r₁ / rho n₁ R) / (π * rho n₁ r₁) * δ :=
  abs_log_le_of_rayTime hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP hδ

/-- Control: with exact angle data (`δ = 0`) the two radii agree, which is the uniqueness theorem
of `HerglotzWaveguideRayData` at one radius. -/
example {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hδ : ∀ p ∈ Ioo (rho n₁ r₁) (rho n₁ R), rayAngle n₁ R p = rayAngle n₂ R p) :
    r₁ = r₂ := by
  have h := abs_log_le_of_rayAngle (δ := 0) hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP
    fun p hp => by rw [hδ p hp, sub_self, abs_zero]
  rw [zero_div, zero_mul] at h
  have hl : Real.log (r₂ / r₁) = 0 := abs_nonpos_iff.1 h
  have := Real.eq_one_of_pos_of_log_eq_zero (div_pos hr₂.1 hr₁.1) hl
  rw [div_eq_one_iff_eq hr₁.1.ne'] at this
  exact this.symm

/-- Control: the Landau bound applied to `sin` against itself shifted by a small constant. -/
example {c : ℝ} (hc : 0 < c) (hc' : 16 * c < π ^ 2) :
    ∀ θ ∈ Ioo 0 π, |cos θ - cos θ| ≤ 2 * √(1 * c) :=
  abs_slope_sub_le_landau (D₂ := fun t => sin t + c) one_pos hc (by linarith)
    (fun t _ => hasDerivAt_sin t) (fun t _ => (hasDerivAt_sin t).add_const c)
    (fun x hx y hy hxy => cos_le_cos_of_nonneg_of_le_pi hx.1.le hy.2.le hxy)
    (fun x hx y hy hxy => cos_le_cos_of_nonneg_of_le_pi hx.1.le hy.2.le hxy)
    (fun x _ y _ => by rw [one_mul]; exact abs_cos_sub_cos_le x y)
    (fun x _ y _ => by rw [one_mul]; exact abs_cos_sub_cos_le x y)
    (fun t _ => by simp [abs_of_pos hc])

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWiechertStability.integral_weight_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_weight_one

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWiechertStability.integral_weight_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_weight_two

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWiechertStability.abs_log_le_of_rayAngle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_le_of_rayAngle

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWiechertStability.abs_index_sub_le_of_rayAngle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_index_sub_le_of_rayAngle

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWiechertStability.abs_log_le_of_rayTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_le_of_rayTime

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWiechertStability.abs_log_lt_of_rayTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_lt_of_rayTime

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWiechertStability.abs_slope_sub_le_landau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_slope_sub_le_landau
