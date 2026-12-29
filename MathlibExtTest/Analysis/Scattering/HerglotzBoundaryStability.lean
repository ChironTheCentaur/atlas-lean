/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzBoundaryStability

set_option autoImplicit false

open Set Real MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBoundaryStability

/-! Test twin of `HerglotzBoundaryStability`: statements re-applied, controls, and axioms. -/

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

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBoundaryStability.pi_mul_log_eq_integral_arcosh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pi_mul_log_eq_integral_arcosh

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBoundaryStability.abs_log_le_of_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_le_of_slope

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBoundaryStability.abs_index_sub_le_of_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_index_sub_le_of_slope

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBoundaryStability.abs_log_le_of_travelTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_le_of_travelTime

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBoundaryStability.arcosh_sub_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arcosh_sub_le_sqrt
