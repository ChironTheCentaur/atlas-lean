/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData

set_option autoImplicit false

open Set Real MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData

/-! Test twin of `HerglotzWaveguideRayData`: the statements re-applied, their axioms, and
controls that must fail. -/

example {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u) :
    ∫ p in s..u, 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) = π :=
  abel_kernel_eq_pi hs hsu

/-- Control: the kernel is not `π / 2`. -/
example {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u) :
    ∫ p in s..u, 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) ≠ π / 2 := by
  rw [abel_kernel_eq_pi hs hsu]; linarith [pi_pos]

/-- Control: the inversion formula with the sign of the logarithm flipped fails. -/
example {n : ℝ → ℝ} {R r₀ : ℝ} (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hr₀ : r₀ ∈ Ioo 0 R) :
    Real.log (r₀ / R) ≠
      π⁻¹ * ∫ p in Ioo (rho n r₀) (rho n R), rayAngle n R p / √(p ^ 2 - rho n r₀ ^ 2) := by
  rw [← herglotz_wiechert_inversion hn hm hr₀]
  have h1 : 1 < R / r₀ := (one_lt_div hr₀.1).2 hr₀.2
  have : Real.log (r₀ / R) = -Real.log (R / r₀) := by
    rw [← Real.log_inv, inv_div]
  rw [this]
  linarith [Real.log_pos h1]

/-- Control: without Herglotz's condition, uniqueness fails (the waveguide). -/
example : ¬ ∀ n₁ n₂ : ℝ → ℝ, ContinuousOn n₁ (Icc 0 3) → ContinuousOn n₂ (Icc 0 3) →
    rho n₁ 3 = rho n₂ 3 → (∀ p ∈ Ioo 0 (rho n₁ 3), rayAngle n₁ 3 p = rayAngle n₂ 3 p) →
    EqOn n₁ n₂ (Icc 0 3) :=
  herglotz_condition_needed

/-- Control: the two waveguide media differ. -/
example : wgN wgB₁ ≠ wgN wgB₂ := fun h =>
  waveguide_blind_zone.2.2.2.2.1 (congrFun h _)

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData.abel_kernel_eq_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abel_kernel_eq_pi

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData.herglotz_wiechert_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_wiechert_inversion

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData.rayAngle_determines_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayAngle_determines_index

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData.waveguide_blind_zone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms waveguide_blind_zone
