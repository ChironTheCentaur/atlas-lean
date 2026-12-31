/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchSphereCoV3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchSphereCoV3D`
-/

namespace MathlibExtTest.LaunchSphereCoV3D

open MeasureTheory Set MathlibExt.Analysis.Scattering.LaunchSphereCoV3D
open scoped ENNReal

/-- The launch direction is a unit vector, so `launchDir λ θ` lands on `S²`. -/
example (l θ : ℝ) : ‖launchDir l θ‖ = 1 := norm_launchDir l θ

/-- At `λ = 0` the direction is `(0, cos θ, sin θ)` and the density is `1`. -/
example (θ : ℝ) : launchDir 0 θ = !₂[0, Real.cos θ, Real.sin θ] ∧ (spd 0)⁻¹ ^ 3 = 1 := by
  refine ⟨?_, by simp [spd]⟩
  simp [launchDir, lv, spd]

/-- Control: the density is not the bare `(1 + λ²)⁻¹` (which would be the `(λ, θ)` Jacobian
WITHOUT the polar factor): they differ at `λ = 1`. -/
example : (spd 1)⁻¹ ^ 3 ≠ (1 + (1 : ℝ) ^ 2)⁻¹ := by
  have h : spd 1 ^ 2 = 2 := by rw [spd_sq]; norm_num
  intro e
  have hp := spd_pos 1
  have : spd 1 = 2 := by
    have e' : (spd 1)⁻¹ ^ 3 = (2 : ℝ)⁻¹ := by rw [e]; norm_num
    rw [inv_pow] at e'
    have : spd 1 ^ 3 = 2 := by simpa using congrArg (·⁻¹) e'
    nlinarith
  nlinarith

/-- info: 'MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.lintegral_eq_launch_radial' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_eq_launch_radial

/-- info: 'MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.lintegral_sphere_launch' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_sphere_launch

/-- info: 'MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.lintegral_sphere_time_launch' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_sphere_time_launch

/-- info: 'MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.lintegral_rad_scale' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_rad_scale

/-- info: 'MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.lintegral_sphere_linear' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_sphere_linear

/-- info: 'MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.sphTime_eq_launchTime' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sphTime_eq_launchTime

/-- info: 'MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.integrable_launch_of_sphere' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integrable_launch_of_sphere

/-- info: 'MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.integral_sphere_time_launch' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_sphere_time_launch

end MathlibExtTest.LaunchSphereCoV3D
