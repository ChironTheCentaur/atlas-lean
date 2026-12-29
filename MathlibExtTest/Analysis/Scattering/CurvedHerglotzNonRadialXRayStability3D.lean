/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D

/-! Test twin of `CurvedHerglotzNonRadialXRayStability3D`: the per-mode estimate instantiated for
`n = 1 + 10 r²` in `ℝ³` on `[1/2, 1]` for the first cosine mode, a non-vacuity check that
`planeMode` is not identically `0`, and exact axiom checks. -/

/-- The per-mode Hölder estimate for `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`, mode `cos φ`. -/
example : ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
    ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 1) →
      (∀ x : EuclideanSpace ℝ (Fin 3), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |f x| ≤ G) →
      (∀ x y : EuclideanSpace ℝ (Fin 3), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
        |f x - f y| ≤ L * ‖x - y‖) →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ c : AdmissibleRadialCurve 1 x y,
          radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
          |geodesicXRayIntegral (quadIndex 1 10) f c.γ c.γ'| ≤ δ) →
      0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
      ∀ r ∈ Icc (1 / 2 : ℝ) 1,
        |planeMode f (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 false r| ≤ C * √(δ * (L + G)) :=
  quadIndex_xray_mode_holder_example (r₀ := 1 / 2) one_pos ⟨by norm_num, by norm_num⟩ 1 false

/-- Non-vacuity of `planeMode`: the zeroth cosine mode of the constant `1` is `2π`. -/
example (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    planeMode (fun _ => (1 : ℝ)) e₁ e₂ 0 false r = 2 * π := by
  simp [planeMode]

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.abel_cos_fubini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abel_cos_fubini

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.abs_abelCos_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_abelCos_integral_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.abs_le_of_volterra_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_le_of_volterra_data

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.abs_le_of_integral_gronwall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_le_of_integral_gronwall

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.volterra_abel_cos_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms volterra_abel_cos_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.plane_mode_radial_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms plane_mode_radial_abs_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.plane_mode_eq_abel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms plane_mode_eq_abel

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.norm_cos_smul_add_sin_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms norm_cos_smul_add_sin_smul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.planeMode_bound_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeMode_bound_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.curved_herglotz_xray_mode_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_mode_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.curved_herglotz_xray_mode_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_mode_holder

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D.quadIndex_xray_mode_holder_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms quadIndex_xray_mode_holder_example
