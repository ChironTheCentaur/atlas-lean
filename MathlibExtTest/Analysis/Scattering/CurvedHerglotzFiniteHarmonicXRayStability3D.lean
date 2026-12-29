/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `CurvedHerglotzFiniteHarmonicXRayStability3D`: the whole-shell estimate for
`n = 1 + 10 r²` in `ℝ³` on `[1/2, 1]` for angular degree `≤ 1`, a non-radial member of that
class, an orthogonality value, and exact axiom checks. -/

/-- The whole-shell Hölder estimate for `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`, degree `≤ 1`. -/
example : ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
    ∀ (f : E3 → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 1) →
      (∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |f x| ≤ G) →
      (∀ x y : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
        |f x - f y| ≤ L * ‖x - y‖) →
      HasAngularDegreeLE f 1 (1 / 2) 1 →
      (∀ x ∈ Metric.sphere (0 : E3) 1,
        ∀ y ∈ Metric.sphere (0 : E3) 1,
        ∀ c : AdmissibleRadialCurve 1 x y,
          radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
          |geodesicXRayIntegral (quadIndex 1 10) f c.γ c.γ'| ≤ δ) →
      0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
      ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |f x| ≤ C * √(δ * (L + G)) :=
  quadIndex_xray_finite_degree_holder_example (r₀ := 1 / 2) one_pos ⟨by norm_num, by norm_num⟩
    1

/-- The class is not only radial: `x ↦ x₀` has angular degree `≤ 1` but takes different values
at `e₀` and `-e₀`, which have the same norm. -/
example : HasAngularDegreeLE
      (fun x : E3 => inner ℝ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 1 (1 / 2) 1 ∧
    inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠
      inner ℝ (-(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) : E3)
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  refine ⟨hasAngularDegreeLE_inner _ _ _, ?_⟩
  simp only [inner_neg_left, ne_eq]
  norm_num [EuclideanSpace.inner_single_left]

/-- Orthogonality is not `0 = 0`: `∫₀^{2π} cos² (2x) dx = π`. -/
example : ∫ x in (0 : ℝ)..2 * π, Real.cos ((2 : ℕ) * x) * Real.cos ((2 : ℕ) * x) = π := by
  rw [integral_cos_mul_cos_nat]; simp

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.integral_cos_int_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms integral_cos_int_mul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.integral_sin_int_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms integral_sin_int_mul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.integral_cos_mul_cos_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms integral_cos_mul_cos_nat

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.integral_sin_mul_sin_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms integral_sin_mul_sin_nat

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.integral_sin_mul_cos_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms integral_sin_mul_cos_nat

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.planeMode_of_trigPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeMode_of_trigPoly

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.abs_le_of_trigPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_le_of_trigPoly

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.hasAngularDegreeLE_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hasAngularDegreeLE_radial

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.hasAngularDegreeLE_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hasAngularDegreeLE_inner

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.exists_orthonormal_partner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms exists_orthonormal_partner

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.curved_herglotz_xray_finite_degree_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_finite_degree_holder

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.curved_herglotz_xray_finite_degree_holder_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_finite_degree_holder_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D.quadIndex_xray_finite_degree_holder_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms quadIndex_xray_finite_degree_holder_example
