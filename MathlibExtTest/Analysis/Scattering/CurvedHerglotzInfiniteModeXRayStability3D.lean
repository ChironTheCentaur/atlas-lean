/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `CurvedHerglotzInfiniteModeXRayStability3D`: the uniform whole-shell stability
for `n = 1 + 10 r²` in `ℝ³` on `[1/2, 1]` with tails of order `σ = 2`, a non-radial member of the
tail class, the explicit-constant bookkeeping at `k = 3`, and exact axiom checks. -/

/-- Uniform stability for `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`, `G = L = A = 1`, `σ = 2`. -/
example : ∀ ε > 0, ∃ δ₀ > 0, ∀ (f : E3 → ℝ) (δ : ℝ), ContinuousOn f (Metric.closedBall 0 1) →
      (∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |f x| ≤ 1) →
      (∀ x y : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
        |f x - f y| ≤ 1 * ‖x - y‖) →
      HasAngularFourierTail f 1 2 (1 / 2) 1 →
      (∀ x ∈ Metric.sphere (0 : E3) 1,
        ∀ y ∈ Metric.sphere (0 : E3) 1,
        ∀ c : AdmissibleRadialCurve 1 x y,
          radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
          |geodesicXRayIntegral (quadIndex 1 10) f c.γ c.γ'| ≤ δ) →
      0 ≤ δ → δ ≤ δ₀ → ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |f x| ≤ ε :=
  quadIndex_xray_fourier_tail_stability_example (r₀ := 1 / 2) one_pos ⟨by norm_num, by norm_num⟩
    1 1 1 2 (by norm_num) (by norm_num)

/-- The tail class is not only radial: `x ↦ x₀`, bounded by `1` on the shell, has tails
`1 · 2² (K + 1)^{-2}`, and takes different values at `e₀` and `-e₀`. -/
example : HasAngularFourierTail
      (fun x : E3 => inner ℝ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (1 * (((1 : ℕ) : ℝ) + 1) ^ (2 : ℝ)) 2 (1 / 2) 1 ∧
    inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠
      inner ℝ (-(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) : E3)
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  refine ⟨hasAngularFourierTail_of_degree (by norm_num) (by norm_num)
    (hasAngularDegreeLE_inner _ _ _) fun x _ hx => ?_, ?_⟩
  · calc |inner ℝ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))|
        ≤ ‖x‖ * ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 := by simpa using hx
  · simp only [inner_neg_left, ne_eq]
    norm_num [EuclideanSpace.inner_single_left]

/-- The bookkeeping is not vacuous: at `k = 3` with all constants `1`, both bounds hold. -/
example : (1 : ℝ) * Real.exp ((((3 : ℕ) : ℝ) ^ 2 * 1 + 1) * 1) * (4 * 1) ≤
    1 * Real.exp 1 * (4 * 1 + 2 * π * (1 + 1 * 1 + 1)) * Real.exp ((1 * 1 + 1) * ((3 : ℕ) : ℝ) ^ 2)
    := (mode_const_le (K := 1) (c := 1) 3 zero_le_one zero_le_one zero_le_one zero_le_one
      zero_le_one zero_le_one).1

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.abelCosKern_lipschitz_fst_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abelCosKern_lipschitz_fst_sq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.volterra_abel_cos_stability_of_lip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms volterra_abel_cos_stability_of_lip

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.mode_const_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mode_const_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.curved_herglotz_xray_mode_stability_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_mode_stability_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.curved_herglotz_xray_mode_holder_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_mode_holder_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.integral_trigPoly_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms integral_trigPoly_mul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.abs_le_of_trig_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_le_of_trig_approx

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.curved_herglotz_xray_fourier_tail_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_fourier_tail_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.curved_herglotz_xray_fourier_tail_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_fourier_tail_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.curved_herglotz_xray_fourier_tail_stability_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_fourier_tail_stability_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.hasAngularFourierTail_of_degree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hasAngularFourierTail_of_degree

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D.quadIndex_xray_fourier_tail_stability_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms quadIndex_xray_fourier_tail_stability_example
