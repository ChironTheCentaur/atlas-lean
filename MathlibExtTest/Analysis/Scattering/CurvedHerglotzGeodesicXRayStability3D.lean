/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D

/-! Test twin of `CurvedHerglotzGeodesicXRayStability3D`: the estimate instantiated for
`n = 1 + 10 r²` in `ℝ³` on `[1/2, 1]`, a non-vacuity check that the Abel identity is not `0 = 0`,
and exact axiom checks. -/

/-- The Hölder estimate for `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`. -/
example : ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
    ∀ (g : ℝ → ℝ) (G L δ : ℝ), ContinuousOn g (Icc 0 1) →
      (∀ r ∈ Icc (1 / 2 : ℝ) 1, |g r| ≤ G) →
      (∀ r₁ ∈ Icc (1 / 2 : ℝ) 1, ∀ r₂ ∈ Icc (1 / 2 : ℝ) 1, |g r₁ - g r₂| ≤ L * |r₁ - r₂|) →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ c : AdmissibleRadialCurve 1 x y,
          radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
          |geodesicXRayIntegral (quadIndex 1 10) (fun z => g ‖z‖) c.γ c.γ'| ≤ δ) →
      0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
      ∀ r ∈ Icc (1 / 2 : ℝ) 1, |g r| ≤ C * √(δ * (L + G)) :=
  quadIndex_xray_holder_radial_example (r₀ := 1 / 2) one_pos ⟨by norm_num, by norm_num⟩

/-- Non-vacuity of `abel_fubini`: with `H = 1`, `s = 1`, `P = 2` the right side is `π`. -/
example : ∫ p in Ioo (1 : ℝ) 2, (2 * p / √(p ^ 2 - 1 ^ 2)) *
    ∫ u in Ioo p 2, (fun _ => (1 : ℝ)) u / √(u ^ 2 - p ^ 2) = π := by
  rw [abel_fubini (H := fun _ => (1 : ℝ)) one_pos continuousOn_const]
  simp only [integral_const, smul_eq_mul, mul_one]
  norm_num

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.abel_fubini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abel_fubini

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.abel_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abel_weight

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.abs_integral_le_of_abel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_integral_le_of_abel

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.abs_le_of_tails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_le_of_tails

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.abs_le_of_abel_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_le_of_abel_data

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.abelDensity_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abelDensity_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.exists_minimizing_radial_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms exists_minimizing_radial_xray

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.radial_xray_eq_abel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms radial_xray_eq_abel

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.curved_herglotz_xray_stability_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_stability_radial

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.curved_herglotz_xray_holder_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_xray_holder_radial

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D.quadIndex_xray_holder_radial_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms quadIndex_xray_holder_radial_example
