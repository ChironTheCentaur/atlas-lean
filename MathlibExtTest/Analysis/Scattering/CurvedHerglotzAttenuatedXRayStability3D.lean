/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `CurvedHerglotzAttenuatedXRayStability3D`: the uniform whole-shell stability from
attenuated data for `n = 1 + 10 r²`, `a = 3 + 5 r²` in `ℝ³` on `[1/2, 1]` with angular
approximation order `σ = 2`, an infinite-degree member of the class (`x ↦ exp x₀`), the diagonal
of the attenuated Abel kernel, the constant bookkeeping at concrete values, and exact axiom
checks. -/

/-- Uniform stability from attenuated data: `n = 1 + 10 r²`, `a = 3 + 5 r²`, `R = 1`,
`r₀ = 1/2`, `G = L = A = 1`, `σ = 2`. -/
example : ∀ ε > 0, ∃ δ₀ > 0, ∀ (f : E3 → ℝ) (δ : ℝ), ContinuousOn f (Metric.closedBall 0 1) →
      (∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |f x| ≤ 1) →
      (∀ x y : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
        |f x - f y| ≤ 1 * ‖x - y‖) →
      HasAngularJacksonBound f 1 2 (1 / 2) 1 →
      (∀ x ∈ Metric.sphere (0 : E3) 1,
        ∀ y ∈ Metric.sphere (0 : E3) 1,
        ∀ c : AdmissibleRadialCurve 1 x y,
          radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
          |attXRayIntegral (quadIndex 1 10) (quadIndex 3 5) f c.γ c.γ'| ≤ δ) →
      0 ≤ δ → δ ≤ δ₀ → ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |f x| ≤ ε :=
  quadIndex_att_xray_angular_approx_stability_example (r₀ := 1 / 2) one_pos
    ⟨by norm_num, by norm_num⟩ 1 1 1 2 (by norm_num) (by norm_num)

/-- The theorem reaches sources of infinite angular degree: `x ↦ exp x₀` on the unit ball of `ℝ³`
is in the class with constant `3` and order `2`, and has angular degree `≤ D` for no `D`. -/
example : HasAngularJacksonBound
      (fun x : E3 => Real.exp (inner ℝ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))) 3 2
      (1 / 2) 1 ∧
    ∀ D : ℕ, ¬ HasAngularDegreeLE
      (fun x : E3 => Real.exp (inner ℝ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))) D
      (1 / 2) 1 := by
  have hn : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)‖ = 1 := by simp
  refine ⟨hasAngularJacksonBound_exp_inner _ (by norm_num) (by rw [hn]; norm_num),
    fun D => not_hasAngularDegreeLE_exp_inner (by simp) ?_ one_pos (by norm_num) D⟩
  intro h0
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- The attenuated Abel kernel is `1` on the diagonal, here at `k = 3`, `B = 1`, `C = 2`,
`s = 5`. -/
example : abelKern (attKern 3 (fun _ _ => 1) (fun _ _ => 2)) 5 5 = 1 :=
  abelKern_attKern_diag 3 _ _ 5

/-- The bookkeeping is not vacuous: with all constants `1` and `Hd = Q = 1` it gives `1 ≤ 5`. -/
example : (1 : ℝ) * 1 ≤ 1 * 1 * 1 * 1 * (4 * 1) * 1 / 1 + 1 * 1 * 1 * 1 * 1 * 1 * 1 :=
  att_mode_const_le (K := 1) (Ex0 := 1) (eA := 1) (eL := 1) (P := 1) (δ := 1) (η := 1) (M := 1)
    (S := 1) zero_le_one zero_le_one zero_le_one le_rfl one_pos zero_le_one zero_le_one
    (by norm_num) le_rfl zero_le_one

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.abel_gen_fubini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abel_gen_fubini

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.abs_abelKern_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_abelKern_integral_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.abelKern_attKern_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abelKern_attKern_diag

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.volterra_attKern_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms volterra_attKern_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.volterra_medium_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms volterra_medium_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.exists_minimizing_clairaut_att_xray_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms exists_minimizing_clairaut_att_xray_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.plane_mode_att_radial_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms plane_mode_att_radial_abs_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.plane_mode_att_volterra_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms plane_mode_att_volterra_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.att_mode_const_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms att_mode_const_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.curved_herglotz_att_xray_mode_stability_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_att_xray_mode_stability_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.curved_herglotz_att_xray_mode_holder_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_att_xray_mode_holder_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.curved_herglotz_att_xray_angular_approx_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_att_xray_angular_approx_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.curved_herglotz_att_xray_angular_approx_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_att_xray_angular_approx_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.curved_herglotz_att_xray_angular_approx_stability_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_att_xray_angular_approx_stability_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D.quadIndex_att_xray_angular_approx_stability_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms quadIndex_att_xray_angular_approx_stability_example
