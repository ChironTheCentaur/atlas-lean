/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "u₀" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)
local notation "u₁" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E3)

/-! Test twin of `CurvedHerglotzOneFormXRayStability3D`: the witness (rotation field about the
`x₂`-axis in the unit ball of `ℝ³`, `r₀ = 1/2`) meeting every hypothesis of the per-mode theorem
with a non-zero mode, the same field as a witness for the whole-shell theorem, the whole-shell
stability for `n = 1 + 10 r²`, and exact axiom checks. -/

/-- The witness in `ℝ³`: the rotation field `x ↦ x₀ e₁ - x₁ e₀` has zero-th plane mode `2π` on
`[1/2, 1]`, and the per-mode bound holds with data `4` and `G + L = 1 + 16`. -/
example : ∃ C₁ C₂ h₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < h₀ ∧ ∀ η ∈ Ioc 0 h₀, ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      planeMode (planeComp (quadIndex 1 0) (1 / 2) (rotField 1 u₀ u₁) u₀ u₁) u₀ u₁ 0 false r =
          2 * π * 1 ∧
        2 * π * 1 ≤ C₁ * (4 * 1 * 1 ^ 2) / η + C₂ * (8 * 1 / (1 / 2) + 1) * η :=
  rotField_oneForm_mode_example (V := E3) one_pos ⟨by norm_num, by norm_num⟩ one_pos (by simp)
    (by simp) (by simp [EuclideanSpace.inner_single_left])

/-- The witness's mode is not zero, so the conclusion is not vacuous. -/
example : (2 * π * 1 : ℝ) ≠ 0 := by positivity

/-- Whole-shell stability for `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`, `G = L = A = 1`, `σ = 2`. -/
example : ∀ ε > 0, ∃ δ₀ > 0, ∀ (ω : E3 → E3) (δ : ℝ),
      ContinuousOn ω (Metric.closedBall 0 1) →
      (∀ x ∈ Metric.closedBall (0 : E3) 1, inner ℝ (ω x) x = 0) →
      (∀ e₁ e₂ : E3, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |planeComp (quadIndex 1 10) (1 / 2) ω e₁ e₂ x| ≤ 1) →
      (∀ e₁ e₂ : E3, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x y : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
          |planeComp (quadIndex 1 10) (1 / 2) ω e₁ e₂ x -
            planeComp (quadIndex 1 10) (1 / 2) ω e₁ e₂ y| ≤ 1 * ‖x - y‖) →
      HasOneFormJacksonBound (quadIndex 1 10) ω 1 2 (1 / 2) 1 →
      (∀ x ∈ Metric.sphere (0 : E3) 1, ∀ y ∈ Metric.sphere (0 : E3) 1,
        ∀ c : AdmissibleRadialCurve 1 x y,
          radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
          |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho (quadIndex 1 10) (1 / 2) * δ) →
      0 ≤ δ → δ ≤ δ₀ → ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
        ‖ω x‖ ≤ ε * (quadIndex 1 10 ‖x‖ ^ 2 * ‖x‖) :=
  curved_herglotz_oneForm_stability_shell (V := E3) one_pos
    (quadIndex_isC2SimpleHerglotzRadial one_pos one_pos (by norm_num)) ⟨by norm_num, by norm_num⟩
    1 1 1 2 (by norm_num) (by norm_num)

/-- The whole-shell witness in `ℝ³`: for every `ε' > 0` the rotation field about the `x₂`-axis,
with a small amplitude `ε`, meets every hypothesis of the shell theorem in the unit ball with
`r₀ = 1/2`, is non-zero at `e₀ / 2`, and so satisfies `‖ω x‖ ≤ ε' ‖x‖` on the shell. -/
example (ε' : ℝ) (hε' : 0 < ε') : ∃ δ₀ > 0, ∃ ε > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
    ‖rotField ε u₀ u₁ ((1 / 2 : ℝ) • u₀)‖ = ε * (1 / 2) ∧
    ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      ‖rotField ε u₀ u₁ x‖ ≤ ε' * (quadIndex 1 0 ‖x‖ ^ 2 * ‖x‖) := by
  obtain ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, -, -, -, -, -, -, hn, hc⟩ :=
    rotField_oneForm_shell_example (V := E3) (r₀ := 1 / 2) (a := u₀) (b := u₁) one_pos
      ⟨by norm_num, by norm_num⟩ (by simp)
      (by simp) (by simp [EuclideanSpace.inner_single_left]) ε' hε'
  exact ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, hn, hc⟩

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.plane_mode_radial_abs_le_of_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms plane_mode_radial_abs_le_of_ray

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeDen_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeDen_pos

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeDen_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeDen_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.polar_oneForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms polar_oneForm

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.oneForm_plane_ray_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms oneForm_plane_ray_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeComp_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_continuousOn

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.curved_herglotz_oneForm_mode_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_mode_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.curved_herglotz_oneForm_mode_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_mode_holder

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.rotField_tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotField_tangential

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.rotField_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotField_continuous

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.norm_rotField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms norm_rotField_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.inner_sq_add_inner_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms inner_sq_add_inner_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeComp_rotField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_rotField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.norm_normalize_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms norm_normalize_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeComp_rotField_bound_lip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_rotField_bound_lip

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.rotField_oneForm_data_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotField_oneForm_data_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeMode_rotField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeMode_rotField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.rotField_oneForm_mode_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotField_oneForm_mode_example

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.n_pos_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms n_pos_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.curved_herglotz_oneForm_mode_stability_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_mode_stability_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.curved_herglotz_oneForm_mode_holder_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_mode_holder_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.curved_herglotz_oneForm_angular_approx_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_angular_approx_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.curved_herglotz_oneForm_angular_approx_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_angular_approx_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.curved_herglotz_oneForm_stability_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_stability_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.rotField_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotField_sub

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.rotField_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotField_smul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeComp_rotField_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_rotField_unit

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeComp_rotField_any_bound_lip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_rotField_any_bound_lip

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.planeComp_rotField_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_rotField_circle

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.rotField_hasOneFormJacksonBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotField_hasOneFormJacksonBound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D.rotField_oneForm_shell_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotField_oneForm_shell_example
