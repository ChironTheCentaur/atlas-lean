/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "u₀" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)
local notation "u₁" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E3)

/-! Test twin of `CurvedHerglotzOneFormShellXRayStability3D`: the shell stability for every `C¹`
1-form for `n = 1 + 10 r²` in `ℝ³`, the non-tangential witness in the unit ball of `ℝ³`, a check
that the constant form `x ↦ u₀` (the counterexample on the ball) has a gauge on the shell, and
exact axiom checks. -/

/-- Shell stability for every `C¹` 1-form, `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`,
`G = L = A = 1`, `σ = 2`. -/
example : ∀ ε > 0, ∃ δ₀ > 0, ∀ (ω : E3 → E3) (δ : ℝ), ContDiffOn ℝ 1 ω (shellNbhd (1 / 2) 1) →
      (∀ e₁ e₂ : E3, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
          |planeComp (quadIndex 1 10) (1 / 2) (shellTangential ω 1) e₁ e₂ x| ≤ 1) →
      (∀ e₁ e₂ : E3, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x y : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
          |planeComp (quadIndex 1 10) (1 / 2) (shellTangential ω 1) e₁ e₂ x -
            planeComp (quadIndex 1 10) (1 / 2) (shellTangential ω 1) e₁ e₂ y| ≤ 1 * ‖x - y‖) →
      HasOneFormJacksonBound (quadIndex 1 10) (shellTangential ω 1) 1 2 (1 / 2) 1 →
      (∀ x ∈ Metric.sphere (0 : E3) 1, ∀ y ∈ Metric.sphere (0 : E3) 1,
        ∀ c : AdmissibleRadialCurve 1 x y,
          radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
          (∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖c.γ t‖) →
          |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho (quadIndex 1 10) (1 / 2) * δ) →
      0 ≤ δ → δ ≤ δ₀ → ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
        ‖shellTangential ω 1 x‖ ≤ ε * (quadIndex 1 10 ‖x‖ ^ 2 * ‖x‖) :=
  curved_herglotz_oneForm_shell_gauge_stability (V := E3) one_pos
    (quadIndex_isC2SimpleHerglotzRadial one_pos one_pos (by norm_num)) ⟨by norm_num, by norm_num⟩
    1 1 1 2 (by norm_num) (by norm_num)

/-- The non-tangential witness in `ℝ³`: `ω = ε (x₀ e₁ - x₁ e₀) + x` with `⟨ω x, x⟩ ≠ 0` at
`e₀ / 2`, whose gauged form is non-zero there and obeys the conclusion. -/
example (ε' : ℝ) (hε' : 0 < ε') : ∃ δ₀ > 0, ∃ ε > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
    inner ℝ (rotRadField ε 1 u₀ u₁ ((1 / 2 : ℝ) • u₀)) ((1 / 2 : ℝ) • u₀) ≠ 0 ∧
    ‖shellTangential (rotRadField ε 1 u₀ u₁) 1 ((1 / 2 : ℝ) • u₀)‖ = ε * (1 / 2) ∧
    ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      ‖shellTangential (rotRadField ε 1 u₀ u₁) 1 x‖ ≤ ε' * (quadIndex 1 0 ‖x‖ ^ 2 * ‖x‖) := by
  obtain ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, -, hnt, -, -, -, -, hn, hc⟩ :=
    rotRadField_shell_gauge_example (V := E3) (r₀ := 1 / 2) (a := u₀) (b := u₁) one_pos
      ⟨by norm_num, by norm_num⟩ (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left])
      ε' hε'
  exact ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, hnt, hn, hc⟩

/-- The gauged form is tangential on the shell for the constant form `x ↦ u₀`, which has no
continuous tangential same-data form on the ball. -/
example (x : E3) (hx : x ∈ shellNbhd (1 / 2) 1) :
    inner ℝ (shellTangential (fun _ : E3 => u₀) 1 x) x = 0 :=
  shellTangential_tangential (by norm_num) (by norm_num) contDiffOn_const hx

/-- The constant-form witness in `ℝ³`: `ω ≡ t e₀`, whose gauge has an angular part; its gauged
form is non-zero at `e₁ / 2` and obeys the conclusion. -/
example (ε' : ℝ) (hε' : 0 < ε') : ∃ δ₀ > 0, ∃ t > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
    ‖shellTangential (fun _ : E3 => t • u₀) 1 ((1 / 2 : ℝ) • u₁)‖ = t * 1 / (1 / 2) ∧
    ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      ‖shellTangential (fun _ : E3 => t • u₀) 1 x‖ ≤ ε' * (quadIndex 1 0 ‖x‖ ^ 2 * ‖x‖) := by
  obtain ⟨δ₀, hδ₀, t, ht, δ, hδ, hδδ₀, -, -, -, -, -, -, hn, hc⟩ :=
    constForm_shell_gauge_example (V := E3) (r₀ := 1 / 2) (a := u₀) (b := u₁) one_pos
      ⟨by norm_num, by norm_num⟩ (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left])
      ε' hε'
  exact ⟨δ₀, hδ₀, t, ht, δ, hδ, hδδ₀, hn, hc⟩

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.isOpen_shellNbhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms isOpen_shellNbhd

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.add_smul_shellDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms add_smul_shellDir

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.norm_add_smul_shellDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms norm_add_smul_shellDir

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.mapsTo_shellNbhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mapsTo_shellNbhd

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.contDiffOn_shellDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms contDiffOn_shellDir

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.contDiffOn_shellGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms contDiffOn_shellGauge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellGauge_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellGauge_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.inner_shellTangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms inner_shellTangential

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.oneFormXRayIntegral_shellTangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms oneFormXRayIntegral_shellTangential

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellTangential_tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellTangential_tangential

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.exists_minimizing_clairaut_oneForm_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms exists_minimizing_clairaut_oneForm_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.oneForm_plane_ray_le_shellData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms oneForm_plane_ray_le_shellData

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.curved_herglotz_oneForm_mode_stability_uniform_shellData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_mode_stability_uniform_shellData

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.curved_herglotz_oneForm_mode_holder_uniform_shellData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_mode_holder_uniform_shellData

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.curved_herglotz_oneForm_angular_approx_bound_shellData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_angular_approx_bound_shellData

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.curved_herglotz_oneForm_angular_approx_stability_shellData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_angular_approx_stability_shellData

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.curved_herglotz_oneForm_stability_shell_shellData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_stability_shell_shellData

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellExt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellExt_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.continuousOn_shellExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms continuousOn_shellExt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellExt_tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellExt_tangential

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.continuousOn_shellTangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms continuousOn_shellTangential

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shell_subset_shellNbhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shell_subset_shellNbhd

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.curved_herglotz_oneForm_shell_gauge_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_oneForm_shell_gauge_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellGauge_rotField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellGauge_rotField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellTangential_rotField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellTangential_rotField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.contDiff_rotField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms contDiff_rotField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellGauge_rotRadField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellGauge_rotRadField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellTangential_rotRadField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellTangential_rotRadField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.contDiff_rotRadField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms contDiff_rotRadField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.rotRadField_shell_gauge_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rotRadField_shell_gauge_example

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellGauge_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellGauge_const

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.hasFDerivAt_shellGauge_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hasFDerivAt_shellGauge_const

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.shellTangential_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellTangential_const

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.planeComp_constGauged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_constGauged

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.abs_inv_sq_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_inv_sq_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.planeComp_constGauged_bound_lip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_constGauged_bound_lip

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.planeComp_constGauged_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp_constGauged_circle

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.constGauged_hasOneFormJacksonBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms constGauged_hasOneFormJacksonBound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.constForm_oneForm_data_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms constForm_oneForm_data_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D.constForm_shell_gauge_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms constForm_shell_gauge_example
