/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "u₀" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)
local notation "u₁" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E3)

/-! Test twin of `CurvedHerglotzSym2TensorXRayStability3D`: the gauge-fixed shell stability for
`n = 1 + 10 r²` in `ℝ³`, the radial-gauge headline in `ℝ³`, both witnesses in the unit ball of
`ℝ³`, and exact axiom checks. -/

/-- Gauge-fixed shell stability, `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`, `G = L = A = 1`,
`σ = 2`: the radial derivative `n'` it produces is the derivative of `n`. -/
example : ∃ n' : ℝ → ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (quadIndex 1 10) (n' r) r :=
  (curved_herglotz_sym2_shell_gauge_stability_3D (n := quadIndex 1 10) (r₀ := 1 / 2) one_pos
    (quadIndex_isC2SimpleHerglotzRadial one_pos one_pos (by norm_num)) ⟨by norm_num, by norm_num⟩
    1 1 1 2 (by norm_num) (by norm_num)).imp fun _ h => h.1

/-- Radial-gauge shell stability in `ℝ³`, `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`. -/
example : ∀ ε > 0, ∃ δ₀ > 0, ∀ (T : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (δ : ℝ),
    ContinuousOn T {x : E3 | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} →
    (∀ x ∈ Metric.closedBall (0 : E3) 1 \ Metric.ball 0 (1 / 2),
      (∀ u w, T x u w = T x w u) ∧ ∀ w, T x x w = 0) →
    (∀ e₁ e₂ : E3, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → |planeComp2 (quadIndex 1 10) (1 / 2) T e₁ e₂ x| ≤ 1) →
    (∀ e₁ e₂ : E3, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
        |planeComp2 (quadIndex 1 10) (1 / 2) T e₁ e₂ x -
          planeComp2 (quadIndex 1 10) (1 / 2) T e₁ e₂ y| ≤ 1 * ‖x - y‖) →
    HasSym2JacksonBound (quadIndex 1 10) T 1 2 (1 / 2) 1 →
    (∀ x ∈ Metric.sphere (0 : E3) 1, ∀ y ∈ Metric.sphere (0 : E3) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        (∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖c.γ t‖) →
        |sym2TensorXRayIntegral (quadIndex 1 10) T c.γ c.γ'| ≤
          rho (quadIndex 1 10) (1 / 2) ^ 2 * δ) →
    0 ≤ δ → δ ≤ δ₀ → ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ u w : E3, ‖u‖ = 1 → ‖w‖ = 1 →
      |T x u w| ≤ ε * (quadIndex 1 10 ‖x‖ ^ 4 * ‖x‖ ^ 2) :=
  curved_herglotz_sym2_stability_shell (V := E3) one_pos
    (quadIndex_isC2SimpleHerglotzRadial one_pos one_pos (by norm_num)) ⟨by norm_num, by norm_num⟩
    1 1 1 2 (by norm_num) (by norm_num)

/-- Radial-gauge witness in the unit ball of `ℝ³`, `r₀ = 1/2`: `tanMetric ε` is not zero at
`e₁ / 2` and obeys the conclusion. -/
example (ε' : ℝ) (hε' : 0 < ε') : ∃ ε > 0,
    tanMetric ε ((1 / 2 : ℝ) • u₁) u₀ u₀ = ε * (1 / 2) ^ 2 ∧
    ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ u w : E3, ‖u‖ = 1 → ‖w‖ = 1 →
      |tanMetric ε x u w| ≤ ε' * (quadIndex 1 0 ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  obtain ⟨-, -, ε, hε, -, -, -, -, -, -, -, -, -, hval, hc⟩ :=
    tanMetric_shell_example (V := E3) (r₀ := 1 / 2) (a := u₀) (b := u₁) one_pos
      ⟨by norm_num, by norm_num⟩ (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left])
      ε' hε'
  exact ⟨ε, hε, hval, hc⟩

/-- Gauge-fixed witness in the unit ball of `ℝ³`, `r₀ = 1/2`: D9's gauge potential of
`tanMetric ε` is `0`, the tensor is not zero at `e₁ / 2`, and it obeys the conclusion. -/
example : ∃ n' : ℝ → ℝ, ∀ ε' > 0, ∃ ε > 0, ∃ Dv : E3 → E3 →L[ℝ] E3,
    radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) 1 = (fun _ => 0) ∧
    tanMetric ε ((1 / 2 : ℝ) • u₁) u₀ u₀ = ε * (1 / 2) ^ 2 ∧
    ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ u w : E3, ‖u‖ = 1 → ‖w‖ = 1 →
      |tanMetric ε x u w - conformalLieDeriv (quadIndex 1 0) n'
        (radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) 1) Dv x u w| ≤
        ε' * (quadIndex 1 0 ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  obtain ⟨n', -, h⟩ := tanMetric_shell_gauge_example_3D (r₀ := 1 / 2) (a := u₀) (b := u₁)
    one_pos ⟨by norm_num, by norm_num⟩ (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])
  refine ⟨n', fun ε' hε' => ?_⟩
  obtain ⟨-, -, ε, hε, -, -, -, Dv, hv, -, -, -, -, -, hval, hc⟩ := h ε' hε'
  exact ⟨ε, hε, Dv, hv, hval, hc⟩

/-- Non-zero-gauge witness in the unit ball of `ℝ³`, `r₀ = 1/2`, `a = e₁`: D9's gauge potential
of `tanMetric ε + L_w g₀` is `w(x) = ((‖x‖² - 1)/2) e₁`, which is not zero at `e₂ / 2`, and the
tensor obeys the conclusion. -/
example : ∃ n' : ℝ → ℝ, ∀ ε' > 0, ∃ ε > 0, ∃ Dv : E3 → E3 →L[ℝ] E3,
    radialGaugePotential (quadIndex 1 0) (tanLie ε u₀) (tanLieDh ε u₀) 1 ((1 / 2 : ℝ) • u₁) =
      (-(3 / 8) : ℝ) • u₀ ∧
    ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ u w : E3, ‖u‖ = 1 → ‖w‖ = 1 →
      |tanLie ε u₀ x u w - conformalLieDeriv (quadIndex 1 0) n'
        (radialGaugePotential (quadIndex 1 0) (tanLie ε u₀) (tanLieDh ε u₀) 1) Dv x u w| ≤
        ε' * (quadIndex 1 0 ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  obtain ⟨n', -, h⟩ := tanLie_shell_gauge_example_3D (r₀ := 1 / 2) one_pos
    ⟨by norm_num, by norm_num⟩ u₀
  refine ⟨n', fun ε' hε' => ?_⟩
  obtain ⟨-, -, ε, hε, -, -, -, Dv, hv, -, -, hc⟩ := h ε' hε'
  have hn : ‖(1 / 2 : ℝ) • u₁‖ = 1 / 2 := by
    rw [norm_smul]; simp
  refine ⟨ε, hε, Dv, ?_, hc⟩
  rw [hv _ ⟨by rw [Metric.mem_closedBall, dist_zero_right, hn]; norm_num,
    fun h0 => by rw [h0, norm_zero] at hn; norm_num at hn⟩, quadField, hn]
  norm_num

/-! ### Axiom checks -/

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.planeDen2_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeDen2_pos

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.planeDen2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeDen2_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.polar_sym2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms polar_sym2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.sym2_plane_ray_le_gi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sym2_plane_ray_le_gi

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.sym2_plane_ray_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sym2_plane_ray_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.planeComp2_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp2_continuousOn

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.curved_herglotz_sym2_mode_stability_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_sym2_mode_stability_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.curved_herglotz_sym2_mode_holder_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_sym2_mode_holder_uniform

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.curved_herglotz_sym2_angular_approx_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_sym2_angular_approx_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.curved_herglotz_sym2_angular_approx_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_sym2_angular_approx_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.abs_sym2_le_of_radial_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_sym2_le_of_radial_gauge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.curved_herglotz_sym2_stability_shell_of_rays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_sym2_stability_shell_of_rays

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.shellExt2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellExt2_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.continuousOn_shellExt2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms continuousOn_shellExt2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.planeComp2_shellExt2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp2_shellExt2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.sym2TensorXRayIntegral_shellExt2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sym2TensorXRayIntegral_shellExt2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.curved_herglotz_sym2_stability_shell_gi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_sym2_stability_shell_gi

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.curved_herglotz_sym2_stability_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_sym2_stability_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.innerBil_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms innerBil_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanMetric_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanMetric_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.continuous_tanMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms continuous_tanMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanMetric_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanMetric_gauge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.planeComp2_tanMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp2_tanMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.planeComp2_tanMetric_bound_lip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms planeComp2_tanMetric_bound_lip

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanMetric_hasSym2JacksonBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanMetric_hasSym2JacksonBound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanMetric_data_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanMetric_data_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanMetric_shell_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanMetric_shell_example

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.continuousOn_conformalLieDerivCLM_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms continuousOn_conformalLieDerivCLM_of

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.sym2TensorXRayIntegral_intervalIntegrable_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sym2TensorXRayIntegral_intervalIntegrable_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.sym2_rem_data_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sym2_rem_data_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.gaugeRem_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms gaugeRem_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.curved_herglotz_sym2_shell_gauge_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_sym2_shell_gauge_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanDh_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanDh_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.hasFDerivAt_tanMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hasFDerivAt_tanMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.hasFDerivAt_tanDh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hasFDerivAt_tanDh

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanMetric_isC2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanMetric_isC2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.radialGaugePotential_tanMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms radialGaugePotential_tanMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.closedBall_diff_zero_subset_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms closedBall_diff_zero_subset_closure

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanMetric_shell_gauge_example_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanMetric_shell_gauge_example_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.eq_zero_of_hasDerivAt_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms eq_zero_of_hasDerivAt_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.flatLie_radial_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms flatLie_radial_part

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.eq_zero_of_flatLie_radial_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms eq_zero_of_flatLie_radial_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.quadFieldD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms quadFieldD_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.hasFDerivAt_quadField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hasFDerivAt_quadField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.continuous_quadField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms continuous_quadField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.continuous_quadFieldD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms continuous_quadFieldD

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.liePart_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms liePart_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.continuous_liePart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms continuous_liePart

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.liePart_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms liePart_symm

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanLie_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanLie_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.hasFDerivAt_liePart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms hasFDerivAt_liePart

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanLie_isC2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanLie_isC2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.nprime_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms nprime_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.conformalLieDerivCLM_quadField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformalLieDerivCLM_quadField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D.tanLie_shell_gauge_example_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tanLie_shell_gauge_example_3D
