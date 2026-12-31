/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapDefs3D`

* Axiom guards for the proved statements of the module.
* `goodMetric_euclid`: the Euclidean metric is a `GoodMetric`, so `A3Statement`, `A6Statement` and
  `A7MeasurableStatement` are not vacuous.
* `smallInvExp_sub`, `ampBounds_const`: the flat data satisfy the hypotheses of `A4Statement`.
* `not_smallInvExp_zero`: `SmallInvExp` excludes the zero map.
-/

namespace MathlibExtTest.Analysis.Scattering.ThinCapDefs3D

open MeasureTheory Set Metric Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ThinCapDefs3D.slope

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.sheetKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sheetKer

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.metricWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms metricWeight

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.SlopeCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SlopeCut

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.halfNorm_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfNorm_scaled

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmallInvExp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SmallInvExp

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.AmpBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AmpBounds

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SmoothMetric

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.GoodMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GoodMetric

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.CapChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CapChart

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A1Statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms A1Statement

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.a1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a1

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A2Statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms A2Statement

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A3Statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms A3Statement

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A4Statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms A4Statement

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A5ChartStatement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms A5ChartStatement

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A5GeodesicStatement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms A5GeodesicStatement

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A6Statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms A6Statement

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A7MeasurableStatement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms A7MeasurableStatement

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDefs3D.A7Statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms A7Statement

/-! ## Controls -/

theorem metricDeriv_euclidG : metricDeriv euclidG = euclidDg := by
  funext x a b
  ext u
  have h : fderiv ℝ euclidG x = 0 := by
    change fderiv ℝ (fun _ : E3 => euclidG 0) x = 0
    simp
  rw [metricDeriv_apply, h]
  rfl

/-- The hypotheses on the metric can be met: the Euclidean metric is a `GoodMetric` at every point
of every sphere. -/
theorem goodMetric_euclid {ρ : ℝ} (hρ : 0 < ρ) {x₁ : E3} (hx : ‖x₁‖ = ρ) :
    GoodMetric euclidG ρ x₁ 1 1 0 0 where
  smooth := (contDiff_const : ContDiff ℝ 3 fun _ : E3 => euclidG 0)
  symm _ u w := real_inner_comm w u
  coercive _ := ⟨1, one_pos, fun u => by
    change 1 * ‖u‖ * ‖u‖ ≤ inner ℝ u u
    rw [real_inner_self_eq_norm_sq]; linarith [sq (‖u‖)]⟩
  ρ_pos := hρ
  norm_x₁ := hx
  eq_euclid _ _ := rfl
  deriv_eq_zero := by
    change fderiv ℝ (fun _ : E3 => euclidG 0) x₁ = 0
    simp
  c₀_pos := one_pos
  lower _ w := by
    change 1 * ‖w‖ ^ 2 ≤ inner ℝ w w
    rw [real_inner_self_eq_norm_sq, one_mul]
  C_pos := one_pos
  M_nonneg := le_rfl
  K_nonneg := le_rfl
  bounds := by rw [metricDeriv_euclidG]; exact collarMetricBounds_euclid _ _
  lipschitz := by rw [metricDeriv_euclidG]; exact derivLipschitz_euclid _
  convex := by norm_num

/-- The flat inverse exponential map satisfies `SmallInvExp`. -/
theorem smallInvExp_sub (x₁ : E3) : SmallInvExp x₁ fun p => p.2 - p.1 := fun ε hε =>
  ⟨1, one_pos, fun p _ _ => by
    have h : fderiv ℝ (fun p : E3 × E3 => p.2 - p.1) p =
        ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3 :=
      (hasFDerivAt_snd.sub hasFDerivAt_fst).fderiv
    refine ⟨(contDiff_snd.sub contDiff_fst).contDiffAt, ?_, ?_⟩
    · rw [sub_self, norm_zero]; positivity
    · rw [h, sub_self, norm_zero]; positivity⟩

/-- `SmallInvExp` is a real condition: the zero map does not satisfy it. -/
theorem not_smallInvExp_zero (x₁ : E3) : ¬ SmallInvExp x₁ fun _ => 0 := fun h => by
  obtain ⟨ρ, hρ, hp⟩ := h 1 one_pos
  obtain ⟨-, -, h3⟩ := hp (x₁, x₁) (mem_ball_self hρ) (mem_ball_self hρ)
  simp only [fderiv_fun_const, Pi.zero_apply, zero_sub, norm_neg, sub_self, norm_zero,
    mul_zero] at h3
  have h4 := congrArg (fun L : E3 × E3 →L[ℝ] E3 => L (0, EuclideanSpace.single 0 1))
    (norm_le_zero_iff.1 h3)
  have h5 := congrFun (congrArg (fun v : E3 => (v : Fin 3 → ℝ)) h4) 0
  simp at h5

/-- A constant is an amplitude equal to itself on the diagonal. -/
theorem ampBounds_const (x₁ : E3) (ρ a : ℝ) : AmpBounds x₁ ρ 0 a fun _ => a where
  smooth _ _ _ _ := contDiffAt_const
  sub_le _ _ _ := by simp
  deriv_le _ _ _ _ := by simp

end MathlibExtTest.Analysis.Scattering.ThinCapDefs3D
