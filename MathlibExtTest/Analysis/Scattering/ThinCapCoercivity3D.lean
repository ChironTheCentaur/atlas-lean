/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapCoercivity3D`

* Axiom guards for every declaration of the module.
* `coercivity_of_pieces_euclid`: the conclusion of `lensCapCoercivity_of_pieces` at a metric that
  meets its hypotheses, the Euclidean one.
* `lensCap_nonempty`: every lens cap contains its touching point, so the conclusion is about
  nonempty caps.
* `touching_mem_ball`: the bound of `exists_lensCap_subset_ball` holds for a unit sphere.
-/

namespace MathlibExtTest.Analysis.Scattering.ThinCapCoercivity3D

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
open MathlibExt.Analysis.Scattering.ThinCapCoercivity3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.unchart_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unchart_shift

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.scaled_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scaled_shift

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.capHalfNorm_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capHalfNorm_shift

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.capU_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capU_shift

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.exists_kernel_lower_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kernel_lower_unif

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.capPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms capPt

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.capPt_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capPt_two

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.framed_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms framed_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.integral_cap_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cap_chart

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.integrable_cap_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cap_chart

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.ae_capPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ae_capPt

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.integral_diff_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_diff_kernel

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.lensCap_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lensCap_mono

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.norm_sub_sq_lt_of_mem_lensCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_sq_lt_of_mem_lensCap

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.exists_lensCap_subset_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_lensCap_subset_ball

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.slopeCut_of_gaussProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slopeCut_of_gaussProfile

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.integrable_sheetKer_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_sheetKer_flat

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.capK_eq_sheetKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capK_eq_sheetKer

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.half_le_integral_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_le_integral_add

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapCoercivity3D.lensCapCoercivity_of_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lensCapCoercivity_of_pieces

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

/-- `A3` and `A4` give coercivity on thin lenses for a metric that meets the hypotheses. -/
theorem coercivity_of_pieces_euclid (h3 : A3Statement) (h4 : A4Statement) {x₁ : E3}
    (hx : ‖x₁‖ = 1) : ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀,
      LensCapCoercivity euclidG (metricDeriv euclidG) (1 / 2) (2 * 1) x₁ 1 1 η :=
  lensCapCoercivity_of_pieces h3 h4 euclidG 1 x₁ 1 1 0 0 1 (goodMetric_euclid one_pos hx) one_pos
    le_rfl

theorem lensCap_nonempty {ρ d η : ℝ} (hd : 0 < d) (hη : 0 < η) {x₁ : E3} (hx : ‖x₁‖ = ρ) :
    x₁ ∈ lensCap x₁ d ρ η := by
  refine ⟨hx.le, ?_⟩
  have h : x₁ + d • x₁ = (1 + d) • x₁ := by module
  rw [h, norm_smul, hx, Real.norm_of_nonneg (by positivity)]
  linarith

theorem touching_mem_ball {x₁ : E3} (hx : ‖x₁‖ = 1) :
    ∃ η₀ > 0, ∀ η, η ≤ η₀ → lensCap x₁ 1 1 η ⊆ ball x₁ (1 / 10) :=
  exists_lensCap_subset_ball one_pos one_pos hx (by norm_num)

end MathlibExtTest.Analysis.Scattering.ThinCapCoercivity3D
