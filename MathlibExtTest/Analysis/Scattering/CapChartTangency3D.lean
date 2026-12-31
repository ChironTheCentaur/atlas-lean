/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CapChartTangency3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CapChartTangency3D`

* Axiom guards for every declaration of the module.
* `refl_capChart`, `tangency_nonvacuous`: the identity chart of `S_1` at `e₂` is a `CapChart` with
  `‖e p‖ = ρ`, so `capChart_inner_symm` applies with every hypothesis proved.
-/

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.CapChartTangency3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.CapChartTangency3D.norm_curve_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CapChartTangency3D.norm_curve_le

/--
info: 'MathlibExt.Analysis.Scattering.CapChartTangency3D.inner_fderiv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CapChartTangency3D.inner_fderiv_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CapChartTangency3D.inner_eq_mul_of_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CapChartTangency3D.inner_eq_mul_of_ker

/--
info: 'MathlibExt.Analysis.Scattering.CapChartTangency3D.fderiv_comp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CapChartTangency3D.fderiv_comp_symm

/--
info: 'MathlibExt.Analysis.Scattering.CapChartTangency3D.capChart_inner_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CapChartTangency3D.capChart_inner_symm

/--
info: 'MathlibExt.Analysis.Scattering.CapChartTangency3D.capChart_slope_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CapChartTangency3D.capChart_slope_small

/-! ## The identity chart -/

namespace Ctl

/-- The identity chart of `S_1` at `e₂` is a cap chart, for any metric. -/
theorem refl_capChart (G : Form3D) :
    CapChart G 1 (EuclideanSpace.single 2 1) (OpenPartialHomeomorph.refl E3) G 1 where
  mem := by simp
  smooth := by simpa using contDiffOn_id
  smooth_symm := by simpa using contDiffOn_id
  isometry y _ a b := by simp
  inside x _ hx := by simpa using hx

/-- `capChart_inner_symm` fires on the identity chart. -/
theorem tangency_nonvacuous (G : Form3D) (w : E3) :
    inner ℝ (EuclideanSpace.single 2 (1 : ℝ)) (fderiv ℝ (OpenPartialHomeomorph.refl E3).symm
        ((OpenPartialHomeomorph.refl E3) (EuclideanSpace.single 2 1)) w) =
      inner ℝ (EuclideanSpace.single 2 (1 : ℝ)) (fderiv ℝ (OpenPartialHomeomorph.refl E3).symm
        ((OpenPartialHomeomorph.refl E3) (EuclideanSpace.single 2 1))
          ((OpenPartialHomeomorph.refl E3) (EuclideanSpace.single 2 1))) /
        ‖(OpenPartialHomeomorph.refl E3) (EuclideanSpace.single 2 (1 : ℝ))‖ ^ 2 *
        inner ℝ ((OpenPartialHomeomorph.refl E3) (EuclideanSpace.single 2 1)) w :=
  capChart_inner_symm (refl_capChart G) one_pos (by simp) one_pos (by simp) w

/-- `capChart_slope_small` fires on the identity chart, at every `σ > 0`. -/
theorem slope_nonvacuous (G : Form3D) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ρ₁ > (0 : ℝ), ∃ s₀ > (0 : ℝ), ball (EuclideanSpace.single 2 (1 : ℝ)) ρ₁ ⊆
      (OpenPartialHomeomorph.refl E3).target := by
  obtain ⟨ρ₁, h1, s₀, h2, h3, -⟩ := capChart_slope_small (refl_capChart G) one_pos (by simp)
    one_pos (by simp) hσ
  exact ⟨ρ₁, h1, s₀, h2, by simp⟩

end Ctl
