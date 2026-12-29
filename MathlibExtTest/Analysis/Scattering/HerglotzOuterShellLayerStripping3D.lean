/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D
  MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D.herglotz_wiechert_inversion_outerShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_wiechert_inversion_outerShell

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D.benndorf_law_outerShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benndorf_law_outerShell

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D.radialLen_ge_twice_radial_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialLen_ge_twice_radial_integral

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D.radialBdryDist_eq_rayTime_of_shell_dominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialBdryDist_eq_rayTime_of_shell_dominant

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D.radial_collar_boundary_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_collar_boundary_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D.radial_outerShell_horizon_boundary_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_outerShell_horizon_boundary_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D.wgN_isOuterShellHerglotzRadial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wgN_isOuterShellHerglotzRadial

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D.gerver_markushevich_3D_sharp_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gerver_markushevich_3D_sharp_dichotomy

/-- Concrete 3D Gerver–Markushevich outer-shell uniqueness + waveguide non-uniqueness
re-instantiation on `B_3 ⊂ ℝ³`. -/
example :
    (∀ n : ℝ → ℝ, IsOuterShellHerglotzRadial n (exp 1) 3 →
      (∀ p ∈ Ioo (rho n (exp 1)) (rho n 3), rayAngle n 3 p < π) →
      (∀ p ∈ Ioo (rho n (exp 1)) (rho n 3),
        ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        angle x y = rayAngle n 3 p → radialBdryDist n 3 x y = rayTime n 3 p) →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        radialBdryDist n 3 x y = radialBdryDist (wgN wgB₁) 3 x y) →
      ∀ r ∈ Icc (exp 1) 3, n r = exp (-1)) ∧
    (IsOuterShellHerglotzRadial (wgN wgB₁) (exp 1) 3 ∧
      IsOuterShellHerglotzRadial (wgN wgB₂) (exp 1) 3 ∧
      wgN wgB₁ (exp (1 / 4)) ≠ wgN wgB₂ (exp (1 / 4)) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        radialBdryDist (wgN wgB₁) 3 x y = radialBdryDist (wgN wgB₂) 3 x y)) :=
  gerver_markushevich_3D_sharp_dichotomy
