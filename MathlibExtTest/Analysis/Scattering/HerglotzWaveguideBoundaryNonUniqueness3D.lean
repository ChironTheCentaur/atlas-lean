/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D

set_option autoImplicit false

open Set Real InnerProductGeometry
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D

/-! Test twin of `HerglotzWaveguideBoundaryNonUniqueness3D`: re-instantiations in `ℝ³` and
exact axiom checks. -/

example :
    Continuous (wgN wgB₁) ∧ Continuous (wgN wgB₂) ∧
      (∀ r, 0 < wgN wgB₁ r) ∧ (∀ r, 0 < wgN wgB₂ r) ∧
      wgN wgB₁ (exp (1 / 4)) ≠ wgN wgB₂ (exp (1 / 4)) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        radialBdryDist (wgN wgB₁) 3 x y = radialBdryDist (wgN wgB₂) 3 x y) ∧
      (∀ p, rayAngle (wgN wgB₁) 3 p = rayAngle (wgN wgB₂) 3 p ∧
        rayTime (wgN wgB₁) 3 p = rayTime (wgN wgB₂) 3 p) :=
  waveguide_3D_boundary_distance_nonuniqueness

example :
    ¬ ∀ n₁ n₂ : ℝ → ℝ, ContinuousOn n₁ (Icc 0 3) → ContinuousOn n₂ (Icc 0 3) →
      (∀ r ∈ Icc 0 3, 0 < n₁ r) → (∀ r ∈ Icc 0 3, 0 < n₂ r) →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        radialBdryDist n₁ 3 x y = radialBdryDist n₂ 3 x y) →
      EqOn n₁ n₂ (Icc 0 3) :=
  herglotz_condition_needed_for_boundary_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D.radialLen_ge_of_rho_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialLen_ge_of_rho_ge

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D.wgDistOfAngle_le_radialLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wgDistOfAngle_le_radialLen

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D.radialBdryDist_wgN_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialBdryDist_wgN_eq

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D.waveguide_3D_boundary_distance_nonuniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms waveguide_3D_boundary_distance_nonuniqueness

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D.herglotz_condition_needed_for_boundary_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_condition_needed_for_boundary_rigidity_3D
