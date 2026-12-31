/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D

/-! ## Axiom Audits for `BoundaryNormalSolenoidalGauge3D` -/

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.zeroExtBall_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zeroExtBall_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.closedBall_banach_diffeo_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_banach_diffeo_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.closedBall_banach_diffeo_bdryDist_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_banach_diffeo_bdryDist_invariant

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.cubicCollarCutoff_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubicCollarCutoff_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.metricOp3DInv_hasFDerivWithinAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricOp3DInv_hasFDerivWithinAt

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.boundaryNormalTarget3D_matches_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundaryNormalTarget3D_matches_metric

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.exists_boundary_normal_gauge_diffeo_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_boundary_normal_gauge_diffeo_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.nonconformal_equal_bdryDist_implies_boundary_normal_gauge_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonconformal_equal_bdryDist_implies_boundary_normal_gauge_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.nonconformal_gauged_equal_covector_implies_equal_velocity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonconformal_gauged_equal_covector_implies_equal_velocity_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.pullbackMetric_sub_conformal_taylor_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pullbackMetric_sub_conformal_taylor_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.exists_outer_shell_radial_gauge_diffeo_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_outer_shell_radial_gauge_diffeo_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.quadIndex_boundary_normal_gauge_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_boundary_normal_gauge_witness_3D

/-! ## Concrete Non-Conformal 3D Boundary-Normal Gauge Smoke Test -/

example :
    let g₁ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun z =>
        MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.conformalMetric
          (MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10) z +
          radialNormalPerturb3D (1 / 4) z
    let g₂ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.conformalMetric
        (MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10)
    ∃ (δ : ℝ) (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dψ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ψ x = x ∧ ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 - δ), ψ z = z ∧ ψInv z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.riemBdryDist
            (MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.pullbackMetric
              ψ Dψ g₁) 1 x y =
          MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.riemBdryDist
            g₁ 1 x y) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.pullbackMetric
            ψ Dψ g₁ x u w = g₂ x u w) :=
  quadIndex_boundary_normal_gauge_witness_3D (by norm_num)
