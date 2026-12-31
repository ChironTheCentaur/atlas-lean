/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D

/-! ## Axiom Audits for `OuterShellSemigeodesicGauge3D` -/

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.IsNonRadialGeodesicOn.speed_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsNonRadialGeodesicOn.speed_const

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.general_metric_semigeodesic_gauss_lemma_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_metric_semigeodesic_gauss_lemma_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.inwardUnitMetricNormal3D_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inwardUnitMetricNormal3D_unit

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.inwardUnitMetricNormal3D_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inwardUnitMetricNormal3D_orth

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.inwardUnitMetricNormal3D_inward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inwardUnitMetricNormal3D_inward

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.inwardUnitMetricNormal3D_c1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inwardUnitMetricNormal3D_c1

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.boundaryNormalExpMap_gauss_orth_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundaryNormalExpMap_gauss_orth_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.semigeodesic_exact_radial_gauge_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms semigeodesic_exact_radial_gauge_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.exists_exact_outer_shell_semigeodesic_diffeo_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_exact_outer_shell_semigeodesic_diffeo_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.outer_shell_semigeodesic_exact_gauge_fusion_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_semigeodesic_exact_gauge_fusion_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D.quadIndex_exact_semigeodesic_gauge_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_exact_semigeodesic_gauge_witness_3D

/-! ## Concrete Unconditional Exact Zero-Residual Semigeodesic Gauge Smoke Test -/

example :
    let n := MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10
    let g₁ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun z =>
        MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.conformalMetric n z +
          MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D.radialNormalPerturb3D
            (1 / 4) z
    ∃ (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dψ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ψ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 1) z) ∧
      ContinuousOn Dψ (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ψ x = x ∧ ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4),
        ψ z = z ∧ ψInv z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.riemBdryDist
            (MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.pullbackMetric
              ψ Dψ g₁) 1 x y =
          MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.riemBdryDist
            g₁ 1 x y) ∧
      (∀ z ∈ MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.outerShell3D (1 / 2) 1,
        ∀ w : EuclideanSpace ℝ (Fin 3),
          (MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.pullbackMetric
            ψ Dψ g₁ z -
            MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.conformalMetric
              n z) z w = 0) :=
  quadIndex_exact_semigeodesic_gauge_witness_3D (by norm_num)
