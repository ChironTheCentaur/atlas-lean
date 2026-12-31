/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

/-! ## Axiom Audits for `NonConformalMetricFlowShooting3D` -/

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.sym_psd_cauchy_schwarz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sym_psd_cauchy_schwarz

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.riemBdryDist_general_ge_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemBdryDist_general_ge_frozen

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.michel_nonconformal_boundary_tangential_determination_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms michel_nonconformal_boundary_tangential_determination_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.michel_nonconformal_boundary_tangential_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms michel_nonconformal_boundary_tangential_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.general_metric_fermat_gauss_lemma_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_metric_fermat_gauss_lemma_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.general_metric_equal_bdryDist_implies_equal_tangential_covector_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_metric_equal_bdryDist_implies_equal_tangential_covector_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.general_metric_boundary_normal_equal_initial_velocity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_metric_boundary_normal_equal_initial_velocity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.nonconformal_equal_lens_shooting_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonconformal_equal_lens_shooting_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.nonconformal_bvp_nonconjugate_shooting_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonconformal_bvp_nonconjugate_shooting_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.outer_shell_stefanov_uhlmann_pseudolinearization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_stefanov_uhlmann_pseudolinearization_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.outer_shell_nonconformal_contraction_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_nonconformal_contraction_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.outer_shell_nonconformal_diffeo_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_nonconformal_diffeo_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.quadIndex_anisoShear_boundary_rigidity_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_anisoShear_boundary_rigidity_witness_3D

/-! ## Concrete Non-Conformal 3D Anisotropic Smoke Test -/

example {ε : ℝ} (hε : |ε| < 1 / 2)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.riemBdryDist
          (fun z =>
            MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.conformalMetric
              (MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10) z +
              anisoShearTensor3D ε) 1 x y =
          MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.radialBdryDist
            (MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10) 1 x y) :
    ε = 0 :=
  quadIndex_anisoShear_boundary_rigidity_witness_3D hε hdist
