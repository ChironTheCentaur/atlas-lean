/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry Matrix
open scoped NNReal ENNReal
open MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D

/-! ## Axiom Audits for `NonRadialConformalSantaloAssembly3D` -/

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.conformalHamiltonianVF_lipschitzOn_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalHamiltonianVF_lipschitzOn_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.conformal_hamiltonian_flow_semigroup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_hamiltonian_flow_semigroup

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.conformal_hamiltonian_flow_momentum_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_hamiltonian_flow_momentum_scale

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.conformal_hamiltonian_flow_local_lipschitz_and_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_hamiltonian_flow_local_lipschitz_and_C1

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.stereoFlowBoxMap_hasFDerivAt_and_det_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stereoFlowBoxMap_hasFDerivAt_and_det_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.nonradialExitTime_spec_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradialExitTime_spec_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.nonradialExitTime_measurable_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradialExitTime_measurable_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.nonradial_conformal_backward_escape_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_backward_escape_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.nonradial_conformal_assembled_santalo_volume_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_assembled_santalo_volume_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.boundary_variation_curve_in_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_variation_curve_in_ball

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.hamiltonian_fermat_gauss_lemma_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hamiltonian_fermat_gauss_lemma_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.nonradial_conformal_equal_exitTime_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_equal_exitTime_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.nonradial_conformal_assembled_equal_volume_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_assembled_equal_volume_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.nonradial_conformal_equal_volume_of_simple_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_equal_volume_of_simple_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.quadIndex_conformalHamiltonianVF_lipschitzOn_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_conformalHamiltonianVF_lipschitzOn_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.radialBdryDist_one_eq_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialBdryDist_one_eq_norm

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D.eucl_nonvacuity_equal_volume_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eucl_nonvacuity_equal_volume_witness_3D

/-! ## Concrete 3D Smoke Tests (`quadIndex 1 10` Lipschitz & Euclidean `f = 0` Non-Vacuity) -/

example :
    ∃ K : ℝ≥0,
      LipschitzOnWith K
        (MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D.conformalHamiltonianVF
          (fun x : EuclideanSpace ℝ (Fin 3) =>
            MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10 ‖x‖ ^ 2)
          (fun x : EuclideanSpace ℝ (Fin 3) =>
            (4 * 10 *
              MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10 ‖x‖) •
              x))
        (Metric.closedBall (0 : MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.Phase3D) 2) :=
  quadIndex_conformalHamiltonianVF_lipschitzOn_closedBall 0 2

example :
    MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.riemVol3D
        (fun _ : EuclideanSpace ℝ (Fin 3) => (1 + (0 : ℝ)) * (1 : ℝ) ^ 2) 1 =
      MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D.riemVol3D
        (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) ^ 2) 1 :=
  eucl_nonvacuity_equal_volume_witness_3D
