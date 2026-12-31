/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry Matrix
open scoped NNReal ENNReal
open MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D

/-! ## Axiom Audits for `NonRadialConformalGlobalFlowBox3D` -/

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.stereoSphere_stereoInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stereoSphere_stereoInv

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.stereoFrame_orthonormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stereoFrame_orthonormal

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.det_stereoFlowBox_jacobian_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_stereoFlowBox_jacobian_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.conformal_hamiltonian_time_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_hamiltonian_time_reversal

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.openUnitCoball_ae_eq_unitCoball_6D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openUnitCoball_ae_eq_unitCoball_6D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.northPole_rays_measure_zero_6D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms northPole_rays_measure_zero_6D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.nonradial_conformal_stereoFlowBox_injOn_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_stereoFlowBox_injOn_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.nonradial_conformal_stereoFlowBox_ae_eq_unitCoball_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_stereoFlowBox_ae_eq_unitCoball_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.nonradial_conformal_stereo_santalo_volume_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_stereo_santalo_volume_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.conformal_equal_bdryDist_implies_equal_scattering_and_exitTime_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_equal_bdryDist_implies_equal_scattering_and_exitTime_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.nonradial_conformal_equal_volume_from_equal_bdryDist_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conformal_equal_volume_from_equal_bdryDist_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D.quadIndex_stereoFlowBox_jacobian_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_stereoFlowBox_jacobian_3D

/-! ## Concrete 3D Smoke Test (`quadIndex 1 10` Stereographic Flow-Box Determinant) -/

example (p : EuclideanSpace ℝ (Fin 3)) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    |((1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) *
        stereoFlowBoxInitMatrix 1 0 0 p
          (MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D.quadIndex 1 10
            ‖stereoSphere 1 0 0‖ ^ 2) C).det| =
      4 * |inner ℝ p (stereoNormal 0 0)| / 121 := by
  have h := quadIndex_stereoFlowBox_jacobian_3D 0 0 p C 1 (by rw [Matrix.det_one, abs_one])
  rw [h]
  norm_num [stereoDenom]
