/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D

/-! # Axiom-hygiene checks for `NonAbelianPositiveCurvScatteringRigidity3D` -/

open MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.naSmooth_posCurv_2D_energy_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naSmooth_posCurv_2D_energy_ineq

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.naSmooth_posCurv_2D_gaugeEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naSmooth_posCurv_2D_gaugeEquiv

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.naSmooth_posCurv_3D_cube_gaugeEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naSmooth_posCurv_3D_cube_gaugeEquiv

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.naScattering_posCurv_2D_gaugeEquiv_zeroHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naScattering_posCurv_2D_gaugeEquiv_zeroHyp

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.naScattering_posCurv_3D_cube_gaugeEquiv_zeroHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naScattering_posCurv_3D_cube_gaugeEquiv_zeroHyp

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.gaussCurv2D_posBumpConfFactor_zero_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussCurv2D_posBumpConfFactor_zero_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.posBumpConfFactor_satisfies_flow_hypotheses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms posBumpConfFactor_satisfies_flow_hypotheses

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.concrete_posCurv_nonabelian_scattering_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_posCurv_nonabelian_scattering_witness_3D
