/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D

/-!
# Axiom Verification for `InteriorGaugeKernelSubCube3D` (AH79B rung 4a)
-/

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.isCompact_closedBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.isCompact_closedBox3

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.closedBox3_subset_openBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.closedBox3_subset_openBox3

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_four_grad_weakAnisoDirichletLift_closedBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_four_grad_weakAnisoDirichletLift_closedBox3

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.continuous_interiorPairing_weakAnisoDirichletLift_closedBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.continuous_interiorPairing_weakAnisoDirichletLift_closedBox3

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_toE9_of_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_toE9_of_entries

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_toE9_gradOuter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_toE9_gradOuter

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.frob_gradOuter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.frob_gradOuter

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_subCubeData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_subCubeData_eq

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.isGaugeField_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.isGaugeField_mono

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.weakAnisoDirichletLiftMeas_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.weakAnisoDirichletLiftMeas_eq

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_liftData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.memLp_liftData

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_liftData_gaugeDir_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_liftData_gaugeDir_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_liftData_eq_zero_of_mem_gaugeClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_liftData_eq_zero_of_mem_gaugeClosure

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.isAnisoElliptic_one'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.isAnisoElliptic_one'

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_liftData_symTrL2_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.inner_liftData_symTrL2_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.ae_symm_of_mem_gaugeClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.ae_symm_of_mem_gaugeClosure

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.subCube_kernel_eq_gaugeClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.subCube_kernel_eq_gaugeClosure

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.subCube_kernel_eq_symTr_h10Jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D.subCube_kernel_eq_symTr_h10Jac
