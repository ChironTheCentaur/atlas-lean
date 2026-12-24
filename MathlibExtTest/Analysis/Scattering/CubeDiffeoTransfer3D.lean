/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeDiffeoTransfer3D

/-!
# Axiom Verification for `CubeDiffeoTransfer3D` (AH79B rung 7)
-/

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.boxPoint_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.boxPoint_self

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.subset_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.subset_box

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.mem_box_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.mem_box_iff

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.image_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.image_box

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.continuous_F' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.continuous_F

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.injective_F' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.injective_F

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_map_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_map_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.quasiMeasurePreserving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.quasiMeasurePreserving

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.integral_box_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.integral_box_comp

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_eLpNorm_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_eLpNorm_comp_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.coeFn_compOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.coeFn_compOp

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.matOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.matOp_apply

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.continuous_matOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.continuous_matOp

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.coeFn_pushL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.coeFn_pushL2

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.pushL2_pushL2_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.pushL2_pushL2_symm

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.symm_pushL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.symm_pushL2

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.pushL2_mem_gaugeClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.pushL2_mem_gaugeClosure

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetMap_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetMap_zero

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetMap_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetMap_succ

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.continuous_jetMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.continuous_jetMap

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetOp_embH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetOp_embH1

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.comp_boxPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.comp_boxPoint

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetOp_mem_H10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetOp_mem_H10

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.h1AnisoBilin_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.h1AnisoBilin_push

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetOp_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jetOp_lift

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.inner_liftData_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.inner_liftData_push

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.mem_gaugeClosure_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.mem_gaugeClosure_push
