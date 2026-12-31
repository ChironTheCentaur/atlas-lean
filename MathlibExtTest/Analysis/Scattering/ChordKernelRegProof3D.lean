/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordKernelRegProof3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordKernelRegProof3D`

* An `example`: `kernelReg` proves `KernelRegStatement` exactly as stated in
  `ChordKernelReg3D`.
* Axiom guards for every theorem of the module.
-/

open MathlibExt.Analysis.Scattering.ChordKernelReg3D
open MathlibExt.Analysis.Scattering.ChordKernelRegProof3D

example : KernelRegStatement := kernelReg

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.gaussCut_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.gaussCut_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.abs_gaussCut_le_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.abs_gaussCut_le_one

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuous_gaussCut'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuous_gaussCut

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.mem_ampDom'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.mem_ampDom

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.ampEntry_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.ampEntry_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuous_projP'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuous_projP

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuousOn_inverse_weight'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuousOn_inverse_weight

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuousOn_ampVec'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuousOn_ampVec

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.exists_ampVec_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.exists_ampVec_bound

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.sgn_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.sgn_sq

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.abs_sgn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.abs_sgn

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.chartAmp_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.chartAmp_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.launchT_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.launchT_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.sq_launchT'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.sq_launchT

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.unit_launch'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.unit_launch

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.norm_le_of_unit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.norm_le_of_unit

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.sqrt_mul_norm_le_launchT'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.sqrt_mul_norm_le_launchT

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.launch_mem_smallLaunches'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.launch_mem_smallLaunches

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.norm_launchV_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.norm_launchV_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.norm_arriveV_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.norm_arriveV_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.norm_flow_vel_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.norm_flow_vel_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuousWithinAt_ampArg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.continuousWithinAt_ampArg

/--
info: 'MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.kernelReg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordKernelRegProof3D.kernelReg
