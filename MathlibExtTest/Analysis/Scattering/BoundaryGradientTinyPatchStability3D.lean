/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D

/-! Axiom checks for `BoundaryGradientTinyPatchStability3D` (AH106a, sixth rung). -/

open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.dipole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dipole

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.hasFDerivAt_inv_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasFDerivAt_inv_norm

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.hasFDerivAt_dipole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasFDerivAt_dipole

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.contDiffAt_dipole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiffAt_dipole

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.norm_fderiv_dipole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fderiv_dipole

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.fderiv_apply_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_apply_comm

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.dipole_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dipole_eq

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.dipole_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dipole_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.mem_box_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_box_coord

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.exists_dipole_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_dipole_input

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.exists_inv_four_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_inv_four_bound

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.exists_concentrated_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_concentrated_input

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.closedBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms closedBox

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.convex_closedBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convex_closedBox

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.mem_closedBox_of_mem_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_closedBox_of_mem_box

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.HolderGradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HolderGradient

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.HolderGradient.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HolderGradient.sub

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.HolderGradient.abs_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HolderGradient.abs_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.HolderGradient.taylor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HolderGradient.taylor

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.pairing_energy_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pairing_energy_le

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.norm_le_of_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_le_of_coord

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.face_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms face_expansion

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.final_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms final_arith

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.normal_deriv_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms normal_deriv_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.tangential_deriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tangential_deriv_le

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.norm_le_sum_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_le_sum_coord

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.boundary_gradient_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boundary_gradient_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.boundary_jet_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boundary_jet_eq

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.sqrt_eq_of_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqrt_eq_of_affine

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.affine_layer_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affine_layer_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D.affine_layer_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affine_layer_witness
