/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D

/-! Axiom checks for `AdjacentFaceAssembly3D` (AH106a P6, steps B, C, S5, S6). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.prodTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.prodTest

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.integral_prodTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.integral_prodTest

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.abs_le_of_product_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.abs_le_of_product_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.eq_zero_of_abs_le_mul_nhdsGT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.eq_zero_of_abs_le_mul_nhdsGT

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.quadratic_eq_zero_of_cubic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.quadratic_eq_zero_of_cubic_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.product_eq_of_kernel_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.product_eq_of_kernel_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.isBoxBdryPoint_of_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.isBoxBdryPoint_of_face

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.isBoxBdryPoint_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.isBoxBdryPoint_edge

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.affineLayer_eq_affineFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.affineLayer_eq_affineFn

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.layers_eq_of_product_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.layers_eq_of_product_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.affineFn_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.affineFn_add_smul

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.affineFn_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.affineFn_add

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.product_eq_of_edge_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.product_eq_of_edge_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.eq_half_of_bdry_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.eq_half_of_bdry_near

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.layers_eq_of_edge_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.layers_eq_of_edge_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.tendsto_rpow_nhdsGT_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.tendsto_rpow_nhdsGT_zero

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.dtnGap_eq_zero_of_layers_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.dtnGap_eq_zero_of_layers_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.localDtNClose_univ_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.localDtNClose_univ_of_gap

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.isBoxBdryPoint_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.isBoxBdryPoint_single

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.eq_of_layers_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D.eq_of_layers_eq
