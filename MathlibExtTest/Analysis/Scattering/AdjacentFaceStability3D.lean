/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceStability3D

/-! Axiom checks for `AdjacentFaceStability3D` (adjacent-face log stability, PS1: layers Hölder-close). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_quadratic_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_quadratic_one_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.affineFn_xN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.affineFn_xN

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.affineFn_facePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.affineFn_facePt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_coeff_sub_le_of_product_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_coeff_sub_le_of_product_close

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_pairing_edge_formula_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_pairing_edge_formula_unif

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_edgeF_product_bound_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_edgeF_product_bound_noisy

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.tsupport_bumpTest_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.tsupport_bumpTest_subset

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.integral_abs_bumpTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.integral_abs_bumpTest

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.isPatchTest_bump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.isPatchTest_bump

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_chiN_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_chiN_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_deriv_chiN_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_deriv_chiN_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_boxNorm_sepTest_bump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_boxNorm_sepTest_bump_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.contDiffAt_kerScaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.contDiffAt_kerScaled

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.coords_of_mem_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.coords_of_mem_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.kerScaled_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.kerScaled_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_kerScaled_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_kerScaled_bounds

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.edgeF_edgeScale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.edgeF_edgeScale

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.supNorm3_le_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.supNorm3_le_of

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.coord_le_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.coord_le_dist

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.supNorm3_edgeScale_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.supNorm3_edgeScale_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_mul_sub_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_mul_sub_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.edgeProd_edgeScale_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.edgeProd_edgeScale_bounds

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_edgeScale_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_edgeScale_preimage

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.prodTest_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.prodTest_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.coords_of_prodTest_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.coords_of_prodTest_ne

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_sub_integral_prodTest_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_sub_integral_prodTest_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_abs_edgeProd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_abs_edgeProd_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.edgeProd_edgeScale_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.edgeProd_edgeScale_quad

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.rpow_inv24_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.rpow_inv24_pow

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_edgeProd_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.abs_edgeProd_one_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.dist_sub_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.dist_sub_edge

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.supNorm3_xN_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.supNorm3_xN_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_layersClose_of_adjacent_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceStability3D.exists_layersClose_of_adjacent_data
