/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D

/-!
# Inverse Obstacle Kirchhoff Shape Tomography in `ℝ³`: API and soundness checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D

open MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.measurableSet_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_slab

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.slab_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slab_neg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.mem_slab_sub_smul_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_slab_sub_smul_iff

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.lineWeight_eq_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineWeight_eq_indicator

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.integral_lineWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_lineWeight

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.measurable_lineWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_lineWeight

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.lineWeight_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineWeight_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.integral_eq_setIntegral_slab_integral_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eq_setIntegral_slab_integral_line

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.chord_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_neg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.shadowCyl_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shadowCyl_neg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.entryHeight_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entryHeight_neg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.chord_bddAbove_bddBelow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_bddAbove_bddBelow

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.isClosed_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_chord

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.convex_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convex_chord

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.chord_eq_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_eq_Icc

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.shadowCyl_eq_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shadowCyl_eq_add

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.isClosed_shadowCyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_shadowCyl

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.measurable_sInf_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_sInf_chord

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.measurable_entryHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_entryHeight

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.measurable_exitHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_exitHeight

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.mem_chord_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_chord_add_smul

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.entryHeight_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entryHeight_add_smul

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.slab_inter_shadowCyl_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slab_inter_shadowCyl_subset

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.conj_poBackscatter_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_poBackscatter_neg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.integral_line_indicator_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_line_indicator_exp

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.poBackscatter_add_conj_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poBackscatter_add_conj_neg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.poBackscatter_add_conj_neg_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poBackscatter_add_conj_neg_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.integrable_indicator_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_indicator_one

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.memLp_two_indicator_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_indicator_one

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.norm_inv_norm_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inv_norm_smul

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.indicator_ae_eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_ae_eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.indicator_ae_eq_of_poBackscatter_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_ae_eq_of_poBackscatter_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.subset_of_indicator_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subset_of_indicator_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.eq_of_poBackscatter_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_poBackscatter_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.supportFunction_eq_sSup_volume_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supportFunction_eq_sSup_volume_pos

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.supportFunction_eq_of_poBackscatter_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supportFunction_eq_of_poBackscatter_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D.closedBall_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_admissible

end MathlibExtTest.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D
