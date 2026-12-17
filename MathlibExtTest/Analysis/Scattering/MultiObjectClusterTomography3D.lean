/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D

/-!
# Multi-Object Cluster Tomography in 3D: API and soundness checks

Verifies that every declaration of `MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.MultiObjectClusterTomography3D

open MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.IsSeparated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSeparated

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.IsSeparated.pairwise_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSeparated.pairwise_disjoint

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_helmholtzGreen3D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzGreen3D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_helmholtzGreen3D_sub_le_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzGreen3D_sub_le_of_separated

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.setIntegral_iUnion_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_iUnion_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.existsUnique_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_le_of_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_sub_le_of_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_sub_of_perturbed_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_of_perturbed_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_sub_decoupled_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_decoupled_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.blockDiag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blockDiag

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.blockOffDiag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blockOffDiag

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.blockDiag_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blockDiag_apply

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.blockOffDiag_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blockOffDiag_apply

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_blockDiag_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_blockDiag_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_blockOffDiag_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_blockOffDiag_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.blockLS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blockLS

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.l1Mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l1Mass

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.l1Mass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l1Mass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.integrableOn_of_volume_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_of_volume_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.l1Mass_le_sqrt_volume_mul_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l1Mass_le_sqrt_volume_mul_norm

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.ae_norm_le_norm_LInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_le_norm_LInf

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.integrable_cross_and_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cross_and_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_helmholtzVolumeRaw_cross_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeRaw_cross_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.aestronglyMeasurable_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_cross

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.memLp_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_cross

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.crossCouplingOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossCouplingOp

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.crossCouplingOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossCouplingOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_crossCouplingOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_crossCouplingOp_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.clusterOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms clusterOp

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.cluster_blockLS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cluster_blockLS

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.tendsto_cluster_decoupling_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cluster_decoupling_bound

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLaxOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLaxOp

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLaxOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLaxOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLaxRatio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLaxRatio

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_foldyLaxOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_foldyLaxOp_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLax_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLax_existsUnique

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.pointFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointFarField

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_pointFarField_sub_born_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pointFarField_sub_born_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLaxDenom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLaxDenom

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLaxInvert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLaxInvert

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLaxDenom_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLaxDenom_eq

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLaxInvert_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLaxInvert_eq

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_foldyLax_field_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_foldyLax_field_ge

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_foldyLaxInvert_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_foldyLaxInvert_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.norm_leftInverse_apply_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_leftInverse_apply_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D.foldyLax_pair_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLax_pair_witness

end MathlibExtTest.Analysis.Scattering.MultiObjectClusterTomography3D
