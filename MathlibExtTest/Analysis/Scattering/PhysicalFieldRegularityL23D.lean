/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D

/-!
# Axiom-Hygiene Tests for `PhysicalFieldRegularityL23D`

Verifies that every theorem of the `L²`-contrast box-duality module (source-form box Green
identity, exterior volume-potential analysis, truncation limit, `L²` duality / uniqueness /
stability) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PhysicalFieldRegularityL23D

open MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.laplacian_mollify_of_weakSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mollify_of_weakSource

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.box_weak_helmholtz_source_green_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_weak_helmholtz_source_green_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.isWeakHelmholtzSourceOn_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isWeakHelmholtzSourceOn_iff

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.isWeakHelmholtzSourceOn_of_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isWeakHelmholtzSourceOn_of_distributional

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.aestronglyMeasurable_contrastSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_contrastSource

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.ae_norm_contrastSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_contrastSource_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.integral_contrastSource_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_contrastSource_mul

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.distributional_totalWavefield3D_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distributional_totalWavefield3D_source

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_bounded

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.continuousOn_greenFDeriv1_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_greenFDeriv1_ne

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.sub_le_norm_sub_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_le_norm_sub_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.aestronglyMeasurable_smul_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_smul_green

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.aestronglyMeasurable_smul_greenFDeriv1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_smul_greenFDeriv1

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.integrable_smul_green_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_smul_green_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.integrable_smul_greenFDeriv1_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_smul_greenFDeriv1_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.norm_volumePotential_le_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_volumePotential_le_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.norm_volumePotentialGrad_le_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_volumePotentialGrad_le_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.volumePotential_sub_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volumePotential_sub_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.volumePotentialGrad_sub_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volumePotentialGrad_sub_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.tendsto_volumePotential_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_volumePotential_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.hasFDerivAt_volumePotential_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_volumePotential_exterior

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.exterior_ball_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exterior_ball_dist

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.continuousAt_volumePotentialGrad_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_volumePotentialGrad_exterior

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.stronglyMeasurable_truncContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_truncContrast

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.norm_truncContrast_le_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_truncContrast_le_nat

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.norm_truncContrast_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_truncContrast_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.tendsto_truncContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_truncContrast

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.ae_coe_truncLInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_coe_truncLInf

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.volumePotential_congr_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volumePotential_congr_ae

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.totalWavefield3D_eq_totalOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalWavefield3D_eq_totalOf

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.totalWavefield3D_truncLInf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalWavefield3D_truncLInf_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.hasFDerivAt_totalOf_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_totalOf_exterior

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.dirDeriv_totalOf_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_totalOf_exterior

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.integrable_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.integrable_trunc_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_trunc_mul

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.integral_norm_trunc_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_trunc_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.tendsto_integral_norm_trunc_mul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_norm_trunc_mul_sub

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.tendsto_farFieldComplexExt3D_truncLInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_farFieldComplexExt3D_truncLInf

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.continuous_boxFaceWronskian_of_contDiff_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_boxFaceWronskian_of_contDiff_one

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.half_le_norm_boxPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_le_norm_boxPoint

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.tendsto_boxBoundaryFluxND_totalOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_boxBoundaryFluxND_totalOf

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.farField_cgo_eq_of_matching_box_cauchy_data_3D_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_of_matching_box_cauchy_data_3D_L2

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.continuous_boxFaceWronskian_of_faceRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_boxFaceWronskian_of_faceRegular

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.boxBoundaryFluxND_sub_right_of_faceRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxBoundaryFluxND_sub_right_of_faceRegular

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.faceRegular_totalOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceRegular_totalOf

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2

end MathlibExtTest.Analysis.Scattering.PhysicalFieldRegularityL23D
