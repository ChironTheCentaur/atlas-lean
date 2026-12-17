/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RoughContrastBoxDuality

/-!
# Axiom-Hygiene Tests for `RoughContrastBoxDuality`

Verifies that every theorem of the rough-contrast box-duality module (weak Green/Alessandrini
identity, rough 3D far-field duality, gap certificate) depends solely on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.RoughContrastBoxDuality

open MathlibExt.Analysis.Scattering.RoughContrastBoxDuality

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.fderiv_mollify_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_mollify_apply

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.hasFDerivAt_comp_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_comp_sub_left

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.hasCompactSupport_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.fderiv_mollify_apply_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_mollify_apply_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.fderiv_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.contDiff_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_mollify

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.hasFDerivAt_mollifyTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_mollifyTest

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.fderiv_mollifyTest_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_mollifyTest_apply

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.laplacian_mollify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mollify_eq

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.contDiff_mollifyTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_mollifyTest

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.support_mollifyTest_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms support_mollifyTest_subset

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.tsupport_mollifyTest_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_mollifyTest_subset

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.hasCompactSupport_mollifyTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_mollifyTest

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.mollify_apply_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mollify_apply_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.laplacian_mollify_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mollify_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.norm_mollify_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mollify_le

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.isCompact_closedBoxND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompact_closedBoxND

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.boxSetND_subset_closedBoxND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxSetND_subset_closedBoxND

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.boxPoint_mem_closedBoxND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxPoint_mem_closedBoxND

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.bumpSeq_rOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpSeq_rOut

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.tendsto_bumpSeq_rOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bumpSeq_rOut

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.bumpSeq_rOut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpSeq_rOut_le

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.bumpSeq_rOut_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpSeq_rOut_lt

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.continuous_boxFaceWronskian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_boxFaceWronskian

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.tendsto_mollify_bumpSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_mollify_bumpSeq

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.dirDeriv_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_mollify

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.box_weak_helmholtz_green_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_weak_helmholtz_green_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.cgo_scattering_eq_neg_boxBoundaryFlux_ND_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_scattering_eq_neg_boxBoundaryFlux_ND_weak

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.ae_norm_lInfR3_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_lInfR3_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.ae_norm_contrastPotential_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_contrastPotential_le

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.aestronglyMeasurable_contrastPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_contrastPotential

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.continuousToLInfR3_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousToLInfR3_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.farField_cgo_eq_of_matching_box_cauchy_data_3D_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_of_matching_box_cauchy_data_3D_weak

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.isWeakHelmholtzOn_of_contDiff_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isWeakHelmholtzOn_of_contDiff_two

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.continuousAt_potential_of_contDiff_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_potential_of_contDiff_two

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.not_continuousAt_indicator_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_continuousAt_indicator_ball

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastBoxDuality.contDiff_two_solution_vanishes_on_interface' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_two_solution_vanishes_on_interface

end MathlibExtTest.Analysis.Scattering.RoughContrastBoxDuality
