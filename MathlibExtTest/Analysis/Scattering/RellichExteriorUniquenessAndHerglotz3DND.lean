/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND

/-!
# Verification Tests for `RellichExteriorUniquenessAndHerglotz3DND`

Verifies that every theorem of Track Z rung Z3 (uniform far-field limit and flux limit, Herglotz
injectivity, passive kernel rigidity, Rellich's lemma for spherical-Hankel multipole expansions,
capstone) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

open MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.farFieldRemConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldRemConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.farFieldAmpBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmpBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.norm_normalizedScattered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_normalizedScattered

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.norm_normalizedScattered_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_normalizedScattered_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.tendstoUniformly_normalizedScattered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendstoUniformly_normalizedScattered

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.aestronglyMeasurable_scattered_S2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_scattered_S2

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.aestronglyMeasurable_farField_S2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_farField_S2

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.tendsto_flux_S2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_flux_S2

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.tendsto_flux_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_flux_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.integrable_L2S2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_L2S2

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.continuous_planeWaveFun_S2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_planeWaveFun_S2

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.norm_herglotzIncident3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_herglotzIncident3D_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.continuous_herglotzIncident3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_herglotzIncident3D

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.herglotzLine_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzLine_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.abs_inner_S2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inner_S2_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.differentiable_herglotzLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_herglotzLine

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.herglotzIncident3D_eq_zero_of_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzIncident3D_eq_zero_of_ball

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.planeWaveCM_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveCM_add

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.star_planeWaveCM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_planeWaveCM

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.one_eq_planeWaveCM_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_eq_planeWaveCM_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.planeWaveStarSubalgebra_separatesPoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveStarSubalgebra_separatesPoints

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.pairingCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairingCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.eq_zero_of_herglotzIncident3D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_herglotzIncident3D_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.eq_zero_of_herglotzIncident3D_eq_zero_on_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_herglotzIncident3D_eq_zero_on_ball

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.ae_norm_le_LInfR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_le_LInfR3

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.linfPairing_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linfPairing_apply

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.herglotzIncidentLInf_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzIncidentLInf_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.herglotzWavefield3D_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzWavefield3D_injective

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.integrable_im_eta_mul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_im_eta_mul_sq

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.eq_zero_of_norm_scatteringMatrix3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_norm_scatteringMatrix3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.farFieldOp3D_injective_of_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_injective_of_absorbing

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.sphHankel1_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphHankel1_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.hankelPoly_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankelPoly_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.continuous_hankelPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_hankelPoly

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.norm_mul_sphHankel1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mul_sphHankel1

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.tendsto_norm_mul_sphHankel1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_norm_mul_sphHankel1

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.norm_sq_L2S2_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_L2S2_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.norm_sq_multipoleField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_multipoleField

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.tendsto_flux_multipoleField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_flux_multipoleField

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.rellich_multipoleField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rellich_multipoleField

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.tendstoUniformly_planeWave_farFieldKernel3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendstoUniformly_planeWave_farFieldKernel3D

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.tendsto_flux_planeWave_S2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_flux_planeWave_S2

/--
info: 'MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND.rellich_exterior_uniqueness_and_herglotz_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rellich_exterior_uniqueness_and_herglotz_3D
