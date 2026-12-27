/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D

/-!
# Chiral bi-isotropic Maxwell tomography: axiom checks

Every theorem of `MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D` depends only
on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D

open MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.k_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.k_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.η_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.η_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.abs_kβ_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.abs_kβ_lt

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.one_sub_kβ_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.one_sub_kβ_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.one_add_kβ_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.one_add_kβ_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.kL_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.kL_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.kR_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.kR_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.η_mul_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.η_mul_k

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.η_mul_ε' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.η_mul_ε

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.ω_ε_η' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.ω_ε_η

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.curl_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_add_smul

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.cI_mul_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.cI_mul_k

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.cI_ε' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.cI_ε

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.one_sub_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.one_sub_ne

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.one_add_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.one_add_ne

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.η_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.η_ne

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.beltrami_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.beltrami_algebra

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.hasFDerivAt_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.pd_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.curl_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_iff_beltrami' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_iff_beltrami

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.differentiable_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.differentiable_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.planeWave_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.planeWave_add_smul

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.cross_cross_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_cross_unit

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.sq_eq_of_helical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_eq_of_helical

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.planeWave_apply_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_apply_zero

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.planeWave_zero_amp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_zero_amp

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.curl_planeWave_of_helical_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_planeWave_of_helical_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.curl_planeWave_of_helical_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_planeWave_of_helical_neg

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.planeWave_dispersion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.planeWave_dispersion

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_beltramiPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_beltramiPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.inner_zhat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_zhat

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.toC3_zhat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toC3_zhat

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.zhat_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zhat_cross

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.zhat_cross_pPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zhat_cross_pPlus

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.zhat_cross_pMinus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zhat_cross_pMinus

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.norm_zhat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_zhat

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_leftCircular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_leftCircular

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_rightCircular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_rightCircular

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_activity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_activity

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.activityE_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.activityE_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.activityE_zero_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.activityE_zero_plane

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.curl_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_add

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.toC3_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toC3_neg

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_add

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_achiral_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_achiral_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.helical_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helical_decomp

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_vac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_vac

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.isDBFMaxwell_tr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.isDBFMaxwell_tr

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.planeWave_zhat_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.planeWave_zhat_plane

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.planeWave_neg_zhat_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.planeWave_neg_zhat_plane

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.trE_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.trE_plane

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.trH_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.trH_plane

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.vacE_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.vacE_plane

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.vacH_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.vacH_plane

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.halfSpace_traces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.halfSpace_traces

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.halfSpace_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.halfSpace_unique

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.recoverK_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.recoverK_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.recoverβ_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.recoverβ_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.recoverε_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.recoverε_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.recoverμ_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.recoverμ_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.etaOfRefl_reflCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms etaOfRefl_reflCoeff

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.reflCoeff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflCoeff_injective

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.ext'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.ext'

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.eq_of_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.eq_of_data

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.rescale_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.rescale_spec

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.abs_inv_sub_inv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inv_sub_inv_le

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.abs_recoverβ_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_recoverβ_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.abs_slowness_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_slowness_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.slowness_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slowness_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.hasDerivAt_phase_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_phase_cos

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.hasDerivAt_phase_sin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_phase_sin

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.phase_rotation_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_rotation_unique

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.single_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.single_two

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.kL_kR_of_activityE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.kL_kR_of_activityE

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.meanPhase_add_rotatoryPower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.meanPhase_add_rotatoryPower

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.ChiralMedium.meanPhase_sub_rotatoryPower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChiralMedium.meanPhase_sub_rotatoryPower

/--
info: 'MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D.chiralBiIsotropicMaxwellTomography3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chiralBiIsotropicMaxwellTomography3D

end MathlibExtTest.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D
