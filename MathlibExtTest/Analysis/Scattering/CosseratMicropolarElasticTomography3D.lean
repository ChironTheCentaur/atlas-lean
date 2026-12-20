/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D`
-/

open MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.tDisp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.tDisp_eq

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.tDisc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.tDisc_eq

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.tDisc_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.tDisc_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.tA_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.tA_pos

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.timeSymbol_inertia' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeSymbol_inertia

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_phase

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.pd_pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_phase

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.gradDiv_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradDiv_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.curl_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.curl_curl_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_curl_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.sum_sq_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.cross_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_cross

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.momEq_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms momEq_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.micEq_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms micEq_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.phase_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.norm_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phase

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.momSym_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms momSym_split

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.micSym_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms micSym_split

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.dot_tPart_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dot_tPart_cross

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.split_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms split_zero

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.solves_planeWave_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solves_planeWave_iff

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.dotDir_dirAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotDir_dirAmp

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.tPart_dirAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tPart_dirAmp

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.cross_dirAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_dirAmp

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.cross_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_zero

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.tPart_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tPart_zero

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.dotDir_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotDir_zero

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.pWave_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pWave_iff

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.lWave_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lWave_iff

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.exists_ne_zero_iff_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_zero_iff_det

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.dotDir_perpDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotDir_perpDir

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.perpDir_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpDir_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.cross_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_lin

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.cross_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_smul

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.tDet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tDet

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.exists_transverse_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transverse_iff

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.tDisp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.tDisp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.pDisp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.pDisp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.lDisp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.lDisp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.transverse_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.transverse_roots

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.transverse_root_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.transverse_root_real

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.tDisp_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.tDisp_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.below_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.below_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.above_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.above_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.lDisp_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.lDisp_root

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.lRoot_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.lRoot_pos_iff

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.pDisp_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.pDisp_root

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.kap_zero_decouple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kap_zero_decouple

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.alpha_beta_only_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_beta_only_sum

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.pDisp_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pDisp_indep

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.lDisp_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lDisp_indep

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.tDisp_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tDisp_indep

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.pRoot_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pRoot_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.scale_disp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.scale_disp

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.twin_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.twin_spec

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.vieta_of_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vieta_of_distinct

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.cosserat_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cosserat_tomography

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.acousticRoot_isRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.acousticRoot_isRoot

/--
info: 'MathlibExt.Analysis.Scattering.CosseratMicropolarElasticTomography3D.CMedium.tendsto_acousticRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CMedium.tendsto_acousticRoot
