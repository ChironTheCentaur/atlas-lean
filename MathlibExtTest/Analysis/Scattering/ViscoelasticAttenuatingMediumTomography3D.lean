/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D

/-!
# Viscoelastic Attenuating-Medium Tomography in 3D: API & Axiom Checks

Verifies every theorem of
`MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D` and confirms each
depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D

open MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.sq_cpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_cpow_half

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.re_cpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_cpow_half

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.im_cpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_cpow_half

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.re_cpow_half_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_cpow_half_pos

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.im_cpow_half_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_cpow_half_pos_iff

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.wavenumber_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_sq

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.im_ofReal_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_ofReal_div

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.re_ofReal_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_ofReal_div

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.ratio_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ratio_admissible

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.wavenumber_re_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_re_pos

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.wavenumber_im_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_im_pos_iff

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.wavenumber_im_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_im_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.eq_of_sq_eq_of_re_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_sq_eq_of_re_pos

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.eq_wavenumber_of_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_wavenumber_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.wavenumber_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_conj

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.invQ_eq_invQOfWavenumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invQ_eq_invQOfWavenumber

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.wavenumber_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.modulusOf_wavenumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulusOf_wavenumber

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.lame_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lame_recovery

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.lame_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lame_unique

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.invQ_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invQ_recovery

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.kelvinVoigt_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinVoigt_re

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.kelvinVoigt_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinVoigt_im

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.kelvinVoigt_im_neg_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinVoigt_im_neg_iff

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.invQ_kelvinVoigt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invQ_kelvinVoigt

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.kelvinVoigt_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinVoigt_recovery

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.wavenumber_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_scale

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.density_not_identifiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms density_not_identifiable

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.impedance_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms impedance_eq

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.density_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms density_recovery

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.modulusOf_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulusOf_sub

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.norm_modulusOf_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_modulusOf_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.norm_recoverLam_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_recoverLam_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_phase

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.pd_pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_phase

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.navier_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms navier_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.sum_sq_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.navierSymbol_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms navierSymbol_split

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.dotDir_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotDir_eq

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.dotDir_transversePart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotDir_transversePart

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.phase_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.navier_planeWave_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms navier_planeWave_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.norm_phase_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phase_smul

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.tendsto_norm_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_norm_phase

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.modulus_mul_wavenumber_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulus_mul_wavenumber_sq

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.transversePart_dirAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transversePart_dirAmp

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.navier_pWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms navier_pWave

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.navier_sWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms navier_sWave

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.viscoelastic_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms viscoelastic_tomography

/--
info: 'MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D.field_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms field_recovery

end MathlibExtTest.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D
