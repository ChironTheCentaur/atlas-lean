/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND

/-!
# Magnetic Schrödinger Gauge Tomography (`d ≥ 3`): API & Axiom Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND`
and confirms each depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND

open MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.hasDerivAt_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_line

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.fderiv_eq_of_hasDerivAt_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_eq_of_hasDerivAt_line

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.pd_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_gauge

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.magCov_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magCov_gauge

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.differentiable_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_pd

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.differentiable_pdR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_pdR

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.differentiable_magCov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_magCov

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.differentiable_gaugeShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_gaugeShift

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.contDiff_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_gauge

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.magSchrod_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magSchrod_gauge

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.pdR_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pdR_neg

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.gaugeShift_gaugeShift_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaugeShift_gaugeShift_neg

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.gauge_mem_solSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gauge_mem_solSet

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.extData_gaugeShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extData_gaugeShift

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.pdR_pdR_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pdR_pdR_comm

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.curl_gaugeShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_gaugeShift

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.pd_magCov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_magCov

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.magSchrod_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magSchrod_eq

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cdotX_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdotX_line

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.differentiable_cdotX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_cdotX

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.differentiable_expo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_expo

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.continuous_expo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_expo

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.pd_expo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_expo

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.expo_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expo_mul

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.integrable_expo_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_expo_mul

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.pd_ofRe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_ofRe

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.continuous_pdR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_pdR

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.hasCompactSupport_pdR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_pdR

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.continuous_ofRe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_ofRe

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.hasCompactSupport_ofRe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_ofRe

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.Fz_pdR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Fz_pdR

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.Fz_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Fz_add

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.Fz_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Fz_sub

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.bornData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_eq

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.contDiff_pdR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_pdR

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.Admissible.gaugeShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Admissible.gaugeShift

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.bornData_gaugeShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_gaugeShift

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.sum_ofReal_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_ofReal_mul

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.tpair_cv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tpair_cv

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.sum_wvec_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_wvec_mul

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.tpair_wvec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tpair_wvec

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.bornData_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_pair

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.sum_cv_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_cv_sq

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cdotC_pairPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdotC_pairPlus

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cdotC_pairMinus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdotC_pairMinus

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cdotC_pair_wvec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdotC_pair_wvec

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cgoAlpha_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoAlpha_pos

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cgoBeta_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoBeta_pos

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cgoAlpha_sq_sub_cgoBeta_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoAlpha_sq_sub_cgoBeta_sq

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cgoDatum_on_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoDatum_on_shell

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cgoDatum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoDatum_eq

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.cgo_closed_form_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_closed_form_inversion

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.exists_unit_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orth

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.fourier_eq_Fz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_Fz

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.eq_zero_of_Fz_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_Fz_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.tpair_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tpair_smul

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.tpair_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tpair_sub

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.tpair_ev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tpair_ev

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.fourier_eq_of_bornData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_of_bornData_eq

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.continuous_curl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_curl

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.hasCompactSupport_curl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_curl

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.Fz_curl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Fz_curl

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.inner_curlVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_curlVec

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.magnetic_born_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magnetic_born_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.contDiff_witnessPhi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_witnessPhi

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.hasCompactSupport_witnessPhi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_witnessPhi

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.witnessPhi_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witnessPhi_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.admissible_zeroA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admissible_zeroA

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.gaugeShift_witness_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaugeShift_witness_ne

/--
info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND.magnetic_gauge_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magnetic_gauge_witness

end MathlibExtTest.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND
