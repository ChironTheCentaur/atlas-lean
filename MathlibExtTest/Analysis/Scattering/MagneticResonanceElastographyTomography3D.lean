/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D`
-/

open MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.differentiableAt_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_pd

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_mul

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.flux_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flux_eq

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.mreResidual_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mreResidual_eq

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.algInv_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algInv_sub

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.algInv_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algInv_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.algInv_eq_of_grad_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algInv_eq_of_grad_zero

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_eq_zero_of_eventuallyEq_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_eq_zero_of_eventuallyEq_const

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.algInv_eq_on_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algInv_eq_on_open

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.norm_algInv_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_algInv_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.hasFDerivAt_coord0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_coord0

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.contDiff_coord0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_coord0

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_lift

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_pd_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_lift

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.rpow_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_aux

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.hasDerivAt_uW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_uW

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.hasDerivAt_uW'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_uW'

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.algInv_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algInv_witness

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.contDiff_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_pd

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_sub

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_add

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_sum

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_pd_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_comm

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.curlPair_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlPair_grad

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.curl_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_grad

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.curl_grad_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_grad_add

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_lap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_lap

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.lap_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_sub

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.contDiff_lap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_lap

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.contDiff_divV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_divV

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.navier_curlPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms navier_curlPair

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.navier_curl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms navier_curl

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.curl_algInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_algInv

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_conv

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.lap_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_conv

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.abs_conv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_conv_le

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_comp_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_comp_smul

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_mollifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_mollifier

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.pd_pd_mollifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_mollifier

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.integral_abs_pd_pd_mollifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_abs_pd_pd_mollifier

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.hasCompactSupport_mollifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_mollifier

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.contDiff_mollifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_mollifier

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.abs_lap_conv_mollifier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_lap_conv_mollifier_le

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.fderiv_gradE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_gradE

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.hasDerivAt_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_along

/--
info: 'MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D.transport_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transport_unique
