/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D

/-!
# Axiom-Hygiene Tests for `EwaldToRadonHighFreqLimit3D`

Verifies that every theorem of the Ewald-to-Radon high-frequency limit module
(Track Y, rung Y3) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.EwaldToRadonHighFreqLimit3D

open MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_add_smul_unit_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_add_smul_unit_sq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.mem_ewaldSphere3D_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_ewaldSphere3D_iff

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.zero_mem_ewaldSphere3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_mem_ewaldSphere3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.inner_eq_of_mem_ewaldSphere3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_of_mem_ewaldSphere3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.abs_inner_le_of_mem_ewaldSphere3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inner_le_of_mem_ewaldSphere3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.smul_sub_mem_ewaldSphere3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_sub_mem_ewaldSphere3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.exists_eq_smul_sub_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_smul_sub_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.inner_ewaldLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_ewaldLift

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.ewaldLift_sub_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldLift_sub_proj

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.sqrt_sub_le_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_sub_le_self

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.ewaldLift_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldLift_mem

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.eq_ewaldLift_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_ewaldLift_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_ewaldLift_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ewaldLift_sub

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_ewaldLift_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ewaldLift_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.le_norm_ewaldLift_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_ewaldLift_sub

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.tendsto_ewaldLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_ewaldLift

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.ewaldLift_eq_smul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldLift_eq_smul_sub

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_ewaldDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ewaldDir

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.bornDatum_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornDatum_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.bornFarField_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFarField_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.fourier_eq_bornDatum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_bornDatum

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_exp_neg_mul_I_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_neg_mul_I_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.continuous_bornDatum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_bornDatum

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.integrable_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_bornDatum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornDatum_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.firstMoment_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstMoment_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_bornDatum_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornDatum_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_bornDatum_ewaldLift_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornDatum_ewaldLift_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_fourier_ewaldLift_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_ewaldLift_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.tendsto_bornDatum_ewaldLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornDatum_ewaldLift

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.bornFarField_ewaldDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFarField_ewaldDir

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.bornDatum_eq_xraySlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornDatum_eq_xraySlice

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.integrable_norm_mul_of_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_mul_of_compact

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.firstMoment_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstMoment_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_bornDatum_ewaldLift_sub_xraySlice_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornDatum_ewaldLift_sub_xraySlice_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_bornDatum_ewaldLift_sub_xraySlice_le_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornDatum_ewaldLift_sub_xraySlice_le_of_support

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.tendsto_bornDatum_ewaldLift_xraySlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornDatum_ewaldLift_xraySlice

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.tendsto_bornFarField_xraySlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornFarField_xraySlice

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.eq_of_tendsto_bornDatum_ewaldLift_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_tendsto_bornDatum_ewaldLift_sub

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.inner_perpVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_perpVec

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.perpVec_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpVec_one

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_perpDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_perpDir

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.inner_perpDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_perpDir

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.continuous_perpVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_perpVec

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.measurable_perpDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_perpDir

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.ewaldLift_perpDir_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldLift_perpDir_mem

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.measurable_ewaldLift_perpDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_ewaldLift_perpDir

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.integrableOn_ewaldRecon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_ewaldRecon

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.continuous_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.integrable_fourierChar_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_fourierChar_smul

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.integrableOn_bandRecon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_bandRecon

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.norm_ewaldRecon_sub_bandRecon_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ewaldRecon_sub_bandRecon_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.tendsto_bandRecon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bandRecon

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.tendsto_ewaldRecon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_ewaldRecon

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.volume_real_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_real_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.tendsto_ewaldRecon_of_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_ewaldRecon_of_pow

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.wavenumber_schedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_schedule

/--
info: 'MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D.ewaldToRadonHighFreqLimit3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldToRadonHighFreqLimit3D

end MathlibExtTest.Analysis.Scattering.EwaldToRadonHighFreqLimit3D
