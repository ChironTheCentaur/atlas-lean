/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D

/-!
# Poroelastic Biot Wave Tomography in 3D: API Checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D` (one guard per theorem) and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PoroelasticBiotWaveTomography3D

open MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.dispPoly_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.dispPoly_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.qB_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.qB_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.qC_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.qC_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.qA_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.qA_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.C0_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.C0_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.R_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.R_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.r22_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.r22_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.H_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.H_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.rhoT_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.rhoT_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_phase

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.pd_pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_phase

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.sum_sq_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.lap_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.gradDiv_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradDiv_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.biotSolid_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms biotSolid_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.biotFluid_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms biotFluid_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.phase_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.dotDir_dirAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotDir_dirAmp

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.biot_longitudinal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms biot_longitudinal_iff

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.longDet_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms longDet_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.exists_ne_zero_iff_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_zero_iff_det

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.exists_longitudinal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_longitudinal_iff

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.d22_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.d22_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.dotDir_transversePart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotDir_transversePart

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.biot_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms biot_shear

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.norm_phase_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phase_smul

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.sq_mul_disc0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.sq_mul_disc0

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.disc0_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.disc0_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.disc0_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.disc0_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.B0_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.B0_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.dispPoly_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.dispPoly_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.realDisp_zFast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.realDisp_zFast

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.realDisp_zSlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.realDisp_zSlow

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.eq_zFast_or_zSlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.eq_zFast_or_zSlow

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.zFast_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.zFast_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.zFast_le_zSlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.zFast_le_zSlow

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.zFast_lt_zSlow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.zFast_lt_zSlow_iff

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.vSlow_le_vFast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.vSlow_le_vFast

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.quadForm_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadForm_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.exists_eigvec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.exists_eigvec

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.sS_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.sS_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.sRho_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.sRho_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.re_pos_of_dispPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.re_pos_of_dispPoly

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.im_nonneg_of_dispPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.im_nonneg_of_dispPoly

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.im_pos_of_dispPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.im_pos_of_dispPoly

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.sq_cpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_cpow_half

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.im_cpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_cpow_half

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.re_cpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_cpow_half

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.re_cpow_half_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_cpow_half_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.im_cpow_half_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_cpow_half_pos_iff

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.wavenumber_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavenumber_mode

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.shearDensity_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.shearDensity_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.shearDensity_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.shearDensity_im

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.shearDensity_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.shearDensity_re

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.shearDensity_re_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.shearDensity_re_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.shearDensity_im_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.shearDensity_im_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.tendsto_shearDensity_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.tendsto_shearDensity_zero

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.tendsto_shearDensity_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.tendsto_shearDensity_atTop

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.dispPoly_eq_of_vieta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.dispPoly_eq_of_vieta

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.exists_ordered_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.exists_ordered_roots

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.mul_qB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.mul_qB

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.mul_qC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.mul_qC

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.tendsto_lowFrequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.tendsto_lowFrequency

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.scale_dispPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.scale_dispPoly

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.BiotMedium.scale_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BiotMedium.scale_shear

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.mInv_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.mInv_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.bigM_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.bigM_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.toMedium_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.toMedium_H

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.toMedium_qA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.toMedium_qA

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.toMedium_rhoT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.toMedium_rhoT

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.toMedium_C0_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.toMedium_C0_div

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.toMedium_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.toMedium_admissible

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.phiOf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.phiOf_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.gE_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.gE_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.gE_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.gE_pos

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.Ksat_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.Ksat_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.KbOf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.KbOf_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.invert_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.invert_eq

/--
info: 'MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D.GassmannRock.biot_gassmann_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GassmannRock.biot_gassmann_tomography

end MathlibExtTest.Analysis.Scattering.PoroelasticBiotWaveTomography3D
