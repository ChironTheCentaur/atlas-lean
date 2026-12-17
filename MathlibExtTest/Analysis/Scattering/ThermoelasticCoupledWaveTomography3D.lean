/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D

/-!
# Axiom-Hygiene Tests for `ThermoelasticCoupledWaveTomography3D` (Track Q, rung Q3)

Every theorem of the Lord–Shulman thermoelastic module (plane-wave reduction, shear decoupling,
coupled dispersion relation, passivity, inversion, identifiability limits, finite wavefronts,
classical and low-frequency limits) depends only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D

open MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.TEMedium.dispPoly_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TEMedium.dispPoly_eq

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.TEMedium.sfac_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TEMedium.sfac_im

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.TEMedium.sfac_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TEMedium.sfac_re

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.TEMedium.sfac_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TEMedium.sfac_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.TEMedium.M_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TEMedium.M_pos

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.timeSymbol_inertia' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms timeSymbol_inertia

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.timeSymbol_heat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms timeSymbol_heat

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_phase

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.pd_pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_pd_phase

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.sum_sq_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_sq_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.lap_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lap_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.gradDiv_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradDiv_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.divg_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms divg_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.slap_scalarWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slap_scalarWave

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.elasticEq_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms elasticEq_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.heatEq_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms heatEq_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.phase_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms phase_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.norm_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_phase

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.dotDir_dirAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dotDir_dirAmp

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.exists_ne_zero_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_ne_zero_coord

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.longitudinal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms longitudinal_iff

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.exists_ne_zero_iff_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_ne_zero_iff_det

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.exists_longitudinal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_longitudinal_iff

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.shear_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shear_iff

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.shear_decoupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shear_decoupled

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.zsystem_of_longSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zsystem_of_longSystem

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.exists_zsystem_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_zsystem_iff

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms energy_identity

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.dispPoly_zero_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispPoly_zero_ne

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.im_nonneg_of_dispPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms im_nonneg_of_dispPoly

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.im_pos_of_dispPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms im_pos_of_dispPoly

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.dispPoly_uncoupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispPoly_uncoupled

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.exists_sqrt_re_im_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_sqrt_re_im_pos

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.attenuated_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms attenuated_mode

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.quadratic_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quadratic_factor

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.exists_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_roots

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.vieta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vieta

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.vieta_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vieta_normalized

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms recover

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.thermoelastic_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms thermoelastic_tomography

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.scale_dispPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms scale_dispPoly

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.scale_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms scale_shear

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.dispPoly_neg_gam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispPoly_neg_gam

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.dispPoly_slowness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispPoly_slowness

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.tendsto_highFrequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_highFrequency

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.hfPoly_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hfPoly_roots

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.hfPoly_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hfPoly_fourier

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.dispPoly_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispPoly_fourier

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.tendsto_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_fourier

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.tendsto_vieta_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_vieta_fourier

/-- info: 'MathlibExt.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D.tendsto_lowFrequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_lowFrequency

end MathlibExtTest.Analysis.Scattering.ThermoelasticCoupledWaveTomography3D
