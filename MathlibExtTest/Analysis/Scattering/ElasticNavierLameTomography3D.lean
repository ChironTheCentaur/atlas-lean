/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D

/-!
# Elastic Navier–Lamé Tomography (3D): axiom checks

Confirms the headline results of `MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D`
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ElasticNavierLameTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_planeWaveField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_planeWaveField

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierSymbol_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierSymbol_split

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierSymbol_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierSymbol_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_planeWave_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_planeWave_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_planeWave_PS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_planeWave_PS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.kP_lt_kS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.kP_lt_kS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.fourierAt_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.fourierAt_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.bornForm_planeWaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.bornForm_planeWaves

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_eq

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_PP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_PP

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_SS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_SS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_PS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_PS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_SP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBornAmplitude_SP

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.inner_crossR3_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.inner_crossR3_self

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticInversion_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticInversion_eq

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBorn_decoupling_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBorn_decoupling_at

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.exists_decoupling_angles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.exists_decoupling_angles

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBorn_closedForm_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBorn_closedForm_decoupling

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBorn_fourier_eq_of_data_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticBorn_fourier_eq_of_data_eq

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.D_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.D_comm

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.coe_LS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.coe_LS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.lapS_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.lapS_eq

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.divS_LS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.divS_LS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.curlS_LS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.curlS_LS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_PS_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_PS_decoupling

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_of_PS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_of_PS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_PS_decoupling_kP_kS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_PS_decoupling_kP_kS

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.aLap_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.aLap_D

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.aDiv_aGreenHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.aDiv_aGreenHat

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.aL_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.aL_smul

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.aL_aGreenHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.aL_aGreenHat

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_congr

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_pd_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_pd_eq

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_comm_of_contDiffAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_comm_of_contDiffAt

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.DO_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.DO_comm

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.coe_aLap_DO_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.coe_aLap_DO_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.contDiffAt_helmholtzGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.contDiffAt_helmholtzGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.helmholtz_greenO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.helmholtz_greenO

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_congr

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.coe_aL_DO_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.coe_aL_DO_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_elasticGreen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.navierLame_elasticGreen

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_pd_helmholtzGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_pd_helmholtzGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_pd_helmholtzGreen3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.pd_pd_helmholtzGreen3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.norm_greenRem_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.norm_greenRem_le

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticGreen_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticGreen_farField

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.longProj_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.longProj_apply

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.transProj_transverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.transProj_transverse

/--
info: 'MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticGreen_farField_polarization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElasticNavierLameTomography3D.elasticGreen_farField_polarization

end MathlibExtTest.Analysis.Scattering.ElasticNavierLameTomography3D
