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

end MathlibExtTest.Analysis.Scattering.ElasticNavierLameTomography3D
