/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D`

Axiom hygiene for the moving Doppler scatterer tomography theorems: every declaration depends only
on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MathlibExtTest.Analysis.Scattering.MovingDopplerScattererTomography3D

open MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.movingScatterer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms movingScatterer

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.movingScatterer_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms movingScatterer_eq

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerBornData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerBornData

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerFrequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerFrequency

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerFrequency_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerFrequency_eq_inner

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.fourier_comp_sub_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_comp_sub_right

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerBornData_zero_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerBornData_zero_time

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerBornData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerBornData_eq

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.receivedSignal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms receivedSignal_eq

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerBornData_of_eta_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerBornData_of_eta_zero

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerBornData_const_of_inner_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerBornData_const_of_inner_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.hasDerivAt_tone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_tone

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.hasDerivAt_dopplerBornData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_dopplerBornData

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerFrequency_eq_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerFrequency_eq_deriv

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerFrequency_eq_arg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerFrequency_eq_arg

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.eq_zero_of_inner_eq_zero_on_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_inner_eq_zero_on_ball

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.freq_eq_of_tone_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_eq_of_tone_eq

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.inner_eq_of_dopplerBornData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_of_dopplerBornData_eq

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.exists_born_config' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_born_config

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.exists_born_config_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_born_config_ewald

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.velocity_eq_of_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms velocity_eq_of_ball

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.DopplerInversionClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DopplerInversionClass

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.eq_of_fourier_eq_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_fourier_eq_of_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.exists_fourier_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fourier_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.joint_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms joint_recovery

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.fourier_eq_on_ewaldBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_on_ewaldBall

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.velocity_eq_of_singleFrequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms velocity_eq_of_singleFrequency

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.moving_doppler_scatterer_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moving_doppler_scatterer_tomography

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.unitVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitVec

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.norm_unitVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_unitVec

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.dopplerFrequency_backscatter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dopplerFrequency_backscatter

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.velocity_eq_backscatter_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms velocity_eq_backscatter_sum

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.norm_le_sum_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_sum_abs

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.norm_velocity_sub_le_backscatter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_velocity_sub_le_backscatter

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.norm_demodulated_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_demodulated_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.norm_sub_le_integral_fourier_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_integral_fourier_sub

/--
info: 'MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D.norm_sub_le_of_measured_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_measured_spectrum

end MathlibExtTest.Analysis.Scattering.MovingDopplerScattererTomography3D
