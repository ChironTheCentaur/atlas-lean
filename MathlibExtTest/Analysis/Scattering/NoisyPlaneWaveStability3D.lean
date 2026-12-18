/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D`

Axiom hygiene checks for the noisy plane-wave far-field to Fourier transfer (stability rung 1).
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyPlaneWaveStability3D

open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D.norm_supportedOf_indicator_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_supportedOf_indicator_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D.norm_totalField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_totalField_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D.norm_integral_totalField_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_totalField_pairing_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D.norm_integral_mul_cgoWaveR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_mul_cgoWaveR_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D.cgoProductPairing_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoProductPairing_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D.norm_fourier_sub_le_of_noisy_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_sub_le_of_noisy_farField

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D.norm_fourier_sub_le_of_noisy_farField_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_sub_le_of_noisy_farField_passive

end MathlibExtTest.Analysis.Scattering.NoisyPlaneWaveStability3D
