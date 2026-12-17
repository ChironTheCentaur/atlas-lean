/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND

/-!
# Axiom-Hygiene Tests for `HolographicPhaselessIntensityTomographyND`

Verifies that every theorem of Track T rung T1 (phase-shifting holography: four-step and `N`-step
formulas, twin-image and no-reference obstructions, sharp intensity-noise transfer, and the link
into the Step 29 spatial-DFT pipeline) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.HolographicPhaselessIntensityTomographyND

open MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoIntensityAt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoIntensityAt_eq

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.exp_zero_mul_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_zero_mul_I

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.exp_three_pi_div_two_mul_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_three_pi_div_two_mul_I

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.fourStep_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourStep_eq

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoRecover_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoRecover_eq

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoIntensity_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoIntensity_injective

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoIntensity_zero_ref' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoIntensity_zero_ref

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoIntensityAt_add_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoIntensityAt_add_neg

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.twinImage_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twinImage_add

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoIntensityAt_twinImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoIntensityAt_twinImage

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.twinImage_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twinImage_neg

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_exp_ofReal_mul_I'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_ofReal_mul_I'

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.exp_add_pi_mul_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_add_pi_mul_I

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoIntensity_twinImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoIntensity_twinImage

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.two_step_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_step_not_injective

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.fourStepCombo_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourStepCombo_add

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_fourStepCombo_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourStepCombo_sq

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoRecover_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoRecover_sub

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_holoRecover_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_holoRecover_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_holoRecover_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_holoRecover_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_holoRecover_sub_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_holoRecover_sub_sharp

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.sum_norm_holoRecover_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_holoRecover_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.nStep_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nStep_eq

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_spatialDFTND_holoRecover_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialDFTND_holoRecover_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_spatialDFTND_holoRecover_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialDFTND_holoRecover_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_planeWaveRef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveRef

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.holoRecover_planeWaveRef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoRecover_planeWaveRef

/--
info: 'MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND.norm_spatialDFTND_holoRecover_planeWave_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialDFTND_holoRecover_planeWave_sub_le

end MathlibExtTest.Analysis.Scattering.HolographicPhaselessIntensityTomographyND
