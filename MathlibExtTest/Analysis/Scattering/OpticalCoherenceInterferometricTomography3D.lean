/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D

/-!
# Axiom-Hygiene Tests for `OpticalCoherenceInterferometricTomography3D`

Verifies that every theorem of the optical coherence tomography module (Wolf coherence and
Wiener–Khinchin, phase-shifting interferometry, A-scan point-spread law, deconvolution and
uniqueness, Gaussian axial resolution, dispersion identifiability, 3D volume uniqueness) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D

open MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.mutualCoherence_eq_convolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mutualCoherence_eq_convolution

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.integrable_reflConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_reflConj

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.fourier_reflConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_reflConj

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.fourier_mutualCoherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_mutualCoherence

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.fourier_selfCoherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_selfCoherence

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.normSq_crossSpectralDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_crossSpectralDensity

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.coherence_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coherence_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.coherence_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coherence_zero

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.coherence_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coherence_neg

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_coherence_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_coherence_le

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.integrable_char_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_char_smul

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.refPhase_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refPhase_values

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.interferogram_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interferogram_eq

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.phaseStepped_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseStepped_eq

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.interferogram_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interferogram_mirror

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.phaseStepped_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseStepped_mirror

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.recover_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recover_spectrum

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.phaseStepped_eq_of_eqOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseStepped_eq_of_eqOn

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_recover_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_recover_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.fourier_eq_of_phaseStepped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_of_phaseStepped

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.reflectivity_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflectivity_unique

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.aScan_of_phaseStepped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aScan_of_phaseStepped

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.fourier_coherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_coherence

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.aScan_eq_convolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aScan_eq_convolution

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.aScan_reflectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aScan_reflectors

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.aScan_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aScan_single

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_aScan_single_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_aScan_single_le

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.gaussSpectrum_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussSpectrum_pos

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.cpow_sq_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cpow_sq_half

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.coherence_gaussSpectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coherence_gaussSpectrum

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_gaussCoherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gaussCoherence

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_gaussCoherence_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gaussCoherence_lt

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_gaussCoherence_eq_half_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gaussCoherence_eq_half_iff

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_aScan_single_gauss_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_aScan_single_gauss_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_circle_coe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_circle_coe

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.fourierChar_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_add

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.norm_phaseStepped_disperse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phaseStepped_disperse

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.compensate_disperse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compensate_disperse

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.disperse_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disperse_add

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.disperse_not_identifiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disperse_not_identifiable

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.phaseStepped_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseStepped_single

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.secondRatio_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secondRatio_single

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.firstRatio_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstRatio_single

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.fourierChar_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.dispersion_identified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersion_identified

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.dispersion_unique_of_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersion_unique_of_window

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.delay_identified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms delay_identified

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.roundTripDelay_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roundTripDelay_scale

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.volume_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_unique

/--
info: 'MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D.volume_unique_gauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_unique_gauss

end MathlibExtTest.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D
