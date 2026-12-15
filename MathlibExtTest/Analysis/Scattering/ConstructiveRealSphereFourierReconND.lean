/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND

/-!
# Axiom-Hygiene Tests for `ConstructiveRealSphereFourierReconND` (Track A Step 15)

Verifies that all ten flagship definitions and theorems of the constructive closed-form real-sphere
`S^{d-1}` → `L²(ℝᵈ)` Fourier reconstruction pipeline (`∀ d ≥ 3`) depend solely on the three
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ConstructiveRealSphereFourierReconND

open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.realFourierCoeff1D_shift_contour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms realFourierCoeff1D_shift_contour

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.norm_realFourierCoeff1D_le_of_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_realFourierCoeff1D_le_of_strip

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.hasSum_fourier_complex_of_periodic_entire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasSum_fourier_complex_of_periodic_entire

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.norm_truncFourierExtrap1D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_truncFourierExtrap1D_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.truncFourierExtrap2D_eq_iterated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms truncFourierExtrap2D_eq_iterated

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.norm_truncFourierExtrap2D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_truncFourierExtrap2D_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.norm_realSphereFourierEstND_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_realSphereFourierEstND_sub_fourier_le

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.realSphereClosedFormReconND_log_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms realSphereClosedFormReconND_log_rate

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.realSphereClosedFormReconND_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms realSphereClosedFormReconND_tendsto_zero

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND.constructive_realSphere_nonlinear_diffraction_tomography_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructive_realSphere_nonlinear_diffraction_tomography_capstone_ND

end MathlibExtTest.Analysis.Scattering.ConstructiveRealSphereFourierReconND
