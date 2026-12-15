/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND

/-!
# Axiom-Hygiene Tests for `DiscreteSampleDFTRealSphereReconND` (Track A Step 16)

Verifies that all nine flagship theorems of the finite-sample 2D DFT real-sphere `S^{d-1}` →
`L²(ℝᵈ)` nonlinear reconstruction pipeline (`∀ d ≥ 3`) depend solely on the three standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND

open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.dft_orthogonality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dft_orthogonality

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.hasSum_dftCoeff1D_aliasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasSum_dftCoeff1D_aliasing

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.norm_dftExtrap1D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_dftExtrap1D_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.dftExtrap2D_eq_iterated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dftExtrap2D_eq_iterated

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.norm_dftExtrap2D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_dftExtrap2D_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.dftRealSphere_angular_sample_complexity_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dftRealSphere_angular_sample_complexity_le

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.norm_dftRealSphereFourierEstND_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_dftRealSphereFourierEstND_sub_fourier_le

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.dftRealSphereClosedFormReconND_log_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dftRealSphereClosedFormReconND_log_rate

/-- info: 'MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND.discrete_dft_realSphere_nonlinear_tomography_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms discrete_dft_realSphere_nonlinear_tomography_capstone_ND

end MathlibExtTest.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
