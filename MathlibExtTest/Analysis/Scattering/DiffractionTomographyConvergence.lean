/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-!
# Closed-form super-resolved nonlinear diffraction tomography: API and soundness checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence`
and confirms the entire multi-pillar convergence stack depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.DiffractionTomographyConvergence

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/--
info: 'MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.fup_spatial_spectral_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fup_spatial_spectral_contraction

/--
info: 'MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.papoulisGerchbergCLM_leftInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms papoulisGerchbergCLM_leftInverse

/--
info: 'MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.fup_superResolution_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fup_superResolution_stability

/--
info: 'MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.nonlinear_diffraction_tomography_closedForm_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_diffraction_tomography_closedForm_superResolution

/--
info: 'MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.fourDim_scatterer_packing_density_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourDim_scatterer_packing_density_bound

/--
info: 'MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.quasiperiodic_bragg_cantor_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quasiperiodic_bragg_cantor_spectrum

/--
info: 'MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.grand_diffraction_tomography_pillar_convergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grand_diffraction_tomography_pillar_convergence

end MathlibExtTest.Analysis.Scattering.DiffractionTomographyConvergence
