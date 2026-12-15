/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography

/-!
# Beurling–Ahlfors FUP & Supercritical / Super-Resolved 2D Beltrami Tomography: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography`
and confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BeurlingAhlforsFUPTomography

open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.beurlingCLM_two_eq_beurlingFourierC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beurlingCLM_two_eq_beurlingFourierC

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.norm_beurlingCLM_two_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_beurlingCLM_two_apply

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.beurlingR2_comm_spectralProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beurlingR2_comm_spectralProj

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.conjR2_comp_spectralProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjR2_comp_spectralProj

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.beurlingAhlfors_fractal_uncertainty_principle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beurlingAhlfors_fractal_uncertainty_principle

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.supercritical_beltrami_masked_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supercritical_beltrami_masked_closedForm

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.supercritical_astalaPaivarinta_masked_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supercritical_astalaPaivarinta_masked_closedForm

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.beurling_nonlinear_tomography_closedForm_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beurling_nonlinear_tomography_closedForm_superResolution

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.pillar5_sharp_beltrami_fup_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pillar5_sharp_beltrami_fup_superResolution

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography.bridge2_rung2_quasiconformal_fup_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bridge2_rung2_quasiconformal_fup_tomography_capstone

end MathlibExtTest.Analysis.Scattering.BeurlingAhlforsFUPTomography
