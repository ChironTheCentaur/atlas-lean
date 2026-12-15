/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-!
# Doubly-Truncated Noisy-Data Nonlinear Diffraction Tomography: API & Axiom Checks

Verifies the headline theorems of
`MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography` and confirms they depend only on
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.DoublyTruncatedNoisyTomography

open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.invBorn_uniform_majorant_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invBorn_uniform_majorant_of_le

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.norm_invBornSum_sub_invBornSum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_invBornSum_sub_invBornSum_le

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.norm_doublyTruncated_noisy_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_doublyTruncated_noisy_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.norm_papoulisGerchbergCLM_sub_trunc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_papoulisGerchbergCLM_sub_trunc_le

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.norm_multiAnglePapoulisGerchbergCLM_sub_trunc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_multiAnglePapoulisGerchbergCLM_sub_trunc_le

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.exists_uniform_doublyTruncated_error_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_doublyTruncated_error_law

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.exists_optimal_linear_rate_doublyTruncated_schedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_optimal_linear_rate_doublyTruncated_schedule

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.helmholtz3D_doublyTruncated_noisy_optimal_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_doublyTruncated_noisy_optimal_rate

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate

/--
info: 'MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography.multiAngle_helmholtz3D_fup_doublyTruncated_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_fup_doublyTruncated_noisy

end MathlibExtTest.Analysis.Scattering.DoublyTruncatedNoisyTomography
