/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.VectorMaxwellTomography

/-!
# Polarized (Vector) 3D Helmholtz–Maxwell Tomography: API and soundness checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.VectorMaxwellTomography` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.VectorMaxwellTomography

open MathlibExt.Analysis.Scattering.VectorMaxwellTomography

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.norm_tensorBilin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tensorBilin_le

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.norm_tensorLeftInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tensorLeftInv_le

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.polarizedSystem_firstBorn_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarizedSystem_firstBorn_apply

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.polarizedSystem_leftInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarizedSystem_leftInverse

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.polarized_inverseBornSeries_recovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarized_inverseBornSeries_recovers

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.norm_polarizedHelmholtz3DSystem_G_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_polarizedHelmholtz3DSystem_G_le

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.polarizedHelmholtz3D_lippmannSchwinger_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarizedHelmholtz3D_lippmannSchwinger_ae

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.polarizedHelmholtz3D_closedForm_of_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarizedHelmholtz3D_closedForm_of_contraction

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.polarizedHelmholtz3D_closedForm_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarizedHelmholtz3D_closedForm_superResolution

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.polarizedHelmholtz3D_doublyTruncated_noisy_optimal_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarizedHelmholtz3D_doublyTruncated_noisy_optimal_rate

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellTomography.polarizedHelmholtz3D_fup_doublyTruncated_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarizedHelmholtz3D_fup_doublyTruncated_noisy

end MathlibExtTest.Analysis.Scattering.VectorMaxwellTomography
