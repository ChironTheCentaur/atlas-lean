/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

/-!
# Global Hybrid Born–CGO 3D Diffraction Tomography: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BornCGOHybridTomography3D

open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.norm_lInfToSupportedL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lInfToSupportedL2_le

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.lInfToSupportedL2_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lInfToSupportedL2_injective

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.born_factor_lInfToSupportedL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_factor_lInfToSupportedL2_le

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.born_cgo_exact_fourier_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_cgo_exact_fourier_agreement

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.born_cgo_noisy_overlap_direct_consistency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_cgo_noisy_overlap_direct_consistency

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.born_cgo_noisy_overlap_alessandrini_consistency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_cgo_noisy_overlap_alessandrini_consistency

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.born_cgo_joint_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_cgo_joint_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.global_two_regime_closedForm_3D_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_two_regime_closedForm_3D_tomography

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.exists_smooth_twoView_superEwald_regime_separation_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_twoView_superEwald_regime_separation_pair

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.global_hybrid_closedForm_3D_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_hybrid_closedForm_3D_tomography_capstone

end MathlibExtTest.Analysis.Scattering.BornCGOHybridTomography3D
