/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

/-!
# Arbitrary-Contrast 3D Faddeev–Hähner CGO Inversion: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.FaddeevCGOInversion3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.helmholtz_cgoPlaneWave_cgoVec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_cgoPlaneWave_cgoVec1

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.helmholtz_cgoPlaneWave_cgoVec2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_cgoPlaneWave_cgoVec2

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.faddeevDiffOp_shiftedMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevDiffOp_shiftedMode

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.helmholtz_cgoPlaneWave_mul_shiftedMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_cgoPlaneWave_mul_shiftedMode

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.norm_faddeevTorusOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevTorusOp_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoRemainder_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoRemainder_solves

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.norm_cgoRemainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoRemainder_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.norm_cgoScatteringTransform_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoScatteringTransform_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.tendsto_cgoScatteringTransform_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgoScatteringTransform_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.sylvester_uhlmann_global_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sylvester_uhlmann_global_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.exists_beyond_born_radius_cgo_recovery_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_beyond_born_radius_cgo_recovery_witness

end MathlibExtTest.Analysis.Scattering.FaddeevCGOInversion3D
