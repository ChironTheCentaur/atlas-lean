/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# Noisy Arbitrary-Contrast 3D Faddeev–Hähner CGO Inversion: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D`
and confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.NoisyFaddeevCGOInversion3D

open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.cgoRemainderTrunc_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoRemainderTrunc_residual

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.norm_cgoScatteringTransform_sub_trunc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoScatteringTransform_sub_trunc_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.norm_cgoScatteringTransform_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoScatteringTransform_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.norm_cgoScatteringTransformTrunc_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoScatteringTransformTrunc_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.noisy_cgo_direct_fourier_linear_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_direct_fourier_linear_stability

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.noisy_cgo_alessandrini_fourier_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_alessandrini_fourier_stability

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.noisy_cgo_alessandrini_fourier_cgoBeta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_alessandrini_fourier_cgoBeta

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.noisy_cgo_direct_L2_holder_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_direct_L2_holder_stability

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.noisy_cgo_alessandrini_L2_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_alessandrini_L2_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.noisy_cgo_alessandrini_H1_L2_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_alessandrini_H1_L2_stability

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.exists_smooth_beyond_born_sobolev_alessandrini_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_beyond_born_sobolev_alessandrini_witness

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D.noisy_faddeev_cgo_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_faddeev_cgo_3D_capstone

end MathlibExtTest.Analysis.Scattering.NoisyFaddeevCGOInversion3D
