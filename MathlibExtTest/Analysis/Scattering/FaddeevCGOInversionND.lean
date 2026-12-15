/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Higher-Dimensional (`d ≥ 3`) Faddeev–Hähner CGO Inversion: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.FaddeevCGOInversionND` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.FaddeevCGOInversionND

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.volume_closedBall_Rd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_closedBall_Rd

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.helmholtz_cgoPlaneWaveND_cgoVec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_cgoPlaneWaveND_cgoVec1

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.helmholtz_cgoPlaneWaveND_mul_shiftedModeND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_cgoPlaneWaveND_mul_shiftedModeND

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.norm_faddeevTorusOpND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevTorusOpND_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.map_torusToBoxND_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_torusToBoxND_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.norm_cgoScatteringTransformND_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoScatteringTransformND_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.sylvester_uhlmann_global_uniqueness_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sylvester_uhlmann_global_uniqueness_ND

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.noisy_cgo_direct_L2_holder_stability_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_direct_L2_holder_stability_ND

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.noisy_cgo_alessandrini_L2_log_stability_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_cgo_alessandrini_L2_log_stability_ND

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.exists_smooth_sobolev_alessandrini_witness_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_sobolev_alessandrini_witness_ND

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.faddeev_cgo_ND_grand_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeev_cgo_ND_grand_capstone

end MathlibExtTest.Analysis.Scattering.FaddeevCGOInversionND
