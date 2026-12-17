/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion

/-!
# Tikhonov-Regularized Closed-Form Inverse Born Series: API & Axiom Checks

Verifies the headline theorems of
`MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion` and confirms they depend only
on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RegularizedTikhonovBornInversion

open MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.isUnit_tikhonovNormalOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_tikhonovNormalOp

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.norm_tikhonovInverse_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tikhonovInverse_le

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.norm_tikhonovInverse_le_of_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tikhonovInverse_le_of_coercive

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.norm_tikhonovInverse_comp_sub_id_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tikhonovInverse_comp_sub_id_le

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.norm_invBornPartialSum_sub_le_of_approxInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_invBornPartialSum_sub_le_of_approxInverse

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.norm_tikhonovBorn_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tikhonovBorn_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.exists_optimal_linear_rate_tikhonovBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_optimal_linear_rate_tikhonovBorn

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.helmholtz3D_firstBorn_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_firstBorn_coercive

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.helmholtz3D_tikhonovBorn_optimal_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_tikhonovBorn_optimal_rate

/--
info: 'MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion.helmholtz3D_fup_tikhonovBorn_optimal_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_fup_tikhonovBorn_optimal_rate

end MathlibExtTest.Analysis.Scattering.RegularizedTikhonovBornInversion
