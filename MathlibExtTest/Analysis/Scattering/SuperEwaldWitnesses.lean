/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.SuperEwaldWitnesses

/-!
# Constructive Super-Ewald Porous Witnesses & General `d`-Dim Riesz Layer-Cake: API Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.SuperEwaldWitnesses` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.SuperEwaldWitnesses

open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses

/--
info: 'MathlibExt.Analysis.Scattering.SuperEwaldWitnesses.porousOnLines_biUnion_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnLines_biUnion_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.SuperEwaldWitnesses.porousOnBalls_biUnion_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnBalls_biUnion_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.SuperEwaldWitnesses.lintegral_inv_norm_rpow_ball_Rd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_inv_norm_rpow_ball_Rd

/--
info: 'MathlibExt.Analysis.Scattering.SuperEwaldWitnesses.lintegral_inv_norm_rpow_sub_le_Rd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_inv_norm_rpow_sub_le_Rd

/--
info: 'MathlibExt.Analysis.Scattering.SuperEwaldWitnesses.exists_nonvacuous_superEwald_helmholtz3D_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonvacuous_superEwald_helmholtz3D_recovery

/--
info: 'MathlibExt.Analysis.Scattering.SuperEwaldWitnesses.exists_nonvacuous_multiParticle_helmholtz3D_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonvacuous_multiParticle_helmholtz3D_recovery

end MathlibExtTest.Analysis.Scattering.SuperEwaldWitnesses
