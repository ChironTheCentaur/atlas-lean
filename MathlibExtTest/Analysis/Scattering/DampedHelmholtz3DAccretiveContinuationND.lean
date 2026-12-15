/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND

/-!
# Tests for `MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND`
-/

open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND

/--
info: 'MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND.fourier_dampedGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_dampedGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND.re_inner_neg_I_smul_dampedHelmholtzFourierOp3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_neg_I_smul_dampedHelmholtzFourierOp3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND.dampedHelmholtz_volumeRaw_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz_volumeRaw_distributional

/--
info: 'MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND.isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing

/--
info: 'MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND.isUnit_one_sub_G_dampedHelmholtz3D_of_passive_quadrant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_G_dampedHelmholtz3D_of_passive_quadrant

/--
info: 'MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND.exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing

/--
info: 'MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND.dampedHelmholtz3D_absorbing_oracleFree_beyondBorn_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz3D_absorbing_oracleFree_beyondBorn_continuation

/--
info: 'MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND.exists_infiniteDim_3D_dampedHelmholtz_bornToBeyondBorn_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_infiniteDim_3D_dampedHelmholtz_bornToBeyondBorn_witness
