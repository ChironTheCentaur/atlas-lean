/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

/-!
# Bukhgeim Decay for Lipschitz Data: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimLipschitzDecay2D

open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.IsLipc.continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.IsLipc.continuous

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.IsLipc.exists_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.IsLipc.exists_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.IsLipc.eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.IsLipc.eq_zero_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_add

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.isLipc_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_lipschitzWith_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_lipschitzWith_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.IsLipc.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.IsLipc.mono

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.decayConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.decayConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.eLpNorm_cauchyT_phase_le_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.eLpNorm_cauchyT_phase_le_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.norm_dbar_le_norm_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.norm_dbar_le_norm_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_smooth_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_smooth_approx

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.cauchyT_add_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.cauchyT_add_apply

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_eLpNorm_cauchyT_phase_le_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_eLpNorm_cauchyT_phase_le_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_eLpNorm_conjCauchyT_phase_le_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_eLpNorm_conjCauchyT_phase_le_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_norm_twistedDbarInv_le_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_norm_twistedDbarInv_le_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_norm_dInv_phase_le_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D.exists_norm_dInv_phase_le_of_isLipc

end MathlibExtTest.Analysis.Scattering.BukhgeimLipschitzDecay2D
