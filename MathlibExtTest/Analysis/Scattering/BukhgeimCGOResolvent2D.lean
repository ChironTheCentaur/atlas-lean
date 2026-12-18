/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D

/-!
# Bukhgeim CGO Remainder (Abstract Resolvent Layer): API Checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D` and confirms they depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCGOResolvent2D

open MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.eventually_norm_le_on_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.eventually_norm_le_on_compact

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.tendsto_opNorm_comp_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.tendsto_opNorm_comp_compact

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.norm_le_of_eq_apply_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.norm_le_of_eq_apply_add

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.existsUnique_eq_apply_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.existsUnique_eq_apply_add

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.exists_remainder_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.exists_remainder_tendsto_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.bukhgeim_remainder_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.bukhgeim_remainder_tendsto_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.integral_mul_chirp_y' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.integral_mul_chirp_y

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.norm_integral_mul_chirp_y' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.norm_integral_mul_chirp_y

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.tendsto_neg_mul_cocompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.tendsto_neg_mul_cocompact

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.tendsto_integral_mul_chirp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.tendsto_integral_mul_chirp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.tendsto_twisted_kernel_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D.tendsto_twisted_kernel_apply

end MathlibExtTest.Analysis.Scattering.BukhgeimCGOResolvent2D

end
