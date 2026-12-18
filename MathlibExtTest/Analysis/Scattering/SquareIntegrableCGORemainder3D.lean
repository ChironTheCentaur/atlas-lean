/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SquareIntegrableCGORemainder3D

open MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.summable_norm_l1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_norm_l1

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_l1_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_l1_eq

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.summable_sq_norm_l2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_sq_norm_l2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_sq_l2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_l2_eq

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.l1ToL2_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l1ToL2_apply

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_l1ToL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_l1ToL2_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.summable_norm_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_norm_mul

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.tsum_norm_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_norm_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.diagL2ToL1_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagL2ToL1_apply

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_diagL2ToL1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_diagL2ToL1_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_l1ToL2_diag_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_l1ToL2_diag_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.repr_synthL1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms repr_synthL1

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_synthL1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_synthL1

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.ae_norm_synthL1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_synthL1_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.l2Norm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2Norm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.memLp_mul_and_eLpNorm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mul_and_eLpNorm_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.memLp_mul_synthL1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mul_synthL1

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.potMulL1_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms potMulL1_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_potMulL1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_potMulL1_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_potMulL1_le_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_potMulL1_le_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.iterL1_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterL1_apply

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_iterL1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iterL1_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_l1ToL2_iterL1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_l1ToL2_iterL1_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_iterL1_le_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iterL1_le_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.iterL1_add_pot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterL1_add_pot

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_iterL1_iterL1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iterL1_iterL1_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.norm_le_of_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.l2Norm_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2Norm_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.exists_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_split

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.exists_delta_norm_iterL1_iterL1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_delta_norm_iterL1_iterL1_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D.exists_bounded_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bounded_remainder

end MathlibExtTest.Analysis.Scattering.SquareIntegrableCGORemainder3D
