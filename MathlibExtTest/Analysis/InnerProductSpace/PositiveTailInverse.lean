/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse.RankLe.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RankLe.add

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse.RankLe.mul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RankLe.mul_left

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse.RankLe.finrank_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RankLe.finrank_range

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse.exists_inverse_add_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_inverse_add_small

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse.exists_proj_small_of_besselBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_proj_small_of_besselBound

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse.tail_ring_identity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms tail_ring_identity

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse.norm_one_sub_tailNorm_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_one_sub_tailNorm_mul_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse.exists_tail_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tail_inverse
