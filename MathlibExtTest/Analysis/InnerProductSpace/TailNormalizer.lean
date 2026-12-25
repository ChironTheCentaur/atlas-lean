/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.InnerProductSpace.TailNormalizer

open MathlibExt.Analysis.InnerProductSpace.TailNormalizer

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.tailSq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailSq_nonneg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.spectrum_tailSq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectrum_tailSq_nonneg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.tailNorm_isSelfAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailNorm_isSelfAdjoint

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.tailNorm_mul_tailNormInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailNorm_mul_tailNormInv

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.tailNormInv_mul_tailNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailNormInv_mul_tailNorm

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.tailNorm_mul_tailSq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailNorm_mul_tailSq_mul

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.norm_tailNorm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tailNorm_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.norm_one_sub_tailNorm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_one_sub_tailNorm_sq_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.norm_adjoint_comp_tailNorm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_adjoint_comp_tailNorm_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.norm_tailNorm_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tailNorm_comp_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.TailNormalizer.norm_one_sub_tailNorm_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_one_sub_tailNorm_apply_le
