/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D

/-!
# Tests for `FrozenHodgeGrad3D` (frozen Hodge split, tensor rigidity step 4f)
-/

namespace MathlibExtTest.Analysis.Scattering.FrozenHodgeGrad3D

open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D

/-- The admissible set is not empty: no bend, any `F > 0`. -/
example : Admissible 0 1 0 0 0 := ⟨le_rfl, by simp, by simp, by simp, by norm_num, one_pos⟩

/-- A bent admissible point: `|a₁|, |a₂|, |b| ≤ 1` and `F = 12`. -/
example : Admissible 1 12 1 1 (1 / 2) :=
  ⟨zero_le_one, by norm_num, by norm_num, by rw [abs_of_pos (by norm_num)]; norm_num,
    by norm_num, by norm_num⟩

/-- (H1) at the bent point, every frequency. -/
example (ν : E3) (a : V3) : zetaSq 12 ν / 8 * ‖a‖ ^ 2 ≤ ‖dHat 12 1 1 (1 / 2) ν a‖ ^ 2 :=
  dHat_lower ⟨zero_le_one, by norm_num, by norm_num, by rw [abs_of_pos (by norm_num)]; norm_num,
    by norm_num, by norm_num⟩ ν a

/-- The `F = 0` control: no positive lower bound at `ν = 0`. -/
example : ¬ ∃ c > 0, ∀ a : V3, c * ‖a‖ ^ 2 ≤ ‖dHat 0 0 0 0 0 a‖ ^ 2 := dHat_lower_fails_F_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.dHat_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dHat_lower

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.hodge_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hodge_split

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.isSelfAdjoint_pGradL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSelfAdjoint_pGradL2

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.isIdempotentElem_pGradL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isIdempotentElem_pGradL2

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.divNegSq_pSolL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divNegSq_pSolL2

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.norm_pGradL2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_pGradL2_le

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.sqrt_negSob1_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_negSob1_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.sqrt_negSob1_errOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_negSob1_errOp_le

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.admissible_of_bend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms admissible_of_bend

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.dHat_lower_fails_F_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dHat_lower_fails_F_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.divNegSq_eq_sum_negSob1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divNegSq_eq_sum_negSob1

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.divNegSq_toLp_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divNegSq_toLp_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.sqrt_negSob1_vec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_negSob1_vec_le

/--
info: 'MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.sqrt_negSob1_errOp_vec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_negSob1_errOp_vec_le

end MathlibExtTest.Analysis.Scattering.FrozenHodgeGrad3D
