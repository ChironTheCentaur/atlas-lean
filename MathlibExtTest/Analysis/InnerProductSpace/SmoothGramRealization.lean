/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.SmoothGramRealization

/-!
# Tests for `SmoothGramRealization`

Axiom audit (standard axioms only) and small uses of the headlines.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.InnerProductSpace.SmoothGramRealization

open MathlibExt.Analysis.InnerProductSpace.SmoothGram Complex ComplexConjugate Set
open scoped ContDiff ComplexOrder _root_.InnerProductSpace

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.IsPSDKernel.conj_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsPSDKernel.conj_symm

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.IsPSDKernel.sum_finset_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsPSDKernel.sum_finset_nonneg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.exists_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_gram

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.second_diff_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms second_diff_bound

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.exists_hasDerivAt_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_hasDerivAt_of_gram

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.inner_deriv_left_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_deriv_left_eq

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.inner_deriv_right_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_deriv_right_eq

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.gram_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gram_deriv

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.contDiffOn_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiffOn_of_gram

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.exists_smoothOn_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_smoothOn_gram

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.exists_smooth_retract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_smooth_retract

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.exists_smooth_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_smooth_gram

/--
info: 'MathlibExt.Analysis.InnerProductSpace.SmoothGram.exists_diag_space' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_diag_space

-- The constant kernel `1` is positive semidefinite (`∑∑ conj cᵢ cⱼ = |∑ cᵢ|²`), so it is a
-- Gram kernel.
theorem isPSDKernel_one {X : Type} : IsPSDKernel (fun _ _ : X => (1 : ℂ)) := by
  intro n x c
  have : ∑ i, ∑ j, conj (c i) * c j * (1 : ℂ) = (∑ i, c i) * conj (∑ i, c i) := by
    rw [mul_comm, map_sum, Finset.sum_mul_sum]
    simp
  rw [this, Complex.mul_conj]
  exact Complex.zero_le_real.2 (Complex.normSq_nonneg _)

example : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (v : ℕ → E), ∀ x y, ⟪v x, v y⟫_ℂ = 1 :=
  exists_gram isPSDKernel_one

-- The Hankel kernel `G(x + y) = 1` on `(-1, 1)` has a realization smooth on `ℝ` (radius `1/2`).
example : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (v : Unit → ℝ → E), (∀ a, ContDiff ℝ ∞ (v a)) ∧
      ∀ a b x y, |x| < 1 / 2 → |y| < 1 / 2 → ⟪v a x, v b y⟫_ℂ = 1 :=
  exists_smooth_gram (r := 1) (G := fun _ _ _ => 1) (fun _ _ => contDiffOn_const)
    isPSDKernel_one (by norm_num) (by norm_num)

end MathlibExtTest.Analysis.InnerProductSpace.SmoothGramRealization
