/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.PosDefBlockBound
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Scaling.PosDefBlockBound`

* Control: without positive definiteness the block bound fails (an even, nonnegative kernel
  supported far from the origin).
* Axiom audit of the three headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.PosDefBlockBound

open StatMech.Ising.Scaling

/-- Control kernel on `ℤ`: `1` at `±5`, `0` elsewhere. Even and nonnegative, not positive
definite. -/
noncomputable def farKernel : (Fin 1 → ℤ) → ℝ := fun x => if x 0 = 5 ∨ x 0 = -5 then 1 else 0

lemma farKernel_even (x : Fin 1 → ℤ) : farKernel (-x) = farKernel x := by
  unfold farKernel
  simp only [Pi.neg_apply]
  congr 1
  apply propext
  omega

/-- The block bound fails for `farKernel`: the block around `5` carries mass `1`, while
`χ_2 = 0`. So positive definiteness cannot be dropped from `block_sum_le`. -/
example : ¬ (∑ z ∈ symBox 1 1, farKernel ((fun _ => 5) + z) ≤ 2 ^ 1 * boxSum farKernel 2) := by
  have hbox : ∀ n : ℕ, symBox 1 n = (Finset.Icc (-(n : ℤ)) n).image (fun t => fun _ => t) := by
    intro n
    ext x
    simp only [mem_symBox, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hx
      refine ⟨x 0, abs_le.mp (hx 0), funext fun i => by fin_cases i; rfl⟩
    · rintro ⟨t, ht, rfl⟩ i
      exact abs_le.mpr ht
  have hinj : ∀ n : ℕ, Set.InjOn (fun t : ℤ => fun _ : Fin 1 => t) (Finset.Icc (-(n : ℤ)) n) :=
    fun n a _ b _ h => congrFun h 0
  have h1 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  have h2 : Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) = {-2, -1, 0, 1, 2} := by decide
  rw [boxSum, hbox, hbox, Finset.sum_image (hinj 1), Finset.sum_image (hinj 2), h1, h2]
  simp only [Pi.add_apply, farKernel]
  norm_num
  norm_cast

/-! ## Axiom audit -/

/--
info: 'StatMech.Ising.Scaling.block_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms block_sum_le

/--
info: 'StatMech.Ising.Scaling.boxSum_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms boxSum_mul_le

/--
info: 'StatMech.Ising.Scaling.boxMass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms boxMass_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.PosDefBlockBound
