/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SlabInsertion
public import Mathlib

/-!
# Tests for `Scaling.SlabInsertion`

Sharpness control (backs the FALSE plant "`‖D_l(B)‖ ≤ K / 2`" of the gate): the insertion
`a ↦ 2 a` on `ℂ` has norm `2`, so no bound below `K` holds for all insertions of norm `≤ K`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SlabInsertion

open StatMech.Ising.Scaling.SlabInsertion

/-- Control: the insertion `a ↦ 2 a` satisfies the hypothesis with `K = 2` and not with `K = 1`. -/
example : (∀ a : ℂ, ‖(2 : ℂ) * a‖ ≤ 2 * ‖a‖) ∧ ¬ ∀ a : ℂ, ‖(2 : ℂ) * a‖ ≤ 2 / 2 * ‖a‖ := by
  refine ⟨fun a => by rw [norm_mul]; norm_num, fun h => ?_⟩
  have := h 1
  norm_num at this

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.norm_insertion_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_insertion_le

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.norm_slabK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_slabK_le

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.slabK_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms slabK_comp

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.norm_truncSlab_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_truncSlab_le

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.inner_truncSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_truncSlab

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.norm_truncSlab_coe_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_truncSlab_coe_le

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.truncSlab_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms truncSlab_sub

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SlabInsertion
