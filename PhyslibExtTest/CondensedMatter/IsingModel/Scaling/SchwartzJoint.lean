/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzJoint
public import Mathlib

/-!
# Tests for `Scaling.SchwartzJoint`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SchwartzJoint

/--
info: 'StatMech.SchwartzKernel.appendS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.appendS

/--
info: 'StatMech.SchwartzKernel.continuous_appendS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.continuous_appendS

/--
info: 'StatMech.SchwartzKernel.permS_tensorS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.permS_tensorS

open StatMech.SchwartzKernel SchwartzMap

example (F G : 𝓢(Fin 1 → ℝ, ℝ)) (x y : ℝ) : appendS F G ![x, y] = F ![x] * G ![y] := by
  rw [appendS_apply]
  congr 2 <;> · ext i; fin_cases i; rfl

example (f g : 𝓢(ℝ, ℝ)) : permS (Equiv.swap 0 1) (tensorS ![f, g]) = tensorS ![g, f] := by
  ext x
  simp [permS_apply, tensorS_apply, mul_comm]

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SchwartzJoint
