/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzTensor
public import Mathlib

/-!
# Tests for `Scaling.SchwartzTensor`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SchwartzTensor

/--
info: 'StatMech.SchwartzKernel.tensorS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.tensorS

open StatMech.SchwartzKernel SchwartzMap

example (f g : 𝓢(ℝ, ℝ)) (x : Fin 2 → ℝ) : tensorS ![f, g] x = f (x 0) * g (x 1) := by
  simp [tensorS_apply]

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SchwartzTensor
