/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzKernel
public import Mathlib

/-!
# Tests for `Scaling.SchwartzKernel`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SchwartzKernel

/--
info: 'StatMech.SchwartzKernel.inner_kernel_jmap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.inner_kernel_jmap

/--
info: 'StatMech.SchwartzKernel.memLp_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.memLp_kernel

open StatMech.SchwartzKernel SchwartzMap

/-- `J` is injective: a Schwartz function is determined by its image in the Hilbert space. -/
example {f g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)} (h : jmap f = jmap g) : f = g := by
  ext x
  have h1 := inner_kernel_jmap f x
  rw [h, inner_kernel_jmap] at h1
  exact (mul_left_cancel₀ (wt_pos x).ne' h1).symm

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SchwartzKernel
