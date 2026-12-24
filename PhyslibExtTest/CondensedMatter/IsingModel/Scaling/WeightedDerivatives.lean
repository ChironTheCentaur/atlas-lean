/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WeightedDerivatives
public import Mathlib

/-!
# Tests for `Scaling.WeightedDerivatives`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.WeightedDerivatives

/--
info: 'StatMech.SchwartzKernel.DerivLE.weight_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.DerivLE.weight_mul

open StatMech.SchwartzKernel

/-- The value at a point, order `0`. -/
example {f : (Fin 2 → Fin 3 → ℝ) → ℝ} {B : ℝ} {x : Fin 2 → Fin 3 → ℝ} (hf : DerivLE 0 x B f) :
    ‖(∏ i, bracket x i ^ 1) * f x‖ ≤ (1 + 3 * ‖x‖ ^ 2) ^ 2 * B := by
  have := (hf.weight_mul 1).2 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at this
  simpa using this

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.WeightedDerivatives
