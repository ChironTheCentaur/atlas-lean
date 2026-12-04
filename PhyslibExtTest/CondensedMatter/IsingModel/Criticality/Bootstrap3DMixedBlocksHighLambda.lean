/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedBlocksHighLambda
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DMixedBlocksHighLambda`

* The recursion is normalised at the leading slot and vanishes off the support.
* The pivot is `δ`-independent, vanishes at the leading slot and at a resonance, and the
  large-`Δ` criterion gives non-resonance at every order.
* The uniqueness theorems apply to every formal block at large `Δ`.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedBlocksHighLambda

open StatMech.Ising.Criticality.Bootstrap3D

/-- The scalar recursion is normalised: `a 0 0 = 1`. -/
example (Δ δ : ℝ) : mixRec Δ 0 δ 0 0 = 1 := by
  simp [mixRec, mixTable, mixFill, mixStep, mixSlot]

/-- Control: off the support (level `0`, `m = 2 > ℓ`) the recursion is `0`. -/
example (Δ δ : ℝ) : mixRec Δ 0 δ 0 2 = 0 := by
  simp [mixRec, mixTable, mixFill, mixStep, mixSlot]

/-- The leading pivot vanishes for every `Δ`. -/
example : mixPivot 7 3 0 (mixSlot 3 0 0) = 0 := mixPivot_lead 7 3

/-- Control: the pivot does vanish at a resonance (`Δ = 2`, `ℓ = 1`, `(n, m) = (1, 0)`), so the
non-resonance hypothesis is not vacuous. -/
example : mixPivot 2 1 1 0 = 0 := by norm_num [mixPivot]

example : mixPivot 3 1 1 0 ≠ 0 := by norm_num [mixPivot]

/-- Non-resonance at every order for `Δ > ℓ(ℓ + 1)/2 + 9/8`. -/
example (K : ℕ) : MixPivotsNe 3 1 K := mixPivotsNe_of_large (by norm_num) K

/-- Every formal spin-`1` block at `Δ = 3` has the recursion's radial ratios to every order. -/
example (δ : ℝ) (F : MixedCasimirFormalBlock 3 1 δ) (k : ℕ) :
    F.rpCoeff k * mixRpCoeff 3 1 δ 0 = F.rpCoeff 0 * mixRpCoeff 3 1 δ k :=
  F.rpCoeff_ratio_eq (mixPivotsNe_of_large (by norm_num) k) le_rfl

end PhyslibExtTest.Criticality.Bootstrap3DMixedBlocksHighLambda
