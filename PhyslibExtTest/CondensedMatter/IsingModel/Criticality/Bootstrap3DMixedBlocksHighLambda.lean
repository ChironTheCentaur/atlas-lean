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
* The pivots are `δ`-independent; the leading pivot vanishes; the right pivot is the Casimir
  difference.
* Regressions: at `(ℓ, Δ) = (0, 1)` and `(2, 4)` the left pivot of the first version vanished at
  level `1`; the two-sided sweep has no zero pivot there at any order.
* Negative controls: genuine Casimir degeneracies at `(0, 1/2)`, `(1, 2)`, `(3, 7)` are caught.
* `c₀ ≥ 1` and the uniqueness theorems apply to every formal block above unitarity for `ℓ ≤ 2`.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedBlocksHighLambda

open StatMech.Ising.Criticality.Bootstrap3D

/-- The scalar recursion is normalised: `a 0 0 = 1`. -/
example (Δ δ : ℝ) : mixRec Δ 0 δ 0 0 = 1 := by
  simp [mixRec, mixTable, mixFillLeft, mixStep, mixSlot]

/-- Control: off the support (level `0`, `m = 2 > ℓ`) the recursion is `0`. -/
example (Δ δ : ℝ) : mixRec Δ 0 δ 0 2 = 0 := by
  simp [mixRec, mixTable, mixFillLeft, mixStep, mixSlot]

/-- The leading pivot vanishes for every `Δ`. -/
example : mixPivot 7 3 0 (mixSlot 3 0 0) = 0 := mixPivot_lead 7 3

/-- The defect of the left-only sweep: at `(ℓ, Δ) = (0, 1)` the left pivot of slot `(1, 1)`
vanishes, although `(0, 1)` is no Casimir degeneracy. -/
example : mixPivot 1 0 1 1 = 0 := by norm_num [mixPivot]

/-- Same at `(ℓ, Δ) = (2, 4)`, slot `(1, 1)`. -/
example : mixPivot 4 2 1 1 = 0 := by norm_num [mixPivot]

/-- The two-sided sweep uses the right pivot there, which is not `0`. -/
example : mixPivotSym 1 0 1 1 ≠ 0 := by
  rw [mixPivotSym_of_pos (by norm_num)]
  norm_num [mixPivotRight]

/-- Regression `(0, 1)`: no zero pivot at any order. -/
example (K : ℕ) : MixPivotsSymNe 1 0 K :=
  mixPivotsSymNe_of_le_two (by norm_num) (Or.inl ⟨rfl, by norm_num⟩) K

/-- Regression `(2, 4)`: no zero pivot at any order. -/
example (K : ℕ) : MixPivotsSymNe 4 2 K :=
  mixPivotsSymNe_of_le_two (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) K

/-- Negative control `(0, 1/2)`: degenerate at level `2`, spin `0`. -/
example : ¬ MixPivotsSymNe (1 / 2) 0 2 := fun h =>
  mixPivotsSymNe_iff.mp h ⟨2, by norm_num, le_rfl, 0, by norm_num, by norm_num,
    by norm_num [casimir3d]⟩

/-- Negative control `(1, 2)` (unitarity bound): degenerate at level `1`, spin `0`. -/
example : ¬ MixPivotsSymNe 2 1 1 := fun h =>
  mixPivotsSymNe_iff.mp h ⟨1, le_rfl, le_rfl, 0, by norm_num, by norm_num,
    by norm_num [casimir3d]⟩

/-- Negative control `(3, 7)`: a genuine degeneracy above unitarity (level `1`, spin `0`), so the
hypothesis is not vacuous for `ℓ ≥ 3`. -/
example : ¬ MixPivotsSymNe 7 3 1 := fun h =>
  mixPivotsSymNe_iff.mp h ⟨1, le_rfl, le_rfl, 0, by norm_num, by norm_num,
    by norm_num [casimir3d]⟩

/-- Non-resonance at every order for `Δ > ℓ(ℓ + 1)/2 + 1`. -/
example (K : ℕ) : MixPivotsSymNe 8 3 K := mixPivotsSymNe_of_large (by norm_num) K

/-- `c₀ ≥ 1` at every point. -/
example (Δ δ : ℝ) (ℓ : ℕ) : 1 ≤ mixRpCoeff Δ ℓ δ 0 := one_le_mixRpCoeff_zero Δ ℓ δ

/-- Every formal scalar block at `Δ = 1` has the recursion's radial ratios to every order. -/
example (δ : ℝ) (F : MixedCasimirFormalBlock 1 0 δ) (k : ℕ) :
    F.rpCoeff k = F.rpCoeff 0 * (mixRpCoeff 1 0 δ k / mixRpCoeff 1 0 δ 0) :=
  F.rpCoeff_div_eq (mixPivotsSymNe_of_le_two (by norm_num) (Or.inl ⟨rfl, by norm_num⟩) k) le_rfl

/-- Every formal spin-`1` block at `Δ = 3` has the recursion's radial ratios to every order. -/
example (δ : ℝ) (F : MixedCasimirFormalBlock 3 1 δ) (k : ℕ) :
    F.rpCoeff k * mixRpCoeff 3 1 δ 0 = F.rpCoeff 0 * mixRpCoeff 3 1 δ k :=
  F.rpCoeff_ratio_eq (mixPivotsSymNe_of_le_two (by norm_num) (Or.inr ⟨le_rfl, by norm_num⟩) k)
    le_rfl

/-! Axiom audit: every declaration of the module. -/

#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivot
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixTerm_pivot
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixCasEqn_diff
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixCasEqn_const_mul
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotRight
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixTerm_pivotRight
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivot_eq_casimir
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotRight_eq_casimir
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixCasEqn_level
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixCasEqn_top
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixCasEqn_topRight
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivot_level_zero_pos
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotRight_level_zero_neg
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixSlot
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixStep
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixFillLeft
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixStepRight
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixFillRight
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixFillSym
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixTable
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixRec
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixLevelSum
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixRpCoeff
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotSym
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotSym_of_nonpos
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotSym_of_pos
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixPivotsSymNe
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivot_lead
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixSlot_inj
#print axioms StatMech.Ising.Criticality.Bootstrap3D.exists_slot_of_supp
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixInv
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInv_start
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInv_step
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInv_fill
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInv_next
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixInvD
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInvD_congr
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInvD_of_mixInv
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInv_of_mixInvD
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInvD_stepRight
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInvD_fillRight
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixInv_table
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedCasimirFormalBlock.a_eq_mixRec
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedCasimirFormalBlock.levelSum_eq_mixLevelSum
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedCasimirFormalBlock.rpCoeff_eq_mixRpCoeff
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedCasimirFormalBlock.rpCoeff_ratio_eq
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixedResonantK
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotsSymNe_iff
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotsSymNe_of_large
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixPivotsSymNe_of_le_two
#print axioms StatMech.Ising.Criticality.Bootstrap3D.mixFillLeft_level_zero
#print axioms StatMech.Ising.Criticality.Bootstrap3D.one_le_mixRpCoeff_zero
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedCasimirFormalBlock.rpCoeff_div_eq

end PhyslibExtTest.Criticality.Bootstrap3DMixedBlocksHighLambda
