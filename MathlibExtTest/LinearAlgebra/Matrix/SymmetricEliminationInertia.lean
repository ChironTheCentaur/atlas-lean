/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia
import Mathlib.Tactic.FinCases

/-!
# Eigenvalue counts from symmetric elimination: axiom guards and API checks

Every theorem of `SymmetricEliminationInertia` depends on the standard axioms only. The examples
run `ldlPivots` on small matrices (including a failure on a zero pivot) and apply the eigenvalue
bounds to a concrete matrix.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.SymmetricEliminationInertia

open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

/-- `[[2, 1], [1, 2]]` has pivots `2` and `3/2`. -/
example : ldlPivots !![(2 : ℚ), 1; 1, 2] = some ![2, 3 / 2] := by decide +kernel

/-- `[[2, 1], [1, 2]] - 2 I` meets a zero pivot. -/
example : ldlPivots (!![(2 : ℚ), 1; 1, 2] - (2 : ℚ) • 1) = none := by decide +kernel

/-- `[[2, 1], [1, 2]] - (3/2) I` has one positive pivot. -/
example : ldlPivots (!![(2 : ℚ), 1; 1, 2] - (3 / 2 : ℚ) • 1) = some ![1 / 2, -3 / 2] := by
  decide +kernel

/-- So the largest eigenvalue of `[[2, 1], [1, 2]]` exceeds `3/2` and the other is at most `3/2`
(they are `3` and `1`). -/
example (hA : (!![(2 : ℚ), 1; 1, 2].map (Rat.castHom ℝ)).IsHermitian) :
    ((3 / 2 : ℚ) : ℝ) < sortedEigenvalues hA 0 ∧ sortedEigenvalues hA 1 ≤ ((3 / 2 : ℚ) : ℝ) := by
  have h : ldlPivots (!![(2 : ℚ), 1; 1, 2] - (3 / 2 : ℚ) • 1) = some ![1 / 2, -3 / 2] := by
    decide +kernel
  have hs : ∀ i j, !![(2 : ℚ), 1; 1, 2] i j = !![(2 : ℚ), 1; 1, 2] j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hc : (Finset.univ.filter fun i => 0 < (![1 / 2, -3 / 2] : Fin 2 → ℚ) i).card = 1 := by
    decide +kernel
  exact ⟨lt_sortedEigenvalues_of_ldlPivots _ hs hA _ h 0 (by rw [hc]; decide),
    sortedEigenvalues_le_of_ldlPivots _ hs hA _ h 1 (by rw [hc]; decide)⟩

/-! ## Axiom guards -/

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.quadForm_succ'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadForm_succ

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.quadForm_eq_schurStep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadForm_eq_schurStep

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.stepMap_injective'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepMap_injective

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.ldlPivots_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ldlPivots_sound

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.ldlPivots_map'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ldlPivots_map

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.toEuclideanLin_apply_coord'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toEuclideanLin_apply_coord

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.rayleighForm_toEuclideanLin'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayleighForm_toEuclideanLin

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.quadForm_sub_smul_one'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadForm_sub_smul_one

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.finrank_coordSubspace'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finrank_coordSubspace

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.mem_coordSubspace'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_coordSubspace

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.exists_pullback_coordSubspace'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_pullback_coordSubspace

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.lt_sortedEigenvalues_of_sumSq'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_sortedEigenvalues_of_sumSq

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.sortedEigenvalues_le_of_sumSq'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sortedEigenvalues_le_of_sumSq

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.abs_sortedEigenvalues_le_of_rowSum_le'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sortedEigenvalues_le_of_rowSum_le

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.map_sub_smul_one_ratCast'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_sub_smul_one_ratCast

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.exists_sumSq_of_ldlPivots'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_sumSq_of_ldlPivots

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.lt_sortedEigenvalues_of_ldlPivots'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_sortedEigenvalues_of_ldlPivots

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.sortedEigenvalues_le_of_ldlPivots'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sortedEigenvalues_le_of_ldlPivots

end MathlibExtTest.LinearAlgebra.Matrix.SymmetricEliminationInertia
