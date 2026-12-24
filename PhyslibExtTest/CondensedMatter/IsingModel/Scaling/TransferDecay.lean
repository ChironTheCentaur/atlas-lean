/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferDecay

/-! Tests for `TransferDecay` (Qiu `sec:raw` pieces 3e-1/3e-2): the zeroth difference is the
plain correlation, the mesh step on the zero function, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TransferDecay

open StatMech.Ising.Scaling.TransferDecay StatMech.Ising.Scaling.TransferStep Metric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {R : F →ₗᵢ[ℂ] F} {V : Submodule ℂ F}

/-- The zeroth difference is the correlation `⟪a, b⟫`. -/
example (D : StepData R V) (a b : F) : StepData'.diff D a b 0 = @inner ℂ _ _ a b := by
  simp [StepData'.diff]

/-- Node selection: one node of `n⁻¹ ℤ` in `[0, 1]` for `n = 4`. -/
example : ∃ m : Fin 1 → ℤ, (∀ k, (0 : ℝ) ≤ (m k : ℝ) / (4 : ℕ) ∧ (m k : ℝ) / (4 : ℕ) ≤ 0 + 1) ∧
    ∀ i j, i ≠ j → (1 / 2 : ℝ) / (1 : ℕ) ≤ |(m i : ℝ) / (4 : ℕ) - (m j : ℝ) / (4 : ℕ)| :=
  exists_mesh_nodes (α := 0) (len := 1) one_pos le_rfl (by norm_num)

/-- The mesh iteration with no parameters is the hypothesis itself. -/
example (G : (Fin 0 → ℝ) → ℂ) (h : ‖G 0‖ ≤ 1) :
    ‖G 0‖ ≤ 1 * meshK 1 1 ^ 0 * Real.exp (-(meshθ 1 1 ^ 0 * 0)) := by
  simpa using h

/--
info: 'StatMech.Ising.Scaling.TransferDecay.StepData'.norm_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TransferDecay.StepData'.norm_diff_le

/--
info: 'StatMech.Ising.Scaling.TransferDecay.exists_mesh_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TransferDecay.exists_mesh_nodes

/--
info: 'StatMech.Ising.Scaling.TransferDecay.norm_le_of_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TransferDecay.norm_le_of_mesh

/--
info: 'StatMech.Ising.Scaling.TransferDecay.norm_le_of_mesh_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TransferDecay.norm_le_of_mesh_iter

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TransferDecay
