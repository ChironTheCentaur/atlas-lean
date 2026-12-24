/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStepLattice

/-! Tests for `TransferStep` and `TransferStepLattice`: the `ℤ³` face-diagonal step (unconditional),
the axial step from `CriticalBondRP`, a necessity control for the one-step positivity hypothesis,
and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TransferStepLattice

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.TransferStepLattice
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.TransferStep
open StatMech.Ising.Scaling.ReflectionSemigroup

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- On `ℤ³` the face-diagonal transfer step in the plane `x₀ = x₁` exists unconditionally, and its
transfer operator is positive. -/
example : (diagStep (d := 3) (by norm_num) (i := 0) (j := 1) (by decide) 0).S.IsPositive :=
  StepData.isPositive_S _

/-- On `ℤ³`, bond-plane positivity gives the axial transfer step with a positive transfer
operator. -/
example (hB : CriticalBondRP 3) : (axialStep (d := 3) (by norm_num) hB 0 5).S.IsPositive :=
  StepData.isPositive_S _

/-- **Necessity control for `StepData.pos`**: on `F = ℂ` with `R = id` (reflection positive on
everything), the step `U = -1` satisfies every other field of `StepData` (`U' = -1`,
`R U = U' R`, `U V ⊆ V`) but violates the one-step positivity, so that hypothesis is not
implied by the others. On the lattice it is the place where bond-plane positivity enters. -/
example : (∀ x : ℂ, ‖-x‖ = ‖x‖) ∧ (∀ x : ℂ, -(-x) = x) ∧
    ¬ (∀ a : ℂ, 0 ≤ (inner ℂ a (-a)).re) := by
  refine ⟨fun x => norm_neg x, fun x => neg_neg x, fun h => ?_⟩
  have := h 1
  norm_num at this

/--
info: 'StatMech.Ising.Scaling.TransferStep.StepData.inner_S_pow_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StepData.inner_S_pow_mk

/--
info: 'StatMech.Ising.Scaling.TransferStep.StepData.mesh_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StepData.mesh_interpolation

/--
info: 'StatMech.Ising.Scaling.TransferStep.StepData.isPositive_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StepData.isPositive_S

/--
info: 'StatMech.Ising.Scaling.TransferStepLattice.axialStep_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms axialStep_mesh

/--
info: 'StatMech.Ising.Scaling.TransferStepLattice.diagStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diagStep

/--
info: 'StatMech.Ising.Scaling.TransferStepLattice.axialStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms axialStep

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TransferStepLattice
