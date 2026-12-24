/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStepCritical

/-! Tests for `TransferStepCritical`: the unconditional `ℤ³` axial step and an axiom audit. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TransferStepCritical

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.TransferStepLattice
open StatMech.Ising.Scaling.TransferStep

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- On `ℤ³` the axial transfer operator above `x₂ = -4` is positive, with no hypotheses. -/
example : (axialStepCrit (d := 3) (by norm_num) 2 (-4)).S.IsPositive := StepData.isPositive_S _

/--
info: 'StatMech.Ising.Scaling.TransferStepLattice.axialStepCrit_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms axialStepCrit_mesh

/--
info: 'StatMech.Ising.Scaling.TransferStepLattice.axialStepCrit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms axialStepCrit

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TransferStepCritical
