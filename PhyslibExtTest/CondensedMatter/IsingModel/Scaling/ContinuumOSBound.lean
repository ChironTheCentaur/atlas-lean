/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSBound

/-! Tests for `ContinuumOSBound` (rung M2b): on `ℤ³`, the transfer operator of the coordinate frame
needs only strong continuity once the orbit bound is in; a check that the crude AM-GM step really
needs its `1 +`; and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSBound

open StatMech StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.ReflectionSemigroup
open MeasureTheory Filter Topology
open scoped NNReal

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- The coordinate frame of `x₀ = 0` in `ℝ³`. -/
noncomputable abbrev F0 : ShiftFrame (coordReal (0 : Fin 3)) :=
  coordFrame (by decide : (0 : Fin 3) ≠ 1)

-- which scales is a parameter; a global instance would fix one choice
set_option linter.concreteInstances false in
/-- The finite combinations of monomials of the coordinate frame. -/
abbrev E0 [MomentScales 3] :=
  KernelSpace (cKernel (isingMoment (d := 3) Fact.out) (coordReal (0 : Fin 3)))

/-- With the orbit bound, only strong continuity remains for the transfer operator. -/
noncomputable example [MomentScales 3]
    (hcont : ∀ x : E0, Tendsto (fun t => (timeShift F0 (isingMoment (d := 3) Fact.out) t x : E0))
      (𝓝 0) (𝓝 x)) : RPSemigroup E0 :=
  osSemigroup F0 _ Fact.out (tendsto_isingSubseq _) (isMomentLimit_isingMoment _)
    (fun x => ⟨_, timeShift_bounded F0 _ Fact.out (tendsto_isingSubseq _)
      (isMomentLimit_isingMoment _) x⟩) hcont

/-- Necessity control: without the `1 +`, the pointwise step fails (`x = 1/2`, `k = 1`). -/
example : ¬ ∀ (x : ℝ) (k : ℕ), |x| ^ k ≤ x ^ (2 * k) := by
  intro h
  have := h (1 / 2) 1
  norm_num [abs_of_pos] at this

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.abs_le

/--
info: 'StatMech.Ising.Scaling.Transfer.abs_cKernel_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms abs_cKernel_shift_le

/--
info: 'StatMech.Ising.Scaling.Transfer.timeShift_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms timeShift_bounded

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSBound
