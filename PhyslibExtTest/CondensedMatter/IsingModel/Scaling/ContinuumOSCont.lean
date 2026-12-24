/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSCont

/-! Tests for `ContinuumOSCont` (rung M2c and the assembly of M2/M3): on `ℤ³`, the transfer
operator and tangential translations of the coordinate frame exist with no further input; a check
that the common box really needs its `+ 1`; and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSCont

open StatMech StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.ReflectionSemigroup
open MeasureTheory Filter Topology
open scoped NNReal

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- The coordinate frame of `x₀ = 0` in `ℝ³`. -/
noncomputable abbrev F0 : ShiftFrame (coordReal (0 : Fin 3)) :=
  coordFrame (by decide : (0 : Fin 3) ≠ 1)

/-- The transfer operator of the coordinate frame: a positive contraction commuting with the
tangential contractions, unconditionally. -/
example [MomentScales 3]
    : 0 ≤ isingS F0 ∧ ‖isingS F0‖ ≤ 1 ∧ (∀ y, Commute (isingS F0) (isingU F0 y)) ∧
    ∀ y w, ‖isingU F0 y w‖ ≤ ‖w‖ :=
  isingS_isingU_spec F0

/-- Necessity control: a translation by less than `1` in `ℓ¹` can still grow the box by one, so
the common box `box + 1` cannot be `box`. -/
example : ⌈(1 / 2 : ℝ)⌉₊ = 1 := by norm_num

/--
info: 'StatMech.Ising.Scaling.Transfer.tendsto_cKernel_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_cKernel_shift

/--
info: 'StatMech.Ising.Scaling.Transfer.timeShift_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms timeShift_tendsto

/--
info: 'StatMech.Ising.Scaling.Transfer.isingS_isingU_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingS_isingU_spec

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSCont
