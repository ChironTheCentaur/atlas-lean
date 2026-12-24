/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSCharts

/-! Tests for `ContinuumOSCharts` (rung M4a): one operator pair for every frame on `ℤ³`'s
continuum limit, the frame classes of `0` and `π/4`, and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSCharts

open StatMech.Ising.Scaling.Transfer

/-- One transfer operator and one tangential group for both mirror classes, unconditionally. -/
example [StatMech.Ising.Scaling.MomentScales 3]
    : 0 ≤ isingSumS ∧ ‖isingSumS‖ ≤ 1 ∧ (∀ y, Commute isingSumS (isingSumU y)) ∧
    ∀ y w, ‖isingSumU y w‖ ≤ ‖w‖ :=
  isingSum_spec

/-- The frame `π/4` reflects in the diagonal mirror. -/
example : frameClass (Real.pi / 4) = true := by
  simp only [frameClass, decide_eq_true_eq]
  exact ⟨0, by ring⟩

/-- The frame `0` reflects in a coordinate mirror (`0 = (2n+1)π/4` has no integer solution). -/
example : frameClass 0 = false := by
  simp only [frameClass, decide_eq_false_iff_not, not_exists]
  intro n h
  have hπ := Real.pi_pos
  have : (2 * (n : ℝ) + 1) = 0 := by
    rcases mul_eq_zero.1 h.symm with h | h
    · exact h
    · linarith
  have h2 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast this
  omega

/--
info: 'StatMech.Ising.Scaling.Transfer.tanU_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tanU_hvec

/--
info: 'StatMech.Ising.Scaling.Transfer.tanU_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tanU_add

/--
info: 'StatMech.Ising.Scaling.Transfer.StripData.stripVector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StripData.stripVector

/--
info: 'StatMech.Ising.Scaling.Transfer.isingSum_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingSum_spec

/--
info: 'StatMech.Ising.Scaling.Transfer.isingSum_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingSum_inputs

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSCharts
