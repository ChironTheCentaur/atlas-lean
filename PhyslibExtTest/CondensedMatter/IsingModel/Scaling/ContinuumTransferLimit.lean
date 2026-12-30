/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit

/-! Tests for `ContinuumTransferLimit`: the limit two-point moment on `ℤ³` is at least `8`,
and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open MeasureTheory Filter Topology

/-- The limit field on `ℤ³` is nonzero: `M_2(f, f) ≥ 8` for a continuous `0 ≤ f`, `f = 1` on
`[-2, 2]^3`. -/
example [MomentScales 3] {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, (∀ i, |y i| ≤ 2) → f y = 1) :
    (8 : ℝ) ≤ isingMoment (d := 3) (by norm_num) 2 (fun _ => 2) (fun _ => f) := by
  have := limit_second_moment_ge (d := 3) (by norm_num) (tendsto_isingSubseq (by norm_num))
    le_rfl hf0 hf1 (tendsto_isingMoment (by norm_num) (fun _ => hf) (fun _ => by norm_num))
  norm_num at this; exact this

/--
info: 'StatMech.Ising.Scaling.Transfer.tendsto_isingMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_isingMoment

/--
info: 'StatMech.Ising.Scaling.Transfer.limit_even_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms limit_even_moment_le

/--
info: 'StatMech.Ising.Scaling.Transfer.limit_second_moment_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms limit_second_moment_ge

/--
info: 'StatMech.Ising.Scaling.Transfer.limit_linear_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms limit_linear_slot

/--
info: 'StatMech.Ising.Scaling.Transfer.limit_box_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms limit_box_indep

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit
