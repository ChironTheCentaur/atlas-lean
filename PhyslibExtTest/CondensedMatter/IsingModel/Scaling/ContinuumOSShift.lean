/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSShift

/-! Tests for `ContinuumOSShift` (rungs M2 algebra, M3): the time and tangential shifts of the
critical `ℤ³` Ising OS space in the coordinate frame `x₀ = 0` and the diagonal frame `x₀ = x₁`, the
transfer operator from the two analytic inputs, and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSShift

open StatMech StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.ReflectionSemigroup
open MeasureTheory Filter Topology
open scoped NNReal

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- The coordinate frame of `x₀ = 0` in `ℝ³`: normal `e₀`, tangential `e₁`. -/
noncomputable abbrev F0 : ShiftFrame (coordReal (0 : Fin 3)) :=
  coordFrame (by decide : (0 : Fin 3) ≠ 1)

/-- The diagonal frame of `x₀ = x₁` in `ℝ³`. -/
noncomputable abbrev F1 : ShiftFrame (diagReal (by decide : (0 : Fin 3) ≠ 1)) :=
  diagFrame (by decide : (0 : Fin 3) ≠ 1)

-- which scales is a parameter; a global instance would fix one choice
set_option linter.concreteInstances false in
/-- The finite combinations of monomials of the coordinate frame. -/
abbrev E0 [MomentScales 3] :=
  KernelSpace (cKernel (isingMoment (d := 3) Fact.out) (coordReal (0 : Fin 3)))

/-- The time shift of the coordinate frame is symmetric for the reflection form. -/
example [MomentScales 3] (t : ℝ≥0) : IsSymm (timeShift F0 (isingMoment (d := 3) Fact.out) t) :=
  isSymm_timeShift F0 _ (by norm_num) (tendsto_isingSubseq _) (isMomentLimit_isingMoment _) t

/-- The tangential shift of the diagonal frame is isometric. -/
example [MomentScales 3] (y : ℝ) (x : KernelSpace (cKernel (isingMoment (d := 3) Fact.out)
    (diagReal (by decide : (0 : Fin 3) ≠ 1)))) :
    ‖tanShift F1 (isingMoment (d := 3) Fact.out) y x‖ = ‖x‖ :=
  norm_tanShift F1 _ (by norm_num) (tendsto_isingSubseq _) (isMomentLimit_isingMoment _) y x

/-- From the two analytic inputs, the transfer operator of the coordinate frame is a positive
contraction commuting with the tangential contractions. -/
example [MomentScales 3]
    (hbdd : ∀ x : E0, ∃ C, ∀ t, ‖timeShift F0 (isingMoment (d := 3) Fact.out) t x‖ ≤ C)
    (hcont : ∀ x : E0, Tendsto (fun t => (timeShift F0 (isingMoment (d := 3) Fact.out) t x : E0))
      (𝓝 0) (𝓝 x)) (y : ℝ) :
    let S := transferS (isingMoment (d := 3) Fact.out) (osSemigroup F0 _ (by norm_num) (tendsto_isingSubseq _)
      (isMomentLimit_isingMoment _) hbdd hcont)
    0 ≤ S ∧ ‖S‖ ≤ 1 ∧
      Commute S (tanU F0 _ (by norm_num) (tendsto_isingSubseq _) (isMomentLimit_isingMoment _) y) :=
  ⟨transferS_nonneg _ _, norm_transferS_le _ _,
    commute_transferS_tanU F0 _ (by norm_num) (tendsto_isingSubseq _) (isMomentLimit_isingMoment _)
      hbdd hcont y⟩

/--
info: 'StatMech.Ising.Scaling.Transfer.cKernel_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cKernel_shift

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.translate_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.translate_box

/--
info: 'StatMech.Ising.Scaling.Transfer.isSymm_timeShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isSymm_timeShift

/--
info: 'StatMech.Ising.Scaling.Transfer.timeShift_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms timeShift_add

/--
info: 'StatMech.Ising.Scaling.Transfer.inner_tanShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_tanShift

/--
info: 'StatMech.Ising.Scaling.Transfer.commute_transferS_tanU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms commute_transferS_tanU

/--
info: 'StatMech.Ising.Scaling.Transfer.diagFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diagFrame

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSShift
