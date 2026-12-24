/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepStrip
public import Mathlib

/-!
# Tests for `Scaling.LawSepStrip`

Axiom audit of 11 declarations (standard axioms only), the match with `PinnedEq.eqOne` and a non-vacuous instance.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepStrip

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.offW_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.offW_congr

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddLeft

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddLeft_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddLeft_rot

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddRight_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddRight_rot

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddL_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddL_zero

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddR_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddR_zero

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_rotTest_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_rotTest_odd

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_oddStripInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_oddStripInputs

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.eqOne_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.eqOne_smooth

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_smooth_group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_smooth_group

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddConfig_smooth_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddConfig_smooth_nonzero

open StatMech.Ising.Scaling StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.AngularInduction (PinnedEq OddConfig two_lt_three qiuμ)
open scoped ContDiff Real

/-- `eqOne_smooth` proves the statement of the field `PinnedEq.eqOne`, on smooth configurations. -/
example {i j : Fin 3} {hij : i ≠ j} (P : PinnedEq hij) (m : ℕ)
    (hrot : RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m))
    (c : OddConfig 3 m i j) (hsm : ∀ l, ContDiff ℝ ∞ (c.gm.g l))
    (hsp : ∀ l, ContDiff ℝ ∞ (c.gp.g l)) :
    P.eqOne m hrot c = eqOne_smooth hij m hrot c hsm hsp := rfl

/-- Its hypotheses on the configuration hold for some configuration with nonzero tests. -/
example {i j : Fin 3} (hij : i ≠ j) (m : ℕ)
    (hrot : RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m)) :
    ∃ c : OddConfig 3 m i j, (∀ l, c.gm.g l ≠ 0) ∧ (∀ l, c.gp.g l ≠ 0) ∧
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ x : ℝ, F x = AngularInduction.oddQ hij AngularInduction.isingSepDensity m c x := by
  obtain ⟨c, h1, h2, h3, h4, -⟩ := oddConfig_smooth_nonzero (d := 3) hij m
  obtain ⟨F, hF, hQ, -⟩ := eqOne_smooth hij m hrot c h1 h2
  exact ⟨c, h3, h4, F, hF, hQ⟩

/-- The rate of the strip fits the sector: `π / (2μ) + π/128 < π/2` at `μ = 6/5`. -/
example : π / (2 * qiuμ) + π / 128 < π / 2 := by
  have := Real.pi_pos
  have e : π / (2 * qiuμ) = 5 * π / 12 := by unfold qiuμ; ring
  rw [e]; linarith

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepStrip
