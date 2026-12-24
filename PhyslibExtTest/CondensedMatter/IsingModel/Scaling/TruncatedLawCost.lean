/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedLawCost
public import Mathlib

/-!
# Tests for `Scaling.TruncatedLawCost`

* The T2 `hcost` of eq. `(one)` is `WeightedCost` with `w = fourierWeight` (definitional).
* Falsity control for the gate's false plant (tail at the larger level `L'`): pointwise,
  `‖truncC 2 z - truncC 1 z‖ ≤ ‖z‖ 1{‖z‖ > 2}` fails at `z = 3/2`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedLawCost

open StatMech.Ising.Scaling.TruncatedLawCost StatMech.Ising.Scaling.SlabInsertion
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.AngleCharts

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : ℤ × ℤ → E →L[ℂ] E) (W : ℤ × ℤ → ℂ → E) (a M C₁ : ℝ) (N : ℕ) :
    WeightedCost D W a N M C₁ fourierWeight ↔
      ∀ n q, ∀ x : ℝ, |x| ≤ a → ‖((slabAbs (D n)) ^ N : E →L[ℂ] E) (W q x)‖ ≤
        C₁ * fourierWeight q * M ^ N := Iff.rfl

/-- Falsity control: the tail at the larger level does not dominate the difference. -/
example : ¬ (‖truncC (lev 1) ((3 / 2 : ℝ) : ℂ) - truncC (lev 0) ((3 / 2 : ℝ) : ℂ)‖ ≤
    if lev 1 < ‖((3 / 2 : ℝ) : ℂ)‖ then ‖((3 / 2 : ℝ) : ℂ)‖ else 0) := by
  have h1 : truncC (lev 1) ((3 / 2 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) :=
    truncC_of_le (lev_pos 1) (by simp [lev]; norm_num)
  have h0 : truncC (lev 0) ((3 / 2 : ℝ) : ℂ) = 1 := by
    simp only [truncC, lev, Complex.norm_real]
    norm_num
  rw [h1, h0]
  split_ifs with h
  · simp only [lev, Complex.norm_real] at h; norm_num at h
  · norm_num

/--
info: 'StatMech.Ising.Scaling.TruncatedLawCost.ae_norm_truncLp_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedLawCost.ae_norm_truncLp_sub_le
/--
info: 'StatMech.Ising.Scaling.TruncatedLawCost.norm_truncBlockSlab_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedLawCost.norm_truncBlockSlab_cost
/--
info: 'StatMech.Ising.Scaling.TruncatedLawCost.norm_truncBlockSlab_sub_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedLawCost.norm_truncBlockSlab_sub_cost
/--
info: 'StatMech.Ising.Scaling.TruncatedLawCost.weightedCost_trunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedLawCost.weightedCost_trunc
/--
info: 'StatMech.Ising.Scaling.TruncatedLawCost.weightedCost_trunc_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedLawCost.weightedCost_trunc_sub

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedLawCost
