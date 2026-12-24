/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenCharts
public import Mathlib

/-!
# Tests for `Scaling.TruncatedEvenCharts`

* The cost of a truncation difference at `M δ` is the statement shape of the S-cost difference
  bound: `CostRealInput (D' - D)` unfolds to `‖|D'_n - D_n|^N W_q(x)‖ ≤ C₁ w_q (M δ)^N`.
* Falsity control for the gate's false plant: `costM² (C₀² + C₁²) = C² (C₀² + C₁²) a h^{-4}` (one
  power of `a`) fails at `C = C₀ = 1`, `C₁ = 0`, `a = 2`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenCharts

open StatMech.Ising.Scaling.TruncatedEvenCharts StatMech.Ising.Scaling.BlockInputs
open StatMech.Ising.Scaling.DyadicGaussianSum StatMech.Ising.Scaling.OddOrder

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D D' : ℤ × ℤ → H →L[ℂ] H) (W : ℤ × ℤ → ℂ → H) (a M δ C₁ : ℝ) (N : ℕ) :
    CostRealInput (fun n => D' n - D n) W a N (M * δ) C₁ ↔
      ∀ n q, ∀ x : ℝ, |x| ≤ a → ‖((slabAbs (D' n - D n)) ^ N : H →L[ℂ] H) (W q x)‖ ≤
        C₁ * ((1 + (|(q.1 : ℝ)| + |(q.2 : ℝ)|)) ^ 4)⁻¹ * (M * δ) ^ N := Iff.rfl

/-- Falsity control: with one power of `a` the product of the edge costs is wrong. -/
example : ¬ (∀ {C cs μ Y₀ a C₀ C₁ : ℝ} (j : ℤ),
    costM C cs μ Y₀ a j * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) *
        (costM C cs μ Y₀ a j * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) =
      C ^ 2 * (C₀ ^ 2 + C₁ ^ 2) * a * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) := by
  intro h
  have h1 := h (C := 1) (cs := 1) (μ := 1) (Y₀ := 2) (a := 2) (C₀ := 1) (C₁ := 0) 0
  rw [costM_sq_mul] at h1
  have hp : 0 < (hEven 1 1 (2 - 2) ((2 : ℝ) ^ (0 : ℤ)))⁻¹ ^ 4 :=
    pow_pos (inv_pos.mpr (hEven_pos one_pos (zpow_pos two_pos 0))) 4
  nlinarith

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.eq_two_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.eq_two_of_charts
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.eq_two_of_truncations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.eq_two_of_truncations
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.summable_and_tsum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.summable_and_tsum_le
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.uniformCauchySeqOn_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.uniformCauchySeqOn_of_le
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.blockFn_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.blockFn_sub
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.blockHyp_of_cost₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.blockHyp_of_cost₂
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.eq_two_of_cost_truncations_offCentre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.eq_two_of_cost_truncations_offCentre
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.eq_two_of_truncations_qiu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.eq_two_of_truncations_qiu

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenCharts.blockFn_subW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenCharts.blockFn_subW

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenCharts
