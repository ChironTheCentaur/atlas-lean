/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenOrder
public import Mathlib

/-!
# Tests for `Scaling.EvenOrder`

* Control for `gauss_shift_le`: the factor `1/2` is needed (`c = 1`, `t = 2`, `y = 1`, `Y = 1`:
  `e^{-1} > e · e^{-4}`).
* Control for `onePlusExp_shift_le`: the factor `e^Y` is needed (`Y = 1`, `s = 0`).
* An instance of `eq_two` with Qiu's even-order `μ = 6/5`, `a₀ = π/3`, the zero block family, so
  that the hypotheses can be met.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.EvenOrder

open Complex Set Filter Topology
open StatMech.Ising.Scaling.EvenOrder StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.DyadicGaussianSum

/-- The factor `1/2` in `gauss_shift_le` cannot be dropped. -/
theorem control_gauss_shift_half :
    ¬ ∀ c t y Ym : ℝ, 0 ≤ c → |y| ≤ Ym →
      Real.exp (-c * (t - y) ^ 2) ≤ Real.exp (c * Ym ^ 2) * Real.exp (-c * t ^ 2) := by
  intro h
  have := h 1 2 1 1 zero_le_one (by norm_num)
  rw [← Real.exp_add] at this
  have := Real.exp_le_exp.mp this
  norm_num at this

/-- The factor `e^Y` in `onePlusExp_shift_le` cannot be dropped. -/
theorem control_onePlusExp_shift :
    ¬ ∀ Y s : ℝ, 0 ≤ Y → 1 + Real.exp (Y - s) ≤ 1 + Real.exp (0 - s) := by
  intro h
  have := h 1 0 zero_le_one
  have h2 := Real.exp_le_exp.mp (by linarith : Real.exp (1 - 0) ≤ Real.exp (0 - 0))
  norm_num at h2

/-- The zero block family is a `DyadicChart`. -/
noncomputable def zeroChart (a₀ μ cs c Kb Y₀ : ℝ) (hcs : 0 < cs) (hKb : 0 ≤ Kb) :
    DyadicChart a₀ μ cs c Kb Y₀ where
  G := fun _ _ => 0
  hG := fun _ => differentiableOn_const 0
  norm_G := fun j _ _ => by
    rw [norm_zero]
    have := hEven_pos (μ := μ) (Y := Y₀ - 2) hcs (zpow_pos two_pos j)
    positivity

/-- An instance of `eq_two` (`μ = 6/5`, `a₀ = π/3`, `Y₀(k) = k + 2`). -/
example : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = (0 : ℂ)) ∧
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop, ∀ θ : ℂ,
      |θ.im| = ((k : ℝ) + 2) - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * (6 / 5) + ε k) * (((k : ℝ) + 2) - 2)) := by
  have ha₀ : Real.pi / 8 < Real.pi / 3 := by
    have := Real.pi_pos; linarith
  refine eq_two (Q := fun _ => 0) (μ := 6 / 5) (a₀ := Real.pi / 3) (cs := 1 / 100) (c := 1)
    (K := 1) (Y₀ := fun k => (k : ℝ) + 2) (a := fun _ => 1) (by norm_num) ha₀ (by norm_num)
    one_pos one_pos (fun k => by simp) (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop) (fun _ => one_pos) (by simp)
    (fun _ k => zeroChart _ _ _ _ _ _ (by norm_num) (by norm_num)) ?_
  intro α _ k x _
  simp [DyadicChart.chartFn, zeroChart]

/--
info: 'StatMech.Ising.Scaling.EvenOrder.gauss_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gauss_shift_le

/--
info: 'StatMech.Ising.Scaling.EvenOrder.summable_hEven_gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_hEven_gauss

/--
info: 'StatMech.Ising.Scaling.EvenOrder.DyadicChart.chart_holo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DyadicChart.chart_holo

/--
info: 'StatMech.Ising.Scaling.EvenOrder.DyadicChart.norm_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DyadicChart.norm_chart_le

/--
info: 'StatMech.Ising.Scaling.EvenOrder.eq_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_two

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.EvenOrder
