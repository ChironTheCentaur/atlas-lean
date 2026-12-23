/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrderVectors
public import Mathlib

/-!
# Tests for `Scaling.OddOrder` and `Scaling.OddOrderVectors`

Necessity controls (each backs a FALSE-statement plant of the gate):
* the exponent `4` in `inv_pow_four_le_fourierWeight`: at `p = (10, 10)` the exponent `3` fails.
* the real-axis agreement in `entire_of_rect_charts`: with `G = 0` and `Q = 1` no entire `F` equals
  `Q` on `ℝ` and obeys the chart bounds.
* the margin `π/8 < a₀` in `frames_cover`: at `a₀ = π/10` the point `π/8` is in no chart.

Consistency control: the hypotheses of `eq_one_of_move` are jointly satisfiable (zero groups,
`Q = 0`, Qiu's constants `μ = 6/5`, `a₀ = π/3`).

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.OddOrder

open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.ReflectionSemigroup
open Complex Set Filter Topology
open scoped Real

/-- Control: the exponent `4` cannot be lowered to `3`. -/
example : ¬ ((1 + (|((10 : ℤ) : ℝ)| + |((10 : ℤ) : ℝ)|)) ^ 3)⁻¹ ≤ fourierWeight (10, 10) := by
  unfold fourierWeight; norm_num

/-- Control: without the real-axis agreement, the gluing conclusion fails (`G = 0`, `Q = 1`). -/
example : ¬ ∃ F : ℂ → ℂ, (∀ x : ℝ, F x = (fun _ : ℝ => (1 : ℂ)) x) ∧
    ∀ k : ℕ, ∀ {t B : ℝ}, t < (fun _ : ℕ => (1 : ℝ)) k →
      (∀ α ∈ frames, ∀ z ∈ rect (π / 3) ((fun _ : ℕ => (1 : ℝ)) k),
        ‖(fun _ _ _ => (0 : ℂ)) α k z‖ ≤ B) → ∀ θ : ℂ, |θ.im| = t → ‖F θ‖ ≤ B := by
  rintro ⟨F, hFQ, hB⟩
  have h := hB 0 (t := 0) (B := 0) (by norm_num) (fun _ _ _ _ => by simp) (0 : ℂ) (by simp)
  have h1 := hFQ 0
  simp only [ofReal_zero] at h1
  rw [h1] at h
  norm_num at h

/-- Control: the margin `π/8 < a₀` cannot be lowered to `π/16`: at `a₀ = π/10`, `π/8` is in no
chart. -/
example : ¬ ∀ x : ℝ, ∃ c ∈ frames, x ∈ Ioo (c - π / 10) (c + π / 10) := by
  intro h
  obtain ⟨c, ⟨n, rfl⟩, h1, h2⟩ := h (π / 8)
  have hπ := Real.pi_pos
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-- Consistency control: `eq_one_of_move`'s hypotheses hold for zero groups and `Q = 0`. -/
example : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = (fun _ : ℝ => (0 : ℂ)) x) ∧
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop, ∀ θ : ℂ, |θ.im| = ((k : ℝ) + 2) - 2 →
      ‖F θ‖ ≤ Real.exp ((2 * (6 / 5) + ε k) * (((k : ℝ) + 2) - 2)) := by
  have hcos : 0 < Real.cos (6 / 5 * (π / 3)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have he : 0 < 1 - Real.exp (-(2 * (6 / 5 : ℝ))) := by
    have : Real.exp (-(2 * (6 / 5 : ℝ))) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  set K₀ : ℝ := (Real.cos (6 / 5 * (π / 3)) * (1 - Real.exp (-(2 * (6 / 5 : ℝ)))))⁻¹
  have hK : 1 ≤ K₀ * Real.cos (6 / 5 * (π / 3)) * (1 - Real.exp (-(2 * (6 / 5 : ℝ)))) := by
    simp only [K₀]; rw [mul_assoc, inv_mul_cancel₀ (by positivity)]
  have hR : ∀ (h : ℝ) (U : ℝ → ℂ →L[ℂ] ℂ) (i : ℤ × ℤ),
      offsetCoeff (fun _ => 1) (moveR (0 : ℂ →L[ℂ] ℂ) U (0 : ℂ → ℂ) h) i = fun _ => 0 := by
    intro h U i; funext z; simp [offsetCoeff, moveR, invSemi]
  have hL : ∀ (h : ℝ) (U : ℝ → ℂ →L[ℂ] ℂ) (i : ℤ × ℤ),
      offsetCoeff (fun _ => 1) (moveL (0 : ℂ →L[ℂ] ℂ) U (0 : ℂ → ℂ) h) i = fun _ => 0 := by
    intro h U i; funext z; simp [offsetCoeff, moveL, invSemi]
  refine eq_one_of_move (Q := fun _ => 0) (μ := 6 / 5) (a₀ := π / 3) (K₀ := K₀) (by norm_num)
    (by nlinarith [Real.pi_pos]) (by
      rw [show π / (2 * (6 / 5 : ℝ)) = 5 * π / 12 by ring]; nlinarith [Real.pi_pos]) hK
    (Y₀ := fun k => (k : ℝ) + 2) (fun k => by simp)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    (N := fun k => ⌈K₀ * Real.exp (6 / 5 * ((k : ℝ) + 2))⌉₊) (fun k => Nat.le_ceil _)
    (cs := 1) (C := 1) one_pos one_pos (a := fun _ => 1) (fun _ => one_pos) (by simp)
    (Cm := 1) (C₀ := 0) (C₁ := 0) one_pos le_rfl le_rfl
    (0 : ℂ →L[ℂ] ℂ) (fun _ => (0 : ℂ →L[ℂ] ℂ)) (fun _ => (0 : ℂ → ℂ)) (fun _ => (0 : ℂ → ℂ))
    (fun _ => 1) (fun _ => 0)
    (fun _ => by simp) (fun _ _ _ => 0) ?_ ?_ ?_ ?_
  · intro α k i
    rw [hL]
    exact ⟨diffContOnCl_const, fun z _ _ => by
      rw [norm_zero]; exact mul_nonneg zero_le_one (fourierWeight_nonneg _)⟩
  · intro α k i
    rw [hR]
    exact ⟨diffContOnCl_const, fun z _ _ => by simp⟩
  · intro α k n q x _
    rw [hR]; simp
  · intro α _ k x _
    simp [hR, hL]

/--
info: 'StatMech.Ising.Scaling.OddOrder.inv_pow_four_le_fourierWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inv_pow_four_le_fourierWeight

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.norm_D_Wp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ChartPairing.norm_D_Wp_le

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.pairing_holo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ChartPairing.pairing_holo

/--
info: 'StatMech.Ising.Scaling.OddOrder.frames_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms frames_cover

/--
info: 'StatMech.Ising.Scaling.OddOrder.entire_of_rect_charts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms entire_of_rect_charts

/--
info: 'StatMech.Ising.Scaling.OddOrder.exists_rate_of_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_rate_of_isLittleO

/--
info: 'StatMech.Ising.Scaling.OddOrder.eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_one

/--
info: 'StatMech.Ising.Scaling.OddOrder.CutDecay.mono_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CutDecay.mono_rate

/--
info: 'StatMech.Ising.Scaling.OddOrder.CutDecay.apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CutDecay.apply

/--
info: 'StatMech.Ising.Scaling.OddOrder.cutDecay_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cutDecay_rect

/--
info: 'StatMech.Ising.Scaling.OddOrder.differentiableOn_moveR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms differentiableOn_moveR

/--
info: 'StatMech.Ising.Scaling.OddOrder.differentiableOn_moveL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms differentiableOn_moveL

/--
info: 'StatMech.Ising.Scaling.OddOrder.hol_moveR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hol_moveR

/--
info: 'StatMech.Ising.Scaling.OddOrder.norm_moveR_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_moveR_le

/--
info: 'StatMech.Ising.Scaling.OddOrder.eq_one_of_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_one_of_move

/--
info: 'StatMech.Ising.Scaling.OddOrder.norm_moveR_le_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_moveR_le_uniform

/--
info: 'StatMech.Ising.Scaling.OddOrder.norm_moveL_le_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_moveL_le_uniform

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.OddOrder
