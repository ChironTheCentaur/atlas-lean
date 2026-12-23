/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffsetFourierDecay
public import Mathlib

/-!
# Tests for `Scaling.OffsetFourierDecay`

Necessity controls (each backs a FALSE-statement plant of the gate):
* the factor `2` in `norm_byParts_sq_le`: at `n = 1` the factor `1` fails (`4/π² > 1/4`).
* the factor `16` in `norm_squareCoeff_le_of_le`: the constant `1` has zero-mode coefficient `16`,
  so `8` fails.

Consistency control: the hypotheses of `offsetFourierDecay_of_derivs` are jointly satisfiable
(`W = 0`, all derivative data `0`).

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.OffsetFourierDecay

open StatMech.Ising.Scaling.OffsetFourierDecay StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open Complex Set MeasureTheory
open scoped Real

/-- Control: the factor `2` in `norm_byParts_sq_le` cannot be lowered to `1`. -/
example : ¬ ‖byParts 1 * byParts 1‖ ≤ 1 * ((1 + |((1 : ℤ) : ℝ)|) ^ 2)⁻¹ := by
  have hnorm : ‖byParts 1 * byParts 1‖ = 4 / (π * π) := by
    rw [byParts, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  rw [hnorm]
  have h4 : π < 4 := by linarith [Real.pi_lt_d2]
  have hp := Real.pi_pos
  rw [not_le, show ((1 : ℤ) : ℝ) = 1 by norm_num, abs_one, lt_div_iff₀ (by positivity)]
  nlinarith

/-- Control: the factor `16` in `norm_squareCoeff_le_of_le` cannot be lowered to `8`. -/
example : ¬ ‖squareCoeff (fun _ => (1 : ℂ)) (0, 0)‖ ≤ 8 * 1 := by
  have : squareCoeff (fun _ => (1 : ℂ)) (0, 0) = 16 := by
    simp only [squareCoeff, phase, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero,
      mul_one, smul_eq_mul]
    rw [setIntegral_const, volume_real_square]
    norm_num
  rw [this]; norm_num

/-- Consistency control: `offsetFourierDecay_of_derivs` applies to `W = 0`. -/
example : OffsetFourierDecay (fun _ => 1) (fun (_ : ℝ × ℝ) (_ : ℂ) => (0 : ℂ)) 1 1 0 := by
  have h := offsetFourierDecay_of_derivs (E := ℂ) (χ := fun _ => 1)
    (W := fun (_ : ℝ × ℝ) (_ : ℂ) => (0 : ℂ)) (a := 1) (Y := 1) (M := 0)
    (fun z _ => ⟨{ f1 := 0, f11 := 0, f2 := 0, f22 := 0, f112 := 0, f1122 := 0
                   cont := by simp only [smul_zero]; exact continuous_const
                   cont1 := continuous_const, cont11 := continuous_const
                   cont2 := continuous_const, cont22 := continuous_const
                   cont112 := continuous_const, cont1122 := continuous_const
                   d1 := fun _ _ => by simpa using hasDerivAt_const _ (0 : ℂ)
                   d11 := fun _ _ => by simpa using hasDerivAt_const _ (0 : ℂ)
                   d2 := fun _ _ => by simpa using hasDerivAt_const _ (0 : ℂ)
                   d22 := fun _ _ => by simpa using hasDerivAt_const _ (0 : ℂ)
                   d112 := fun _ _ => by simpa using hasDerivAt_const _ (0 : ℂ)
                   d1122 := fun _ _ => by simpa using hasDerivAt_const _ (0 : ℂ)
                   vanish := fun _ _ => by simp }, fun _ => by simp⟩)
    (fun _ => by simpa using diffContOnCl_const)
  simpa using h

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.integral_phase_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_phase_smul_eq

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.integral_phase_smul_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_phase_smul_eq_twice

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.norm_byParts_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_byParts_sq_le

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.norm_squareCoeff_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_squareCoeff_le_of_le

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.squareCoeff_eq_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms squareCoeff_eq_fst

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.squareCoeff_eq_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms squareCoeff_eq_snd

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.norm_squareCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_squareCoeff_le

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.offsetCoeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetCoeff_eq

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.diffContOnCl_offsetCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diffContOnCl_offsetCoeff

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.offsetFourierDecay_of_derivs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetFourierDecay_of_derivs

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.offsetFourierDecay_moveR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetFourierDecay_moveR

/--
info: 'StatMech.Ising.Scaling.OffsetFourierDecay.offsetFourierDecay_moveL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetFourierDecay_moveL

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.OffsetFourierDecay
