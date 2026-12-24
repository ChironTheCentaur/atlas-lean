/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStripInputs
public import Mathlib

/-!
# Tests for `Scaling.LawStripInputs`

Axiom audit of the headlines (standard axioms only), and non-vacuity: the numerical hypotheses of
`eq_one_of_chart_tests` hold together at `μ = 3`, and a nonzero bump satisfies `RotTest` for a
range `r` with `π / (2μ) < r`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawStripInputs

open StatMech.Ising.Scaling.LawStripRep

/--
info: 'StatMech.Ising.Scaling.LawStripRep.coordSetup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coordSetup

/--
info: 'StatMech.Ising.Scaling.LawStripRep.diagSetup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diagSetup

/--
info: 'StatMech.Ising.Scaling.LawStripRep.VectorInput.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms VectorInput.mono

/--
info: 'StatMech.Ising.Scaling.LawStripRep.exists_bound_rotTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_bound_rotTest

/--
info: 'StatMech.Ising.Scaling.LawStripRep.exists_vectorInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_vectorInput

/--
info: 'StatMech.Ising.Scaling.LawStripRep.exists_height_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_height_threshold

/--
info: 'StatMech.Ising.Scaling.LawStripRep.exists_vectorInputs_heights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_vectorInputs_heights

/--
info: 'StatMech.Ising.Scaling.LawStripRep.eq_one_of_chart_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_one_of_chart_tests

open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open scoped Real ContDiff

/-- The numerical hypotheses of `eq_one_of_chart_tests` are satisfiable together. -/
example : ∃ μ a₀ K₀ aV r cs : ℝ, 1 ≤ μ ∧ π / (2 * μ) < aV ∧ aV < r ∧ r ≤ 6 / 5 ∧ π / 8 < a₀ ∧ a₀ ≤ π / (2 * μ) ∧
    1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))) ∧ 0 < cs ∧ cs ≤ 1 / 8 := by
  have hc : 0 < Real.cos (3 * (π / 7)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have he : 0 < 1 - Real.exp (-(2 * 3) : ℝ) := by
    have : Real.exp (-(2 * 3) : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  refine ⟨3, π / 7, (Real.cos (3 * (π / 7)) * (1 - Real.exp (-(2 * 3))))⁻¹, 1, 6 / 5, 1 / 8,
    by norm_num, by linarith [Real.pi_lt_d2], by norm_num, le_rfl, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], ?_, by norm_num, le_rfl⟩
  rw [mul_assoc, inv_mul_cancel₀ (mul_pos hc he).ne']

/-- A nonzero test satisfies `RotTest` over the coordinate mirror with `r = 6/5`. -/
example {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∃ f : Fin 1 → (Fin d → ℝ) → ℝ, RotTest (coordSetup hij).C 3 (1 / 10) (6 / 5) f ∧
      ∃ z, f 0 z ≠ 0 := by
  let b : ContDiffBump (Pi.single i 2 : Fin d → ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hb : ∀ z, b z ≠ 0 → ∀ l, |z l - (Pi.single i 2 : Fin d → ℝ) l| < 1 / 4 := by
    intro z hz l
    have h1 : z ∈ Metric.ball (Pi.single i 2 : Fin d → ℝ) (1 / 4) := by
      have h2 : z ∈ Function.support b := hz
      rwa [b.support_eq] at h2
    exact (norm_le_pi_norm (z - Pi.single i 2) l).trans_lt (by rwa [← dist_eq_norm])
  refine ⟨fun _ => b, ⟨fun _ => b.contDiff, fun _ z hz l => ?_,
    fun p q hpq => absurd (Subsingleton.elim p q) hpq, fun _ s hs z hz => ?_⟩,
    Pi.single i 2, ?_⟩
  · have h1 := abs_lt.1 (hb z hz l)
    have h2 : 0 ≤ (Pi.single i 2 : Fin d → ℝ) l ∧ (Pi.single i 2 : Fin d → ℝ) l ≤ 2 := by
      by_cases h : l = i
      · subst h; simp
      · simp [h]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hi := abs_lt.1 (hb _ hz i)
    have hj := abs_lt.1 (hb _ hz j)
    change -(1 / 4) < planeRot i j (-s) z i - _ ∧ planeRot i j (-s) z i - _ < _ at hi
    change -(1 / 4) < planeRot i j (-s) z j - _ ∧ planeRot i j (-s) z j - _ < _ at hj
    simp only [planeRot, ite_true, hij.symm, ite_false, Real.cos_neg, Real.sin_neg,
      Pi.single_eq_same, ne_eq, not_false_eq_true, Pi.single_eq_of_ne] at hi hj
    change 1 / 10 ≤ z i
    have hcos : (28 : ℝ) / 100 ≤ Real.cos s := by
      have := Real.one_sub_sq_div_two_le_cos (x := s)
      have h2 := abs_lt.1 hs
      nlinarith
    have hsin := abs_le.1 (Real.abs_sin_le_one s)
    have hsc := Real.sin_sq_add_cos_sq s
    have e : z i = Real.cos s * (Real.cos s * z i - -Real.sin s * z j) -
        Real.sin s * (-Real.sin s * z i + Real.cos s * z j) := by linear_combination -(z i) * hsc
    rw [e]
    generalize Real.cos s * z i - -Real.sin s * z j = u at hi
    generalize -Real.sin s * z i + Real.cos s * z j = v at hj
    have h1 : Real.sin s * v ≤ 1 / 4 := by
      have : |Real.sin s * v| ≤ 1 * (1 / 4) := by
        rw [abs_mul]
        exact mul_le_mul (Real.abs_sin_le_one s) (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_nonneg _) zero_le_one
      linarith [le_abs_self (Real.sin s * v)]
    nlinarith
  · exact (b.pos_of_mem_ball (Metric.mem_ball_self (by norm_num [b]))).ne'

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawStripInputs
