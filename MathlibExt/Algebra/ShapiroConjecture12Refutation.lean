/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to Shapiro's Conjecture 12 (Katkova–Tyaglov–Vishnyakova 2025)

We construct the degree-4 real polynomial `p(x) = x⁴ / 4 + x² / 2 + 1` of Katkova, Tyaglov and
Vishnyakova (*Some generalizations of the Hawaii conjecture and beyond*, Complex Anal. Oper.
Theory 19 (2025), Proposition 2.11), showing that both `p` and
`G₁(p) = (deg p - 1) (p')² - (deg p) p p''` have no real roots.
-/

namespace MathlibExt.Algebra.ShapiroConjecture12Refutation

open Polynomial

private noncomputable def counterexamplePoly : ℝ[X] :=
  C (1 / 4 : ℝ) * X ^ 4 + C (1 / 2 : ℝ) * X ^ 2 + 1

private lemma counterexamplePoly_natDegree : counterexamplePoly.natDegree = 4 := by
  dsimp only [counterexamplePoly]
  compute_degree!

private lemma counterexamplePoly_deriv :
    derivative counterexamplePoly = X ^ 3 + X := by
  dsimp only [counterexamplePoly]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_one, add_zero]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  norm_num

private lemma counterexamplePoly_deriv2 :
    derivative (derivative counterexamplePoly) = C 3 * X ^ 2 + 1 := by
  rw [counterexamplePoly_deriv]
  simp only [derivative_add, derivative_X_pow, derivative_X]
  norm_num

@[expose] public section

/-- **Katkova–Tyaglov–Vishnyakova counterexample to Shapiro's Conjecture 12.** The degree-4 real
polynomial `p(x) = x⁴ / 4 + x² / 2 + 1` satisfies `4 ≤ deg p`, `Even (deg p)`, and both `p` and
`G₁(p) = (deg p - 1) (p')² - (deg p) p p''` have zero real roots. -/
public theorem exists_evenDegree_no_real_roots :
    ∃ p : ℝ[X], 4 ≤ p.natDegree ∧ Even p.natDegree ∧
      Multiset.card (((p.natDegree : ℝ) - 1) • derivative p ^ 2 -
        (p.natDegree : ℝ) • (p * derivative (derivative p))).roots = 0 ∧
      Multiset.card p.roots = 0 := by
  refine ⟨counterexamplePoly, ?_, ?_, ?_, ?_⟩
  · rw [counterexamplePoly_natDegree]
  · rw [counterexamplePoly_natDegree]; exact ⟨2, rfl⟩
  · set G : ℝ[X] :=
      ((counterexamplePoly.natDegree : ℝ) - 1) • derivative counterexamplePoly ^ 2 -
        (counterexamplePoly.natDegree : ℝ) •
          (counterexamplePoly * derivative (derivative counterexamplePoly))
    have hG_eval : ∀ x : ℝ, G.eval x = -(x ^ 4 + 11 * x ^ 2 + 4) := fun x => by
      dsimp only [G]
      rw [counterexamplePoly_natDegree, counterexamplePoly_deriv2, counterexamplePoly_deriv]
      simp only [smul_eq_C_mul, eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_one,
        counterexamplePoly, eval_C]
      ring
    have hG_roots : G.roots = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
      have h0 : G.eval x = 0 := (mem_roots (by
        intro hG0
        have := hG_eval 0
        rw [hG0, eval_zero] at this
        norm_num at this)).mp hx
      rw [hG_eval] at h0
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    rw [hG_roots, Multiset.card_zero]
  · have hp_eval : ∀ x : ℝ, counterexamplePoly.eval x = x ^ 4 / 4 + x ^ 2 / 2 + 1 := fun x => by
      simp only [counterexamplePoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      ring
    have hp_roots : counterexamplePoly.roots = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
      have h0 : counterexamplePoly.eval x = 0 := (mem_roots (by
        intro hp0
        have := hp_eval 0
        rw [hp0, eval_zero] at this
        norm_num at this)).mp hx
      rw [hp_eval] at h0
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    rw [hp_roots, Multiset.card_zero]

end

end MathlibExt.Algebra.ShapiroConjecture12Refutation
