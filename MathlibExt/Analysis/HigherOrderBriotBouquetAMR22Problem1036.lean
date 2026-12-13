/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Refutation of Hayman–Lingham Problem 1.36 (higher-order Briot–Bouquet equations)

Proves `entireSolutionsInClassW_refuted` using the entire function
`y(z) = exp z + exp (I * z)`, which satisfies `y⁽⁴⁾ = y` (`n = 4`, `F = X₀ - X₁ ≠ 0`).
The function `y` has no nonzero period on any pair of points `z₁, z₂` with
`exp ((1 - I) * (z₁ - z₂)) ≠ 1`, ruling out both doubly periodic functions and rational functions
of a single exponential `R(exp (a * z))` (which have period `2 π i / a` off the poles), while its
exponential growth along the positive real axis rules out rational functions `P(z) / Q(z)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.HigherOrderBriotBouquetAMR22Problem1036Wanted

/-- The class `W` of Eremenko–Liao–Ng, for an entire function `y`: `y` is doubly periodic
(two `ℝ`-linearly independent periods), or a rational function `P/Q`, or `R(e^{az})` for a
rational `R = P/Q` and `a ≠ 0`; the identities are required away from the (finitely many, resp.
discrete) zeros of the denominator. -/
def IsInClassW (y : ℂ → ℂ) : Prop :=
  (∃ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] ∧ ∀ z, y (z + ω₁) = y z ∧ y (z + ω₂) = y z) ∨
    (∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ z, Q.eval z ≠ 0 → y z = P.eval z / Q.eval z) ∨
    ∃ a : ℂ, a ≠ 0 ∧ ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ z, Q.eval (Complex.exp (a * z)) ≠ 0 →
      y z = P.eval (Complex.exp (a * z)) / Q.eval (Complex.exp (a * z))

/-- Eremenko's question (Hayman–Lingham Problem 1.36), for entire solutions: for every `n ≥ 1` and
every nonzero polynomial `F` in two variables, every entire solution `y` of `F(y⁽ⁿ⁾, y) = 0` is an
elliptic function, a rational function of an exponential, or a rational function (class `W`). -/
def entireSolutionsInClassW : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin 2) ℂ, F ≠ 0 → ∀ y : ℂ → ℂ, Differentiable ℂ y →
    (∀ z, MvPolynomial.eval ![iteratedDeriv n y z, y z] F = 0) → IsInClassW y

private noncomputable def counterY (z : ℂ) : ℂ :=
  Complex.exp z + Complex.exp (Complex.I * z)

private theorem differentiable_counterY : Differentiable ℂ counterY :=
  Complex.differentiable_exp.add (Complex.differentiable_exp.comp (differentiable_id.const_mul _))

private theorem hasDerivAt_exp_I_mul (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * w))
      (Complex.I * Complex.exp (Complex.I * z)) z := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I z := by
    simpa using (hasDerivAt_id z).const_mul Complex.I
  have h2 := (Complex.hasDerivAt_exp (Complex.I * z)).comp z h1
  simpa [Function.comp_def, mul_comm] using h2

private theorem iteratedDeriv_four_counterY (z : ℂ) : iteratedDeriv 4 counterY z = counterY z := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero]
  have hd1 : deriv counterY = fun w => Complex.exp w + Complex.I * Complex.exp (Complex.I * w) := by
    funext w
    exact ((Complex.hasDerivAt_exp w).add (hasDerivAt_exp_I_mul w)).deriv
  have hd2 : deriv (deriv counterY) = fun w => Complex.exp w - Complex.exp (Complex.I * w) := by
    rw [hd1]
    funext w
    have h := (Complex.hasDerivAt_exp w).add ((hasDerivAt_exp_I_mul w).const_mul Complex.I)
    have heq : Complex.exp w + Complex.I * (Complex.I * Complex.exp (Complex.I * w)) =
        Complex.exp w - Complex.exp (Complex.I * w) := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [heq] at h
    exact h.deriv
  have hd3 : deriv (deriv (deriv counterY)) =
      fun w => Complex.exp w - Complex.I * Complex.exp (Complex.I * w) := by
    rw [hd2]
    funext w
    exact ((Complex.hasDerivAt_exp w).sub (hasDerivAt_exp_I_mul w)).deriv
  have hd4 : deriv (deriv (deriv (deriv counterY))) = counterY := by
    rw [hd3]
    funext w
    have h := (Complex.hasDerivAt_exp w).sub ((hasDerivAt_exp_I_mul w).const_mul Complex.I)
    have heq : Complex.exp w - Complex.I * (Complex.I * Complex.exp (Complex.I * w)) =
        counterY w := by
      rw [← mul_assoc, Complex.I_mul_I]; unfold counterY; ring
    rw [heq] at h
    exact h.deriv
  rw [hd4]

private theorem no_nonzero_period_two_pts {T z₁ z₂ : ℂ} (hT : T ≠ 0)
    (h1 : counterY (z₁ + T) = counterY z₁) (h2 : counterY (z₂ + T) = counterY z₂)
    (hsep : Complex.exp ((1 - Complex.I) * (z₁ - z₂)) ≠ 1) : False := by
  let c₁ : ℂ := Complex.exp T - 1
  let c₂ : ℂ := Complex.exp (Complex.I * T) - 1
  have eq1 : c₁ * Complex.exp z₁ + c₂ * Complex.exp (Complex.I * z₁) = 0 := by
    have h1' : Complex.exp z₁ * Complex.exp T +
        Complex.exp (Complex.I * z₁) * Complex.exp (Complex.I * T) =
        Complex.exp z₁ + Complex.exp (Complex.I * z₁) := by
      simpa [counterY, mul_add, Complex.exp_add] using h1
    dsimp only [c₁, c₂]
    linear_combination h1'
  have eq2 : c₁ * Complex.exp z₂ + c₂ * Complex.exp (Complex.I * z₂) = 0 := by
    have h2' : Complex.exp z₂ * Complex.exp T +
        Complex.exp (Complex.I * z₂) * Complex.exp (Complex.I * T) =
        Complex.exp z₂ + Complex.exp (Complex.I * z₂) := by
      simpa [counterY, mul_add, Complex.exp_add] using h2
    dsimp only [c₁, c₂]
    linear_combination h2'
  have helim : c₁ * (Complex.exp z₁ * Complex.exp (Complex.I * z₂) -
      Complex.exp z₂ * Complex.exp (Complex.I * z₁)) = 0 := by
    linear_combination Complex.exp (Complex.I * z₂) * eq1 - Complex.exp (Complex.I * z₁) * eq2
  have hfac : Complex.exp z₁ * Complex.exp (Complex.I * z₂) -
      Complex.exp z₂ * Complex.exp (Complex.I * z₁) =
      Complex.exp (z₂ + Complex.I * z₁) * (Complex.exp ((1 - Complex.I) * (z₁ - z₂)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    congr 1
    ring
  rw [hfac] at helim
  have hne1 : Complex.exp (z₂ + Complex.I * z₁) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : Complex.exp ((1 - Complex.I) * (z₁ - z₂)) - 1 ≠ 0 := sub_ne_zero.mpr hsep
  have hc1 : c₁ = 0 := by
    rcases mul_eq_zero.mp helim with h | h
    · exact h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact (hne1 h').elim
      · exact (hne2 h').elim
  have hc2 : c₂ = 0 := by
    rw [hc1, zero_mul, zero_add] at eq1
    exact (mul_eq_zero.mp eq1).resolve_right (Complex.exp_ne_zero _)
  have hexp1 : Complex.exp T = 1 := sub_eq_zero.mp hc1
  have hexp2 : Complex.exp (Complex.I * T) = 1 := sub_eq_zero.mp hc2
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp2
  have hre : (Complex.I * T).re = 0 := by
    rw [hn]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hre2 : (Complex.I * T).re = -((m : ℝ) * (2 * Real.pi)) := by
    rw [hm]
    have : Complex.I * ((m : ℂ) * (2 * Real.pi * Complex.I)) =
        -(((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      calc Complex.I * ((m : ℂ) * (2 * ↑Real.pi * Complex.I))
          = (m : ℂ) * (2 * ↑Real.pi) * (Complex.I * Complex.I) := by ring
        _ = -((m : ℂ) * (2 * ↑Real.pi)) := by rw [Complex.I_mul_I]; ring
    rw [this]
    simp
  have hm0 : (m : ℝ) = 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hmZ : m = 0 := by exact_mod_cast hm0
  rw [hmZ, Int.cast_zero, zero_mul] at hm
  exact hT hm

private theorem poly_eval_norm_le (P : Polynomial ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖P.eval (x : ℂ)‖ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) * x ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (norm_nonneg _)

private theorem poly_eval_norm_ge (Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ x : ℝ, R₀ ≤ x → ‖Q.leadingCoeff‖ / 2 ≤ ‖Q.eval (x : ℂ)‖ := by
  have hlc : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  by_cases hd : Q.natDegree = 0
  · refine ⟨1, le_rfl, fun x _ => ?_⟩
    rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_one, pow_zero, mul_one]
    have hlead : Q.coeff 0 = Q.leadingCoeff := by rw [← hd]; rfl
    rw [hlead]
    linarith
  · let M : ℝ := ∑ i ∈ Finset.range Q.natDegree, ‖Q.coeff i‖
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨max 1 (2 * M / ‖Q.leadingCoeff‖ + 1), le_max_left _ _, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 * M / ‖Q.leadingCoeff‖ + 1 ≤ x := (le_max_right _ _).trans hx
    have hMx : M ≤ (‖Q.leadingCoeff‖ / 2) * x := by
      have : 2 * M / ‖Q.leadingCoeff‖ ≤ x := by linarith
      have := (div_le_iff₀ hlc).mp this
      linarith
    have htail : ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (x : ℂ) ^ i‖ ≤
        M * x ^ (Q.natDegree - 1) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' : i ≤ Q.natDegree - 1 := by
        have := Finset.mem_range.mp hi; omega
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hi') (norm_nonneg _)
    have hpow : x ^ Q.natDegree = x ^ (Q.natDegree - 1) * x := by
      conv_lhs => rw [show Q.natDegree = (Q.natDegree - 1) + 1 by omega, pow_succ]
    have htail' : ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (x : ℂ) ^ i‖ ≤
        (‖Q.leadingCoeff‖ / 2) * x ^ Q.natDegree := by
      calc ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (x : ℂ) ^ i‖
          ≤ M * x ^ (Q.natDegree - 1) := htail
        _ ≤ ((‖Q.leadingCoeff‖ / 2) * x) * x ^ (Q.natDegree - 1) := by gcongr
        _ = (‖Q.leadingCoeff‖ / 2) * x ^ Q.natDegree := by rw [hpow]; ring
    have heval : Q.eval (x : ℂ) =
        (∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (x : ℂ) ^ i) +
          Q.leadingCoeff * (x : ℂ) ^ Q.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    have hlead_norm : ‖Q.leadingCoeff * (x : ℂ) ^ Q.natDegree‖ =
        ‖Q.leadingCoeff‖ * x ^ Q.natDegree := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have htri : ‖Q.leadingCoeff * (x : ℂ) ^ Q.natDegree‖ ≤
        ‖Q.eval (x : ℂ)‖ + ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (x : ℂ) ^ i‖ := by
      have : Q.leadingCoeff * (x : ℂ) ^ Q.natDegree =
          Q.eval (x : ℂ) - ∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (x : ℂ) ^ i := by
        rw [heval]; ring
      rw [this]
      exact norm_sub_le _ _
    have hpow_ge : (1 : ℝ) ≤ x ^ Q.natDegree := one_le_pow₀ hx1
    nlinarith

/--
Resolved false: Eremenko, Liao and Ng note that `y‴ = y` (`n = 3`, `F = X₀ - X₁`) has solutions
outside `W`, for instance `y(z) = e^z + e^{ωz}` with `ω = e^{2πi/3}`, an entire solution that is not
rational, not doubly periodic, and not `R(e^{az})`; the list's Update 1.36 records the problem as
solved by this example. Source: W. K. Hayman and E. F. Lingham, Research Problems in Function
Theory, Fiftieth Anniversary Edition (2019), arXiv:1809.07200, Problem 1.36 (A. Eremenko);
resolution: A. Eremenko, L. Liao and T. W. Ng, Meromorphic solutions of higher order Briot–Bouquet
differential equations, Math. Proc. Cambridge Philos. Soc. 146 (2009), no. 1, 197-206,
arXiv:0707.2898; recorded in Hayman–Lingham, Update 1.36, §1: W is the class of doubly periodic
functions, rational functions and R(e^{az}) with R rational; Theorem 1: every meromorphic solution
with at least one pole belongs to W; 'It is not true that all meromorphic solutions of higher order
Briot–Bouquet equations belong to W, a simple counterexample is y‴ = y'; Update 1.36: they 'give an
example of an entire solution which is neither rational, nor a rational function of an exponential',
https://arxiv.org/abs/0707.2898.
-/
public theorem entireSolutionsInClassW_refuted : ¬ entireSolutionsInClassW := by
  intro hclaim
  let F : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.X 1
  have hF : F ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) h0
    simp [F] at this
  have hode : ∀ z, MvPolynomial.eval ![iteratedDeriv 4 counterY z, counterY z] F = 0 := fun z => by
    simp [F, iteratedDeriv_four_counterY]
  have hW := hclaim 4 (by omega) F hF counterY differentiable_counterY hode
  rcases hW with ⟨ω₁, ω₂, hli, hper⟩ | ⟨P, Q, hQ, hrat⟩ | ⟨a, ha, P, Q, hQ, hexp⟩
  · have hω₁ : ω₁ ≠ 0 := hli.ne_zero 0
    have hsep : Complex.exp ((1 - Complex.I) * (1 - 0)) ≠ 1 := by
      intro heq
      have hnorm := congrArg (fun z : ℂ => ‖z‖) heq
      simp only [sub_zero, mul_one, Complex.norm_exp, Complex.sub_re, Complex.one_re,
        Complex.I_re, norm_one] at hnorm
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    exact no_nonzero_period_two_pts hω₁ (hper 1).1 (hper 0).1 hsep
  · obtain ⟨R₀, hR₀, hQge⟩ := poly_eval_norm_ge Q hQ
    have hlc : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    let M : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
    let d : ℕ := P.natDegree
    let B : ℝ := 2 * M / ‖Q.leadingCoeff‖ + 2
    let x : ℝ := max R₀ (B * ((d + 1).factorial : ℝ) + 1)
    have hxR : R₀ ≤ x := le_max_left _ _
    have hx1 : 1 ≤ x := hR₀.trans hxR
    have hx0 : 0 ≤ x := by linarith
    have hQx_ge : ‖Q.leadingCoeff‖ / 2 ≤ ‖Q.eval (x : ℂ)‖ := hQge x hxR
    have hQx_ne : Q.eval (x : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hQx_ge; linarith
    have hPx_le : ‖P.eval (x : ℂ)‖ ≤ M * x ^ d := poly_eval_norm_le P hx1
    have hy_eq : counterY (x : ℂ) * Q.eval (x : ℂ) = P.eval (x : ℂ) := by
      rw [hrat (x : ℂ) hQx_ne, div_mul_cancel₀ _ hQx_ne]
    have hy_ge : Real.exp x - 1 ≤ ‖counterY (x : ℂ)‖ := by
      have he1 : ‖Complex.exp (x : ℂ)‖ = Real.exp x := by simp [Complex.norm_exp]
      have he2 : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
        simp [Complex.norm_exp]
      have htri : ‖Complex.exp (x : ℂ)‖ ≤ ‖counterY (x : ℂ)‖ +
          ‖Complex.exp (Complex.I * (x : ℂ))‖ := by
        have : Complex.exp (x : ℂ) = counterY (x : ℂ) - Complex.exp (Complex.I * (x : ℂ)) := by
          unfold counterY; ring
        rw [this]
        exact norm_sub_le _ _
      linarith
    have hyQ : ‖counterY (x : ℂ)‖ * (‖Q.leadingCoeff‖ / 2) ≤ M * x ^ d := by
      calc ‖counterY (x : ℂ)‖ * (‖Q.leadingCoeff‖ / 2)
          ≤ ‖counterY (x : ℂ)‖ * ‖Q.eval (x : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hQx_ge (norm_nonneg _)
        _ = ‖P.eval (x : ℂ)‖ := by rw [← norm_mul, hy_eq]
        _ ≤ M * x ^ d := hPx_le
    have hexp_le : Real.exp x ≤ B * x ^ d := by
      have h1 : (Real.exp x - 1) * (‖Q.leadingCoeff‖ / 2) ≤ M * x ^ d :=
        (mul_le_mul_of_nonneg_right hy_ge (by positivity)).trans hyQ
      have h2 : Real.exp x - 1 ≤ (2 * M / ‖Q.leadingCoeff‖) * x ^ d := by
        have hdiv : 0 < ‖Q.leadingCoeff‖ / 2 := by positivity
        have h3 := (le_div_iff₀ hdiv).mpr h1
        have heq : M * x ^ d / (‖Q.leadingCoeff‖ / 2) = (2 * M / ‖Q.leadingCoeff‖) * x ^ d := by
          field_simp
        rwa [heq] at h3
      have hxd : (1 : ℝ) ≤ x ^ d := one_le_pow₀ hx1
      dsimp only [B]
      nlinarith
    have hexp_ge : x ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x hx0 (d + 1)
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
    have hxB : B * ((d + 1).factorial : ℝ) < x :=
      lt_of_lt_of_le (by linarith) (le_max_right R₀ _)
    have hxd_pos : (0 : ℝ) < x ^ d := pow_pos (by linarith) d
    have hgt : B * x ^ d < x ^ (d + 1) / ((d + 1).factorial : ℝ) := by
      rw [lt_div_iff₀ hfac_pos, pow_succ]
      nlinarith
    linarith
  · obtain ⟨R₀, hR₀, hQge⟩ := poly_eval_norm_ge Q hQ
    have hlc : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    let T : ℂ := 2 * Real.pi * Complex.I / a
    have hT : T ≠ 0 := by
      dsimp only [T]
      refine div_ne_zero ?_ ha
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have haT : ∀ z : ℂ, Complex.exp (a * (z + T)) = Complex.exp (a * z) := fun z => by
      have : a * (z + T) = a * z + 2 * Real.pi * Complex.I := by
        dsimp only [T]; field_simp
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hper_of_ne : ∀ z : ℂ, Q.eval (Complex.exp (a * z)) ≠ 0 →
        counterY (z + T) = counterY z := fun z hz => by
      rw [hexp (z + T) (by rwa [haT]), hexp z hz, haT]
    let u : ℂ := starRingEnd ℂ a
    have hu : u ≠ 0 := star_ne_zero.mpr ha
    have hau : a * u = (‖a‖ ^ 2 : ℝ) := by
      dsimp only [u]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
    let t₁ : ℝ := (R₀ + 1) / ‖a‖ ^ 2
    let v : ℂ := (1 - Complex.I) * u
    have hv : v ≠ 0 := by
      refine mul_ne_zero ?_ hu
      intro h0
      have := congrArg Complex.re h0
      simp at this
    let ε : ℝ := 1 / ‖v‖
    have hε : 0 < ε := by positivity
    let z₁ : ℂ := ((t₁ + ε : ℝ) : ℂ) * u
    let z₂ : ℂ := (t₁ : ℂ) * u
    have hQ_at : ∀ t : ℝ, t₁ ≤ t → Q.eval (Complex.exp (a * ((t : ℂ) * u))) ≠ 0 := by
      intro t ht
      have heq : a * ((t : ℂ) * u) = ((‖a‖ ^ 2 * t : ℝ) : ℂ) := by
        calc a * ((t : ℂ) * u) = (t : ℂ) * (a * u) := by ring
          _ = (t : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [hau]
          _ = ((‖a‖ ^ 2 * t : ℝ) : ℂ) := by push_cast; ring
      rw [heq, ← Complex.ofReal_exp]
      have hge : R₀ ≤ Real.exp (‖a‖ ^ 2 * t) := by
        have h1 : R₀ + 1 ≤ ‖a‖ ^ 2 * t := by
          have := mul_le_mul_of_nonneg_left ht ha_pos.le
          have hmul : ‖a‖ ^ 2 * t₁ = R₀ + 1 := by dsimp only [t₁]; field_simp
          linarith
        linarith [Real.add_one_le_exp (‖a‖ ^ 2 * t)]
      have hnorm := hQge (Real.exp (‖a‖ ^ 2 * t)) hge
      intro h0; rw [h0, norm_zero] at hnorm; linarith
    have hp1 : counterY (z₁ + T) = counterY z₁ := hper_of_ne z₁ (hQ_at (t₁ + ε) (by linarith))
    have hp2 : counterY (z₂ + T) = counterY z₂ := hper_of_ne z₂ (hQ_at t₁ le_rfl)
    have hsep : Complex.exp ((1 - Complex.I) * (z₁ - z₂)) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hdiff : (1 - Complex.I) * (z₁ - z₂) = (ε : ℂ) * v := by
        dsimp only [z₁, z₂, v]; push_cast; ring
      rw [hdiff] at hm
      have hnorm := congrArg (fun w : ℂ => ‖w‖) hm
      have hnorm_lhs : ‖(ε : ℂ) * v‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        dsimp only [ε]
        have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        field_simp
      have hnorm_rhs : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ = |(m : ℝ)| * (2 * Real.pi) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      rw [hnorm_lhs, hnorm_rhs] at hnorm
      have hpi : 3 < Real.pi := Real.pi_gt_three
      by_cases hm0 : m = 0
      · subst hm0; simp at hnorm
      · have habs : (1 : ℝ) ≤ |(m : ℝ)| := by
          have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
          exact_mod_cast this
        nlinarith
    exact no_nonzero_period_two_pts hT hp1 hp2 hsep

end MathlibExt.Analysis.HigherOrderBriotBouquetAMR22Problem1036Wanted
