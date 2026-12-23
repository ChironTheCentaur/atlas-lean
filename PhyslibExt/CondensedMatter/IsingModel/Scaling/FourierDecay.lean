/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Fourier Coefficients of Smooth Periodic Functions Decay (rung 1 of eq. `(kbound)`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:two`, eq. `(kbound)`: "For any fixed `l` the Fourier coefficients satisfy
`‖K_{p,q}‖ ≤ C_l (1+|p|+|q|)^{-l} ...`": every derivative of the kernel in the offsets costs a fixed
constant, and `l` integrations by parts give the polynomial decay.

This file is the integration-by-parts engine, one variable at a time, on a period interval
`[a, b]` (Qiu's tori have period four):

* `fourierCoeffOn_deriv_of_periodic`: for a `C¹` function of period `b - a`,
  `f̂(n) = (b-a)/(2πin) · (f')^(n)`, `n ≠ 0`;
* `norm_fourierCoeffOn_le`: `‖f̂(n)‖ ≤ sup ‖f‖`;
* `norm_fourierCoeffOn_le_of_iteratedDeriv`: for a `Cˡ` function of period `b - a` with
  `‖f^{(l)}‖ ≤ M`, `‖f̂(n)‖ ≤ ((b-a)/(2π|n|))^l M` for `n ≠ 0`;
* `norm_fourierCoeffOn_le_poly`: the combined form `‖f̂(n)‖ ≤ C (1+|n|)^{-l}` with
  `C = max 1 (2(b-a)/π)^l · max (sup ‖f‖) (sup ‖f^{(l)}‖)`, valid for all `n` including `0`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.FourierDecay

open Complex MeasureTheory intervalIntegral
open scoped Real

variable {a b : ℝ}

/-- Derivatives of a periodic differentiable function are periodic. -/
theorem periodic_deriv {f : ℝ → ℂ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have h : (fun y => f (y + T)) = f := funext hf
  rw [← deriv_comp_add_const, h]

theorem periodic_iteratedDeriv {f : ℝ → ℂ} {T : ℝ} (hf : Function.Periodic f T) (j : ℕ) :
    Function.Periodic (iteratedDeriv j f) T := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact periodic_deriv ih

/-- **One integration by parts**: `f̂(n) = (b-a)/(2πin) · (f')^(n)` for `C¹`,
`(b-a)`-periodic `f`. -/
theorem fourierCoeffOn_deriv_of_periodic (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (b - a)) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hab f n = ((b - a) / (2 * π * I * n)) * fourierCoeffOn hab (deriv f) n := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfb : f b = f a := by simpa using hper a
  rw [fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => (hd x).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _), hfb, sub_self,
    mul_zero, zero_sub]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- `‖f̂(n)‖ ≤ sup ‖f‖`. -/
theorem norm_fourierCoeffOn_le (hab : a < b) {f : ℝ → ℂ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn hab f n‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral, norm_smul]
  have hba : 0 < b - a := by linarith
  have hint : ‖∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x‖ ≤ M * |b - a| := by
    refine norm_integral_le_of_norm_le_const (fun x _ => ?_)
    rw [norm_smul]
    have : ‖(fourier (-n) (x : AddCircle (b - a)) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [this, one_mul]; exact hM x
  rw [abs_of_pos hba] at hint
  calc ‖(1 / (b - a) : ℝ)‖ * ‖∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x‖
      ≤ (1 / (b - a)) * (M * (b - a)) := by
        refine mul_le_mul ?_ hint (norm_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ = M := by field_simp

/-- **Polynomial decay**: `‖f̂(n)‖ ≤ ((b-a)/(2π|n|))^l · sup ‖f^{(l)}‖` for `Cˡ` periodic `f`. -/
theorem norm_fourierCoeffOn_le_of_iteratedDeriv (hab : a < b) (l : ℕ) :
    ∀ {f : ℝ → ℂ}, ContDiff ℝ l f → Function.Periodic f (b - a) → ∀ {M : ℝ},
      (∀ x, ‖iteratedDeriv l f x‖ ≤ M) → ∀ {n : ℤ}, n ≠ 0 →
      ‖fourierCoeffOn hab f n‖ ≤ ((b - a) / (2 * π * |(n : ℝ)|)) ^ l * M := by
  induction l with
  | zero =>
    intro f _ _ M hM n _
    simpa using norm_fourierCoeffOn_le hab (fun x => by simpa using hM x) n
  | succ l ih =>
    intro f hf hper M hM n hn
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 l)
    have hdf : ContDiff ℝ l (deriv f) := by
      simpa [Function.iterate_succ, Function.comp_def] using
        (contDiff_succ_iff_deriv.1 (by simpa using hf)).2.2
    have hM' : ∀ x, ‖iteratedDeriv l (deriv f) x‖ ≤ M := fun x => by
      rw [← iteratedDeriv_succ']; exact hM x
    rw [fourierCoeffOn_deriv_of_periodic hab hf1 hper hn, norm_mul]
    have hba : 0 < b - a := by linarith
    have hn0 : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    have hnorm : ‖((b - a) / (2 * π * I * n) : ℂ)‖ = (b - a) / (2 * π * |(n : ℝ)|) := by
      have hc : ((b : ℂ) - (a : ℂ)) = ((b - a : ℝ) : ℂ) := by push_cast; ring
      rw [norm_div, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba, norm_mul, norm_mul,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_intCast]
      norm_num
    rw [hnorm, pow_succ]
    have := ih hdf (periodic_deriv hper) hM' hn
    calc (b - a) / (2 * π * |(n : ℝ)|) * ‖fourierCoeffOn hab (deriv f) n‖
        ≤ (b - a) / (2 * π * |(n : ℝ)|) * (((b - a) / (2 * π * |(n : ℝ)|)) ^ l * M) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- **Combined decay** `‖f̂(n)‖ ≤ C (1+|n|)^{-l}`, all `n`. -/
theorem norm_fourierCoeffOn_le_poly (hab : a < b) (l : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ l f)
    (hper : Function.Periodic f (b - a)) {M₀ M : ℝ} (hM₀ : ∀ x, ‖f x‖ ≤ M₀)
    (hM : ∀ x, ‖iteratedDeriv l f x‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn hab f n‖ ≤ max 1 (2 * (b - a) / π) ^ l * max M₀ M / (1 + |(n : ℝ)|) ^ l := by
  have hba : 0 < b - a := by linarith
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hmax : 0 ≤ max M₀ M := hM₀0.trans (le_max_left _ _)
  have hpos : 0 < (1 + |(n : ℝ)|) ^ l := by positivity
  rw [le_div_iff₀ hpos]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one]
    refine (norm_fourierCoeffOn_le hab hM₀ 0).trans ((le_max_left M₀ M).trans ?_)
    exact le_mul_of_one_le_left hmax (one_le_pow₀ (le_max_left _ _))
  · have h1 := norm_fourierCoeffOn_le_of_iteratedDeriv hab l hf hper hM hn
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    have hq : (1 + |(n : ℝ)|) ≤ 2 * |(n : ℝ)| := by linarith
    calc ‖fourierCoeffOn hab f n‖ * (1 + |(n : ℝ)|) ^ l
        ≤ ((b - a) / (2 * π * |(n : ℝ)|)) ^ l * M * (2 * |(n : ℝ)|) ^ l :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hq l) (by positivity)
            ((norm_nonneg _).trans h1)
      _ = ((b - a) / π) ^ l * M := by
          have hn0 : |(n : ℝ)| ≠ 0 := by linarith
          rw [mul_right_comm, ← mul_pow,
            show (b - a) / (2 * π * |(n : ℝ)|) * (2 * |(n : ℝ)|) = (b - a) / π by field_simp]
      _ ≤ max 1 (2 * (b - a) / π) ^ l * max M₀ M := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ l) (le_max_right _ _)
            ((norm_nonneg _).trans (hM 0)) (by positivity)
          refine le_trans ?_ (le_max_right _ _)
          gcongr; linarith

end StatMech.Ising.Scaling.FourierDecay
