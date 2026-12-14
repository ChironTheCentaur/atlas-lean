/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import MathlibExt.Analysis.Fourier.Fejer

/-!
# Counterexample to Erdős Problem #227 (Clunie–Hayman)

This file disproves Erdős Problem #227 (`maximumTermRatioLimitIsZero` in
`WantedExt.Analysis.MaximumTermRatioLimitErdosProblem227Wanted`): there exists a transcendental
entire function `f(z) = ∑_{n ≥ 0} a_n z^n` such that the ratio of its maximum term
`μ(r) = sup_n |a_n| r^n` to its maximum modulus `M(r) = sup_{|z| = r} |f(z)|` converges to
`1 / π ≠ 0` as `r → ∞`.

## Proof overview

1. **Disjoint-support bump and Fourier coefficients:** Let `ψ(θ) = max(0, cos θ)` on `ℝ`. Then
   `ψ` and `θ ↦ ψ(θ - π)` have disjoint supports, `0 ≤ ψ ≤ 1`, `ψ(0) = 1`, `ψ̂(0) = 1 / π`,
   and `|ψ̂(t)| ≤ 1 / 4 < 1 / π` for every `t ≠ 0`.
2. **Fejér block polynomials:** By Fejér's theorem (`MathlibExt.Analysis.Fourier.Fejer.fejer`),
   the Cesàro means `σ_{m}(ψ)(θ) = ∑_{|t| ≤ m} (1 - |t|/(m+1)) ψ̂(t) e^{itθ}` converge uniformly
   to `ψ`. Setting `m_k = ⌊k^{1/4}⌋`, `s_k = k + 2`, `C_k = 4^{k+1}`, and recursive weights
   `B_{k+1} = B_k s_{k+1}^{-(C_{k+1} - C_k)}`, we place alternating shifts `σ_{m_k}(ψ)(θ)` (even
   `k`) and `σ_{m_k}(ψ)(θ - π)` (odd `k`) on disjoint exponent blocks `[C_k - m_k, C_k + m_k]`.
3. **Exact maximum term and asymptotic maximum modulus:** For `r ∈ [s_k, s_{k+1}]` with `k` large,
   at most two adjacent (hence opposite-parity) blocks contribute significantly to `f(r e^{iθ})`,
   all other blocks decay geometrically, `(r / s_j)^t = 1 + O(m_{k+1} / (k + 1))`, and
   `μ(r) = (1 / π) B_k r^{C_k}` holds identically while `M(r) = (1 + o(1)) B_k r^{C_k}`. Hence
   `μ(r) / M(r) → 1 / π ≠ 0`.

## References

* J. Clunie and W. K. Hayman, *The maximum term of a power series*, J. Analyse Math. 12 (1964),
  143–186.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.MaximumTermRatioLimit

open _root_.Complex Filter MeasureTheory Set Topology
open MathlibExt.Analysis.FourierConvergenceWanted.Analysis

section ElementaryBounds

/-- Bernoulli-style upper bound: if `0 ≤ x` and `n * x ≤ 1 / 2`, then
`(1 + x) ^ n ≤ 1 + 2 * n * x`. -/
private lemma pow_one_add_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, (n : ℝ) * x ≤ 1 / 2 → (1 + x) ^ n ≤ 1 + 2 * (n : ℝ) * x := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hnx
    have hnx' : (n : ℝ) * x ≤ 1 / 2 := by
      have : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    have hih := ih hnx'
    have h1x : 0 ≤ 1 + x := by linarith
    calc (1 + x) ^ (n + 1)
        = (1 + x) ^ n * (1 + x) := pow_succ _ n
      _ ≤ (1 + 2 * (n : ℝ) * x) * (1 + x) := mul_le_mul_of_nonneg_right hih h1x
      _ = 1 + 2 * ((n + 1 : ℕ) : ℝ) * x - x * (1 - 2 * (n : ℝ) * x) := by push_cast; ring
      _ ≤ 1 + 2 * ((n + 1 : ℕ) : ℝ) * x := by nlinarith

/-- Lower bound for inverse powers: for `0 ≤ x` and `n * x ≤ 1 / 2`,
`1 - 2 * n * x ≤ ((1 + x) ^ n)⁻¹`. -/
private lemma one_sub_two_mul_le_inv_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hnx : (n : ℝ) * x ≤ 1 / 2) :
    1 - 2 * (n : ℝ) * x ≤ ((1 + x) ^ n)⁻¹ := by
  have hpos : 0 < (1 + x) ^ n := pow_pos (by linarith) n
  have hup := pow_one_add_le_one_add_two_mul hx n hnx
  have hmul : (1 - 2 * (n : ℝ) * x) * (1 + x) ^ n ≤ 1 := by
    have hnn : 0 ≤ 1 - 2 * (n : ℝ) * x := by linarith
    calc (1 - 2 * (n : ℝ) * x) * (1 + x) ^ n
        ≤ (1 - 2 * (n : ℝ) * x) * (1 + 2 * (n : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hup hnn
      _ = 1 - (2 * (n : ℝ) * x) ^ 2 := by ring
      _ ≤ 1 := by nlinarith
  rw [← one_div]
  exact (le_div_iff₀ hpos).mpr hmul

/-- Bernoulli ratio bound: for `n ≥ 1` and any `q : ℕ`, `(n / (n + 1)) ^ (n * q) ≤ (1 / 2) ^ q`. -/
private lemma div_succ_pow_mul_le_half_pow {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    ((n : ℝ) / ((n : ℝ) + 1)) ^ (n * q) ≤ (1 / 2 : ℝ) ^ q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hstep : ((n : ℝ) / ((n : ℝ) + 1)) ^ n ≤ (1 / 2 : ℝ) := by
    have hinv : (2 : ℝ) ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ n := by
      have h1 : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [h1]
      have hnonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have hbern := one_add_mul_le_pow (a := 1 / (n : ℝ)) (by linarith) n
      have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
      linarith
    have hpos : 0 < (((n : ℝ) + 1) / (n : ℝ)) ^ n := by positivity
    have heq : ((n : ℝ) / ((n : ℝ) + 1)) ^ n = ((((n : ℝ) + 1) / (n : ℝ)) ^ n)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [heq, one_div]
    exact inv_anti₀ (by norm_num) hinv
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hstep q

/-- Monotonicity of `(n / (n + 1)) ^ e` in the exponent `e`. -/
private lemma div_succ_pow_le_half_pow_of_le {n e q : ℕ} (hn : 1 ≤ n) (he : n * q ≤ e) :
    ((n : ℝ) / ((n : ℝ) + 1)) ^ e ≤ (1 / 2 : ℝ) ^ q := by
  have hle1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  exact (pow_le_pow_of_le_one (by positivity) hle1 he).trans
    (div_succ_pow_mul_le_half_pow hn q)

end ElementaryBounds

section BumpAndFourier

/-- Nonnegative `2π`-periodic bump `ψ(θ) = max(0, cos θ)`, supported on `[-π/2, π/2]` modulo `2π`
and disjoint from `θ ↦ ψ(θ - π)`. -/
private noncomputable def bump (θ : ℝ) : ℝ := max 0 (Real.cos θ)

/-- Complex-valued lift of `bump`. -/
private noncomputable def bumpC (θ : ℝ) : ℂ := (bump θ : ℂ)

private lemma bump_nonneg (θ : ℝ) : 0 ≤ bump θ := le_max_left _ _

private lemma bump_le_one (θ : ℝ) : bump θ ≤ 1 := max_le (by norm_num) (Real.cos_le_one θ)

private lemma bump_zero : bump 0 = 1 := by simp [bump]

private lemma bump_pi : bump Real.pi = 0 := by simp [bump]

private lemma bump_neg_pi : bump (-Real.pi) = 0 := by simp [bump]

private lemma bump_sub_pi (θ : ℝ) : bump (θ - Real.pi) = max 0 (-Real.cos θ) := by
  simp [bump, Real.cos_sub_pi]

private lemma bump_disjoint_add {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (θ : ℝ) :
    α * bump θ + β * bump (θ - Real.pi) ≤ max α β := by
  rw [bump_sub_pi]
  by_cases hcos : 0 ≤ Real.cos θ
  · have h2 : max 0 (-Real.cos θ) = 0 := max_eq_left (by linarith)
    rw [h2, mul_zero, add_zero]
    exact (mul_le_of_le_one_right hα (bump_le_one θ)).trans (le_max_left α β)
  · push Not at hcos
    have h1 : bump θ = 0 := max_eq_left hcos.le
    rw [h1, mul_zero, zero_add]
    have hle1 : max 0 (-Real.cos θ) ≤ 1 :=
      max_le (by norm_num) (by linarith [Real.neg_one_le_cos θ])
    exact (mul_le_of_le_one_right hβ hle1).trans (le_max_right α β)

private lemma bumpC_periodic : Function.Periodic bumpC (2 * Real.pi) := by
  intro θ
  simp [bumpC, bump, Real.cos_add_two_pi]

private lemma bumpC_continuous : Continuous bumpC :=
  Complex.continuous_ofReal.comp (continuous_const.max Real.continuous_cos)

/-- The `t`-th Fourier coefficient of `bumpC` on `[0, 2π]`. -/
private noncomputable def fhat (t : ℤ) : ℂ := fourierCoeffOn Real.two_pi_pos bumpC t

private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma integral_exp_I_int_mul (n : ℤ) (hn : n ≠ 0) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      (Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (n : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ))) /
        (Complex.I * (n : ℂ)) := by
  have hIn : Complex.I * (n : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ : ℝ => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) / (Complex.I * (n : ℂ)))
    (f' := fun θ : ℝ => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun θ _ => by
      have hcoe : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => Complex.I * (n : ℂ) * (x : ℂ))
          (Complex.I * (n : ℂ)) θ := by
        simpa using hcoe.const_mul (Complex.I * (n : ℂ))
      have hexp := hlin.cexp
      convert hexp.div_const (Complex.I * (n : ℂ)) using 1
      field_simp [hIn])
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
  rw [hftc, sub_div]

private lemma norm_integral_exp_I_int_mul_le (n : ℤ) (hn : n ≠ 0) :
    ‖∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ ≤
      2 / |(n : ℝ)| := by
  rw [integral_exp_I_int_mul n hn, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast]
  have hnum : ‖Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) -
      Complex.exp (Complex.I * (n : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ))‖ ≤ 2 := by
    have h1 : ‖Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * (((n : ℝ) * (Real.pi / 2) : ℝ) : ℂ) by push_cast; ring]
      exact norm_exp_I_mul_real _
    have h2 : ‖Complex.exp (Complex.I * (n : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * (n : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ) =
        Complex.I * (((n : ℝ) * (-(Real.pi / 2)) : ℝ) : ℂ) by push_cast; ring]
      exact norm_exp_I_mul_real _
    calc ‖Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (n : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ))‖
        ≤ ‖Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))‖ +
            ‖Complex.exp (Complex.I * (n : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [h1, h2]; norm_num
  exact div_le_div_of_nonneg_right hnum (abs_nonneg _)

/-- Integral representation of `fhat t` over `[-π/2, π/2]`. -/
private lemma fhat_eq_integral (t : ℤ) :
    fhat t = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Complex.exp (Complex.I * ((-t : ℤ) : ℂ) * (θ : ℂ)) * (Real.cos θ : ℂ) := by
  unfold fhat
  rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul]
  congr 1
  simp only [smul_eq_mul, fourier_coe_two_pi]
  let g : ℝ → ℂ := fun θ => Complex.exp (Complex.I * ((-t : ℤ) : ℂ) * (θ : ℂ)) * bumpC θ
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp only [g]
    have hexp : Complex.exp (Complex.I * ((-t : ℤ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-t : ℤ) : ℂ) * (θ : ℂ)) := by
      have harg : Complex.I * ((-t : ℤ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * ((-t : ℤ) : ℂ) * (θ : ℂ) + ((-t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, bumpC_periodic θ]
  have hg_cont : Continuous g :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      bumpC_continuous
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    have h := hg_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    exact h.symm
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = _
  rw [hshift]
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -Real.pi) (b := -(Real.pi / 2)) (c := Real.pi)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -(Real.pi / 2)) (b := Real.pi / 2) (c := Real.pi)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  rw [hsplit1, hsplit2]
  have hleft : ∫ θ in (-Real.pi)..(-(Real.pi / 2)), g θ = 0 := by
    have h0 : ∀ θ ∈ Set.uIcc (-Real.pi) (-(Real.pi / 2)), g θ = 0 := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos : Real.cos θ ≤ 0 := by
        have h1 : Real.cos θ = -Real.cos (θ + Real.pi) := by rw [Real.cos_add_pi, neg_neg]
        rw [h1]
        have hnn : 0 ≤ Real.cos (θ + Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
        linarith
      simp [g, bumpC, bump, max_eq_left hcos]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hright : ∫ θ in (Real.pi / 2)..Real.pi, g θ = 0 := by
    have h0 : ∀ θ ∈ Set.uIcc (Real.pi / 2) Real.pi, g θ = 0 := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos : Real.cos θ ≤ 0 := by
        have h1 : Real.cos θ = -Real.cos (θ - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
        rw [h1]
        have hnn : 0 ≤ Real.cos (θ - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
        linarith
      simp [g, bumpC, bump, max_eq_left hcos]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hmid : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g θ =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Complex.exp (Complex.I * ((-t : ℤ) : ℂ) * (θ : ℂ)) * (Real.cos θ : ℂ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    simp [g, bumpC, bump, max_eq_right hcos]
  rw [hleft, hright, hmid, zero_add, add_zero]

private lemma fhat_zero : fhat 0 = ((1 / Real.pi : ℝ) : ℂ) := by
  rw [fhat_eq_integral 0]
  simp only [neg_zero, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_ofReal]
  have hcos_int : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ = 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.sin) (f' := Real.cos) (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (fun θ _ => Real.hasDerivAt_sin θ) (Real.continuous_cos.intervalIntegrable _ _)
    rw [hftc, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  rw [hcos_int]
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma norm_fhat_zero : ‖fhat 0‖ = 1 / Real.pi := by
  rw [fhat_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.pi_pos)]

private lemma norm_fhat_ne_zero {t : ℤ} (ht : t ≠ 0) : ‖fhat t‖ ≤ 1 / 4 := by
  rw [fhat_eq_integral t]
  have hsplit : ∀ θ : ℝ,
      Complex.exp (Complex.I * ((-t : ℤ) : ℂ) * (θ : ℂ)) * (Real.cos θ : ℂ) =
        (Complex.exp (Complex.I * ((1 - t : ℤ) : ℂ) * (θ : ℂ)) +
          Complex.exp (Complex.I * ((-(1 + t) : ℤ) : ℂ) * (θ : ℂ))) / 2 := by
    intro θ
    rw [Complex.ofReal_cos, Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun θ : ℝ => Complex.exp (Complex.I * ((1 - t : ℤ) : ℂ) * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hc2 : Continuous (fun θ : ℝ => Complex.exp (Complex.I * ((-(1 + t) : ℤ) : ℂ) * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hpi_pos := Real.pi_pos
  have hpi_gt3 := Real.pi_gt_three
  by_cases ht1 : t = 1
  · subst ht1
    have h1 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Complex.exp (Complex.I * ((1 - 1 : ℤ) : ℂ) * (θ : ℂ)) = (Real.pi : ℂ) := by
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one]
      push_cast; ring
    have h2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Complex.exp (Complex.I * ((-(1 + 1) : ℤ) : ℂ) * (θ : ℂ)) = 0 := by
      rw [integral_exp_I_int_mul (-(1 + 1)) (by omega)]
      have he1 : Complex.I * ((-(1 + 1 : ℤ) : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
          -(Real.pi * Complex.I) := by push_cast; ring
      have he2 : Complex.I * ((-(1 + 1 : ℤ) : ℤ) : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ) =
          Real.pi * Complex.I := by push_cast; ring
      rw [he1, he2, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [h1, h2, add_zero]
    have hval : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((Real.pi : ℂ) / 2) = ((1 / 4 : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · by_cases htm1 : t = -1
    · subst htm1
      have h1 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Complex.exp (Complex.I * ((1 - (-1) : ℤ) : ℂ) * (θ : ℂ)) = 0 := by
        rw [integral_exp_I_int_mul (1 - (-1)) (by omega)]
        have he1 : Complex.I * ((1 - (-1 : ℤ) : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
            Real.pi * Complex.I := by push_cast; ring
        have he2 : Complex.I * ((1 - (-1 : ℤ) : ℤ) : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ) =
            -(Real.pi * Complex.I) := by push_cast; ring
        rw [he1, he2, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      have h2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Complex.exp (Complex.I * ((-(1 + (-1)) : ℤ) : ℂ) * (θ : ℂ)) = (Real.pi : ℂ) := by
        simp only [add_neg_cancel, neg_zero, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
          intervalIntegral.integral_const, Complex.real_smul, mul_one]
        push_cast; ring
      rw [h1, h2, zero_add]
      have hval : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((Real.pi : ℂ) / 2) = ((1 / 4 : ℝ) : ℂ) := by
        push_cast; field_simp [Real.pi_ne_zero]; ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · have hn1 : (1 - t : ℤ) ≠ 0 := by omega
      have hn2 : (-(1 + t) : ℤ) ≠ 0 := by omega
      have hb1 := norm_integral_exp_I_int_mul_le (1 - t) hn1
      have hb2 := norm_integral_exp_I_int_mul_le (-(1 + t)) hn2
      have hsum_inv : 2 / |((1 - t : ℤ) : ℝ)| + 2 / |((-(1 + t) : ℤ) : ℝ)| ≤ 8 / 3 := by
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · have ht_le : t ≤ -2 := by omega
          have h1 : (3 : ℝ) ≤ |((1 - t : ℤ) : ℝ)| := by
            have : (3 : ℝ) ≤ ((1 - t : ℤ) : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ 1 - t)
            exact this.trans (le_abs_self _)
          have h2 : (1 : ℝ) ≤ |((-(1 + t) : ℤ) : ℝ)| := by
            have : (1 : ℝ) ≤ ((-(1 + t) : ℤ) : ℝ) := by
              exact_mod_cast (by omega : (1 : ℤ) ≤ -(1 + t))
            exact this.trans (le_abs_self _)
          have hd1 : 2 / |((1 - t : ℤ) : ℝ)| ≤ 2 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
          have hd2 : 2 / |((-(1 + t) : ℤ) : ℝ)| ≤ 2 / 1 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
          linarith
        · have ht_ge : 2 ≤ t := by omega
          have h1 : (1 : ℝ) ≤ |((1 - t : ℤ) : ℝ)| := by
            have : (1 : ℝ) ≤ -((1 - t : ℤ) : ℝ) := by
              have : ((1 - t : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : 1 - t ≤ (-1 : ℤ))
              linarith
            exact this.trans (neg_le_abs _)
          have h2 : (3 : ℝ) ≤ |((-(1 + t) : ℤ) : ℝ)| := by
            have : (3 : ℝ) ≤ -((-(1 + t) : ℤ) : ℝ) := by
              have : ((-(1 + t) : ℤ) : ℝ) ≤ -3 := by
                exact_mod_cast (by omega : -(1 + t) ≤ (-3 : ℤ))
              linarith
            exact this.trans (neg_le_abs _)
          have hd1 : 2 / |((1 - t : ℤ) : ℝ)| ≤ 2 / 1 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
          have hd2 : 2 / |((-(1 + t) : ℤ) : ℝ)| ≤ 2 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
          linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)), norm_div, Complex.norm_ofNat]
      have htri : ‖(∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Complex.exp (Complex.I * ((1 - t : ℤ) : ℂ) * (θ : ℂ))) +
          (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Complex.exp (Complex.I * ((-(1 + t) : ℤ) : ℂ) * (θ : ℂ)))‖ ≤ 8 / 3 :=
        (norm_add_le _ _).trans (by linarith)
      calc 1 / (2 * Real.pi) *
            (‖(∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
                Complex.exp (Complex.I * ((1 - t : ℤ) : ℂ) * (θ : ℂ))) +
              (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
                Complex.exp (Complex.I * ((-(1 + t) : ℤ) : ℂ) * (θ : ℂ)))‖ / 2)
          ≤ 1 / (2 * Real.pi) * ((8 / 3 : ℝ) / 2) := by
            gcongr
        _ = 2 / (3 * Real.pi) := by field_simp [Real.pi_ne_zero]; ring
        _ ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith

private lemma norm_fhat_le_one (t : ℤ) : ‖fhat t‖ ≤ 1 := by
  by_cases ht : t = 0
  · subst ht
    rw [norm_fhat_zero, one_div_le (Real.pi_pos) (by norm_num)]
    linarith [Real.pi_gt_three]
  · exact (norm_fhat_ne_zero ht).trans (by norm_num)

/-- Cesàro-weighted Fourier coefficient `(1 - |t|/(m+1)) * fhat t` for `|t| ≤ m`. -/
private noncomputable def cesaroCoeff (m : ℕ) (t : ℤ) : ℂ :=
  ((m + 1 - t.natAbs : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ) * fhat t

private lemma cesaroCoeff_zero (m : ℕ) : cesaroCoeff m 0 = ((1 / Real.pi : ℝ) : ℂ) := by
  unfold cesaroCoeff
  simp only [Int.natAbs_zero, Nat.sub_zero]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [div_self hm, one_mul, fhat_zero]

private lemma norm_cesaroCoeff_zero (m : ℕ) : ‖cesaroCoeff m 0‖ = 1 / Real.pi := by
  rw [cesaroCoeff_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr Real.pi_pos)]

private lemma norm_cesaroCoeff_le_norm_fhat (m : ℕ) (t : ℤ) :
    ‖cesaroCoeff m t‖ ≤ ‖fhat t‖ := by
  unfold cesaroCoeff
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hle : ((m + 1 - t.natAbs : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le (m + 1) t.natAbs
  exact mul_le_of_le_one_left (norm_nonneg _) hle

private lemma norm_cesaroCoeff_ne_zero (m : ℕ) {t : ℤ} (ht : t ≠ 0) :
    ‖cesaroCoeff m t‖ ≤ 1 / 4 :=
  (norm_cesaroCoeff_le_norm_fhat m t).trans (norm_fhat_ne_zero ht)

private lemma norm_cesaroCoeff_le_one (m : ℕ) (t : ℤ) : ‖cesaroCoeff m t‖ ≤ 1 :=
  (norm_cesaroCoeff_le_norm_fhat m t).trans (norm_fhat_le_one t)

/-- Rewrite `fourierCesaroMean bumpC m θ` as a single sum over `t ∈ [-m, m]` with `cesaroCoeff`. -/
private lemma fourierCesaroMean_bumpC_eq (m : ℕ) (θ : ℝ) :
    fourierCesaroMean bumpC m θ =
      ∑ t ∈ Finset.Icc (-(m : ℤ)) m,
        cesaroCoeff m t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
  unfold fourierCesaroMean fourierPartialSum
  have hinner : ∀ k ∈ Finset.range (m + 1),
      (∑ t ∈ Finset.Icc (-(k : ℤ)) k, fhat t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) =
        ∑ t ∈ Finset.Icc (-(m : ℤ)) m,
          if t.natAbs ≤ k then fhat t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) else 0 := by
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro ht
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨_, habs⟩
      omega
  change (∑ k ∈ Finset.range (m + 1),
      ∑ t ∈ Finset.Icc (-(k : ℤ)) k, fhat t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) /
        ((m : ℂ) + 1) = _
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hmem := Finset.mem_Icc.mp ht
  have habs_le : t.natAbs ≤ m := by omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.range (m + 1)).filter (fun k => t.natAbs ≤ k) =
      Finset.Ico t.natAbs (m + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt, Nat.card_Ico]
  unfold cesaroCoeff
  push_cast
  ring

end BumpAndFourier

section BlockConstruction

/-- Half-width of block `k`: `m_k = ⌊k^{1/4}⌋`. -/
private def mParam (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)

/-- Transition radius `s_k = k + 2`. -/
private def sParam (k : ℕ) : ℝ := (k : ℝ) + 2

/-- Center exponent `C_k = 4^{k+1}`. -/
private def cParam (k : ℕ) : ℕ := 4 ^ (k + 1)

/-- Exponent gap `Δ_k = C_{k+1} - C_k = 3 * 4^{k+1}`. -/
private def gapParam (k : ℕ) : ℕ := cParam (k + 1) - cParam k

private lemma mParam_pow_four_le (k : ℕ) : mParam k ^ 4 ≤ k := by
  have h1 : mParam k * mParam k ≤ Nat.sqrt k := Nat.sqrt_le (Nat.sqrt k)
  have h2 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have hsq : (mParam k * mParam k) * (mParam k * mParam k) ≤ Nat.sqrt k * Nat.sqrt k :=
    Nat.mul_le_mul h1 h1
  calc mParam k ^ 4 = (mParam k * mParam k) * (mParam k * mParam k) := by ring
    _ ≤ Nat.sqrt k * Nat.sqrt k := hsq
    _ ≤ k := h2

private lemma mParam_le (k : ℕ) : mParam k ≤ k := by
  have h1 : mParam k ≤ Nat.sqrt k := Nat.sqrt_le_self _
  exact h1.trans (Nat.sqrt_le_self k)

private lemma mParam_mono : Monotone mParam := fun _ _ hab =>
  Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hab)

private lemma tendsto_mParam : Tendsto mParam atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 4, fun k hk => ?_⟩
  have h1 : b ^ 2 ≤ Nat.sqrt k := by
    rw [Nat.le_sqrt]
    calc b ^ 2 * b ^ 2 = b ^ 4 := by ring
      _ ≤ k := hk
  rw [mParam, Nat.le_sqrt]
  calc b * b = b ^ 2 := by ring
    _ ≤ Nat.sqrt k := h1

private lemma two_le_mParam {k : ℕ} (hk : 16 ≤ k) : 2 ≤ mParam k := by
  have h1 : 4 ≤ Nat.sqrt k := by rw [Nat.le_sqrt]; omega
  rw [mParam, Nat.le_sqrt]; omega

private lemma sParam_pos (k : ℕ) : 0 < sParam k := by
  dsimp only [sParam]; positivity

private lemma two_le_sParam (k : ℕ) : 2 ≤ sParam k := by
  dsimp only [sParam]; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma sParam_mono : Monotone sParam := fun _ _ hab => by
  dsimp only [sParam]
  have : (↑_ : ℝ) ≤ ↑_ := Nat.cast_le.mpr hab
  linarith

private lemma sParam_strictMono : StrictMono sParam := fun _ _ hab => by
  dsimp only [sParam]
  have : (↑_ : ℝ) < ↑_ := Nat.cast_lt.mpr hab
  linarith

private lemma sParam_succ_div_le_two (k : ℕ) : sParam (k + 1) / sParam k ≤ 2 := by
  dsimp only [sParam]
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma cParam_even (k : ℕ) : Even (cParam k) := by
  refine ⟨2 * 4 ^ k, ?_⟩
  dsimp only [cParam]
  rw [pow_succ']
  ring

private lemma gapParam_eq (k : ℕ) : gapParam k = 3 * 4 ^ (k + 1) := by
  dsimp only [gapParam, cParam]
  rw [pow_succ']
  omega

private lemma four_pow_ge_linear (k : ℕ) : 3 * k + 4 ≤ 4 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ']; omega

private lemma cParam_sub_mParam_pos (k : ℕ) : 1 ≤ cParam k - mParam k := by
  have h1 := mParam_le k
  have h2 := four_pow_ge_linear k
  dsimp only [cParam]
  omega

private lemma le_cParam_sub_mParam (k : ℕ) : k + 1 ≤ cParam k - mParam k := by
  have h1 := mParam_le k
  have h2 := four_pow_ge_linear k
  dsimp only [cParam]
  omega

private lemma block_disjoint (k : ℕ) :
    cParam k + mParam k < cParam (k + 1) - mParam (k + 1) := by
  have hm1 := mParam_le k
  have hm2 := mParam_le (k + 1)
  have hlin := four_pow_ge_linear k
  dsimp only [cParam]
  rw [pow_succ']
  omega

private lemma block_lt_of_lt {j k : ℕ} (hjk : j < k) :
    cParam j + mParam j < cParam k - mParam k := by
  induction hjk with
  | refl => exact block_disjoint j
  | @step m hjm ih =>
    have h1 : cParam m - mParam m ≤ cParam m + mParam m := by omega
    exact lt_trans (lt_of_lt_of_le ih h1) (block_disjoint m)

/-- Recursive positive block weights `B_0 = 1`, `B_{k+1} = B_k / s_{k+1}^{Δ_k}`. -/
private noncomputable def bWeight : ℕ → ℝ
  | 0 => 1
  | k + 1 => bWeight k / (sParam (k + 1)) ^ (gapParam k)

private lemma bWeight_pos (k : ℕ) : 0 < bWeight k := by
  induction k with
  | zero => simp [bWeight]
  | succ k ih =>
    dsimp only [bWeight]
    exact div_pos ih (pow_pos (sParam_pos (k + 1)) _)

/-- Central amplitude of block `k` at radius `r`: `M_k(r) = B_k r^{C_k}`. -/
private noncomputable def amp (k : ℕ) (r : ℝ) : ℝ := bWeight k * r ^ (cParam k)

private lemma amp_pos (k : ℕ) {r : ℝ} (hr : 0 < r) : 0 < amp k r :=
  mul_pos (bWeight_pos k) (pow_pos hr _)

private lemma amp_succ_eq (k : ℕ) (r : ℝ) :
    amp (k + 1) r = amp k r * (r / sParam (k + 1)) ^ (gapParam k) := by
  dsimp only [amp, bWeight]
  have hadd : cParam (k + 1) = cParam k + gapParam k := by
    dsimp only [gapParam, cParam]; rw [pow_succ']; omega
  rw [hadd, pow_add, div_pow]
  have hs : (sParam (k + 1)) ^ gapParam k ≠ 0 := (pow_pos (sParam_pos (k + 1)) _).ne'
  field_simp [hs]

/-- Monotonicity of `amp`: for `r ≥ s_k`, `amp j r ≤ amp k r` for all `j ≤ k`. -/
private lemma amp_le_amp_of_le {k : ℕ} {r : ℝ} (hr : 0 < r) (hge : sParam k ≤ r) :
    ∀ j : ℕ, j ≤ k → amp j r ≤ amp k r := by
  intro j hjk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : sParam (j + d + 1) ≤ r := hge
    have hge' : sParam (j + d) ≤ r := (sParam_mono (Nat.le_succ _)).trans hge
    have h1 := ih hge' (by omega)
    rw [show j + (d + 1) = j + d + 1 by omega, amp_succ_eq]
    have hratio : 1 ≤ r / sParam (j + d + 1) :=
      (one_le_div (sParam_pos _)).mpr hstep
    have hpow : 1 ≤ (r / sParam (j + d + 1)) ^ gapParam (j + d) := one_le_pow₀ hratio
    calc amp j r ≤ amp (j + d) r := h1
      _ = amp (j + d) r * 1 := (mul_one _).symm
      _ ≤ amp (j + d) r * (r / sParam (j + d + 1)) ^ gapParam (j + d) :=
        mul_le_mul_of_nonneg_left hpow (amp_pos (j + d) hr).le

/-- Clean monotonicity of `amp`: for `r ≤ s_{k+1}`, `amp j r ≤ amp k r` for all `j ≥ k`. -/
private lemma amp_le_amp_of_ge {k : ℕ} {r : ℝ} (hr : 0 < r) (hle : r ≤ sParam (k + 1)) :
    ∀ j : ℕ, k ≤ j → amp j r ≤ amp k r := by
  intro j hkj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k + (d + 1) = k + d + 1 by omega, amp_succ_eq]
    have hle' : r ≤ sParam (k + d + 1) := hle.trans (sParam_mono (by omega))
    have hratio : r / sParam (k + d + 1) ≤ 1 := (div_le_one (sParam_pos _)).mpr hle'
    have hpow : (r / sParam (k + d + 1)) ^ gapParam (k + d) ≤ 1 :=
      pow_le_one₀ (div_nonneg hr.le (sParam_pos _).le) hratio
    calc amp (k + d) r * (r / sParam (k + d + 1)) ^ gapParam (k + d)
        ≤ amp (k + d) r * 1 := mul_le_mul_of_nonneg_left hpow (amp_pos (k + d) hr).le
      _ = amp (k + d) r := mul_one _
      _ ≤ amp k r := ih (by omega)

/-- Upper bound for `amp j r` when `j ≥ k + 2` and `r ≤ s_{k+1}`: keeps the jump `j - 1 → j`. -/
private lemma amp_le_mul_last_jump {k j : ℕ} {r : ℝ} (hr : 0 < r) (hle : r ≤ sParam (k + 1))
    (hj : k + 2 ≤ j) :
    amp j r ≤ amp k r * (r / sParam j) ^ gapParam (j - 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, amp_succ_eq]
  have h1 : amp j' r ≤ amp k r := amp_le_amp_of_ge hr hle j' (by omega)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (div_nonneg hr.le (sParam_pos _).le) _)

/-- Upper bound for `amp j r` when `j < k` and `s_k ≤ r`: keeps the single jump `j → j + 1`. -/
private lemma amp_le_mul_first_jump {k j : ℕ} {r : ℝ} (hr : 0 < r) (hge : sParam k ≤ r)
    (hj : j < k) :
    amp j r ≤ amp k r * (sParam (j + 1) / r) ^ gapParam j := by
  have h1 : amp (j + 1) r ≤ amp k r := amp_le_amp_of_le hr hge (j + 1) hj
  have h2 := amp_succ_eq j r
  have heq : amp j r = amp (j + 1) r * (sParam (j + 1) / r) ^ gapParam j := by
    rw [h2, mul_assoc, ← mul_pow]
    have hc : (r / sParam (j + 1)) * (sParam (j + 1) / r) = 1 := by
      field_simp [hr.ne', (sParam_pos (j + 1)).ne']
    rw [hc, one_pow, mul_one]
  rw [heq]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (div_nonneg (sParam_pos _).le hr.le) _)

/-- Upper bound for `amp j r` when `j + 2 < k` and `s_k ≤ r`: keeps BOTH jumps `j → j + 1` and
`k - 2 → k - 1`. -/
private lemma amp_le_mul_two_jumps {k j : ℕ} {r : ℝ} (hr : 0 < r) (hge : sParam k ≤ r)
    (hj : j + 2 < k) :
    amp j r ≤ amp k r * (sParam (j + 1) / r) ^ gapParam j *
      (sParam (k - 1) / r) ^ gapParam (k - 2) := by
  have hge_prev : sParam (k - 2) ≤ r := (sParam_mono (by omega)).trans hge
  have h1 : amp (j + 1) r ≤ amp (k - 2) r := amp_le_amp_of_le hr hge_prev (j + 1) (by omega)
  have h2 : amp (k - 2) r ≤ amp k r * (sParam (k - 1) / r) ^ gapParam (k - 2) := by
    have h := amp_le_mul_first_jump hr hge (j := k - 2) (by omega)
    rwa [show k - 2 + 1 = k - 1 by omega] at h
  have hstep : amp j r = amp (j + 1) r * (sParam (j + 1) / r) ^ gapParam j := by
    rw [amp_succ_eq j r, mul_assoc, ← mul_pow]
    have hc : (r / sParam (j + 1)) * (sParam (j + 1) / r) = 1 := by
      field_simp [hr.ne', (sParam_pos (j + 1)).ne']
    rw [hc, one_pow, mul_one]
  rw [hstep]
  calc amp (j + 1) r * (sParam (j + 1) / r) ^ gapParam j
      ≤ (amp k r * (sParam (k - 1) / r) ^ gapParam (k - 2)) *
          (sParam (j + 1) / r) ^ gapParam j :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg (div_nonneg (sParam_pos _).le hr.le) _)
    _ = amp k r * (sParam (j + 1) / r) ^ gapParam j *
          (sParam (k - 1) / r) ^ gapParam (k - 2) := by ring

/-- Parity sign `(-1)^t` for odd blocks `k`, `1` for even blocks `k`. -/
private noncomputable def paritySign (k : ℕ) (t : ℤ) : ℂ :=
  if Even k then 1 else (-1 : ℂ) ^ t

private lemma norm_paritySign (k : ℕ) (t : ℤ) : ‖paritySign k t‖ = 1 := by
  unfold paritySign
  split_ifs
  · simp
  · rw [norm_zpow, norm_neg, norm_one, one_zpow]

private lemma paritySign_mul_exp (k : ℕ) (t : ℤ) (θ : ℝ) :
    paritySign k t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) =
      if Even k then Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))
      else Complex.exp (Complex.I * (t : ℂ) * ((θ - Real.pi : ℝ) : ℂ)) := by
  unfold paritySign
  split_ifs
  · simp
  · have hpi : (-1 : ℂ) ^ t = Complex.exp (-(Complex.I * (t : ℂ) * (Real.pi : ℂ))) := by
      have h1 : (-1 : ℂ) = Complex.exp (-(Complex.I * (Real.pi : ℂ))) := by
        rw [Complex.exp_neg, mul_comm Complex.I, Complex.exp_pi_mul_I]
        norm_num
      rw [h1, ← Complex.exp_int_mul]
      congr 1; ring
    rw [hpi, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- Power-series coefficient inside block `k` at offset `t ∈ [-m_k, m_k]`. -/
private noncomputable def blockCoeff (k : ℕ) (t : ℤ) : ℂ :=
  paritySign k t * cesaroCoeff (mParam k) t * ((bWeight k * (sParam k) ^ (-t) : ℝ) : ℂ)

private lemma norm_blockCoeff_mul_pow (k : ℕ) (t : ℤ) {r : ℝ} (hr : 0 < r)
    (ht : -(mParam k : ℤ) ≤ t) :
    ‖blockCoeff k t‖ * r ^ ((cParam k : ℤ) + t).toNat =
      ‖cesaroCoeff (mParam k) t‖ * amp k r * (r / sParam k) ^ t := by
  have hnonneg : 0 ≤ (cParam k : ℤ) + t := by
    have := cParam_sub_mParam_pos k
    omega
  have hzpow : r ^ ((cParam k : ℤ) + t).toNat = r ^ ((cParam k : ℤ) + t) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  unfold blockCoeff amp
  rw [norm_mul, norm_mul, norm_paritySign, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (bWeight_pos k) (zpow_pos (sParam_pos k) (-t))), hzpow,
    zpow_add₀ hr.ne', zpow_natCast, div_zpow, zpow_neg]
  ring

/-- The coefficient sequence `a : ℕ → ℂ` of our entire function counterexample. -/
private noncomputable def coeffA (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    if cParam k - mParam k ≤ n ∧ n ≤ cParam k + mParam k then
      blockCoeff k ((n : ℤ) - (cParam k : ℤ))
    else 0

private lemma coeffA_eq_blockCoeff (k : ℕ) {t : ℤ}
    (ht : t ∈ Finset.Icc (-(mParam k : ℤ)) (mParam k)) :
    coeffA ((cParam k : ℤ) + t).toNat = blockCoeff k t := by
  have hmem := Finset.mem_Icc.mp ht
  have hcp := cParam_sub_mParam_pos k
  have hnonneg : 0 ≤ (cParam k : ℤ) + t := by omega
  set n := ((cParam k : ℤ) + t).toNat
  have hn_cast : (n : ℤ) = (cParam k : ℤ) + t := Int.toNat_of_nonneg hnonneg
  have hn_in : cParam k - mParam k ≤ n ∧ n ≤ cParam k + mParam k := by omega
  have hk_lt : k < n + 1 := by
    have := le_cParam_sub_mParam k
    omega
  unfold coeffA
  rw [Finset.sum_eq_single k]
  · simp only [hn_in, and_self, ↓reduceIte, show (n : ℤ) - (cParam k : ℤ) = t by omega]
  · intro j _ hjk
    split_ifs with hj_in
    · exfalso
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have := block_lt_of_lt hlt; omega
      · have := block_lt_of_lt hgt; omega
    · rfl
  · intro hk'
    exact (hk' (Finset.mem_range.mpr hk_lt)).elim

private lemma coeffA_eq_zero_of_outside {n : ℕ}
    (h : ∀ k : ℕ, ¬ (cParam k - mParam k ≤ n ∧ n ≤ cParam k + mParam k)) :
    coeffA n = 0 := by
  unfold coeffA
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [h k, ↓reduceIte]

private lemma coeffA_cParam (k : ℕ) :
    coeffA (cParam k) =
      ((1 / Real.pi : ℝ) : ℂ) * ((bWeight k : ℝ) : ℂ) := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(mParam k : ℤ)) (mParam k) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have heq := coeffA_eq_blockCoeff k h0
  simp only [add_zero, Int.toNat_natCast] at heq
  rw [heq]
  unfold blockCoeff paritySign
  split_ifs <;> simp [cesaroCoeff_zero]

private lemma coeffA_cParam_ne_zero (k : ℕ) : coeffA (cParam k) ≠ 0 := by
  rw [coeffA_cParam]
  refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (bWeight_pos k).ne')
  exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero Real.pi_ne_zero)

/-- Infinitely many coefficients `a_n` are nonzero (transcendental entire function). -/
private lemma infinite_support_coeffA : {n : ℕ | coeffA n ≠ 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := cParam) ?_ fun k => coeffA_cParam_ne_zero k
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := block_lt_of_lt hlt; omega
  · have := block_lt_of_lt hgt; omega

/-- The `k`-th polynomial block `P_k(z) = ∑_{|t| ≤ m_k} blockCoeff k t * z^{C_k + t}`. -/
private noncomputable def blockSum (k : ℕ) (z : ℂ) : ℂ :=
  ∑ t ∈ Finset.Icc (-(mParam k : ℤ)) (mParam k),
    blockCoeff k t * z ^ ((cParam k : ℤ) + t).toNat

/-- Upper-bound norm sum of block `k` at radius `r`. -/
private noncomputable def blockNorm (k : ℕ) (r : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc (-(mParam k : ℤ)) (mParam k),
    ‖blockCoeff k t‖ * r ^ ((cParam k : ℤ) + t).toNat

private lemma norm_blockSum_le (k : ℕ) (z : ℂ) :
    ‖blockSum k z‖ ≤ blockNorm k ‖z‖ := by
  unfold blockSum blockNorm
  calc ‖∑ t ∈ Finset.Icc (-(mParam k : ℤ)) (mParam k),
          blockCoeff k t * z ^ ((cParam k : ℤ) + t).toNat‖
      ≤ ∑ t ∈ Finset.Icc (-(mParam k : ℤ)) (mParam k),
          ‖blockCoeff k t * z ^ ((cParam k : ℤ) + t).toNat‖ := norm_sum_le _ _
    _ = ∑ t ∈ Finset.Icc (-(mParam k : ℤ)) (mParam k),
          ‖blockCoeff k t‖ * ‖z‖ ^ ((cParam k : ℤ) + t).toNat := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [norm_mul, norm_pow]

/-- Exact sum of `a_n z^n` over the interval `[0, cParam K + mParam K]` equals
`∑_{k ≤ K} blockSum k z`. -/
private lemma sum_range_coeffA_eq_sum_blockSum (z : ℂ) (K : ℕ) :
    ∑ n ∈ Finset.range (cParam K + mParam K + 1), coeffA n * z ^ n =
      ∑ k ∈ Finset.range (K + 1), blockSum k z := by
  induction K with
  | zero =>
    rw [Finset.sum_range_one]
    have hsplit : ∑ n ∈ Finset.range (cParam 0 + mParam 0 + 1), coeffA n * z ^ n =
        ∑ n ∈ Finset.Icc (cParam 0 - mParam 0) (cParam 0 + mParam 0), coeffA n * z ^ n := by
      have hsub : Finset.Icc (cParam 0 - mParam 0) (cParam 0 + mParam 0) ⊆
          Finset.range (cParam 0 + mParam 0 + 1) := fun n hn => by
        have := Finset.mem_Icc.mp hn
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      intro n hn hnot
      have hn' := Finset.mem_range.mp hn
      rw [Finset.mem_Icc] at hnot
      have h0 : coeffA n = 0 := coeffA_eq_zero_of_outside fun j => by
        by_cases hj : j = 0
        · subst hj; exact hnot
        · have hdisj := block_lt_of_lt (show 0 < j by omega)
          omega
      rw [h0, zero_mul]
    rw [hsplit]
    unfold blockSum
    refine Finset.sum_bij (fun n _ => (n : ℤ) - (cParam 0 : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      have := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; omega
    · intro t ht
      have hmem := Finset.mem_Icc.mp ht
      have hcp := cParam_sub_mParam_pos 0
      refine ⟨((cParam 0 : ℤ) + t).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      have hmem := Finset.mem_Icc.mp hn
      have ht : (n : ℤ) - (cParam 0 : ℤ) ∈ Finset.Icc (-(mParam 0 : ℤ)) (mParam 0) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq := coeffA_eq_blockCoeff 0 ht
      have hnat : ((cParam 0 : ℤ) + ((n : ℤ) - (cParam 0 : ℤ))).toNat = n := by omega
      rw [hnat] at heq ⊢
      rw [heq]
  | succ K ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [← ih]
    have hlt : cParam K + mParam K + 1 ≤ cParam (K + 1) + mParam (K + 1) + 1 := by
      have := block_disjoint K; omega
    rw [← Finset.sum_range_add_sum_Ico _ hlt]
    congr 1
    have hsub : Finset.Icc (cParam (K + 1) - mParam (K + 1)) (cParam (K + 1) + mParam (K + 1)) ⊆
        Finset.Ico (cParam K + mParam K + 1) (cParam (K + 1) + mParam (K + 1) + 1) := by
      intro n hn
      have := Finset.mem_Icc.mp hn
      have := block_disjoint K
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · unfold blockSum
      refine Finset.sum_bij (fun n _ => (n : ℤ) - (cParam (K + 1) : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn
        have := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; omega
      · intro t ht
        have hmem := Finset.mem_Icc.mp ht
        have hcp := cParam_sub_mParam_pos (K + 1)
        refine ⟨((cParam (K + 1) : ℤ) + t).toNat,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have hmem := Finset.mem_Icc.mp hn
        have ht : (n : ℤ) - (cParam (K + 1) : ℤ) ∈
            Finset.Icc (-(mParam (K + 1) : ℤ)) (mParam (K + 1)) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have heq := coeffA_eq_blockCoeff (K + 1) ht
        have hnat : ((cParam (K + 1) : ℤ) + ((n : ℤ) - (cParam (K + 1) : ℤ))).toNat = n := by omega
        rw [hnat] at heq ⊢
        rw [heq]
    · intro n hn hnot
      have hico := Finset.mem_Ico.mp hn
      rw [Finset.mem_Icc] at hnot
      have h0 : coeffA n = 0 := coeffA_eq_zero_of_outside fun j => by
        by_cases hj : j = K + 1
        · subst hj; exact hnot
        · rcases lt_or_gt_of_ne hj with hlt' | hgt'
          · by_cases hjk : j = K
            · subst hjk; omega
            · have := block_lt_of_lt (show j < K by omega); omega
          · have := block_lt_of_lt hgt'; omega
      rw [h0, zero_mul]

/-- Same identity for nonnegative norms. -/
private lemma sum_range_norm_coeffA_eq_sum_blockNorm (r : ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range (cParam K + mParam K + 1), ‖coeffA n‖ * r ^ n =
      ∑ k ∈ Finset.range (K + 1), blockNorm k r := by
  induction K with
  | zero =>
    rw [Finset.sum_range_one]
    have hsub : Finset.Icc (cParam 0 - mParam 0) (cParam 0 + mParam 0) ⊆
        Finset.range (cParam 0 + mParam 0 + 1) := fun n hn => by
      have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · unfold blockNorm
      refine Finset.sum_bij (fun n _ => (n : ℤ) - (cParam 0 : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; omega
      · intro t ht
        have hmem := Finset.mem_Icc.mp ht
        have hcp := cParam_sub_mParam_pos 0
        refine ⟨((cParam 0 : ℤ) + t).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have hmem := Finset.mem_Icc.mp hn
        have ht : (n : ℤ) - (cParam 0 : ℤ) ∈ Finset.Icc (-(mParam 0 : ℤ)) (mParam 0) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have heq := coeffA_eq_blockCoeff 0 ht
        have hnat : ((cParam 0 : ℤ) + ((n : ℤ) - (cParam 0 : ℤ))).toNat = n := by omega
        rw [hnat] at heq ⊢
        rw [heq]
    · intro n hn hnot
      have hn' := Finset.mem_range.mp hn
      rw [Finset.mem_Icc] at hnot
      have h0 : coeffA n = 0 := coeffA_eq_zero_of_outside fun j => by
        by_cases hj : j = 0
        · subst hj; exact hnot
        · have := block_lt_of_lt (show 0 < j by omega); omega
      rw [h0, norm_zero, zero_mul]
  | succ K ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [← ih]
    have hlt : cParam K + mParam K + 1 ≤ cParam (K + 1) + mParam (K + 1) + 1 := by
      have := block_disjoint K; omega
    rw [← Finset.sum_range_add_sum_Ico _ hlt]
    congr 1
    have hsub : Finset.Icc (cParam (K + 1) - mParam (K + 1)) (cParam (K + 1) + mParam (K + 1)) ⊆
        Finset.Ico (cParam K + mParam K + 1) (cParam (K + 1) + mParam (K + 1) + 1) := by
      intro n hn; have := Finset.mem_Icc.mp hn; have := block_disjoint K
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · unfold blockNorm
      refine Finset.sum_bij (fun n _ => (n : ℤ) - (cParam (K + 1) : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; omega
      · intro t ht
        have hmem := Finset.mem_Icc.mp ht
        have hcp := cParam_sub_mParam_pos (K + 1)
        refine ⟨((cParam (K + 1) : ℤ) + t).toNat,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have hmem := Finset.mem_Icc.mp hn
        have ht : (n : ℤ) - (cParam (K + 1) : ℤ) ∈
            Finset.Icc (-(mParam (K + 1) : ℤ)) (mParam (K + 1)) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have heq := coeffA_eq_blockCoeff (K + 1) ht
        have hnat : ((cParam (K + 1) : ℤ) + ((n : ℤ) - (cParam (K + 1) : ℤ))).toNat = n := by omega
        rw [hnat] at heq ⊢
        rw [heq]
    · intro n hn hnot
      have hico := Finset.mem_Ico.mp hn
      rw [Finset.mem_Icc] at hnot
      have h0 : coeffA n = 0 := coeffA_eq_zero_of_outside fun j => by
        by_cases hj : j = K + 1
        · subst hj; exact hnot
        · rcases lt_or_gt_of_ne hj with hlt' | hgt'
          · by_cases hjk : j = K
            · subst hjk; omega
            · have := block_lt_of_lt (show j < K by omega); omega
          · have := block_lt_of_lt hgt'; omega
      rw [h0, norm_zero, zero_mul]

/-- Cardinality of `Finset.Icc (-(m : ℤ)) m` is `2 * m + 1`. -/
private lemma card_Icc_symm (m : ℕ) : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
  rw [Int.card_Icc]
  omega

/-- Elementary polynomial-vs-exponential bounds for the gap exponents `gapParam j = 3 * 4^{j+1}`. -/
private lemma gap_ge_upper_tail {j : ℕ} (hj : 2 ≤ j) :
    (j + 1) * (2 * j) + mParam j ≤ gapParam (j - 1) := by
  have hm := mParam_le j
  rw [gapParam_eq (j - 1), show j - 1 + 1 = j by omega]
  have haux : ∀ n : ℕ, 2 ≤ n → (n + 1) * (2 * n) + n ≤ 3 * 4 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      calc (n + 1 + 1) * (2 * (n + 1)) + (n + 1)
          ≤ 4 * ((n + 1) * (2 * n) + n) := by nlinarith
        _ ≤ 4 * (3 * 4 ^ n) := Nat.mul_le_mul_left 4 ih
        _ = 3 * 4 ^ (n + 1) := by ring
  exact (Nat.add_le_add_left hm _).trans (haux j hj)

private lemma gap_ge_lower_absorb (j : ℕ) :
    (j + 3) * mParam j + mParam j ≤ gapParam j := by
  have hm := mParam_le j
  rw [gapParam_eq j]
  have haux : ∀ n : ℕ, (n + 3) * n + n ≤ 3 * 4 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h2 : 12 ≤ 3 * 4 ^ (n + 1) := by
        have := four_pow_ge_linear n; omega
      calc (n + 1 + 3) * (n + 1) + (n + 1)
          ≤ 3 * ((n + 3) * n + n) + 12 := by nlinarith
        _ ≤ 3 * (3 * 4 ^ (n + 1)) + 3 * 4 ^ (n + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 ih) h2
        _ = 3 * 4 ^ (n + 1 + 1) := by ring
  have hmul : (j + 3) * mParam j ≤ (j + 3) * j := Nat.mul_le_mul_left _ hm
  exact (Nat.add_le_add hmul hm).trans (haux j)

private lemma gap_ge_lower_tail {k : ℕ} (hk : 4 ≤ k) :
    (k + 1) * (3 * k) + mParam (k - 2) ≤ gapParam (k - 2) := by
  have hm : mParam (k - 2) ≤ k := (mParam_le _).trans (by omega)
  rw [gapParam_eq (k - 2), show k - 2 + 1 = k - 1 by omega]
  have haux : ∀ n : ℕ, 4 ≤ n → (n + 1) * (3 * n) + n ≤ 3 * 4 ^ (n - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub]
      calc (n + 1 + 1) * (3 * (n + 1)) + (n + 1)
          ≤ 4 * ((n + 1) * (3 * n) + n) := by nlinarith
        _ ≤ 4 * (3 * 4 ^ (n - 1)) := Nat.mul_le_mul_left 4 ih
        _ = 3 * 4 ^ (n - 1 + 1) := by ring
  exact (Nat.add_le_add_left hm _).trans (haux k hk)

private lemma gap_ge_caseA {k : ℕ} (hk : 4 ≤ k) :
    2 * ((k + 2) * (2 * k)) + mParam (k + 1) ≤ gapParam k := by
  have hm : mParam (k + 1) ≤ k + 1 := mParam_le _
  rw [gapParam_eq k]
  have haux : ∀ n : ℕ, 4 ≤ n → 2 * ((n + 2) * (2 * n)) + (n + 1) ≤ 3 * 4 ^ (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      calc 2 * ((n + 1 + 2) * (2 * (n + 1))) + (n + 1 + 1)
          ≤ 4 * (2 * ((n + 2) * (2 * n)) + (n + 1)) := by nlinarith
        _ ≤ 4 * (3 * 4 ^ (n + 1)) := Nat.mul_le_mul_left 4 ih
        _ = 3 * 4 ^ (n + 1 + 1) := by ring
  exact (Nat.add_le_add_left hm _).trans (haux k hk)

private lemma gap_ge_caseB {k : ℕ} (hk : 4 ≤ k) :
    2 * ((k + 2) * (3 * k)) + mParam (k - 1) ≤ gapParam (k - 1) := by
  have hm : mParam (k - 1) ≤ k := (mParam_le _).trans (by omega)
  rw [gapParam_eq (k - 1), show k - 1 + 1 = k by omega]
  have haux : ∀ n : ℕ, 4 ≤ n → 2 * ((n + 2) * (3 * n)) + n ≤ 3 * 4 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      calc 2 * ((n + 1 + 2) * (3 * (n + 1))) + (n + 1)
          ≤ 4 * (2 * ((n + 2) * (3 * n)) + n) := by nlinarith
        _ ≤ 4 * (3 * 4 ^ n) := Nat.mul_le_mul_left 4 ih
        _ = 3 * 4 ^ (n + 1) := by ring
  exact (Nat.add_le_add_left hm _).trans (haux k hk)

private lemma two_mul_add_one_le_two_pow {j : ℕ} (hj : 3 ≤ j) : 2 * j + 1 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ']; omega

private lemma two_mul_mParam_add_one_le_two_pow {j : ℕ} (hj : 2 ≤ j) :
    2 * mParam j + 1 ≤ 2 ^ j := by
  by_cases hj2 : j = 2
  · subst hj2
    have hm1 : mParam 2 ≤ 1 := by
      have h4 := mParam_pow_four_le 2
      by_contra hlt
      push Not at hlt
      have : 2 ^ 4 ≤ mParam 2 ^ 4 := Nat.pow_le_pow_left hlt 4
      omega
    omega
  · have h1 : 2 * mParam j + 1 ≤ 2 * j + 1 := by have := mParam_le j; omega
    exact h1.trans (two_mul_add_one_le_two_pow (by omega))

/-- Upper-tail decay for block `j ≥ k + 2` when `r ≤ s_{k+1}`. -/
private lemma blockNorm_upper_tail_le {k j : ℕ} {r : ℝ} (hr : 0 < r) (hle : r ≤ sParam (k + 1))
    (hj : k + 2 ≤ j) :
    blockNorm j r ≤ amp k r * (1 / 2 : ℝ) ^ j := by
  have hj2 : 2 ≤ j := by omega
  have hr_le_sj : r ≤ sParam j := hle.trans (sParam_mono (by omega))
  have hr_div_le : r / sParam j ≤ ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) := by
    have h1 : r / sParam j ≤ sParam (j - 1) / sParam j :=
      div_le_div_of_nonneg_right (hle.trans (sParam_mono (by omega))) (sParam_pos j).le
    refine h1.trans_eq ?_
    dsimp only [sParam]
    have hsub : ((j - 1 : ℕ) : ℝ) + 2 = ((j + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
    rw [hsub]; push_cast; ring
  have hterm : ∀ t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j),
      ‖blockCoeff j t‖ * r ^ ((cParam j : ℤ) + t).toNat ≤
        amp k r * (1 / 2 : ℝ) ^ (2 * j) := by
    intro t ht
    have hmem := Finset.mem_Icc.mp ht
    rw [norm_blockCoeff_mul_pow j t hr hmem.1]
    have hc1 : ‖cesaroCoeff (mParam j) t‖ ≤ 1 := norm_cesaroCoeff_le_one _ _
    have hpow_le : (r / sParam j) ^ t ≤ (sParam j / r) ^ mParam j := by
      have hinv_ge1 : 1 ≤ sParam j / r := (one_le_div hr).mpr hr_le_sj
      have heq : (r / sParam j) ^ t = (sParam j / r) ^ (-t) := by
        rw [zpow_neg, ← inv_zpow, inv_div]
      rw [heq, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hinv_ge1 (by omega)
    have hamp := amp_le_mul_last_jump hr hle hj
    have hgap := gap_ge_upper_tail hj2
    have hcomb : (r / sParam j) ^ gapParam (j - 1) * (sParam j / r) ^ mParam j =
        (r / sParam j) ^ (gapParam (j - 1) - mParam j) := by
      have hsplit : gapParam (j - 1) = (gapParam (j - 1) - mParam j) + mParam j := by omega
      conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow]
      have hc : (r / sParam j) * (sParam j / r) = 1 := by
        field_simp [hr.ne', (sParam_pos j).ne']
      rw [hc, one_pow, mul_one]
    have hdecay : (r / sParam j) ^ (gapParam (j - 1) - mParam j) ≤ (1 / 2 : ℝ) ^ (2 * j) := by
      calc (r / sParam j) ^ (gapParam (j - 1) - mParam j)
          ≤ (((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)) ^ (gapParam (j - 1) - mParam j) :=
            pow_le_pow_left₀ (div_nonneg hr.le (sParam_pos j).le) hr_div_le _
        _ ≤ (1 / 2 : ℝ) ^ (2 * j) :=
            div_succ_pow_le_half_pow_of_le (by omega) (by omega)
    have hr_sj_pos : 0 < r / sParam j := div_pos hr (sParam_pos j)
    have hamp_k_nn : 0 ≤ amp k r := (amp_pos k hr).le
    calc ‖cesaroCoeff (mParam j) t‖ * amp j r * (r / sParam j) ^ t
        ≤ 1 * (amp k r * (r / sParam j) ^ gapParam (j - 1)) * (sParam j / r) ^ mParam j := by
          have h1 : ‖cesaroCoeff (mParam j) t‖ * amp j r ≤
              1 * (amp k r * (r / sParam j) ^ gapParam (j - 1)) :=
            mul_le_mul hc1 hamp (amp_pos j hr).le (by norm_num)
          exact mul_le_mul h1 hpow_le (zpow_nonneg hr_sj_pos.le t)
            (mul_nonneg (by norm_num) (mul_nonneg hamp_k_nn (pow_nonneg hr_sj_pos.le _)))
      _ = amp k r * ((r / sParam j) ^ gapParam (j - 1) * (sParam j / r) ^ mParam j) := by ring
      _ = amp k r * (r / sParam j) ^ (gapParam (j - 1) - mParam j) := by rw [hcomb]
      _ ≤ amp k r * (1 / 2 : ℝ) ^ (2 * j) :=
          mul_le_mul_of_nonneg_left hdecay hamp_k_nn
  have hcard_le : ((2 * mParam j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast two_mul_mParam_add_one_le_two_pow hj2
  calc blockNorm j r
      ≤ ∑ _t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j), amp k r * (1 / 2 : ℝ) ^ (2 * j) :=
        Finset.sum_le_sum hterm
    _ = ((2 * mParam j + 1 : ℕ) : ℝ) * (amp k r * (1 / 2 : ℝ) ^ (2 * j)) := by
        rw [Finset.sum_const, card_Icc_symm, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ j * (amp k r * (1 / 2 : ℝ) ^ (2 * j)) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (amp_pos k hr).le (by positivity))
    _ = amp k r * (1 / 2 : ℝ) ^ j := by
        rw [show (2 * j : ℕ) = j + j by omega, pow_add]
        have hcancel : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ j * (amp k r * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j))
            = amp k r * (((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ j) := by ring
          _ = amp k r * (1 / 2 : ℝ) ^ j := by rw [hcancel, one_mul]

/-- The power series `∑ coeffA n * z ^ n` converges absolutely on all of `ℂ` (entire function). -/
private lemma summable_norm_coeffA (z : ℂ) : Summable (fun n : ℕ => ‖coeffA n * z ^ n‖) := by
  by_cases hz : z = 0
  · subst hz
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set K := Nat.ceil ‖z‖
    have hle : ‖z‖ ≤ sParam (K + 1) := by
      dsimp only [sParam]
      have := Nat.le_ceil ‖z‖
      push_cast; linarith
    have hblock_sum : Summable (fun j : ℕ => blockNorm j ‖z‖) := by
      have hgeom : Summable (fun j : ℕ => amp K ‖z‖ * (1 / 2 : ℝ) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine Summable.of_nonneg_of_le (fun j => Finset.sum_nonneg fun _ _ => by positivity) ?_
        (hgeom.comp_injective (add_left_injective (K + 2))) |>
        (summable_nat_add_iff (K + 2)).mp
      intro i
      exact blockNorm_upper_tail_le hr hle (by omega)
    refine summable_of_sum_range_le (c := ∑' j : ℕ, blockNorm j ‖z‖)
      (fun n => norm_nonneg _) fun N => ?_
    have hN_le : N ≤ cParam N + mParam N + 1 := by
      have := le_cParam_sub_mParam N; omega
    calc ∑ n ∈ Finset.range N, ‖coeffA n * z ^ n‖
        ≤ ∑ n ∈ Finset.range (cParam N + mParam N + 1), ‖coeffA n * z ^ n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) fun _ _ _ => norm_nonneg _
      _ = ∑ n ∈ Finset.range (cParam N + mParam N + 1), ‖coeffA n‖ * ‖z‖ ^ n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, norm_pow]
      _ = ∑ j ∈ Finset.range (N + 1), blockNorm j ‖z‖ :=
          sum_range_norm_coeffA_eq_sum_blockNorm ‖z‖ N
      _ ≤ ∑' j : ℕ, blockNorm j ‖z‖ :=
          hblock_sum.sum_le_tsum _ fun j _ => Finset.sum_nonneg fun _ _ => by positivity

private lemma summable_coeffA (z : ℂ) : Summable (fun n : ℕ => coeffA n * z ^ n) :=
  (summable_norm_coeffA z).of_norm

private lemma summable_blockNorm {r : ℝ} (hr : 0 < r) : Summable (fun j : ℕ => blockNorm j r) := by
  set K := Nat.ceil r
  have hle : r ≤ sParam (K + 1) := by
    dsimp only [sParam]; have := Nat.le_ceil r; push_cast; linarith
  have hgeom : Summable (fun j : ℕ => amp K r * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact (summable_nat_add_iff (K + 2)).mp
    (Summable.of_nonneg_of_le (fun j => Finset.sum_nonneg fun _ _ => by positivity)
      (fun i => blockNorm_upper_tail_le hr hle (by omega))
      (hgeom.comp_injective (add_left_injective (K + 2))))

private lemma summable_blockSum (z : ℂ) : Summable (fun j : ℕ => blockSum j z) := by
  by_cases hz : z = 0
  · subst hz
    refine summable_of_ne_finset_zero (s := ∅) fun j _ => ?_
    unfold blockSum
    refine Finset.sum_eq_zero fun t ht => ?_
    have hmem := Finset.mem_Icc.mp ht
    have hpos : 1 ≤ ((cParam j : ℤ) + t).toNat := by
      have := cParam_sub_mParam_pos j; omega
    rw [zero_pow (by omega), mul_zero]
  · exact ((summable_blockNorm (norm_pos_iff.mpr hz)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => norm_blockSum_le j z)).of_norm

/-- The power series sum `∑' n, coeffA n * z ^ n` equals the block sum `∑' k, blockSum k z`. -/
private lemma tsum_coeffA_eq_tsum_blockSum (z : ℂ) :
    (∑' n : ℕ, coeffA n * z ^ n) = ∑' k : ℕ, blockSum k z := by
  have h1 : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (cParam K + mParam K + 1), coeffA n * z ^ n)
      atTop (𝓝 (∑' n : ℕ, coeffA n * z ^ n)) := by
    refine ((summable_coeffA z).hasSum.tendsto_sum_nat).comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun K hK => ?_⟩
    have := le_cParam_sub_mParam K; omega
  have h2 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), blockSum k z)
      atTop (𝓝 (∑' k : ℕ, blockSum k z)) :=
    ((summable_blockSum z).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  simp_rw [sum_range_coeffA_eq_sum_blockSum z] at h1
  exact tendsto_nhds_unique h1 h2

end BlockConstruction

section TailAndMainEstimates

/-- Tail sum of `blockNorm j r` for `j ≥ k + 2` when `r ≤ s_{k+1}`. -/
private lemma tsum_blockNorm_upper_tail {k : ℕ} {r : ℝ} (hr : 0 < r) (hle : r ≤ sParam (k + 1)) :
    (∑' i : ℕ, blockNorm (i + (k + 2)) r) ≤ amp k r * (1 / 2 : ℝ) ^ (k + 1) := by
  have hsum_lhs : Summable (fun i : ℕ => blockNorm (i + (k + 2)) r) :=
    (summable_blockNorm hr).comp_injective (add_left_injective (k + 2))
  have hsum_rhs : Summable (fun i : ℕ => amp k r * (1 / 2 : ℝ) ^ (i + (k + 2))) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective (k + 2))).mul_left _
  have hle_tsum : (∑' i : ℕ, blockNorm (i + (k + 2)) r) ≤
      ∑' i : ℕ, amp k r * (1 / 2 : ℝ) ^ (i + (k + 2)) :=
    hsum_lhs.tsum_le_tsum (fun i => blockNorm_upper_tail_le hr hle (by omega)) hsum_rhs
  have hgeom : (∑' i : ℕ, amp k r * (1 / 2 : ℝ) ^ (i + (k + 2))) =
      amp k r * (1 / 2 : ℝ) ^ (k + 1) := by
    have hpow : (fun i : ℕ => amp k r * (1 / 2 : ℝ) ^ (i + (k + 2))) =
        fun i : ℕ => (amp k r * (1 / 2 : ℝ) ^ (k + 2)) * (1 / 2 : ℝ) ^ i := by
      ext i; rw [pow_add]; ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
    ring
  exact hle_tsum.trans_eq hgeom

/-- Individual lower-tail bound: for `k ≥ 4`, `s_k ≤ r`, and `j ≤ k - 2`,
`blockNorm j r ≤ amp k r * (2 * k + 1) * 2 ^ k * (1 / 2) ^ (3 * k)`. -/
private lemma blockNorm_lower_tail_term {k j : ℕ} {r : ℝ} (hk : 4 ≤ k) (hr : 0 < r)
    (hge : sParam k ≤ r) (hj : j ≤ k - 2) :
    blockNorm j r ≤ amp k r * ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := by
  have hsj_le_r : sParam j ≤ r := (sParam_mono (by omega)).trans hge
  have hratio_k : sParam (k - 1) / r ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
    have h1 : sParam (k - 1) / r ≤ sParam (k - 1) / sParam k :=
      div_le_div_of_nonneg_left (sParam_pos _).le (sParam_pos k) hge
    refine h1.trans_eq ?_
    dsimp only [sParam]
    have hsub : ((k - 1 : ℕ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hsub]; push_cast; ring
  have hterm : ∀ t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j),
      ‖blockCoeff j t‖ * r ^ ((cParam j : ℤ) + t).toNat ≤
        amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := by
    intro t ht
    have hmem := Finset.mem_Icc.mp ht
    rw [norm_blockCoeff_mul_pow j t hr hmem.1]
    have hc1 : ‖cesaroCoeff (mParam j) t‖ ≤ 1 := norm_cesaroCoeff_le_one _ _
    have hpow_le : (r / sParam j) ^ t ≤ (2 * (r / sParam (j + 1))) ^ mParam j := by
      have hge1 : 1 ≤ r / sParam j := (one_le_div (sParam_pos j)).mpr hsj_le_r
      have h1 : (r / sParam j) ^ t ≤ (r / sParam j) ^ mParam j := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ hge1 hmem.2
      have h2 : r / sParam j ≤ 2 * (r / sParam (j + 1)) := by
        have hstep := sParam_succ_div_le_two j
        calc r / sParam j = (sParam (j + 1) / sParam j) * (r / sParam (j + 1)) := by
              field_simp [(sParam_pos j).ne', (sParam_pos (j + 1)).ne']
          _ ≤ 2 * (r / sParam (j + 1)) :=
              mul_le_mul_of_nonneg_right hstep (div_nonneg hr.le (sParam_pos _).le)
      exact h1.trans (pow_le_pow_left₀ (div_nonneg hr.le (sParam_pos j).le) h2 _)
    have hamp_k_nn : 0 ≤ amp k r := (amp_pos k hr).le
    have hr_sj_nn : 0 ≤ r / sParam j := div_nonneg hr.le (sParam_pos j).le
    have hskm1_r_nn : 0 ≤ sParam (k - 1) / r := div_nonneg (sParam_pos _).le hr.le
    by_cases hjk : j = k - 2
    · subst hjk
      have hamp := amp_le_mul_first_jump hr hge (j := k - 2) (by omega)
      rw [show k - 2 + 1 = k - 1 by omega] at hamp
      have hgap := gap_ge_lower_tail hk
      have hcomb : (sParam (k - 1) / r) ^ gapParam (k - 2) *
            (2 * (r / sParam (k - 1))) ^ mParam (k - 2) =
          (2 : ℝ) ^ mParam (k - 2) *
            (sParam (k - 1) / r) ^ (gapParam (k - 2) - mParam (k - 2)) := by
        rw [mul_pow]
        have hsplit : gapParam (k - 2) =
            (gapParam (k - 2) - mParam (k - 2)) + mParam (k - 2) := by omega
        have hc : (sParam (k - 1) / r) * (r / sParam (k - 1)) = 1 := by
          field_simp [hr.ne', (sParam_pos (k - 1)).ne']
        calc (sParam (k - 1) / r) ^ gapParam (k - 2) *
              ((2 : ℝ) ^ mParam (k - 2) * (r / sParam (k - 1)) ^ mParam (k - 2))
            = (2 : ℝ) ^ mParam (k - 2) *
              ((sParam (k - 1) / r) ^ (gapParam (k - 2) - mParam (k - 2)) *
                ((sParam (k - 1) / r) * (r / sParam (k - 1))) ^ mParam (k - 2)) := by
              conv_lhs => rw [hsplit, pow_add]
              rw [mul_pow]; ring
          _ = (2 : ℝ) ^ mParam (k - 2) *
              (sParam (k - 1) / r) ^ (gapParam (k - 2) - mParam (k - 2)) := by
              rw [hc, one_pow, mul_one]
      have h2m : (2 : ℝ) ^ mParam (k - 2) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) ((mParam_le _).trans (by omega))
      have hdecay : (sParam (k - 1) / r) ^ (gapParam (k - 2) - mParam (k - 2)) ≤
          (1 / 2 : ℝ) ^ (3 * k) := by
        calc (sParam (k - 1) / r) ^ (gapParam (k - 2) - mParam (k - 2))
            ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ^
                (gapParam (k - 2) - mParam (k - 2)) :=
              pow_le_pow_left₀ hskm1_r_nn hratio_k _
          _ ≤ (1 / 2 : ℝ) ^ (3 * k) :=
              div_succ_pow_le_half_pow_of_le (by omega) (by omega)
      rw [show k - 2 + 1 = k - 1 by omega] at hpow_le
      calc ‖cesaroCoeff (mParam (k - 2)) t‖ * amp (k - 2) r * (r / sParam (k - 2)) ^ t
          ≤ 1 * (amp k r * (sParam (k - 1) / r) ^ gapParam (k - 2)) *
              (2 * (r / sParam (k - 1))) ^ mParam (k - 2) := by
            have h1 := mul_le_mul hc1 hamp (amp_pos (k - 2) hr).le (by norm_num)
            exact mul_le_mul h1 hpow_le (zpow_nonneg hr_sj_nn t)
              (mul_nonneg (by norm_num) (mul_nonneg hamp_k_nn (pow_nonneg hskm1_r_nn _)))
        _ = amp k r * ((sParam (k - 1) / r) ^ gapParam (k - 2) *
              (2 * (r / sParam (k - 1))) ^ mParam (k - 2)) := by ring
        _ = amp k r * ((2 : ℝ) ^ mParam (k - 2) *
              (sParam (k - 1) / r) ^ (gapParam (k - 2) - mParam (k - 2))) := by rw [hcomb]
        _ ≤ amp k r * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h2m hdecay (pow_nonneg hskm1_r_nn _) (by positivity))
              hamp_k_nn
        _ = amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := by ring
    · have hj_lt : j + 2 < k := by omega
      have hamp := amp_le_mul_two_jumps hr hge hj_lt
      have habs_gap := gap_ge_lower_absorb j
      have hsj1_r_nn : 0 ≤ sParam (j + 1) / r := div_nonneg (sParam_pos _).le hr.le
      have hcomb : (sParam (j + 1) / r) ^ gapParam j * (2 * (r / sParam (j + 1))) ^ mParam j =
          (2 : ℝ) ^ mParam j * (sParam (j + 1) / r) ^ (gapParam j - mParam j) := by
        rw [mul_pow]
        have hsplit : gapParam j = (gapParam j - mParam j) + mParam j := by omega
        have hc : (sParam (j + 1) / r) * (r / sParam (j + 1)) = 1 := by
          field_simp [hr.ne', (sParam_pos (j + 1)).ne']
        calc (sParam (j + 1) / r) ^ gapParam j *
              ((2 : ℝ) ^ mParam j * (r / sParam (j + 1)) ^ mParam j)
            = (2 : ℝ) ^ mParam j * ((sParam (j + 1) / r) ^ (gapParam j - mParam j) *
                ((sParam (j + 1) / r) * (r / sParam (j + 1))) ^ mParam j) := by
              conv_lhs => rw [hsplit, pow_add]
              rw [mul_pow]; ring
          _ = (2 : ℝ) ^ mParam j * (sParam (j + 1) / r) ^ (gapParam j - mParam j) := by
              rw [hc, one_pow, mul_one]
      have hratio_j : sParam (j + 1) / r ≤ ((j + 3 : ℕ) : ℝ) / (((j + 3 : ℕ) : ℝ) + 1) := by
        have h1 : sParam (j + 1) / r ≤ sParam (j + 1) / sParam (j + 2) :=
          div_le_div_of_nonneg_left (sParam_pos _).le (sParam_pos _)
            ((sParam_mono (by omega)).trans hge)
        refine h1.trans_eq ?_
        dsimp only [sParam]; push_cast; ring
      have habs_le1 : (2 : ℝ) ^ mParam j * (sParam (j + 1) / r) ^ (gapParam j - mParam j) ≤ 1 := by
        have hdec : (sParam (j + 1) / r) ^ (gapParam j - mParam j) ≤ (1 / 2 : ℝ) ^ mParam j := by
          calc (sParam (j + 1) / r) ^ (gapParam j - mParam j)
              ≤ (((j + 3 : ℕ) : ℝ) / (((j + 3 : ℕ) : ℝ) + 1)) ^ (gapParam j - mParam j) :=
                pow_le_pow_left₀ hsj1_r_nn hratio_j _
            _ ≤ (1 / 2 : ℝ) ^ mParam j :=
                div_succ_pow_le_half_pow_of_le (by omega) (by omega)
        calc (2 : ℝ) ^ mParam j * (sParam (j + 1) / r) ^ (gapParam j - mParam j)
            ≤ (2 : ℝ) ^ mParam j * (1 / 2 : ℝ) ^ mParam j :=
              mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      have hgap_k := gap_ge_lower_tail hk
      have hdecay_k : (sParam (k - 1) / r) ^ gapParam (k - 2) ≤ (1 / 2 : ℝ) ^ (3 * k) := by
        calc (sParam (k - 1) / r) ^ gapParam (k - 2)
            ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ^ gapParam (k - 2) :=
              pow_le_pow_left₀ hskm1_r_nn hratio_k _
          _ ≤ (1 / 2 : ℝ) ^ (3 * k) :=
              div_succ_pow_le_half_pow_of_le (by omega) (by omega)
      have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc ‖cesaroCoeff (mParam j) t‖ * amp j r * (r / sParam j) ^ t
          ≤ 1 * (amp k r * (sParam (j + 1) / r) ^ gapParam j *
              (sParam (k - 1) / r) ^ gapParam (k - 2)) *
              (2 * (r / sParam (j + 1))) ^ mParam j := by
            have h1 := mul_le_mul hc1 hamp (amp_pos j hr).le (by norm_num)
            exact mul_le_mul h1 hpow_le (zpow_nonneg hr_sj_nn t)
              (mul_nonneg (by norm_num)
                (mul_nonneg (mul_nonneg hamp_k_nn (pow_nonneg hsj1_r_nn _))
                  (pow_nonneg hskm1_r_nn _)))
        _ = amp k r *
              ((sParam (j + 1) / r) ^ gapParam j * (2 * (r / sParam (j + 1))) ^ mParam j) *
              (sParam (k - 1) / r) ^ gapParam (k - 2) := by ring
        _ = amp k r *
              ((2 : ℝ) ^ mParam j * (sParam (j + 1) / r) ^ (gapParam j - mParam j)) *
              (sParam (k - 1) / r) ^ gapParam (k - 2) := by rw [hcomb]
        _ ≤ amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := by
            have hleft : amp k r *
                ((2 : ℝ) ^ mParam j * (sParam (j + 1) / r) ^ (gapParam j - mParam j)) ≤
                amp k r * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (habs_le1.trans h1_le_2k) hamp_k_nn
            exact mul_le_mul hleft hdecay_k (pow_nonneg hskm1_r_nn _)
              (mul_nonneg hamp_k_nn (by positivity))
  have hcard : ((2 * mParam j + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    have := (mParam_le j).trans (show j ≤ k by omega)
    exact_mod_cast (by omega : 2 * mParam j + 1 ≤ 2 * k + 1)
  calc blockNorm j r
      ≤ ∑ _t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j),
          amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := Finset.sum_le_sum hterm
    _ = ((2 * mParam j + 1 : ℕ) : ℝ) * (amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) := by
        rw [Finset.sum_const, card_Icc_symm, nsmul_eq_mul]
    _ ≤ ((2 * k + 1 : ℕ) : ℝ) * (amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg (amp_pos k hr).le (by positivity)) (by positivity))
    _ = amp k r * ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := by ring

/-- Sum of `blockNorm j r` over `j < k - 1` (i.e. `j ≤ k - 2`) is `≤ 3 * amp k r * (1 / 2) ^ k`. -/
private lemma sum_blockNorm_lower_tail {k : ℕ} {r : ℝ} (hk : 4 ≤ k) (hr : 0 < r)
    (hge : sParam k ≤ r) :
    (∑ j ∈ Finset.range (k - 1), blockNorm j r) ≤ amp k r * (3 * (1 / 2 : ℝ) ^ k) := by
  have hle : (∑ j ∈ Finset.range (k - 1), blockNorm j r) ≤
      ∑ _j ∈ Finset.range (k - 1),
        (amp k r * ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) :=
    Finset.sum_le_sum fun j hj =>
      blockNorm_lower_tail_term hk hr hge (by have := Finset.mem_range.mp hj; omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hpoly : ((k - 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
    have hnat : (k - 1) * (2 * k + 1) ≤ 3 * 2 ^ k := by
      have hsq : k * k ≤ 2 ^ k := by
        have haux : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
            calc (n + 1) * (n + 1) ≤ 2 * (n * n) := by nlinarith
              _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (n + 1) := by ring
        exact haux k hk
      have hsub : (k - 1) * (2 * k + 1) ≤ k * (2 * k + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le k 1)
      nlinarith
    exact_mod_cast hnat
  have hamp_nn : 0 ≤ amp k r := (amp_pos k hr).le
  calc (∑ j ∈ Finset.range (k - 1), blockNorm j r)
      ≤ ((k - 1 : ℕ) : ℝ) * (amp k r * ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k *
          (1 / 2 : ℝ) ^ (3 * k)) := hle
    _ = amp k r * (((k - 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) *
          ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) := by ring
    _ ≤ amp k r * (3 * (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) := by
        gcongr
    _ = amp k r * (3 * (1 / 2 : ℝ) ^ k) := by
        rw [show (3 * k : ℕ) = k + k + k by omega, pow_add, pow_add]
        have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc amp k r * (3 * (2 : ℝ) ^ k) *
              ((2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k))
            = amp k r * (3 * (((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
                ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k)) := by ring
          _ = amp k r * (3 * (1 / 2 : ℝ) ^ k) := by rw [hcancel, one_mul, one_mul]

/-- Case A (`r ^ 2 ≤ s_k * s_{k+1}`): block `k + 1` is `≤ 2 * amp k r * (1 / 2) ^ k`. -/
private lemma blockNorm_succ_caseA {k : ℕ} {r : ℝ} (hk : 4 ≤ k) (hr : 0 < r)
    (hcaseA : r ^ 2 ≤ sParam k * sParam (k + 1)) :
    blockNorm (k + 1) r ≤ amp k r * (2 * (1 / 2 : ℝ) ^ k) := by
  have hsq_ratio : (r / sParam (k + 1)) ^ 2 ≤
      ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) + 1) := by
    rw [div_pow, div_le_iff₀ (pow_pos (sParam_pos (k + 1)) 2)]
    have h1 : (((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) = sParam k / sParam (k + 1) := by
      dsimp only [sParam]; push_cast; ring
    rw [h1]
    calc r ^ 2 ≤ sParam k * sParam (k + 1) := hcaseA
      _ = sParam k / sParam (k + 1) * sParam (k + 1) ^ 2 := by
          field_simp [(sParam_pos (k + 1)).ne']
  have hr_le : r ≤ sParam (k + 1) := by
    have h1 : r ^ 2 ≤ sParam (k + 1) ^ 2 := by
      nlinarith [sParam_mono (Nat.le_succ k), sParam_pos (k + 1)]
    nlinarith [sParam_pos (k + 1)]
  have hamp_k_nn : 0 ≤ amp k r := (amp_pos k hr).le
  have hr_sk1_nn : 0 ≤ r / sParam (k + 1) := div_nonneg hr.le (sParam_pos _).le
  have hterm : ∀ t ∈ Finset.Icc (-(mParam (k + 1) : ℤ)) (mParam (k + 1)),
      ‖blockCoeff (k + 1) t‖ * r ^ ((cParam (k + 1) : ℤ) + t).toNat ≤
        amp k r * (1 / 2 : ℝ) ^ (2 * k) := by
    intro t ht
    have hmem := Finset.mem_Icc.mp ht
    rw [norm_blockCoeff_mul_pow (k + 1) t hr hmem.1, amp_succ_eq]
    have hc1 : ‖cesaroCoeff (mParam (k + 1)) t‖ ≤ 1 := norm_cesaroCoeff_le_one _ _
    have hpow_le : (r / sParam (k + 1)) ^ t ≤ (sParam (k + 1) / r) ^ mParam (k + 1) := by
      have hinv : 1 ≤ sParam (k + 1) / r := (one_le_div hr).mpr hr_le
      have heq : (r / sParam (k + 1)) ^ t = (sParam (k + 1) / r) ^ (-t) := by
        rw [zpow_neg, ← inv_zpow, inv_div]
      rw [heq, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hinv (by omega)
    have hgap := gap_ge_caseA hk
    have hcomb : (r / sParam (k + 1)) ^ gapParam k * (sParam (k + 1) / r) ^ mParam (k + 1) =
        (r / sParam (k + 1)) ^ (gapParam k - mParam (k + 1)) := by
      have hsplit : gapParam k = (gapParam k - mParam (k + 1)) + mParam (k + 1) := by omega
      conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow]
      have hc : (r / sParam (k + 1)) * (sParam (k + 1) / r) = 1 := by
        field_simp [hr.ne', (sParam_pos (k + 1)).ne']
      rw [hc, one_pow, mul_one]
    have hdecay : (r / sParam (k + 1)) ^ (gapParam k - mParam (k + 1)) ≤
        (1 / 2 : ℝ) ^ (2 * k) := by
      have hle1 : r / sParam (k + 1) ≤ 1 := (div_le_one (sParam_pos _)).mpr hr_le
      calc (r / sParam (k + 1)) ^ (gapParam k - mParam (k + 1))
          ≤ (r / sParam (k + 1)) ^ (2 * ((k + 2) * (2 * k))) :=
            pow_le_pow_of_le_one hr_sk1_nn hle1 (by omega)
        _ = ((r / sParam (k + 1)) ^ 2) ^ ((k + 2) * (2 * k)) := pow_mul _ 2 _
        _ ≤ (((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) ^ ((k + 2) * (2 * k)) :=
            pow_le_pow_left₀ (by positivity) hsq_ratio _
        _ ≤ (1 / 2 : ℝ) ^ (2 * k) :=
            div_succ_pow_mul_le_half_pow (by omega) (2 * k)
    calc ‖cesaroCoeff (mParam (k + 1)) t‖ *
            (amp k r * (r / sParam (k + 1)) ^ gapParam k) * (r / sParam (k + 1)) ^ t
        ≤ 1 * (amp k r * (r / sParam (k + 1)) ^ gapParam k) *
            (sParam (k + 1) / r) ^ mParam (k + 1) := by
          have h1 : ‖cesaroCoeff (mParam (k + 1)) t‖ *
              (amp k r * (r / sParam (k + 1)) ^ gapParam k) ≤
              1 * (amp k r * (r / sParam (k + 1)) ^ gapParam k) :=
            mul_le_mul_of_nonneg_right hc1 (mul_nonneg hamp_k_nn (pow_nonneg hr_sk1_nn _))
          exact mul_le_mul h1 hpow_le (zpow_nonneg hr_sk1_nn t)
            (mul_nonneg (by norm_num) (mul_nonneg hamp_k_nn (pow_nonneg hr_sk1_nn _)))
      _ = amp k r * ((r / sParam (k + 1)) ^ gapParam k *
            (sParam (k + 1) / r) ^ mParam (k + 1)) := by ring
      _ = amp k r * (r / sParam (k + 1)) ^ (gapParam k - mParam (k + 1)) := by rw [hcomb]
      _ ≤ amp k r * (1 / 2 : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hdecay hamp_k_nn
  have hcard : ((2 * mParam (k + 1) + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have h1 : 2 * mParam (k + 1) + 1 ≤ 2 * (k + 1) + 1 := by have := mParam_le (k + 1); omega
    have h2 : 2 * (k + 1) + 1 ≤ 2 * 2 ^ k := by
      have := two_mul_add_one_le_two_pow (show 3 ≤ k + 1 by omega)
      rw [pow_succ'] at this; omega
    exact_mod_cast h1.trans h2
  calc blockNorm (k + 1) r
      ≤ ∑ _t ∈ Finset.Icc (-(mParam (k + 1) : ℤ)) (mParam (k + 1)),
          amp k r * (1 / 2 : ℝ) ^ (2 * k) := Finset.sum_le_sum hterm
    _ = ((2 * mParam (k + 1) + 1 : ℕ) : ℝ) * (amp k r * (1 / 2 : ℝ) ^ (2 * k)) := by
        rw [Finset.sum_const, card_Icc_symm, nsmul_eq_mul]
    _ ≤ (2 * (2 : ℝ) ^ k) * (amp k r * (1 / 2 : ℝ) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hamp_k_nn (by positivity))
    _ = amp k r * (2 * (1 / 2 : ℝ) ^ k) := by
        rw [show (2 * k : ℕ) = k + k by omega, pow_add]
        have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc 2 * (2 : ℝ) ^ k * (amp k r * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k))
            = amp k r * (2 * (((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k)) := by ring
          _ = amp k r * (2 * (1 / 2 : ℝ) ^ k) := by rw [hcancel, one_mul]

/-- Case B (`s_k * s_{k+1} ≤ r ^ 2`): block `k - 1` is negligible (`≤ amp k r * (1 / 2) ^ k`). -/
private lemma blockNorm_pred_caseB {k : ℕ} {r : ℝ} (hk : 4 ≤ k) (hr : 0 < r)
    (hcaseB : sParam k * sParam (k + 1) ≤ r ^ 2) :
    blockNorm (k - 1) r ≤ amp k r * (1 / 2 : ℝ) ^ k := by
  have hamp_k_nn : 0 ≤ amp k r := (amp_pos k hr).le
  have hsk_r_nn : 0 ≤ sParam k / r := div_nonneg (sParam_pos k).le hr.le
  have hr_skm1_nn : 0 ≤ r / sParam (k - 1) := div_nonneg hr.le (sParam_pos _).le
  have hsq_ratio : (sParam k / r) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) + 1) := by
    rw [div_pow, div_le_iff₀ (pow_pos hr 2)]
    have h1 : (((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) = sParam k / sParam (k + 1) := by
      dsimp only [sParam]; push_cast; ring
    rw [h1]
    have hmul : sParam k ^ 2 ≤ sParam k / sParam (k + 1) * (sParam k * sParam (k + 1)) := by
      field_simp [(sParam_pos (k + 1)).ne']
      exact le_rfl
    exact hmul.trans
      (mul_le_mul_of_nonneg_left hcaseB (div_nonneg (sParam_pos k).le (sParam_pos _).le))
  have hge : sParam k ≤ r := by
    have h1 : sParam k ^ 2 ≤ r ^ 2 := by
      nlinarith [sParam_mono (Nat.le_succ k), sParam_pos k]
    nlinarith [sParam_pos k]
  have hs_prev_le : sParam (k - 1) ≤ r := (sParam_mono (by omega)).trans hge
  have hterm : ∀ t ∈ Finset.Icc (-(mParam (k - 1) : ℤ)) (mParam (k - 1)),
      ‖blockCoeff (k - 1) t‖ * r ^ ((cParam (k - 1) : ℤ) + t).toNat ≤
        amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := by
    intro t ht
    have hmem := Finset.mem_Icc.mp ht
    rw [norm_blockCoeff_mul_pow (k - 1) t hr hmem.1]
    have hc1 : ‖cesaroCoeff (mParam (k - 1)) t‖ ≤ 1 := norm_cesaroCoeff_le_one _ _
    have hpow_le : (r / sParam (k - 1)) ^ t ≤ (2 * (r / sParam k)) ^ mParam (k - 1) := by
      have hge1 : 1 ≤ r / sParam (k - 1) := (one_le_div (sParam_pos _)).mpr hs_prev_le
      have h1 : (r / sParam (k - 1)) ^ t ≤ (r / sParam (k - 1)) ^ mParam (k - 1) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ hge1 hmem.2
      have h2 : r / sParam (k - 1) ≤ 2 * (r / sParam k) := by
        have hstep := sParam_succ_div_le_two (k - 1)
        rw [show k - 1 + 1 = k by omega] at hstep
        calc r / sParam (k - 1) = (sParam k / sParam (k - 1)) * (r / sParam k) := by
              field_simp [(sParam_pos (k - 1)).ne', (sParam_pos k).ne']
          _ ≤ 2 * (r / sParam k) :=
              mul_le_mul_of_nonneg_right hstep (div_nonneg hr.le (sParam_pos k).le)
      exact h1.trans (pow_le_pow_left₀ hr_skm1_nn h2 _)
    have hamp := amp_le_mul_first_jump hr hge (j := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hamp
    have hgap := gap_ge_caseB hk
    have hcomb : (sParam k / r) ^ gapParam (k - 1) * (2 * (r / sParam k)) ^ mParam (k - 1) =
        (2 : ℝ) ^ mParam (k - 1) * (sParam k / r) ^ (gapParam (k - 1) - mParam (k - 1)) := by
      rw [mul_pow]
      have hsplit : gapParam (k - 1) = (gapParam (k - 1) - mParam (k - 1)) + mParam (k - 1) := by
        omega
      have hc : (sParam k / r) * (r / sParam k) = 1 := by
        field_simp [hr.ne', (sParam_pos k).ne']
      calc (sParam k / r) ^ gapParam (k - 1) *
            ((2 : ℝ) ^ mParam (k - 1) * (r / sParam k) ^ mParam (k - 1))
          = (2 : ℝ) ^ mParam (k - 1) *
            ((sParam k / r) ^ (gapParam (k - 1) - mParam (k - 1)) *
              ((sParam k / r) * (r / sParam k)) ^ mParam (k - 1)) := by
            conv_lhs => rw [hsplit, pow_add]
            rw [mul_pow]; ring
        _ = (2 : ℝ) ^ mParam (k - 1) * (sParam k / r) ^ (gapParam (k - 1) - mParam (k - 1)) := by
            rw [hc, one_pow, mul_one]
    have h2m : (2 : ℝ) ^ mParam (k - 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) ((mParam_le _).trans (by omega))
    have hdecay : (sParam k / r) ^ (gapParam (k - 1) - mParam (k - 1)) ≤
        (1 / 2 : ℝ) ^ (3 * k) := by
      have hle1 : sParam k / r ≤ 1 := (div_le_one hr).mpr hge
      calc (sParam k / r) ^ (gapParam (k - 1) - mParam (k - 1))
          ≤ (sParam k / r) ^ (2 * ((k + 2) * (3 * k))) :=
            pow_le_pow_of_le_one hsk_r_nn hle1 (by omega)
        _ = ((sParam k / r) ^ 2) ^ ((k + 2) * (3 * k)) := pow_mul _ 2 _
        _ ≤ (((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) ^ ((k + 2) * (3 * k)) :=
            pow_le_pow_left₀ (by positivity) hsq_ratio _
        _ ≤ (1 / 2 : ℝ) ^ (3 * k) :=
            div_succ_pow_mul_le_half_pow (by omega) (3 * k)
    calc ‖cesaroCoeff (mParam (k - 1)) t‖ * amp (k - 1) r * (r / sParam (k - 1)) ^ t
        ≤ 1 * (amp k r * (sParam k / r) ^ gapParam (k - 1)) *
            (2 * (r / sParam k)) ^ mParam (k - 1) := by
          have h1 := mul_le_mul hc1 hamp (amp_pos (k - 1) hr).le (by norm_num)
          exact mul_le_mul h1 hpow_le (zpow_nonneg hr_skm1_nn t)
            (mul_nonneg (by norm_num) (mul_nonneg hamp_k_nn (pow_nonneg hsk_r_nn _)))
      _ = amp k r * ((sParam k / r) ^ gapParam (k - 1) *
            (2 * (r / sParam k)) ^ mParam (k - 1)) := by ring
      _ = amp k r * ((2 : ℝ) ^ mParam (k - 1) *
            (sParam k / r) ^ (gapParam (k - 1) - mParam (k - 1))) := by rw [hcomb]
      _ ≤ amp k r * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h2m hdecay (pow_nonneg hsk_r_nn _) (by positivity))
            hamp_k_nn
      _ = amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := by ring
  have hcard : ((2 * mParam (k - 1) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : 2 * mParam (k - 1) + 1 ≤ 2 * k + 1 := by
      have := (mParam_le (k - 1)).trans (by omega : k - 1 ≤ k); omega
    have h2 : 2 * k + 1 ≤ 2 ^ k := two_mul_add_one_le_two_pow (by omega)
    exact_mod_cast h1.trans h2
  calc blockNorm (k - 1) r
      ≤ ∑ _t ∈ Finset.Icc (-(mParam (k - 1) : ℤ)) (mParam (k - 1)),
          amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := Finset.sum_le_sum hterm
    _ = ((2 * mParam (k - 1) + 1 : ℕ) : ℝ) *
          (amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) := by
        rw [Finset.sum_const, card_Icc_symm, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (amp k r * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg hamp_k_nn (by positivity)) (by positivity))
    _ = amp k r * (1 / 2 : ℝ) ^ k := by
        rw [show (3 * k : ℕ) = k + k + k by omega, pow_add, pow_add]
        have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ k * (amp k r * (2 : ℝ) ^ k *
              ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k))
            = amp k r * (((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
                ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k) := by ring
          _ = amp k r * (1 / 2 : ℝ) ^ k := by rw [hcancel, one_mul, one_mul]

/-- Distortion bound on `(r / s_j)^t - 1` for active blocks `j ∈ {k - 1, k, k + 1}` when
`r ∈ [s_k, s_{k+1}]` and `k ≥ 16`. -/
private lemma abs_ratio_zpow_sub_one_le {k j : ℕ} {r : ℝ} (hk : 16 ≤ k)
    (hge : sParam k ≤ r) (hle : r ≤ sParam (k + 1)) (hj_lo : k - 1 ≤ j) (hj_hi : j ≤ k + 1)
    {t : ℤ} (ht : t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j)) :
    |(r / sParam j) ^ t - 1| ≤ 4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1) := by
  have hr : 0 < r := (sParam_pos k).trans_le hge
  have hmem := Finset.mem_Icc.mp ht
  have hu_le : t.natAbs ≤ mParam (k + 1) := by
    have hm_le : mParam j ≤ mParam (k + 1) := mParam_mono hj_hi
    omega
  set x : ℝ := 2 / ((k : ℝ) + 1)
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have h1x_pos : 0 < 1 + x := by linarith
  have hux : (t.natAbs : ℝ) * x ≤ 1 / 2 := by
    dsimp only [x]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h4 : (4 * mParam (k + 1)) ^ 4 ≤ (k + 1) ^ 4 := by
      have hm4 := mParam_pow_four_le (k + 1)
      have h256 : 256 ≤ (k + 1) ^ 3 := by
        have : 17 ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      calc (4 * mParam (k + 1)) ^ 4 = 256 * mParam (k + 1) ^ 4 := by ring
        _ ≤ 256 * (k + 1) := Nat.mul_le_mul_left 256 hm4
        _ ≤ (k + 1) ^ 3 * (k + 1) := Nat.mul_le_mul_right (k + 1) h256
        _ = (k + 1) ^ 4 := by ring
    have h4m : 4 * mParam (k + 1) ≤ k + 1 := by
      by_contra hlt
      push Not at hlt
      have : (k + 1) ^ 4 < (4 * mParam (k + 1)) ^ 4 :=
        Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    have h4u : (4 * t.natAbs : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (by omega : 4 * t.natAbs ≤ k + 1)
    linarith
  have hupper_base : r / sParam j ≤ 1 + x := by
    have h1 : r / sParam j ≤ sParam (k + 1) / sParam (k - 1) :=
      div_le_div₀ (sParam_pos (k + 1)).le hle (sParam_pos _) (sParam_mono hj_lo)
    refine h1.trans_eq ?_
    dsimp only [sParam, x]
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hden : (k : ℝ) - 1 + 2 = (k : ℝ) + 1 := by ring
    rw [hden]
    field_simp [hk1]
  have hlower_base : (1 + x)⁻¹ ≤ r / sParam j := by
    have h1 : sParam k / sParam (k + 1) ≤ r / sParam j :=
      div_le_div₀ hr.le hge (sParam_pos j) (sParam_mono hj_hi)
    have h2 : (1 + x)⁻¹ ≤ sParam k / sParam (k + 1) := by
      rw [inv_le_iff_one_le_mul₀ h1x_pos]
      dsimp only [sParam, x]
      push_cast
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 3 ≠ 0)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact h2.trans h1
  have hr_sj_nn : 0 ≤ r / sParam j := div_nonneg hr.le (sParam_pos j).le
  have hup_zpow : (r / sParam j) ^ t ≤ (1 + x) ^ t.natAbs := by
    rcases le_or_gt 0 t with hnn | hneg
    · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      simp only [zpow_natCast, Int.natAbs_natCast]
      exact pow_le_pow_left₀ hr_sj_nn hupper_base u
    · obtain ⟨u, hu⟩ := Int.exists_eq_neg_ofNat hneg.le
      rw [hu, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]
      have hinv : (r / sParam j)⁻¹ ≤ 1 + x := by
        rw [inv_le_comm₀ (div_pos hr (sParam_pos j)) h1x_pos]
        exact hlower_base
      exact pow_le_pow_left₀ (inv_nonneg.mpr hr_sj_nn) hinv u
  have hlo_zpow : ((1 + x) ^ t.natAbs)⁻¹ ≤ (r / sParam j) ^ t := by
    rcases le_or_gt 0 t with hnn | hneg
    · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      simp only [zpow_natCast, Int.natAbs_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hlower_base u
    · obtain ⟨u, hu⟩ := Int.exists_eq_neg_ofNat hneg.le
      rw [hu, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, ← inv_pow]
      have hinv : (1 + x)⁻¹ ≤ (r / sParam j)⁻¹ :=
        inv_anti₀ (div_pos hr (sParam_pos j)) hupper_base
      exact pow_le_pow_left₀ (by positivity) hinv u
  have hup := hup_zpow.trans (pow_one_add_le_one_add_two_mul hx t.natAbs hux)
  have hlo := (one_sub_two_mul_le_inv_pow hx hux).trans hlo_zpow
  have h2ux : 2 * (t.natAbs : ℝ) * x ≤ 4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1) := by
    dsimp only [x]
    have hcast : (t.natAbs : ℝ) ≤ (mParam (k + 1) : ℝ) := by exact_mod_cast hu_le
    have hmul : 2 * (t.natAbs : ℝ) * (2 / ((k : ℝ) + 1)) =
        4 * (t.natAbs : ℝ) / ((k : ℝ) + 1) := by ring
    rw [hmul]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- Block approximation error: on `|z| = r ∈ [s_k, s_{k+1}]` with `z = r e^{iθ}` and
`j ∈ {k - 1, k, k + 1}`, `blockSum j z` is close to
`e^{i C_j θ} * amp j r * σ_{m_j}(bumpC)(θ - (j mod 2) π)`. -/
private lemma norm_blockSum_sub_cesaro_le {k j : ℕ} {r : ℝ} (hk : 16 ≤ k)
    (hge : sParam k ≤ r) (hle : r ≤ sParam (k + 1)) (hj_lo : k - 1 ≤ j) (hj_hi : j ≤ k + 1)
    (θ : ℝ) :
    ‖blockSum j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
          fourierCesaroMean bumpC (mParam j) (if Even j then θ else θ - Real.pi)‖ ≤
      amp k r * (12 * (mParam (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1)) := by
  have hr : 0 < r := (sParam_pos k).trans_le hge
  have hamp_le : amp j r ≤ amp k r := by
    by_cases hjk : j ≤ k
    · exact amp_le_amp_of_le hr hge j hjk
    · exact amp_le_amp_of_ge hr hle j (by omega)
  have hterm_eq : ∀ t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j),
      blockCoeff j t * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ ((cParam j : ℤ) + t).toNat =
        Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
          (cesaroCoeff (mParam j) t *
            Complex.exp (Complex.I * (t : ℂ) * ((if Even j then θ else θ - Real.pi : ℝ) : ℂ))) *
          (((r / sParam j) ^ t : ℝ) : ℂ) := by
    intro t ht
    have hmem := Finset.mem_Icc.mp ht
    have hnonneg : 0 ≤ (cParam j : ℤ) + t := by have := cParam_sub_mParam_pos j; omega
    have hpow_r : (r : ℂ) ^ ((cParam j : ℤ) + t).toNat =
        ((r ^ cParam j : ℝ) : ℂ) * ((r ^ t : ℝ) : ℂ) := by
      have hreal : r ^ ((cParam j : ℤ) + t).toNat = r ^ cParam j * r ^ t := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_add₀ hr.ne', zpow_natCast]
      rw [← Complex.ofReal_pow, hreal, Complex.ofReal_mul]
    have hpow_e : Complex.exp (Complex.I * (θ : ℂ)) ^ ((cParam j : ℤ) + t).toNat =
        Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hcast : (((cParam j : ℤ) + t).toNat : ℂ) = (cParam j : ℂ) + (t : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [hcast]; ring
    have hpar := paritySign_mul_exp j t θ
    have hsplit_if : Complex.exp (Complex.I * (t : ℂ) *
          ((if Even j then θ else θ - Real.pi : ℝ) : ℂ)) =
        paritySign j t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
      rw [hpar]; split_ifs <;> rfl
    rw [mul_pow, hpow_r, hpow_e, hsplit_if]
    unfold blockCoeff amp
    have hs_zpow : ((bWeight j * (sParam j) ^ (-t) : ℝ) : ℂ) *
          (((r ^ cParam j : ℝ) : ℂ) * ((r ^ t : ℝ) : ℂ)) =
        ((bWeight j * r ^ cParam j : ℝ) : ℂ) * (((r / sParam j) ^ t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [div_zpow, zpow_neg]
      ring
    calc paritySign j t * cesaroCoeff (mParam j) t * ((bWeight j * (sParam j) ^ (-t) : ℝ) : ℂ) *
          (((r ^ cParam j : ℝ) : ℂ) * ((r ^ t : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))))
        = Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) *
          (((bWeight j * (sParam j) ^ (-t) : ℝ) : ℂ) *
            (((r ^ cParam j : ℝ) : ℂ) * ((r ^ t : ℝ) : ℂ))) *
          (cesaroCoeff (mParam j) t *
            (paritySign j t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)))) := by ring
      _ = Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) *
          (((bWeight j * r ^ cParam j : ℝ) : ℂ) * (((r / sParam j) ^ t : ℝ) : ℂ)) *
          (cesaroCoeff (mParam j) t *
            (paritySign j t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)))) := by rw [hs_zpow]
      _ = Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) *
          ((bWeight j * r ^ cParam j : ℝ) : ℂ) *
          (cesaroCoeff (mParam j) t *
            (paritySign j t * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)))) *
          (((r / sParam j) ^ t : ℝ) : ℂ) := by ring
  unfold blockSum
  rw [Finset.sum_congr rfl hterm_eq, fourierCesaroMean_bumpC_eq, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hamp_k_nn : 0 ≤ amp k r := (amp_pos k hr).le
  have hterm_le : ∀ t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j),
      ‖Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
            (cesaroCoeff (mParam j) t *
              Complex.exp (Complex.I * (t : ℂ) * ((if Even j then θ else θ - Real.pi : ℝ) : ℂ))) *
            (((r / sParam j) ^ t : ℝ) : ℂ) -
          Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
            (cesaroCoeff (mParam j) t *
              Complex.exp (Complex.I * (t : ℂ) *
                ((if Even j then θ else θ - Real.pi : ℝ) : ℂ)))‖ ≤
        amp k r * (4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1)) := by
    intro t ht
    have hfac : Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
            (cesaroCoeff (mParam j) t *
              Complex.exp (Complex.I * (t : ℂ) * ((if Even j then θ else θ - Real.pi : ℝ) : ℂ))) *
            (((r / sParam j) ^ t : ℝ) : ℂ) -
          Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
            (cesaroCoeff (mParam j) t *
              Complex.exp (Complex.I * (t : ℂ) *
                ((if Even j then θ else θ - Real.pi : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
          cesaroCoeff (mParam j) t *
          Complex.exp (Complex.I * (t : ℂ) * ((if Even j then θ else θ - Real.pi : ℝ) : ℂ)) *
          ((((r / sParam j) ^ t - 1 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul]
    have he1 : ‖Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [show Complex.I * (cParam j : ℂ) * (θ : ℂ) =
        Complex.I * (((cParam j : ℝ) * θ : ℝ) : ℂ) by push_cast; ring]
      exact norm_exp_I_mul_real _
    have he2 : ‖Complex.exp (Complex.I * (t : ℂ) *
        ((if Even j then θ else θ - Real.pi : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * (t : ℂ) * ((if Even j then θ else θ - Real.pi : ℝ) : ℂ) =
        Complex.I * (((t : ℝ) * (if Even j then θ else θ - Real.pi) : ℝ) : ℂ) by push_cast; ring]
      exact norm_exp_I_mul_real _
    rw [he1, he2, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (amp_pos j hr), Complex.norm_real, Real.norm_eq_abs]
    have hc1 := norm_cesaroCoeff_le_one (mParam j) t
    have hdist := abs_ratio_zpow_sub_one_le hk hge hle hj_lo hj_hi ht
    calc amp j r * ‖cesaroCoeff (mParam j) t‖ * |(r / sParam j) ^ t - 1|
        ≤ amp k r * 1 * (4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1)) := by
          have h1 : amp j r * ‖cesaroCoeff (mParam j) t‖ ≤ amp k r * 1 :=
            mul_le_mul hamp_le hc1 (norm_nonneg _) hamp_k_nn
          exact mul_le_mul h1 hdist (abs_nonneg _) (mul_nonneg hamp_k_nn (by norm_num))
      _ = amp k r * (4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1)) := by ring
  have hcard : ((2 * mParam j + 1 : ℕ) : ℝ) ≤ 3 * (mParam (k + 1) : ℝ) := by
    have h2 : 2 ≤ mParam (k + 1) := two_le_mParam (by omega)
    have hm_le : mParam j ≤ mParam (k + 1) := mParam_mono hj_hi
    exact_mod_cast (by omega : 2 * mParam j + 1 ≤ 3 * mParam (k + 1))
  calc ‖∑ t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j), _‖
      ≤ ∑ t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j),
          amp k r * (4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
    _ = ((2 * mParam j + 1 : ℕ) : ℝ) *
          (amp k r * (4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1))) := by
        rw [Finset.sum_const, card_Icc_symm, nsmul_eq_mul]
    _ ≤ (3 * (mParam (k + 1) : ℝ)) *
          (amp k r * (4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hamp_k_nn (by positivity))
    _ = amp k r * (12 * (mParam (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1)) := by ring

/-- Exact maximum term `⨆ n, ‖coeffA n‖ * r ^ n = (1 / π) * amp k r` for `r ∈ [s_k, s_{k+1}]`
once `k` is sufficiently large. -/
private lemma maxTerm_eq_inv_pi_mul_amp :
    ∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ r : ℝ, sParam k ≤ r → r ≤ sParam (k + 1) →
      (⨆ n : ℕ, ‖coeffA n‖ * r ^ n) = (1 / Real.pi) * amp k r := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hgap_pi : 0 < 4 / Real.pi - 1 := by
    rw [sub_pos, one_lt_div Real.pi_pos]; exact hpi4
  have htend_dist :
      Tendsto (fun k : ℕ => 4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      (show Tendsto (fun k : ℕ => 4 / Real.sqrt ((k : ℝ) + 1)) atTop (𝓝 0) by
        have hsqrt : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.div_atTop hsqrt)
    have hm_le : (mParam (k + 1) : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h1 : mParam (k + 1) ^ 2 ≤ k + 1 := by
        have h2 : mParam (k + 1) ^ 2 ≤ Nat.sqrt (k + 1) := by
          simpa [mParam, sq] using Nat.sqrt_le (Nat.sqrt (k + 1))
        exact h2.trans (Nat.sqrt_le_self (k + 1))
      exact_mod_cast h1
    have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    calc 4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1)
        ≤ 4 * Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * Real.sqrt ((k : ℝ) + 1) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = 4 / Real.sqrt ((k : ℝ) + 1) := by field_simp [hpos.ne']
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htend_dist) (4 / Real.pi - 1) hgap_pi
  refine ⟨max 16 K₁, le_max_left _ _, fun k hk r hge hle => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
  have hkK₁ : K₁ ≤ k := le_trans (le_max_right _ _) hk
  have hr : 0 < r := (sParam_pos k).trans_le hge
  have hdist_lt : 4 * (mParam (k + 1) : ℝ) / ((k : ℝ) + 1) ≤ 4 / Real.pi - 1 := by
    have h := hK₁ k hkK₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  have hub : ∀ n : ℕ, ‖coeffA n‖ * r ^ n ≤ (1 / Real.pi) * amp k r := by
    intro n
    by_cases hin : ∃ j : ℕ, cParam j - mParam j ≤ n ∧ n ≤ cParam j + mParam j
    · obtain ⟨j, hj_lo, hj_hi⟩ := hin
      set t : ℤ := (n : ℤ) - (cParam j : ℤ)
      have ht : t ∈ Finset.Icc (-(mParam j : ℤ)) (mParam j) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hn_eq : ((cParam j : ℤ) + t).toNat = n := by omega
      have hcoeff : coeffA n = blockCoeff j t := by
        have := coeffA_eq_blockCoeff j ht
        rwa [hn_eq] at this
      rw [hcoeff, ← hn_eq]
      by_cases hj_act : k - 1 ≤ j ∧ j ≤ k + 1
      · rw [norm_blockCoeff_mul_pow j t hr (Finset.mem_Icc.mp ht).1]
        have hamp_le : amp j r ≤ amp k r := by
          by_cases hjk : j ≤ k
          · exact amp_le_amp_of_le hr hge j hjk
          · exact amp_le_amp_of_ge hr hle j (by omega)
        by_cases ht0 : t = 0
        · rw [ht0, norm_cesaroCoeff_zero, zpow_zero, mul_one]
          exact mul_le_mul_of_nonneg_left hamp_le (by positivity)
        · have hc_le := norm_cesaroCoeff_ne_zero (mParam j) ht0
          have hr_zpow : (r / sParam j) ^ t ≤ 4 / Real.pi := by
            have hd := abs_ratio_zpow_sub_one_le hk16 hge hle hj_act.1 hj_act.2 ht
            linarith [(abs_le.mp hd).2]
          calc ‖cesaroCoeff (mParam j) t‖ * amp j r * (r / sParam j) ^ t
              ≤ (1 / 4 : ℝ) * amp k r * (4 / Real.pi) := by
                have h1 : ‖cesaroCoeff (mParam j) t‖ * amp j r ≤ (1 / 4 : ℝ) * amp k r :=
                  mul_le_mul hc_le hamp_le (amp_pos j hr).le (by norm_num)
                exact mul_le_mul h1 hr_zpow
                  (zpow_nonneg (div_nonneg hr.le (sParam_pos j).le) t)
                  (mul_nonneg (by norm_num) (amp_pos k hr).le)
            _ = (1 / Real.pi) * amp k r := by ring
      · have hbn_term : ‖blockCoeff j t‖ * r ^ ((cParam j : ℤ) + t).toNat ≤ blockNorm j r :=
          Finset.single_le_sum (f := fun s : ℤ => ‖blockCoeff j s‖ * r ^ ((cParam j : ℤ) + s).toNat)
            (fun _ _ => by positivity) ht
        have hinv_pi : (1 / 4 : ℝ) < 1 / Real.pi := by
          rw [one_div_lt_one_div (by norm_num) Real.pi_pos]; exact hpi4
        by_cases hjl : j ≤ k - 2
        · have hlt := blockNorm_lower_tail_term (by omega) hr hge hjl
          have hsmall : ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) ≤
              1 / Real.pi := by
            have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
              exact_mod_cast two_mul_add_one_le_two_pow (by omega)
            have h2 : ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) ≤
                (1 / 2 : ℝ) ^ k := by
              calc ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)
                  ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k) := by gcongr
                _ = (1 / 2 : ℝ) ^ k := by
                    rw [show (3 * k : ℕ) = k + k + k by omega, pow_add, pow_add]
                    have hc : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
                    calc (2 : ℝ) ^ k * (2 : ℝ) ^ k *
                          ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k)
                        = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
                            (1 / 2 : ℝ) ^ k := by ring
                      _ = (1 / 2 : ℝ) ^ k := by rw [hc, one_mul, one_mul]
            have h3 : (1 / 2 : ℝ) ^ k ≤ 1 / 4 := by
              calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                _ = 1 / 4 := by norm_num
            linarith
          calc ‖blockCoeff j t‖ * r ^ ((cParam j : ℤ) + t).toNat
              ≤ blockNorm j r := hbn_term
            _ ≤ amp k r * (((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (3 * k)) := by
                linarith
            _ ≤ amp k r * (1 / Real.pi) := mul_le_mul_of_nonneg_left hsmall (amp_pos k hr).le
            _ = (1 / Real.pi) * amp k r := mul_comm _ _
        · have hjg : k + 2 ≤ j := by omega
          have hlt := blockNorm_upper_tail_le hr hle hjg
          have hsmall : (1 / 2 : ℝ) ^ j ≤ 1 / Real.pi := by
            have h1 : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h2 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
            linarith
          calc ‖blockCoeff j t‖ * r ^ ((cParam j : ℤ) + t).toNat
              ≤ blockNorm j r := hbn_term
            _ ≤ amp k r * (1 / 2 : ℝ) ^ j := hlt
            _ ≤ amp k r * (1 / Real.pi) := mul_le_mul_of_nonneg_left hsmall (amp_pos k hr).le
            _ = (1 / Real.pi) * amp k r := mul_comm _ _
    · push Not at hin
      rw [coeffA_eq_zero_of_outside (fun j ⟨h1, h2⟩ => (hin j h1).not_ge h2), norm_zero, zero_mul]
      exact mul_nonneg (by positivity) (amp_pos k hr).le
  apply le_antisymm
  · exact ciSup_le hub
  · have hbdd : BddAbove (Set.range (fun n : ℕ => ‖coeffA n‖ * r ^ n)) :=
      ⟨(1 / Real.pi) * amp k r, Set.forall_mem_range.mpr hub⟩
    have hck : ‖coeffA (cParam k)‖ * r ^ cParam k = (1 / Real.pi) * amp k r := by
      rw [coeffA_cParam, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr Real.pi_pos), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (bWeight_pos k)]
      unfold amp; ring
    rw [← hck]
    exact le_ciSup hbdd (cParam k)

/-- Splitting the full block sum `∑' j, blockSum j z` around a surviving pair `{k - 1, k}`
(Case A) or `{k, k + 1}` (Case B). -/
private lemma norm_tsum_sub_pair_caseA {k : ℕ} {z : ℂ} (hk : 4 ≤ k)
    (hge : sParam k ≤ ‖z‖) (hcaseA : ‖z‖ ^ 2 ≤ sParam k * sParam (k + 1)) :
    ‖(∑' j : ℕ, blockSum j z) - (blockSum (k - 1) z + blockSum k z)‖ ≤
      amp k ‖z‖ * (6 * (1 / 2 : ℝ) ^ k) := by
  have hr : 0 < ‖z‖ := (sParam_pos k).trans_le hge
  have hle : ‖z‖ ≤ sParam (k + 1) := by
    have : ‖z‖ ^ 2 ≤ sParam (k + 1) ^ 2 := by
      nlinarith [sParam_mono (Nat.le_succ k), sParam_pos (k + 1)]
    nlinarith [sParam_pos (k + 1)]
  have hsum := summable_blockSum z
  have hsplit := hsum.sum_add_tsum_nat_add (k + 2)
  have hrange : ∑ j ∈ Finset.range (k + 2), blockSum j z =
      (∑ j ∈ Finset.range (k - 1), blockSum j z) +
        (blockSum (k - 1) z + blockSum k z) + blockSum (k + 1) z := by
    have h1 : k + 2 = (k - 1) + 1 + 1 + 1 := by omega
    conv_lhs => rw [h1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show k - 1 + 1 + 1 = k + 1 by omega, show k - 1 + 1 = k by omega]
    ring
  have hdiff : (∑' j : ℕ, blockSum j z) - (blockSum (k - 1) z + blockSum k z) =
      (∑ j ∈ Finset.range (k - 1), blockSum j z) + blockSum (k + 1) z +
        (∑' i : ℕ, blockSum (i + (k + 2)) z) := by
    rw [← hsplit, hrange]; ring
  rw [hdiff]
  have hlow : ‖∑ j ∈ Finset.range (k - 1), blockSum j z‖ ≤ amp k ‖z‖ * (3 * (1 / 2 : ℝ) ^ k) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => norm_blockSum_le j z).trans
      (sum_blockNorm_lower_tail hk hr hge))
  have hmid : ‖blockSum (k + 1) z‖ ≤ amp k ‖z‖ * (2 * (1 / 2 : ℝ) ^ k) :=
    (norm_blockSum_le (k + 1) z).trans (blockNorm_succ_caseA hk hr hcaseA)
  have hhi : ‖∑' i : ℕ, blockSum (i + (k + 2)) z‖ ≤ amp k ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) := by
    have hsub : Summable (fun i : ℕ => blockNorm (i + (k + 2)) ‖z‖) :=
      (summable_blockNorm hr).comp_injective (add_left_injective (k + 2))
    have hns : Summable (fun i : ℕ => ‖blockSum (i + (k + 2)) z‖) :=
      hsub.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_blockSum_le _ z)
    calc ‖∑' i : ℕ, blockSum (i + (k + 2)) z‖
        ≤ ∑' i : ℕ, ‖blockSum (i + (k + 2)) z‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' i : ℕ, blockNorm (i + (k + 2)) ‖z‖ :=
          hns.tsum_le_tsum (fun i => norm_blockSum_le _ z) hsub
      _ ≤ amp k ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) := tsum_blockNorm_upper_tail hr hle
  have hhalf : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  calc ‖(∑ j ∈ Finset.range (k - 1), blockSum j z) + blockSum (k + 1) z +
          ∑' i : ℕ, blockSum (i + (k + 2)) z‖
      ≤ ‖(∑ j ∈ Finset.range (k - 1), blockSum j z) + blockSum (k + 1) z‖ +
          ‖∑' i : ℕ, blockSum (i + (k + 2)) z‖ := norm_add_le _ _
    _ ≤ (‖∑ j ∈ Finset.range (k - 1), blockSum j z‖ + ‖blockSum (k + 1) z‖) +
          ‖∑' i : ℕ, blockSum (i + (k + 2)) z‖ := by gcongr; exact norm_add_le _ _
    _ ≤ amp k ‖z‖ * (3 * (1 / 2 : ℝ) ^ k) + amp k ‖z‖ * (2 * (1 / 2 : ℝ) ^ k) +
          amp k ‖z‖ * (1 / 2 : ℝ) ^ k := by
        have hhi' := hhi.trans (mul_le_mul_of_nonneg_left hhalf (amp_pos k hr).le)
        linarith
    _ = amp k ‖z‖ * (6 * (1 / 2 : ℝ) ^ k) := by ring

private lemma norm_tsum_sub_pair_caseB {k : ℕ} {z : ℂ} (hk : 4 ≤ k)
    (hle : ‖z‖ ≤ sParam (k + 1)) (hcaseB : sParam k * sParam (k + 1) ≤ ‖z‖ ^ 2) :
    ‖(∑' j : ℕ, blockSum j z) - (blockSum k z + blockSum (k + 1) z)‖ ≤
      amp k ‖z‖ * (6 * (1 / 2 : ℝ) ^ k) := by
  have hge : sParam k ≤ ‖z‖ := by
    have : sParam k ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sParam_mono (Nat.le_succ k), sParam_pos k]
    nlinarith [sParam_pos k, norm_nonneg z]
  have hr : 0 < ‖z‖ := (sParam_pos k).trans_le hge
  have hsum := summable_blockSum z
  have hsplit := hsum.sum_add_tsum_nat_add (k + 2)
  have hrange : ∑ j ∈ Finset.range (k + 2), blockSum j z =
      (∑ j ∈ Finset.range (k - 1), blockSum j z) + blockSum (k - 1) z +
        (blockSum k z + blockSum (k + 1) z) := by
    have h1 : k + 2 = (k - 1) + 1 + 1 + 1 := by omega
    conv_lhs => rw [h1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show k - 1 + 1 + 1 = k + 1 by omega, show k - 1 + 1 = k by omega]
    ring
  have hdiff : (∑' j : ℕ, blockSum j z) - (blockSum k z + blockSum (k + 1) z) =
      (∑ j ∈ Finset.range (k - 1), blockSum j z) + blockSum (k - 1) z +
        (∑' i : ℕ, blockSum (i + (k + 2)) z) := by
    rw [← hsplit, hrange]; ring
  rw [hdiff]
  have hlow : ‖∑ j ∈ Finset.range (k - 1), blockSum j z‖ ≤ amp k ‖z‖ * (3 * (1 / 2 : ℝ) ^ k) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => norm_blockSum_le j z).trans
      (sum_blockNorm_lower_tail hk hr hge))
  have hmid : ‖blockSum (k - 1) z‖ ≤ amp k ‖z‖ * (1 / 2 : ℝ) ^ k :=
    (norm_blockSum_le (k - 1) z).trans (blockNorm_pred_caseB hk hr hcaseB)
  have hhi : ‖∑' i : ℕ, blockSum (i + (k + 2)) z‖ ≤ amp k ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) := by
    have hsub : Summable (fun i : ℕ => blockNorm (i + (k + 2)) ‖z‖) :=
      (summable_blockNorm hr).comp_injective (add_left_injective (k + 2))
    have hns : Summable (fun i : ℕ => ‖blockSum (i + (k + 2)) z‖) :=
      hsub.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_blockSum_le _ z)
    calc ‖∑' i : ℕ, blockSum (i + (k + 2)) z‖
        ≤ ∑' i : ℕ, ‖blockSum (i + (k + 2)) z‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' i : ℕ, blockNorm (i + (k + 2)) ‖z‖ :=
          hns.tsum_le_tsum (fun i => norm_blockSum_le _ z) hsub
      _ ≤ amp k ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) := tsum_blockNorm_upper_tail hr hle
  have hhalf : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  calc ‖(∑ j ∈ Finset.range (k - 1), blockSum j z) + blockSum (k - 1) z +
          ∑' i : ℕ, blockSum (i + (k + 2)) z‖
      ≤ ‖(∑ j ∈ Finset.range (k - 1), blockSum j z) + blockSum (k - 1) z‖ +
          ‖∑' i : ℕ, blockSum (i + (k + 2)) z‖ := norm_add_le _ _
    _ ≤ (‖∑ j ∈ Finset.range (k - 1), blockSum j z‖ + ‖blockSum (k - 1) z‖) +
          ‖∑' i : ℕ, blockSum (i + (k + 2)) z‖ := by gcongr; exact norm_add_le _ _
    _ ≤ amp k ‖z‖ * (3 * (1 / 2 : ℝ) ^ k) + amp k ‖z‖ * (1 / 2 : ℝ) ^ k +
          amp k ‖z‖ * (1 / 2 : ℝ) ^ k := by
        have hhi' := hhi.trans (mul_le_mul_of_nonneg_left hhalf (amp_pos k hr).le)
        linarith
    _ ≤ amp k ‖z‖ * (6 * (1 / 2 : ℝ) ^ k) := by
        have : 0 ≤ amp k ‖z‖ * (1 / 2 : ℝ) ^ k := mul_nonneg (amp_pos k hr).le (by positivity)
        linarith

/-- Two adjacent blocks have opposite parity, so their bump approximations satisfy
`‖e^{i C_j θ} M_j ψ_j(θ) + e^{i C_{j+1} θ} M_{j+1} ψ_{j+1}(θ)‖ ≤ max M_j M_{j+1}`. -/
private lemma norm_pair_bump_le (j : ℕ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((α : ℝ) : ℂ) *
          bumpC (if Even j then θ else θ - Real.pi) +
        Complex.exp (Complex.I * (cParam (j + 1) : ℂ) * (θ : ℂ)) * ((β : ℝ) : ℂ) *
          bumpC (if Even (j + 1) then θ else θ - Real.pi)‖ ≤ max α β := by
  have he : ∀ m : ℕ, ‖Complex.exp (Complex.I * (cParam m : ℂ) * (θ : ℂ))‖ = 1 := fun m => by
    rw [show Complex.I * (cParam m : ℂ) * (θ : ℂ) =
      Complex.I * (((cParam m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring]
    exact norm_exp_I_mul_real _
  have htri : ‖Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((α : ℝ) : ℂ) *
            bumpC (if Even j then θ else θ - Real.pi) +
          Complex.exp (Complex.I * (cParam (j + 1) : ℂ) * (θ : ℂ)) * ((β : ℝ) : ℂ) *
            bumpC (if Even (j + 1) then θ else θ - Real.pi)‖ ≤
      α * bump (if Even j then θ else θ - Real.pi) +
        β * bump (if Even (j + 1) then θ else θ - Real.pi) := by
    calc _ ≤ ‖Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((α : ℝ) : ℂ) *
              bumpC (if Even j then θ else θ - Real.pi)‖ +
            ‖Complex.exp (Complex.I * (cParam (j + 1) : ℂ) * (θ : ℂ)) * ((β : ℝ) : ℂ) *
              bumpC (if Even (j + 1) then θ else θ - Real.pi)‖ := norm_add_le _ _
      _ = α * bump (if Even j then θ else θ - Real.pi) +
            β * bump (if Even (j + 1) then θ else θ - Real.pi) := by
          simp only [bumpC, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hα, abs_of_nonneg hβ, abs_of_nonneg (bump_nonneg _)]
  refine htri.trans ?_
  by_cases hev : Even j
  · have hodd : ¬ Even (j + 1) := by
      rw [Nat.even_add_one]; push Not; exact hev
    simp only [hev, hodd, ↓reduceIte]
    exact bump_disjoint_add hα hβ θ
  · have hev' : Even (j + 1) := by rwa [Nat.even_add_one]
    simp only [hev, hev', ↓reduceIte]
    rw [add_comm, max_comm]
    exact bump_disjoint_add hβ hα θ

/-- Main asymptotic theorem: `μ(r) / M(r) → 1 / π` as `r → ∞`. -/
private theorem tendsto_maxTerm_div_maxModulus :
    Tendsto
      (fun r : ℝ =>
        (⨆ n : ℕ, ‖coeffA n‖ * r ^ n) /
          (⨆ z : Metric.sphere (0 : ℂ) r, ‖∑' n : ℕ, coeffA n * (z : ℂ) ^ n‖))
      atTop (𝓝 (1 / Real.pi)) := by
  obtain ⟨K₀, hK₀_16, hmaxTerm⟩ := maxTerm_eq_inv_pi_mul_amp
  have hfejer := fejer bumpC_periodic bumpC_continuous
  have hfejer_m : Tendsto (fun k : ℕ => mParam (k - 1)) atTop atTop :=
    tendsto_mParam.comp (tendsto_sub_atTop_nat 1)
  have htend_dist2 :
      Tendsto (fun k : ℕ => 12 * (mParam (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      (show Tendsto (fun k : ℕ => 12 / Real.sqrt ((k : ℝ) + 1)) atTop (𝓝 0) by
        have hsqrt : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.div_atTop hsqrt)
    have hm2 : (mParam (k + 1) : ℝ) ^ 2 ≤ Real.sqrt ((k : ℝ) + 1) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h4 : mParam (k + 1) ^ 4 ≤ k + 1 := mParam_pow_four_le (k + 1)
      have hcast : ((mParam (k + 1) : ℝ) ^ 2) ^ 2 = ((mParam (k + 1) ^ 4 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      exact_mod_cast h4
    have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    calc 12 * (mParam (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1)
        ≤ 12 * Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 12 * Real.sqrt ((k : ℝ) + 1) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = 12 / Real.sqrt ((k : ℝ) + 1) := by field_simp [hpos.ne']
  have htend_tail : Tendsto (fun k : ℕ => 6 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 6
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `η > 0` small enough that `(1/π)/(1 ± 5η)` is within `ε` of `1/π`.
  set η : ℝ := min (1 / 10) (ε / 10)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 / 10 := min_le_left _ _
  have hη_le2 : η ≤ ε / 10 := min_le_right _ _
  have hev_fejer := (Metric.tendstoUniformly_iff.mp hfejer) η hη_pos
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev_fejer
  obtain ⟨K₁, hK₁⟩ :=
    Filter.eventually_atTop.mp (hfejer_m.eventually (Filter.eventually_ge_atTop M₁))
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp htend_dist2) η hη_pos
  obtain ⟨K₃, hK₃⟩ := (Metric.tendsto_atTop.mp htend_tail) η hη_pos
  set K : ℕ := max (max K₀ K₁) (max K₂ K₃)
  refine ⟨sParam K, fun r hr_ge => ?_⟩
  have hr_pos : 0 < r := (sParam_pos K).trans_le hr_ge
  -- Pick `k` with `sParam k ≤ r ≤ sParam (k + 1)` and `K ≤ k`.
  set k : ℕ := Nat.floor (r - 2)
  have hk_ge_K : K ≤ k := by
    rw [Nat.le_floor_iff (by dsimp only [sParam] at hr_ge; linarith [Nat.cast_nonneg (α := ℝ) K])]
    dsimp only [sParam] at hr_ge
    linarith
  have hr_lo : sParam k ≤ r := by
    dsimp only [sParam]
    have hfl := Nat.floor_le (show 0 ≤ r - 2 by
      dsimp only [sParam] at hr_ge; linarith [Nat.cast_nonneg (α := ℝ) K])
    linarith
  have hr_hi : r ≤ sParam (k + 1) := by
    dsimp only [sParam]
    have hlt := Nat.lt_floor_add_one (r - 2)
    push_cast; linarith
  have hk0 : K₀ ≤ k := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hk_ge_K
  have hk16 : 16 ≤ k := hK₀_16.trans hk0
  have hk1 : K₁ ≤ k := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hk_ge_K
  have hk2 : K₂ ≤ k := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hk_ge_K
  have hk3 : K₃ ≤ k := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hk_ge_K
  have hfejer_act : ∀ j : ℕ, k - 1 ≤ j → ∀ φ : ℝ,
      ‖fourierCesaroMean bumpC (mParam j) φ - bumpC φ‖ < η := fun j hj φ => by
    have hm_ge : M₁ ≤ mParam j := (hK₁ k hk1).trans (mParam_mono hj)
    have h := hM₁ (mParam j) hm_ge φ
    rwa [dist_comm, dist_eq_norm] at h
  have hdist2_lt : 12 * (mParam (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) < η := by
    have h := hK₂ k hk2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have htail_lt : 6 * (1 / 2 : ℝ) ^ k < η := by
    have h := hK₃ k hk3
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  -- Exact maximum term:
  have hMT : (⨆ n : ℕ, ‖coeffA n‖ * r ^ n) = (1 / Real.pi) * amp k r :=
    hmaxTerm k hk0 r hr_lo hr_hi
  -- Helper: approximate `blockSum j (r e^{iθ})` by `e^{i C_j θ} * amp j r * bumpC(θ - (j%2)π)`
  -- with error `≤ 2 η * amp k r`.
  have hblock_approx : ∀ j : ℕ, k - 1 ≤ j → j ≤ k + 1 → ∀ θ : ℝ,
      ‖blockSum j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
            bumpC (if Even j then θ else θ - Real.pi)‖ ≤ amp k r * (2 * η) := by
    intro j hj_lo hj_hi θ
    have h1 := norm_blockSum_sub_cesaro_le hk16 hr_lo hr_hi hj_lo hj_hi θ
    have hamp_le : amp j r ≤ amp k r := by
      by_cases hjk : j ≤ k
      · exact amp_le_amp_of_le hr_pos hr_lo j hjk
      · exact amp_le_amp_of_ge hr_pos hr_hi j (by omega)
    have h2 : ‖Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
            fourierCesaroMean bumpC (mParam j) (if Even j then θ else θ - Real.pi) -
          Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
            bumpC (if Even j then θ else θ - Real.pi)‖ ≤ amp k r * η := by
      rw [← mul_sub, norm_mul, norm_mul]
      have he : ‖Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show Complex.I * (cParam j : ℂ) * (θ : ℂ) =
          Complex.I * (((cParam j : ℝ) * θ : ℝ) : ℂ) by push_cast; ring]
        exact norm_exp_I_mul_real _
      rw [he, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (amp_pos j hr_pos)]
      exact mul_le_mul hamp_le (hfejer_act j hj_lo _).le (norm_nonneg _) (amp_pos k hr_pos).le
    have h1' : ‖blockSum j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
            fourierCesaroMean bumpC (mParam j) (if Even j then θ else θ - Real.pi)‖ ≤
        amp k r * η :=
      h1.trans (mul_le_mul_of_nonneg_left hdist2_lt.le (amp_pos k hr_pos).le)
    calc ‖blockSum j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
            Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
              bumpC (if Even j then θ else θ - Real.pi)‖
        = ‖(blockSum j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
              Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
                fourierCesaroMean bumpC (mParam j) (if Even j then θ else θ - Real.pi)) +
            (Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
                fourierCesaroMean bumpC (mParam j) (if Even j then θ else θ - Real.pi) -
              Complex.exp (Complex.I * (cParam j : ℂ) * (θ : ℂ)) * ((amp j r : ℝ) : ℂ) *
                bumpC (if Even j then θ else θ - Real.pi))‖ := by ring_nf
      _ ≤ amp k r * η + amp k r * η := (norm_add_le _ _).trans (add_le_add h1' h2)
      _ = amp k r * (2 * η) := by ring
  -- Helper: upper and lower bounds on `‖∑' n, coeffA n * z ^ n‖` on the circle `‖z‖ = r`.
  have hcircle_ub : ∀ z : Metric.sphere (0 : ℂ) r,
      ‖∑' n : ℕ, coeffA n * (z : ℂ) ^ n‖ ≤ amp k r * (1 + 5 * η) := by
    intro z
    have hz_norm : ‖(z : ℂ)‖ = r := by
      have hz_mem := Metric.mem_sphere.mp z.2
      rwa [dist_zero_right] at hz_mem
    set θ := Complex.arg (z : ℂ)
    have hz_polar : (z : ℂ) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [hz_norm] at h
      rw [mul_comm Complex.I (θ : ℂ)]
      exact h.symm
    rw [tsum_coeffA_eq_tsum_blockSum]
    by_cases hcaseA : r ^ 2 ≤ sParam k * sParam (k + 1)
    · have htail := norm_tsum_sub_pair_caseA (k := k) (z := (z : ℂ)) (by omega)
        (by rw [hz_norm]; exact hr_lo) (by rw [hz_norm]; exact hcaseA)
      rw [hz_norm] at htail
      have htail' := htail.trans (mul_le_mul_of_nonneg_left htail_lt.le (amp_pos k hr_pos).le)
      have ha1 := hblock_approx (k - 1) le_rfl (by omega) θ
      have ha2 := hblock_approx k (by omega) (by omega) θ
      have hmain := norm_pair_bump_le (k - 1) (amp_pos (k - 1) hr_pos).le (amp_pos k hr_pos).le θ
      rw [show k - 1 + 1 = k by omega] at hmain
      have hmax_le : max (amp (k - 1) r) (amp k r) ≤ amp k r :=
        max_le (amp_le_amp_of_le hr_pos hr_lo (k - 1) (by omega)) le_rfl
      rw [hz_polar] at htail' ⊢
      set B₁ := Complex.exp (Complex.I * (cParam (k - 1) : ℂ) * (θ : ℂ)) *
        ((amp (k - 1) r : ℝ) : ℂ) * bumpC (if Even (k - 1) then θ else θ - Real.pi)
      set B₂ := Complex.exp (Complex.I * (cParam k : ℂ) * (θ : ℂ)) *
        ((amp k r : ℝ) : ℂ) * bumpC (if Even k then θ else θ - Real.pi)
      set S := ∑' j : ℕ, blockSum j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      set P₁ := blockSum (k - 1) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      set P₂ := blockSum k ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      have hdecomp : S = (S - (P₁ + P₂)) + ((P₁ - B₁) + (P₂ - B₂)) + (B₁ + B₂) := by ring
      calc ‖S‖ = ‖(S - (P₁ + P₂)) + ((P₁ - B₁) + (P₂ - B₂)) + (B₁ + B₂)‖ := by rw [← hdecomp]
        _ ≤ ‖(S - (P₁ + P₂)) + ((P₁ - B₁) + (P₂ - B₂))‖ + ‖B₁ + B₂‖ := norm_add_le _ _
        _ ≤ (‖S - (P₁ + P₂)‖ + (‖P₁ - B₁‖ + ‖P₂ - B₂‖)) + ‖B₁ + B₂‖ := by
            linarith [norm_add_le (S - (P₁ + P₂)) ((P₁ - B₁) + (P₂ - B₂)),
              norm_add_le (P₁ - B₁) (P₂ - B₂)]
        _ ≤ (amp k r * η + (amp k r * (2 * η) + amp k r * (2 * η))) + amp k r := by
            linarith [hmain.trans hmax_le]
        _ = amp k r * (1 + 5 * η) := by ring
    · push Not at hcaseA
      have htail := norm_tsum_sub_pair_caseB (k := k) (z := (z : ℂ)) (by omega)
        (by rw [hz_norm]; exact hr_hi) (by rw [hz_norm]; exact hcaseA.le)
      rw [hz_norm] at htail
      have htail' := htail.trans (mul_le_mul_of_nonneg_left htail_lt.le (amp_pos k hr_pos).le)
      have ha1 := hblock_approx k (by omega) (by omega) θ
      have ha2 := hblock_approx (k + 1) (by omega) le_rfl θ
      have hmain := norm_pair_bump_le k (amp_pos k hr_pos).le (amp_pos (k + 1) hr_pos).le θ
      have hmax_le : max (amp k r) (amp (k + 1) r) ≤ amp k r :=
        max_le le_rfl (amp_le_amp_of_ge hr_pos hr_hi (k + 1) (Nat.le_succ k))
      rw [hz_polar] at htail' ⊢
      set B₁ := Complex.exp (Complex.I * (cParam k : ℂ) * (θ : ℂ)) *
        ((amp k r : ℝ) : ℂ) * bumpC (if Even k then θ else θ - Real.pi)
      set B₂ := Complex.exp (Complex.I * (cParam (k + 1) : ℂ) * (θ : ℂ)) *
        ((amp (k + 1) r : ℝ) : ℂ) * bumpC (if Even (k + 1) then θ else θ - Real.pi)
      set S := ∑' j : ℕ, blockSum j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      set P₁ := blockSum k ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      set P₂ := blockSum (k + 1) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      have hdecomp : S = (S - (P₁ + P₂)) + ((P₁ - B₁) + (P₂ - B₂)) + (B₁ + B₂) := by ring
      calc ‖S‖ = ‖(S - (P₁ + P₂)) + ((P₁ - B₁) + (P₂ - B₂)) + (B₁ + B₂)‖ := by rw [← hdecomp]
        _ ≤ ‖(S - (P₁ + P₂)) + ((P₁ - B₁) + (P₂ - B₂))‖ + ‖B₁ + B₂‖ := norm_add_le _ _
        _ ≤ (‖S - (P₁ + P₂)‖ + (‖P₁ - B₁‖ + ‖P₂ - B₂‖)) + ‖B₁ + B₂‖ := by
            linarith [norm_add_le (S - (P₁ + P₂)) ((P₁ - B₁) + (P₂ - B₂)),
              norm_add_le (P₁ - B₁) (P₂ - B₂)]
        _ ≤ (amp k r * η + (amp k r * (2 * η) + amp k r * (2 * η))) + amp k r := by
            linarith [hmain.trans hmax_le]
        _ = amp k r * (1 + 5 * η) := by ring
  -- Lower bound on `maxModulus` by evaluating at `θ₀ = 0` (if `Even k`) or `θ₀ = π` (if `Odd k`).
  set θ₀ : ℝ := if Even k then 0 else Real.pi
  set z₀_val : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))
  have hz₀_norm : ‖z₀_val‖ = r := by
    dsimp only [z₀_val]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, norm_exp_I_mul_real,
      mul_one]
  let z₀ : Metric.sphere (0 : ℂ) r :=
    ⟨z₀_val, by rw [Metric.mem_sphere, dist_zero_right]; exact hz₀_norm⟩
  have hbump_k : bumpC (if Even k then θ₀ else θ₀ - Real.pi) = 1 := by
    dsimp only [θ₀, bumpC]
    split_ifs <;> simp [bump_zero]
  have hbump_opp : ∀ j : ℕ, (Even j ↔ ¬ Even k) →
      bumpC (if Even j then θ₀ else θ₀ - Real.pi) = 0 := by
    intro j hj
    dsimp only [θ₀, bumpC]
    by_cases hev : Even k
    · have hnot : ¬ Even j := fun h => (hj.mp h) hev
      simp only [hev, hnot, ↓reduceIte, zero_sub, bump_neg_pi, Complex.ofReal_zero]
    · have hyes : Even j := hj.mpr hev
      simp only [hev, hyes, ↓reduceIte, bump_pi, Complex.ofReal_zero]
  have hcircle_lb : amp k r * (1 - 5 * η) ≤ ‖∑' n : ℕ, coeffA n * (z₀ : ℂ) ^ n‖ := by
    change amp k r * (1 - 5 * η) ≤ ‖∑' n : ℕ, coeffA n * z₀_val ^ n‖
    rw [tsum_coeffA_eq_tsum_blockSum]
    have hnorm_Bk : ‖Complex.exp (Complex.I * (cParam k : ℂ) * (θ₀ : ℂ)) * ((amp k r : ℝ) : ℂ) *
        bumpC (if Even k then θ₀ else θ₀ - Real.pi)‖ = amp k r := by
      rw [hbump_k, mul_one, norm_mul]
      have he : ‖Complex.exp (Complex.I * (cParam k : ℂ) * (θ₀ : ℂ))‖ = 1 := by
        rw [show Complex.I * (cParam k : ℂ) * (θ₀ : ℂ) =
          Complex.I * (((cParam k : ℝ) * θ₀ : ℝ) : ℂ) by push_cast; ring]
        exact norm_exp_I_mul_real _
      rw [he, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (amp_pos k hr_pos)]
    by_cases hcaseA : r ^ 2 ≤ sParam k * sParam (k + 1)
    · have htail := norm_tsum_sub_pair_caseA (k := k) (z := z₀_val) (by omega)
        (hz₀_norm ▸ hr_lo) (hz₀_norm ▸ hcaseA)
      rw [hz₀_norm] at htail
      have htail' := htail.trans (mul_le_mul_of_nonneg_left htail_lt.le (amp_pos k hr_pos).le)
      have ha1 := hblock_approx (k - 1) le_rfl (by omega) θ₀
      have ha2 := hblock_approx k (by omega) (by omega) θ₀
      have hopp : Even (k - 1) ↔ ¬ Even k := by
        have h1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.even_add_one]
        simp
      have hB1_zero : Complex.exp (Complex.I * (cParam (k - 1) : ℂ) * (θ₀ : ℂ)) *
          ((amp (k - 1) r : ℝ) : ℂ) * bumpC (if Even (k - 1) then θ₀ else θ₀ - Real.pi) = 0 := by
        rw [hbump_opp (k - 1) hopp, mul_zero]
      set B₂ := Complex.exp (Complex.I * (cParam k : ℂ) * (θ₀ : ℂ)) *
        ((amp k r : ℝ) : ℂ) * bumpC (if Even k then θ₀ else θ₀ - Real.pi)
      set S := ∑' j : ℕ, blockSum j z₀_val
      set P₁ := blockSum (k - 1) z₀_val
      set P₂ := blockSum k z₀_val
      have hdiff_le : ‖S - B₂‖ ≤ amp k r * (5 * η) := by
        have h1 : S - B₂ = (S - (P₁ + P₂)) + (P₁ - 0) + (P₂ - B₂) := by ring
        rw [h1]
        have ha1' : ‖P₁ - 0‖ ≤ amp k r * (2 * η) := by
          simpa only [hB1_zero] using ha1
        calc ‖(S - (P₁ + P₂)) + (P₁ - 0) + (P₂ - B₂)‖
            ≤ ‖(S - (P₁ + P₂)) + (P₁ - 0)‖ + ‖P₂ - B₂‖ := norm_add_le _ _
          _ ≤ (‖S - (P₁ + P₂)‖ + ‖P₁ - 0‖) + ‖P₂ - B₂‖ := by gcongr; exact norm_add_le _ _
          _ ≤ amp k r * η + amp k r * (2 * η) + amp k r * (2 * η) := by linarith
          _ = amp k r * (5 * η) := by ring
      have hrev : ‖B₂‖ - ‖S‖ ≤ ‖S - B₂‖ := by
        have := norm_sub_norm_le B₂ S
        rwa [norm_sub_rev] at this
      linarith [hnorm_Bk]
    · push Not at hcaseA
      have htail := norm_tsum_sub_pair_caseB (k := k) (z := z₀_val) (by omega)
        (hz₀_norm ▸ hr_hi) (hz₀_norm ▸ hcaseA.le)
      rw [hz₀_norm] at htail
      have htail' := htail.trans (mul_le_mul_of_nonneg_left htail_lt.le (amp_pos k hr_pos).le)
      have ha1 := hblock_approx k (by omega) (by omega) θ₀
      have ha2 := hblock_approx (k + 1) (by omega) le_rfl θ₀
      have hopp : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
      have hB2_zero : Complex.exp (Complex.I * (cParam (k + 1) : ℂ) * (θ₀ : ℂ)) *
          ((amp (k + 1) r : ℝ) : ℂ) * bumpC (if Even (k + 1) then θ₀ else θ₀ - Real.pi) = 0 := by
        rw [hbump_opp (k + 1) hopp, mul_zero]
      set B₁ := Complex.exp (Complex.I * (cParam k : ℂ) * (θ₀ : ℂ)) *
        ((amp k r : ℝ) : ℂ) * bumpC (if Even k then θ₀ else θ₀ - Real.pi)
      set S := ∑' j : ℕ, blockSum j z₀_val
      set P₁ := blockSum k z₀_val
      set P₂ := blockSum (k + 1) z₀_val
      have hdiff_le : ‖S - B₁‖ ≤ amp k r * (5 * η) := by
        have h1 : S - B₁ = (S - (P₁ + P₂)) + (P₁ - B₁) + (P₂ - 0) := by ring
        rw [h1]
        have ha2' : ‖P₂ - 0‖ ≤ amp k r * (2 * η) := by
          simpa only [hB2_zero] using ha2
        calc ‖(S - (P₁ + P₂)) + (P₁ - B₁) + (P₂ - 0)‖
            ≤ ‖(S - (P₁ + P₂)) + (P₁ - B₁)‖ + ‖P₂ - 0‖ := norm_add_le _ _
          _ ≤ (‖S - (P₁ + P₂)‖ + ‖P₁ - B₁‖) + ‖P₂ - 0‖ := by gcongr; exact norm_add_le _ _
          _ ≤ amp k r * η + amp k r * (2 * η) + amp k r * (2 * η) := by linarith
          _ = amp k r * (5 * η) := by ring
      have hrev : ‖B₁‖ - ‖S‖ ≤ ‖S - B₁‖ := by
        have := norm_sub_norm_le B₁ S
        rwa [norm_sub_rev] at this
      linarith [hnorm_Bk]
  -- Assemble the `ciSup` bounds for `maxModulus` and conclude `|μ(r)/M(r) - 1/π| < ε`.
  have : Nonempty (Metric.sphere (0 : ℂ) r) := ⟨z₀⟩
  have hMM_ub : (⨆ z : Metric.sphere (0 : ℂ) r, ‖∑' n : ℕ, coeffA n * (z : ℂ) ^ n‖) ≤
      amp k r * (1 + 5 * η) := ciSup_le hcircle_ub
  have hMM_bdd : BddAbove (Set.range fun z : Metric.sphere (0 : ℂ) r =>
      ‖∑' n : ℕ, coeffA n * (z : ℂ) ^ n‖) :=
    ⟨amp k r * (1 + 5 * η), Set.forall_mem_range.mpr hcircle_ub⟩
  have hMM_lb : amp k r * (1 - 5 * η) ≤
      (⨆ z : Metric.sphere (0 : ℂ) r, ‖∑' n : ℕ, coeffA n * (z : ℂ) ^ n‖) :=
    hcircle_lb.trans (le_ciSup hMM_bdd z₀)
  set MM := ⨆ z : Metric.sphere (0 : ℂ) r, ‖∑' n : ℕ, coeffA n * (z : ℂ) ^ n‖
  have hamp_pos : 0 < amp k r := amp_pos k hr_pos
  have h1m5_pos : 0 < 1 - 5 * η := by linarith
  have h1p5_pos : 0 < 1 + 5 * η := by linarith
  have hMM_pos : 0 < MM := lt_of_lt_of_le (mul_pos hamp_pos h1m5_pos) hMM_lb
  have hratio_ub : ((1 / Real.pi) * amp k r) / MM ≤ (1 / Real.pi) / (1 - 5 * η) := by
    calc ((1 / Real.pi) * amp k r) / MM
        ≤ ((1 / Real.pi) * amp k r) / (amp k r * (1 - 5 * η)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hamp_pos h1m5_pos) hMM_lb
      _ = (1 / Real.pi) / (1 - 5 * η) := by field_simp [hamp_pos.ne', h1m5_pos.ne']
  have hratio_lb : (1 / Real.pi) / (1 + 5 * η) ≤ ((1 / Real.pi) * amp k r) / MM := by
    calc (1 / Real.pi) / (1 + 5 * η)
        = ((1 / Real.pi) * amp k r) / (amp k r * (1 + 5 * η)) := by
          field_simp [hamp_pos.ne', h1p5_pos.ne']
      _ ≤ ((1 / Real.pi) * amp k r) / MM :=
          div_le_div_of_nonneg_left (by positivity) hMM_pos hMM_ub
  rw [hMT, Real.dist_eq, abs_lt]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hinv_pi_lt : 1 / Real.pi < 1 / 3 := by
    rw [one_div_lt_one_div Real.pi_pos (by norm_num)]; exact hpi3
  constructor
  · have h1 : (1 / Real.pi) - (1 / Real.pi) / (1 + 5 * η) < ε := by
      have heq : (1 / Real.pi) - (1 / Real.pi) / (1 + 5 * η) =
          (1 / Real.pi) * (5 * η / (1 + 5 * η)) := by
        field_simp [h1p5_pos.ne']; ring
      rw [heq]
      have hfrac : 5 * η / (1 + 5 * η) ≤ 5 * η := by
        rw [div_le_iff₀ h1p5_pos]; nlinarith
      calc (1 / Real.pi) * (5 * η / (1 + 5 * η))
          ≤ (1 / Real.pi) * (5 * η) := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ < (1 / 3) * (5 * η) := mul_lt_mul_of_pos_right hinv_pi_lt (by positivity)
        _ ≤ ε := by linarith
    linarith
  · have h2 : (1 / Real.pi) / (1 - 5 * η) - (1 / Real.pi) < ε := by
      have heq : (1 / Real.pi) / (1 - 5 * η) - (1 / Real.pi) =
          (1 / Real.pi) * (5 * η / (1 - 5 * η)) := by
        field_simp [h1m5_pos.ne']; ring
      rw [heq]
      have hfrac : 5 * η / (1 - 5 * η) ≤ 10 * η := by
        rw [div_le_iff₀ h1m5_pos]; nlinarith
      calc (1 / Real.pi) * (5 * η / (1 - 5 * η))
          ≤ (1 / Real.pi) * (10 * η) := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ < (1 / 3) * (10 * η) := mul_lt_mul_of_pos_right hinv_pi_lt (by positivity)
        _ ≤ ε := by linarith
    linarith

/-- **Refutation of Erdős Problem #227 (Clunie–Hayman 1964):**
there exists a transcendental entire function `f(z) = ∑ a_n z^n` such that
`lim_{r → ∞} μ(r) / M(r) = 1 / π ≠ 0`. -/
public theorem exists_counterexample :
    ∃ (a : ℕ → ℂ) (L : ℝ),
      (∀ z : ℂ, Summable (fun n => a n * z ^ n)) ∧
      {n : ℕ | a n ≠ 0}.Infinite ∧
      Tendsto
        (fun r : ℝ =>
          (⨆ n : ℕ, ‖a n‖ * r ^ n) /
            (⨆ z : Metric.sphere (0 : ℂ) r, ‖∑' n : ℕ, a n * (z : ℂ) ^ n‖))
        atTop (𝓝 L) ∧
      L ≠ 0 :=
  ⟨coeffA, 1 / Real.pi, summable_coeffA, infinite_support_coeffA,
    tendsto_maxTerm_div_maxModulus, one_div_ne_zero Real.pi_ne_zero⟩

end TailAndMainEstimates

end MathlibExt.Analysis.Complex.MaximumTermRatioLimit
