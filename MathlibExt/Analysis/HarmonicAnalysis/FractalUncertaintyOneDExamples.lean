/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact fractal uncertainty constants for two small Cantor alphabets

We compute the fractal uncertainty norm `r_k = fupNorm M A k` exactly at level one for two
alphabets, and deduce explicit bounds at higher levels.

* **Middle-thirds Cantor set** `M = 3`, `A = {0, 2}`: `r_1 = 1`
  (`fupNorm_three_zero_two_one`), so there is no gain at level one, while `r_3 < 1`
  (`fupNorm_three_zero_two_three_lt_one`) by `fupNorm_lt_one`, since `2^3 · 3 ≤ 3^3`.
* **Base four, alphabet `{0, 1}`**: `r_1 = √((2 + √2) / 4) < 1`
  (`fupNorm_four_zero_one_one_eq`, `fupNorm_four_zero_one_one_lt_one`), hence the explicit
  geometric decay `r_k ≤ (√((2 + √2) / 4))^k` (`fupNorm_four_zero_one_le`).

At level one with a two-letter alphabet `{a, b}` the restricted transform is the `2 × 2` matrix
with entries `e^{-2πi xξ/M}`, `x, ξ ∈ {a, b}`. The upper bound for `{0, 1}` in base four is
`‖u + v‖² + ‖u - i v‖² ≤ (2 + √2)(‖u‖² + ‖v‖²)`; the lower bounds come from explicit test
vectors `u = (1, e^{iπ/3})` and `u = (1, e^{iπ/4})`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

open Complex Finset

section Phase

theorem ephase_zero : ephase 0 = 1 := by
  simp [ephase]

theorem ephase_re (t : ℝ) : (ephase t).re = Real.cos (2 * Real.pi * t) := by
  rw [ephase, show (-(2 * (Real.pi : ℂ) * t * I)) = ((-(2 * Real.pi * t) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem ephase_im (t : ℝ) : (ephase t).im = -Real.sin (2 * Real.pi * t) := by
  rw [ephase, show (-(2 * (Real.pi : ℂ) * t * I)) = ((-(2 * Real.pi * t) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

theorem norm_one_add_ephase_sq (t : ℝ) :
    ‖1 + ephase t‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * t) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, ephase_re, ephase_im]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * t)

theorem ephase_one_div_four : ephase (1 / 4) = -I := by
  apply Complex.ext
  · rw [ephase_re, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    simp
  · rw [ephase_im, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp

end Phase

section LevelOne

/-- At level one with a two-letter alphabet the restricted transform is a `2 × 2` sum. -/
theorem cantorDFT_one_pair {M a b : ℕ} (hab : a ≠ b) (u : ℕ → ℂ) (ξ : ℕ) :
    cantorDFT M {a, b} 1 u ξ =
      ephase ((a : ℝ) * ξ / M) * u a + ephase ((b : ℝ) * ξ / M) * u b := by
  rw [cantorDFT, cantorSet_one, Finset.sum_pair hab, pow_one]

end LevelOne

section MiddleThirds

/-- **No gain at level one for the middle-thirds Cantor set**: `r_1 = 1` for `M = 3`,
`A = {0, 2}`. The test vector `u = (1, e^{iπ/3})` has `‖F u‖² = 3 + 3 = 3 · ‖u‖²`. -/
theorem fupNorm_three_zero_two_one : fupNorm 3 {0, 2} 1 = 1 := by
  have hA : ∀ a ∈ ({0, 2} : Finset ℕ), a < 3 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by norm_num
  refine le_antisymm (fupNorm_le_one hA 1) ?_
  have hu : cexp ((Real.pi / 3 : ℝ) * I) = ephase (-1 / 6) := by
    rw [ephase]; congr 1; push_cast; ring
  have h := isFUPBound_fupNorm hA 1 fun x => if x = 0 then 1 else cexp ((Real.pi / 3 : ℝ) * I)
  rw [cantorSet_one, Finset.sum_pair h02, Finset.sum_pair h02, cantorDFT_one_pair h02,
    cantorDFT_one_pair h02] at h
  simp only [hu, Nat.cast_zero, Nat.cast_ofNat, zero_mul, mul_zero, zero_div, ephase_zero,
    one_mul, ↓reduceIte, OfNat.ofNat_ne_zero, pow_one, norm_one, norm_ephase, one_pow] at h
  rw [← ephase_add, norm_one_add_ephase_sq, norm_one_add_ephase_sq] at h
  have c1 : Real.cos (2 * Real.pi * (-1 / 6)) = 1 / 2 := by
    rw [show 2 * Real.pi * (-1 / 6) = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  have c2 : Real.cos (2 * Real.pi * (2 * 2 / 3 + -1 / 6)) = 1 / 2 := by
    rw [show 2 * Real.pi * (2 * 2 / 3 + -1 / 6) = Real.pi / 3 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_three]
  rw [c1, c2] at h
  nlinarith [fupNorm_nonneg (M := 3) (A := {0, 2}) 1]

/-- **Gain at level three for the middle-thirds Cantor set**: `r_3 < 1`, since
`|A|^3 · M = 24 ≤ 27 = M^3`. -/
theorem fupNorm_three_zero_two_three_lt_one : fupNorm 3 {0, 2} 3 < 1 :=
  fupNorm_lt_one (by decide) (by norm_num) (by decide) (by decide)

end MiddleThirds

section BaseFour

/-- The level-one inequality behind `r_1 = √((2 + √2) / 4)` for `M = 4`, `A = {0, 1}`:
`‖a + b‖² + ‖a - i b‖² ≤ (2 + √2)(‖a‖² + ‖b‖²)`. -/
theorem norm_add_sq_add_norm_sub_I_mul_sq_le (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - I * b‖ ^ 2 ≤ (2 + Real.sqrt 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have key : Real.sqrt 2 * ((2 + Real.sqrt 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) -
      (‖a + b‖ ^ 2 + ‖a - I * b‖ ^ 2)) =
      (Real.sqrt 2 * a.re - b.re - b.im) ^ 2 + (Real.sqrt 2 * a.im - b.im + b.re) ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    linear_combination (b.re ^ 2 + b.im ^ 2) * hs
  have hD : 0 ≤ (2 + Real.sqrt 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) - (‖a + b‖ ^ 2 + ‖a - I * b‖ ^ 2) :=
    nonneg_of_mul_nonneg_right (key ▸ by positivity) hs0
  linarith

theorem isFUPBound_four_zero_one_one :
    IsFUPBound 4 {0, 1} 1 (Real.sqrt ((2 + Real.sqrt 2) / 4)) := by
  intro u
  have h01 : (0 : ℕ) ≠ 1 := by norm_num
  have e : ephase (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = -I := by
    rw [← ephase_one_div_four]; norm_num
  rw [cantorSet_one, Finset.sum_pair h01, Finset.sum_pair h01, cantorDFT_one_pair h01,
    cantorDFT_one_pair h01, e, Real.sq_sqrt (by positivity)]
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, zero_div, ephase_zero, one_mul,
    pow_one, neg_mul, ← sub_eq_add_neg]
  have := norm_add_sq_add_norm_sub_I_mul_sq_le (u 0) (u 1)
  linarith

/-- **Exact level-one constant in base four**: `r_1 = √((2 + √2) / 4)` for `M = 4`,
`A = {0, 1}`. Equality is attained at `u = (1, e^{iπ/4})`. -/
theorem fupNorm_four_zero_one_one_eq :
    fupNorm 4 {0, 1} 1 = Real.sqrt ((2 + Real.sqrt 2) / 4) := by
  have hA : ∀ a ∈ ({0, 1} : Finset ℕ), a < 4 := by decide
  have h01 : (0 : ℕ) ≠ 1 := by norm_num
  refine le_antisymm (fupNorm_le (Real.sqrt_nonneg _) isFUPBound_four_zero_one_one) ?_
  have hu : cexp ((Real.pi / 4 : ℝ) * I) = ephase (-1 / 8) := by
    rw [ephase]; congr 1; push_cast; ring
  have e : ephase (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = ephase (1 / 4) := by
    norm_num
  have h := isFUPBound_fupNorm hA 1 fun x => if x = 0 then 1 else cexp ((Real.pi / 4 : ℝ) * I)
  rw [cantorSet_one, Finset.sum_pair h01, Finset.sum_pair h01, cantorDFT_one_pair h01,
    cantorDFT_one_pair h01, e] at h
  simp only [hu, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero, zero_div,
    ephase_zero, one_mul, ↓reduceIte, one_ne_zero, pow_one, norm_one, norm_ephase,
    one_pow] at h
  rw [← ephase_add, norm_one_add_ephase_sq, norm_one_add_ephase_sq] at h
  have c1 : Real.cos (2 * Real.pi * (-1 / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * Real.pi * (-1 / 8) = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
  have c2 : Real.cos (2 * Real.pi * (1 / 4 + -1 / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * Real.pi * (1 / 4 + -1 / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  rw [c1, c2] at h
  rw [← Real.sqrt_sq (fupNorm_nonneg (M := 4) (A := {0, 1}) 1)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem fupNorm_four_zero_one_one_lt_one : fupNorm 4 {0, 1} 1 < 1 := by
  rw [fupNorm_four_zero_one_one_eq, Real.sqrt_lt' one_pos]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- **Explicit geometric decay in base four**: `r_k ≤ (√((2 + √2) / 4))^k` for `M = 4`,
`A = {0, 1}`, by sub-multiplicativity from the exact level-one constant. -/
theorem fupNorm_four_zero_one_le (k : ℕ) :
    fupNorm 4 {0, 1} k ≤ Real.sqrt ((2 + Real.sqrt 2) / 4) ^ k := by
  have hA : ∀ a ∈ ({0, 1} : Finset ℕ), a < 4 := by decide
  induction k with
  | zero => simpa using fupNorm_le_one hA 0
  | succ k ih =>
    calc fupNorm 4 {0, 1} (k + 1) ≤ fupNorm 4 {0, 1} k * fupNorm 4 {0, 1} 1 :=
          fupNorm_add_le hA (by norm_num) k 1
      _ ≤ Real.sqrt ((2 + Real.sqrt 2) / 4) ^ k * Real.sqrt ((2 + Real.sqrt 2) / 4) := by
          rw [fupNorm_four_zero_one_one_eq]
          exact mul_le_mul_of_nonneg_right ih (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 + Real.sqrt 2) / 4) ^ (k + 1) := (pow_succ _ _).symm

end BaseFour

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
