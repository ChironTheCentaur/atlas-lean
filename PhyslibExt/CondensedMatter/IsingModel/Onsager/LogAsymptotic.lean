/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CosineKernel
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!

# The logarithmic singularity of Onsager's second derivative

With `s = 1 + ε`, the single integral `∫_{-π}^{π} ons_innerF2 (1 + ε) k dk` (the inner momentum
integral of the second `s`-derivative of Onsager's free energy, evaluated in closed form in
`CosineKernel`) diverges like `8π log (1 / ε)`, with a bounded remainder:

`|∫_{-π}^{π} ons_innerF2 (1 + ε) k dk - 8π log (1 / ε)| ≤ C` for `0 < ε ≤ 1`.

## i. Overview

Write `A = 2 - cos k + δ` with `δ = ε² / (1 + ε)` and `a = A - 1`, so `A² - 1 = 2a + a²`. The
closed form `ons_innerF2` is a constant, plus a coefficient `≈ 4π` times `1 / √(A² - 1)`, plus a
coefficient `= O(ε²)` times `A / (A² - 1)^{3/2}`.

* `1 / √(A² - 1)` differs from `1 / √(k² + 2δ)` by at most `2` on `[-π, π]`: first replace
  `2a + a²` by `2a`, then `2a = 2(1 - cos k) + 2δ` by `k² + 2δ`, using
  `1 - k²/2 ≤ cos k`, the quartic Taylor bound near `0` and `cos k ≤ 1 - 2k²/π²` away from it.
* `∫_{-π}^{π} dk / √(k² + b) = 2 arsinh (π / √b)` (closed form via `arsinh`), which is
  `log (1 / ε) + O(1)` for `b = 2δ`.
* `A / (A² - 1)^{3/2} ≤ 32 / (k² + 2δ)^{3/2}`, and `∫_{-π}^{π} dk / (k² + b)^{3/2} ≤ 2 / b`,
  so the `O(ε²)` term is bounded.

The sharp coefficient `8π` comes only from the `1 / √` term. Numerically the remainder converges
to about `-29.78`; only its boundedness is proved here.

The same `ons_logJ` bound controls the first derivative: its single integral is
`4π² / (1 + ε) + 2π ε (2 + ε) / (1 + ε)² · ons_logJ (1 + ε)`, which is `4π² + O(ε log (1 / ε))`,
so `Φ'` stays bounded (and tends to `4π²`) as `s → 1⁺`.

## ii. Key results

- `ons_integral_inv_sqrt_sq_add` : `∫_{-π}^{π} dk / √(k² + b) = 2 arsinh (π / √b)`
- `ons_integral_inv_sqrt_sq_add_cube_le` : `∫_{-π}^{π} dk / ((k² + b) √(k² + b)) ≤ 2 / b`
- `ons_abs_inv_sqrt_innerA_sub_le` : the pointwise comparison with `1 / √(k² + 2δ)`
- `ons_integral_innerF2_log_asymptotic` : the logarithmic asymptotic with bounded remainder
- `ons_integral_innerF1_sub_le` : the first-derivative single integral is `4π² + O(ε log (1/ε))`
- `ons_integral_innerF1_bounded` : the first-derivative single integral is bounded near `s = 1⁺`

## iii. Table of contents

- A. Two elementary kernels
- B. Pointwise comparisons
- C. The logarithm of `arsinh`
- D. The asymptotic
- E. The first derivative is bounded

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder
  transition*, Phys. Rev. 65 (1944), 117–149

-/

@[expose] public section

namespace StatMech.Onsager

open Real intervalIntegral

/-! ## A. Two elementary kernels -/

section Kernels

variable {b : ℝ}

lemma ons_sqrt_sq_add_pos (hb : 0 < b) (k : ℝ) : 0 < √(k ^ 2 + b) :=
  Real.sqrt_pos.mpr (by positivity)

lemma ons_hasDerivAt_arsinh_div (hb : 0 < b) (k : ℝ) :
    HasDerivAt (fun x => Real.arsinh (x / √b)) (1 / √(k ^ 2 + b)) k := by
  set c := √b with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have h := (Real.hasDerivAt_arsinh (k / c)).comp k ((hasDerivAt_id k).div_const c)
  refine h.congr_deriv ?_
  have hs : √(1 + (k / c) ^ 2) * c = √(k ^ 2 + b) := by
    have he : (1 + (k / c) ^ 2) * c ^ 2 = k ^ 2 + b := by
      rw [← hc2]
      field_simp
      ring
    rw [← he, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  have hpos : 0 < √(1 + (k / c) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [← hs]
  field_simp

/-- `∫_{-π}^{π} dk / √(k² + b) = 2 arsinh (π / √b)` for `b > 0`. -/
theorem ons_integral_inv_sqrt_sq_add (hb : 0 < b) :
    ∫ k in (-π)..π, 1 / √(k ^ 2 + b) = 2 * Real.arsinh (π / √b) := by
  rw [integral_eq_sub_of_hasDerivAt (fun k _ => ons_hasDerivAt_arsinh_div hb k)]
  · rw [neg_div, Real.arsinh_neg]
    ring
  · refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.div (by fun_prop) fun k => (ons_sqrt_sq_add_pos hb k).ne'

lemma ons_hasDerivAt_kernel3 (hb : 0 < b) (k : ℝ) :
    HasDerivAt (fun x => x / (b * √(x ^ 2 + b)))
      (1 / ((k ^ 2 + b) * √(k ^ 2 + b))) k := by
  have hq := ons_sqrt_sq_add_pos hb k
  have hq2 : √(k ^ 2 + b) ^ 2 = k ^ 2 + b := Real.sq_sqrt (by positivity)
  have hf : HasDerivAt (fun x => x ^ 2 + b) (2 * k) k := by
    simpa using (hasDerivAt_pow 2 k).add_const b
  have hs := (hf.sqrt (by positivity)).const_mul b
  have h := (hasDerivAt_id k).div hs (by positivity)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  rw [hq2]
  ring

/-- `∫_{-π}^{π} dk / ((k² + b) √(k² + b)) ≤ 2 / b` for `b > 0`. -/
theorem ons_integral_inv_sqrt_sq_add_cube_le (hb : 0 < b) :
    ∫ k in (-π)..π, 1 / ((k ^ 2 + b) * √(k ^ 2 + b)) ≤ 2 / b := by
  rw [integral_eq_sub_of_hasDerivAt (fun k _ => ons_hasDerivAt_kernel3 hb k)]
  · have hq := ons_sqrt_sq_add_pos hb π
    have hpi : π ≤ √(π ^ 2 + b) := by
      rw [Real.le_sqrt pi_pos.le (by positivity)]
      linarith
    rw [neg_sq, ← sub_div, div_le_div_iff₀ (by positivity) hb]
    nlinarith [pi_pos]
  · refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.div (by fun_prop) fun k =>
      (mul_pos (by positivity) (ons_sqrt_sq_add_pos hb k)).ne'

end Kernels

/-! ## B. Pointwise comparisons -/

section Pointwise

/-- For `0 < X ≤ Y`: `0 ≤ 1/√X - 1/√Y` and `(1/√X - 1/√Y) · 2X√X ≤ Y - X`. -/
lemma ons_inv_sqrt_sub_inv_sqrt {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) :
    0 ≤ 1 / √X - 1 / √Y ∧ (1 / √X - 1 / √Y) * (2 * X * √X) ≤ Y - X := by
  have hp : 0 < √X := Real.sqrt_pos.mpr hX
  have hpq : √X ≤ √Y := Real.sqrt_le_sqrt hXY
  have hq : 0 < √Y := hp.trans_le hpq
  have hp2 : √X ^ 2 = X := Real.sq_sqrt hX.le
  have hq2 : √Y ^ 2 = Y := Real.sq_sqrt (hX.le.trans hXY)
  constructor
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le hp hpq
  · set p := √X
    set q := √Y
    rw [← hp2, ← hq2]
    have he : (1 / p - 1 / q) * (2 * p ^ 2 * p) = 2 * p ^ 2 * (q - p) / q := by
      field_simp
    rw [he, div_le_iff₀ hq]
    have h1 : 0 ≤ q - p := sub_nonneg.mpr hpq
    have h2 : 0 ≤ q ^ 2 + p * q - 2 * p ^ 2 := by nlinarith
    nlinarith [mul_nonneg h1 h2]

variable {δ k : ℝ}

lemma ons_one_eighth_le : (1 : ℝ) / 8 ≤ 2 / π ^ 2 := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [pi_pos, pi_le_four]

/-- `k²/4 + 2δ ≤ 2(1 - cos k + δ)` on `[-π, π]`. -/
lemma ons_two_a_lower (hk : |k| ≤ π) :
    k ^ 2 / 4 + 2 * δ ≤ 2 * (1 - Real.cos k + δ) := by
  have h := Real.cos_le_one_sub_mul_cos_sq hk
  have h8 : k ^ 2 / 8 ≤ 2 / π ^ 2 * k ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right ons_one_eighth_le (sq_nonneg k)]
  linarith

/-- `2(1 - cos k + δ) ≤ k² + 2δ`. -/
lemma ons_two_a_upper : 2 * (1 - Real.cos k + δ) ≤ k ^ 2 + 2 * δ := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := k)]

/-- **Pointwise comparison.** For `0 < δ ≤ 1` and `|k| ≤ π`,
`|1/√((2 - cos k + δ)² - 1) - 1/√(k² + 2δ)| ≤ 2`. -/
theorem ons_abs_inv_sqrt_innerA_sub_le (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : |k| ≤ π) :
    |1 / √((2 - Real.cos k + δ) ^ 2 - 1) - 1 / √(k ^ 2 + 2 * δ)| ≤ 2 := by
  set a := 1 - Real.cos k + δ with hadef
  have hc1 := Real.cos_le_one k
  have hc1' := Real.neg_one_le_cos k
  have ha : 0 < a := by rw [hadef]; linarith
  have ha3 : a ≤ 3 := by rw [hadef]; linarith
  have hP : (2 - Real.cos k + δ) ^ 2 - 1 = 2 * a + a ^ 2 := by rw [hadef]; ring
  rw [hP]
  have hX : 0 < 2 * a := by linarith
  have hsX : 0 < √(2 * a) := Real.sqrt_pos.mpr hX
  have hT : 0 < 2 * (2 * a) * √(2 * a) := by positivity
  -- step 1: `2a + a²` versus `2a`
  obtain ⟨h1a, h1b⟩ := ons_inv_sqrt_sub_inv_sqrt (X := 2 * a) (Y := 2 * a + a ^ 2) hX
    (by nlinarith)
  have hd1 : 1 / √(2 * a) - 1 / √(2 * a + a ^ 2) ≤ 1 := by
    have hr : a / 4 ≤ √(2 * a) := by
      rw [Real.le_sqrt (by linarith) hX.le]
      nlinarith
    have hle : 2 * a + a ^ 2 - 2 * a ≤ 2 * (2 * a) * √(2 * a) := by nlinarith
    exact (mul_le_iff_le_one_left hT).mp (h1b.trans hle)
  -- step 2: `2a` versus `k² + 2δ`
  have hlow := ons_two_a_lower (δ := δ) hk
  obtain ⟨h2a, h2b⟩ := ons_inv_sqrt_sub_inv_sqrt (X := 2 * a) (Y := k ^ 2 + 2 * δ) hX
    (by rw [hadef]; exact ons_two_a_upper)
  have hsk : |k| / 2 ≤ √(2 * a) := by
    rw [Real.le_sqrt (by positivity) hX.le, div_pow, sq_abs]
    rw [hadef]
    linarith
  have hd2 : 1 / √(2 * a) - 1 / √(k ^ 2 + 2 * δ) ≤ 2 := by
    rcases le_or_gt |k| 1 with hk1 | hk1
    · have hcb := Real.cos_bound hk1
      have hq : k ^ 2 + 2 * δ - 2 * a ≤ |k| ^ 4 * (5 / 48) := by
        rw [hadef]
        have := (abs_le.mp hcb).2
        linarith
      have hk0 : 0 ≤ |k| := abs_nonneg k
      have hk4 : |k| ^ 4 ≤ |k| ^ 3 := by
        have : |k| ^ 4 = |k| ^ 3 * |k| := by ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) hk1
      have hk2 : |k| ^ 2 / 4 ≤ 2 * a := by
        rw [sq_abs]
        rw [hadef]
        linarith
      have hcube : |k| ^ 3 / 8 ≤ (2 * a) * √(2 * a) := by
        have : |k| ^ 3 / 8 = (|k| ^ 2 / 4) * (|k| / 2) := by ring
        rw [this]
        exact mul_le_mul hk2 hsk (by positivity) hX.le
      have hle : k ^ 2 + 2 * δ - 2 * a ≤ 2 * (2 * (2 * a) * √(2 * a)) := by nlinarith
      exact le_of_mul_le_mul_right (h2b.trans hle) hT
    · have h1 : 1 / √(2 * a) ≤ 2 := by
        rw [div_le_iff₀ hsX]
        linarith
      have h2 : 0 ≤ 1 / √(k ^ 2 + 2 * δ) := by positivity
      linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Pointwise bound for the `O(ε²)` term.** For `0 < δ ≤ 1` and `|k| ≤ π`, with
`A = 2 - cos k + δ`: `A / ((A² - 1) √(A² - 1)) ≤ 32 / ((k² + 2δ) √(k² + 2δ))`. -/
theorem ons_innerA_cube_le (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : |k| ≤ π) :
    (2 - Real.cos k + δ) / (((2 - Real.cos k + δ) ^ 2 - 1) *
        √((2 - Real.cos k + δ) ^ 2 - 1)) ≤
      32 / ((k ^ 2 + 2 * δ) * √(k ^ 2 + 2 * δ)) := by
  set a := 1 - Real.cos k + δ with hadef
  have hc1 := Real.cos_le_one k
  have hc1' := Real.neg_one_le_cos k
  have ha : 0 < a := by rw [hadef]; linarith
  have hP : (2 - Real.cos k + δ) ^ 2 - 1 = 2 * a + a ^ 2 := by rw [hadef]; ring
  have hA : 2 - Real.cos k + δ ≤ 4 := by linarith
  have hlow := ons_two_a_lower (δ := δ) hk
  set Q := k ^ 2 + 2 * δ with hQ
  have hQ0 : 0 < Q := by positivity
  have hQP : Q / 4 ≤ 2 * a + a ^ 2 := by
    rw [hadef]; nlinarith [sq_nonneg (1 - Real.cos k + δ)]
  have hsQP : √Q / 2 ≤ √(2 * a + a ^ 2) := by
    have : √Q / 2 = √(Q / 4) := by
      rw [Real.sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_le_sqrt hQP
  have hsQ : 0 < √Q := Real.sqrt_pos.mpr hQ0
  rw [hP]
  calc (2 - Real.cos k + δ) / ((2 * a + a ^ 2) * √(2 * a + a ^ 2))
      ≤ 4 / ((Q / 4) * (√Q / 2)) := by
        apply div_le_div₀ (by norm_num) hA (by positivity)
        exact mul_le_mul hQP hsQP (by positivity) (by positivity)
    _ = 32 / (Q * √Q) := by field_simp; norm_num

end Pointwise

/-! ## C. The logarithm of `arsinh` -/

section Arsinh

variable {ε : ℝ}

/-- With `b = 2ε² / (1 + ε)` and `0 < ε ≤ 1`:
`0 ≤ arsinh (π / √b) - log (1 / ε) ≤ 2π + 1`. -/
theorem ons_arsinh_sub_log_bounds (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ Real.arsinh (π / √(2 * (ε ^ 2 / (1 + ε)))) - Real.log (1 / ε) ∧
      Real.arsinh (π / √(2 * (ε ^ 2 / (1 + ε)))) - Real.log (1 / ε) ≤ 2 * π + 1 := by
  set b := 2 * (ε ^ 2 / (1 + ε)) with hbdef
  have hb : 0 < b := by positivity
  set c := √b with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hεc : ε ≤ c := by
    rw [hcdef, Real.le_sqrt hε0.le hb.le, hbdef, mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have hc2 : c ≤ 2 * ε := by
    rw [hcdef, Real.sqrt_le_left (by linarith), hbdef]
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  set x := π / c with hxdef
  have hx : 0 < x := div_pos pi_pos hc
  have hxε : 1 / ε ≤ x := by
    rw [hxdef, div_le_div_iff₀ hε0 hc]
    nlinarith [two_le_pi]
  have hxε' : x * ε ≤ π := by
    rw [hxdef, div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith [pi_pos]
  have hsq : √(1 + x ^ 2) ≤ 1 + x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsq0 : 0 ≤ √(1 + x ^ 2) := Real.sqrt_nonneg _
  have hdef : Real.arsinh x = Real.log (x + √(1 + x ^ 2)) := rfl
  constructor
  · rw [hdef, sub_nonneg]
    exact Real.log_le_log (by positivity) (by linarith)
  · have h1 : Real.log (x + √(1 + x ^ 2)) ≤ Real.log (2 * x + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * x + 1) - Real.log (1 / ε) = Real.log ((2 * x + 1) * ε) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    have h3 := Real.log_le_sub_one_of_pos (show 0 < (2 * x + 1) * ε by positivity)
    rw [hdef]
    nlinarith

end Arsinh

/-! ## D. The asymptotic -/

section Asymptotic

lemma ons_innerA_one_add (ε k : ℝ) :
    ons_innerA (1 + ε) k = 2 - Real.cos k + ε ^ 2 / (1 + ε) := by
  unfold ons_innerA
  ring

lemma ons_innerA_sq_sub_one_pos {s : ℝ} (hs : 1 < s) (k : ℝ) : 0 < ons_innerA s k ^ 2 - 1 := by
  have := ons_innerA_gt_one hs k
  nlinarith

lemma ons_continuous_innerA (s : ℝ) : Continuous (ons_innerA s) := by
  unfold ons_innerA
  fun_prop

/-- The `1 / √(A² - 1)` part of the single integral. -/
noncomputable def ons_logJ (s : ℝ) : ℝ :=
  ∫ k in (-π)..π, 1 / √(ons_innerA s k ^ 2 - 1)

/-- The `A / (A² - 1)^{3/2}` part of the single integral. -/
noncomputable def ons_logK (s : ℝ) : ℝ :=
  ∫ k in (-π)..π, ons_innerA s k / ((ons_innerA s k ^ 2 - 1) * √(ons_innerA s k ^ 2 - 1))

lemma ons_continuous_logJ_integrand {s : ℝ} (hs : 1 < s) :
    Continuous fun k => 1 / √(ons_innerA s k ^ 2 - 1) :=
  continuous_const.div (Real.continuous_sqrt.comp ((ons_continuous_innerA s).pow 2 |>.sub
    continuous_const)) fun k => (Real.sqrt_pos.mpr (ons_innerA_sq_sub_one_pos hs k)).ne'

lemma ons_continuous_logK_integrand {s : ℝ} (hs : 1 < s) :
    Continuous fun k =>
      ons_innerA s k / ((ons_innerA s k ^ 2 - 1) * √(ons_innerA s k ^ 2 - 1)) := by
  have hc : Continuous fun k => ons_innerA s k ^ 2 - 1 :=
    (ons_continuous_innerA s).pow 2 |>.sub continuous_const
  exact (ons_continuous_innerA s).div (hc.mul (Real.continuous_sqrt.comp hc)) fun k =>
    (mul_pos (ons_innerA_sq_sub_one_pos hs k)
      (Real.sqrt_pos.mpr (ons_innerA_sq_sub_one_pos hs k))).ne'

/-- The single integral split into its constant, `1/√` and `O(ε²)` parts. -/
theorem ons_integral_innerF2_eq {s : ℝ} (hs : 1 < s) :
    ∫ k in (-π)..π, ons_innerF2 s k =
      -(2 * π) / s ^ 2 * (2 * π) +
        ((4 - 2 * s) / s + 2 * (s - 1) ^ 2 / s ^ 2) * (2 * π / s) * ons_logJ s +
        (-2 * (s - 1) ^ 2 - (4 - 2 * s) * (s - 1) ^ 2 / s - ((s - 1) ^ 2) ^ 2 / s ^ 2) *
          (2 * π / s ^ 2) * ons_logK s := by
  have hs0 : s ≠ 0 := by positivity
  have hfun : (fun k => ons_innerF2 s k) = fun k =>
      -(2 * π) / s ^ 2 +
        (((4 - 2 * s) / s + 2 * (s - 1) ^ 2 / s ^ 2) * (2 * π / s)) *
          (1 / √(ons_innerA s k ^ 2 - 1)) +
        ((-2 * (s - 1) ^ 2 - (4 - 2 * s) * (s - 1) ^ 2 / s - ((s - 1) ^ 2) ^ 2 / s ^ 2) *
          (2 * π / s ^ 2)) *
          (ons_innerA s k / ((ons_innerA s k ^ 2 - 1) * √(ons_innerA s k ^ 2 - 1))) := by
    funext k
    have hP := ons_innerA_sq_sub_one_pos hs k
    have hq := Real.sqrt_pos.mpr hP
    unfold ons_innerF2
    rw [mul_div_assoc', mul_div_assoc']
    field_simp
  have hJ := ons_continuous_logJ_integrand hs
  have hK := ons_continuous_logK_integrand hs
  rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ons_logJ, ons_logK]
  · simp only [smul_eq_mul]
    ring
  all_goals first
    | exact intervalIntegrable_const
    | exact (hJ.const_mul _).intervalIntegrable _ _
    | exact (hK.const_mul _).intervalIntegrable _ _
    | exact (continuous_const.add (hJ.const_mul _)).intervalIntegrable _ _

variable {ε : ℝ}

/-- `ons_logJ (1 + ε) = 2 log (1 / ε) + O(1)`: `-4π ≤ ons_logJ (1 + ε) - 2 log (1 / ε) ≤ 8π + 2`
for `0 < ε ≤ 1`. -/
theorem ons_logJ_bounds (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    -(4 * π) ≤ ons_logJ (1 + ε) - 2 * Real.log (1 / ε) ∧
      ons_logJ (1 + ε) - 2 * Real.log (1 / ε) ≤ 8 * π + 2 := by
  set δ := ε ^ 2 / (1 + ε) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by linarith)]
    nlinarith
  have hb : 0 < 2 * δ := by positivity
  have hJ0 := ons_integral_inv_sqrt_sq_add hb
  obtain ⟨hlo, hhi⟩ := ons_arsinh_sub_log_bounds hε0 hε1
  rw [← hδdef] at hlo hhi
  have hi1 := (ons_continuous_logJ_integrand (s := 1 + ε) (by linarith)).intervalIntegrable
    (μ := MeasureTheory.volume) (-π) π
  have hi2 : IntervalIntegrable (fun k : ℝ => 1 / √(k ^ 2 + 2 * δ)) MeasureTheory.volume
      (-π) π :=
    (continuous_const.div (by fun_prop) fun k =>
      (ons_sqrt_sq_add_pos hb k).ne').intervalIntegrable _ _
  have hdiff : |ons_logJ (1 + ε) - ∫ k in (-π)..π, 1 / √(k ^ 2 + 2 * δ)| ≤ 2 * (2 * π) := by
    rw [ons_logJ, ← intervalIntegral.integral_sub hi1 hi2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := 2)
      (f := fun k => 1 / √(ons_innerA (1 + ε) k ^ 2 - 1) - 1 / √(k ^ 2 + 2 * δ)) (by
        intro k hk
        rw [Set.uIoc_of_le (by linarith [pi_pos])] at hk
        rw [Real.norm_eq_abs, ons_innerA_one_add, ← hδdef]
        exact ons_abs_inv_sqrt_innerA_sub_le hδ0 hδ1 (abs_le.mpr ⟨hk.1.le, hk.2⟩))
    rw [Real.norm_eq_abs] at h
    have he : |π - -π| = 2 * π := by
      rw [abs_of_pos (by linarith [pi_pos])]
      ring
    rw [he] at h
    linarith
  rw [hJ0] at hdiff
  have h1 := (abs_le.mp hdiff).1
  have h2 := (abs_le.mp hdiff).2
  constructor <;> linarith

/-- `ons_logK (1 + ε) = O(ε⁻²)`: `0 ≤ ons_logK (1 + ε)` and `ε² ons_logK (1 + ε) ≤ 64`. -/
theorem ons_logK_bounds (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ ons_logK (1 + ε) ∧ ε ^ 2 * ons_logK (1 + ε) ≤ 64 := by
  set δ := ε ^ 2 / (1 + ε) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by linarith)]
    nlinarith
  have hb : 0 < 2 * δ := by positivity
  have hs : (1 : ℝ) < 1 + ε := by linarith
  constructor
  · apply intervalIntegral.integral_nonneg (by linarith [pi_pos])
    intro k _
    have hP := ons_innerA_sq_sub_one_pos hs k
    have hA := ons_innerA_gt_one hs k
    exact div_nonneg (by linarith) (mul_nonneg hP.le (Real.sqrt_nonneg _))
  · have h1 : ons_logK (1 + ε) ≤
        ∫ k in (-π)..π, 32 * (1 / ((k ^ 2 + 2 * δ) * √(k ^ 2 + 2 * δ))) := by
      apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
        ((ons_continuous_logK_integrand hs).intervalIntegrable _ _)
      · refine (Continuous.intervalIntegrable ?_ _ _)
        exact continuous_const.mul (continuous_const.div (by fun_prop) fun k =>
          (mul_pos (by positivity) (ons_sqrt_sq_add_pos hb k)).ne')
      · intro k hk
        rw [mul_one_div, ons_innerA_one_add, ← hδdef]
        exact ons_innerA_cube_le hδ0 hδ1 (abs_le.mpr ⟨hk.1, hk.2⟩)
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := ons_integral_inv_sqrt_sq_add_cube_le hb
    have h3 : ons_logK (1 + ε) ≤ 32 * (2 / (2 * δ)) := by nlinarith
    have h4 : ε ^ 2 * (32 * (2 / (2 * δ))) = 32 * (1 + ε) := by
      rw [hδdef]
      field_simp
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
    linarith

/-- The coefficient of `ons_logJ` is `4π + O(ε)`. -/
lemma ons_coeff1_bound (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |((4 - 2 * (1 + ε)) / (1 + ε) + 2 * (1 + ε - 1) ^ 2 / (1 + ε) ^ 2) * (2 * π / (1 + ε)) -
        4 * π| ≤ 28 * π * ε := by
  have hs : 0 < 1 + ε := by linarith
  have he : ((4 - 2 * (1 + ε)) / (1 + ε) + 2 * (1 + ε - 1) ^ 2 / (1 + ε) ^ 2) *
      (2 * π / (1 + ε)) - 4 * π = -((2 * π) * (6 * ε + 6 * ε ^ 2 + 2 * ε ^ 3) / (1 + ε) ^ 3) := by
    field_simp
    ring
  have hs3 : 1 ≤ (1 + ε) ^ 3 := one_le_pow₀ (by linarith)
  have hn : 0 ≤ (2 * π) * (6 * ε + 6 * ε ^ 2 + 2 * ε ^ 3) := by positivity
  rw [he, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h14 : 6 * ε + 6 * ε ^ 2 + 2 * ε ^ 3 ≤ 14 * ε := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left h14 (by positivity : (0 : ℝ) ≤ 2 * π)
  have h2 := mul_le_mul_of_nonneg_left hs3 (by positivity : (0 : ℝ) ≤ 28 * π * ε)
  linarith

/-- The coefficient of `ons_logK` is `O(ε²)`. -/
lemma ons_coeff2_bound (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |(-2 * (1 + ε - 1) ^ 2 - (4 - 2 * (1 + ε)) * (1 + ε - 1) ^ 2 / (1 + ε) -
        ((1 + ε - 1) ^ 2) ^ 2 / (1 + ε) ^ 2) * (2 * π / (1 + ε) ^ 2)| ≤ 18 * π * ε ^ 2 := by
  have hs : 0 < 1 + ε := by linarith
  have he : (-2 * (1 + ε - 1) ^ 2 - (4 - 2 * (1 + ε)) * (1 + ε - 1) ^ 2 / (1 + ε) -
        ((1 + ε - 1) ^ 2) ^ 2 / (1 + ε) ^ 2) * (2 * π / (1 + ε) ^ 2) =
      -((2 * π) * (ε ^ 2 * (2 + ε) ^ 2) / (1 + ε) ^ 4) := by
    field_simp
    ring
  have hs4 : 1 ≤ (1 + ε) ^ 4 := one_le_pow₀ (by linarith)
  rw [he, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h9' : (2 + ε) ^ 2 ≤ 9 := by nlinarith
  have h9 : ε ^ 2 * (2 + ε) ^ 2 ≤ 9 * ε ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h9' (sq_nonneg ε)]
  have h1 := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 2 * π)
  have h2 := mul_le_mul_of_nonneg_left hs4 (by positivity : (0 : ℝ) ≤ 18 * π * ε ^ 2)
  linarith

lemma ons_log_inv_bounds (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ Real.log (1 / ε) ∧ ε * Real.log (1 / ε) ≤ 1 := by
  constructor
  · exact Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 / ε by positivity)
    have h2 := mul_le_mul_of_nonneg_left h hε0.le
    have h3 : ε * (1 / ε - 1) = 1 - ε := by field_simp
    linarith

/-- **The logarithmic singularity.** For `0 < ε ≤ 1`,
`|∫_{-π}^{π} ons_innerF2 (1 + ε) k dk - 8π log (1 / ε)| ≤ 4π² + 4π(8π + 2) + 28π(8π + 4) + 1152π`.
-/
theorem ons_integral_innerF2_log_bound (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |(∫ k in (-π)..π, ons_innerF2 (1 + ε) k) - 8 * π * Real.log (1 / ε)| ≤
      4 * π ^ 2 + 4 * π * (8 * π + 2) + 28 * π * (8 * π + 4) + 1152 * π := by
  rw [ons_integral_innerF2_eq (by linarith)]
  set J := ons_logJ (1 + ε)
  set K := ons_logK (1 + ε)
  set L := Real.log (1 / ε)
  set α := ((4 - 2 * (1 + ε)) / (1 + ε) + 2 * (1 + ε - 1) ^ 2 / (1 + ε) ^ 2) *
    (2 * π / (1 + ε)) with hαdef
  set β := (-2 * (1 + ε - 1) ^ 2 - (4 - 2 * (1 + ε)) * (1 + ε - 1) ^ 2 / (1 + ε) -
        ((1 + ε - 1) ^ 2) ^ 2 / (1 + ε) ^ 2) * (2 * π / (1 + ε) ^ 2) with hβdef
  have hαb : |α - 4 * π| ≤ 28 * π * ε := ons_coeff1_bound hε0 hε1
  have hβb : |β| ≤ 18 * π * ε ^ 2 := ons_coeff2_bound hε0 hε1
  obtain ⟨hJlo, hJhi⟩ := ons_logJ_bounds hε0 hε1
  obtain ⟨hK0, hKε⟩ := ons_logK_bounds hε0 hε1
  obtain ⟨hL0, hεL⟩ := ons_log_inv_bounds hε0 hε1
  have hpi := pi_pos
  have hsplit : -(2 * π) / (1 + ε) ^ 2 * (2 * π) + α * J + β * K - 8 * π * L =
      -(4 * π ^ 2 / (1 + ε) ^ 2) + 4 * π * (J - 2 * L) + (α - 4 * π) * J + β * K := by ring
  rw [show ((4 - 2 * (1 + ε)) / (1 + ε) + 2 * (1 + ε - 1) ^ 2 / (1 + ε) ^ 2) *
      (2 * π / (1 + ε)) * J = α * J from rfl,
    show (-2 * (1 + ε - 1) ^ 2 - (4 - 2 * (1 + ε)) * (1 + ε - 1) ^ 2 / (1 + ε) -
        ((1 + ε - 1) ^ 2) ^ 2 / (1 + ε) ^ 2) * (2 * π / (1 + ε) ^ 2) * K = β * K from rfl,
    hsplit]
  have e1 : |-(4 * π ^ 2 / (1 + ε) ^ 2)| ≤ 4 * π ^ 2 := by
    have hs2 : 1 ≤ (1 + ε) ^ 2 := one_le_pow₀ (by linarith)
    rw [abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have e2 : |4 * π * (J - 2 * L)| ≤ 4 * π * (8 * π + 2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    constructor <;> linarith
  have hJabs : |J| ≤ 2 * L + 8 * π + 2 := by
    rw [abs_le]
    constructor <;> linarith
  have e3 : |(α - 4 * π) * J| ≤ 28 * π * (8 * π + 4) := by
    rw [abs_mul]
    have h1 : |α - 4 * π| * |J| ≤ 28 * π * ε * (2 * L + 8 * π + 2) :=
      mul_le_mul hαb hJabs (abs_nonneg _) (by positivity)
    have h2 : ε * (2 * L + 8 * π + 2) ≤ 8 * π + 4 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 28 * π)
    linarith
  have e4 : |β * K| ≤ 1152 * π := by
    rw [abs_mul, abs_of_nonneg hK0]
    have h1 := mul_le_mul_of_nonneg_right hβb hK0
    have h2 := mul_le_mul_of_nonneg_left hKε (by positivity : (0 : ℝ) ≤ 18 * π)
    nlinarith
  calc |-(4 * π ^ 2 / (1 + ε) ^ 2) + 4 * π * (J - 2 * L) + (α - 4 * π) * J + β * K|
      ≤ |-(4 * π ^ 2 / (1 + ε) ^ 2)| + |4 * π * (J - 2 * L)| + |(α - 4 * π) * J| +
          |β * K| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- **The logarithmic singularity**, existential form: there is `C` with
`|∫_{-π}^{π} ons_innerF2 (1 + ε) k dk - 8π log (1 / ε)| ≤ C` for all `0 < ε ≤ 1`. -/
theorem ons_integral_innerF2_log_asymptotic :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |(∫ k in (-π)..π, ons_innerF2 (1 + ε) k) - 8 * π * Real.log (1 / ε)| ≤ C :=
  ⟨_, fun _ h0 h1 => ons_integral_innerF2_log_bound h0 h1⟩

end Asymptotic

/-! ## E. The first derivative is bounded -/

section FirstDerivative

/-- The single integral of the first derivative, in terms of `ons_logJ`. -/
theorem ons_integral_innerF1_eq {s : ℝ} (hs : 1 < s) :
    ∫ k in (-π)..π, ons_innerF1 s k =
      2 * π / s * (2 * π) + 2 * π * (s ^ 2 - 1) / s ^ 2 * ons_logJ s := by
  have hs0 : 0 < s := by linarith
  have hfun : (fun k => ons_innerF1 s k) = fun k =>
      2 * π / s + 2 * π * (s ^ 2 - 1) / s ^ 2 * (1 / √(ons_innerA s k ^ 2 - 1)) := by
    funext k
    have hq := Real.sqrt_pos.mpr (ons_innerA_sq_sub_one_pos hs k)
    unfold ons_innerF1
    field_simp
  have hJ := ons_continuous_logJ_integrand hs
  rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, ons_logJ]
  · simp only [smul_eq_mul]
    ring
  · exact intervalIntegrable_const
  · exact (hJ.const_mul _).intervalIntegrable _ _

lemma ons_logJ_nonneg {s : ℝ} : 0 ≤ ons_logJ s := by
  unfold ons_logJ
  exact intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun k _ => by positivity

variable {ε : ℝ}

/-- The coefficient `2π((1 + ε)² - 1)/(1 + ε)²` of `ons_logJ` lies in `[0, 6πε]`. -/
lemma ons_coeffF1_bounds (hε0 : 0 < ε) :
    0 ≤ 2 * π * ((1 + ε) ^ 2 - 1) / (1 + ε) ^ 2 ∧
      2 * π * ((1 + ε) ^ 2 - 1) / (1 + ε) ^ 2 ≤ 6 * π * ε := by
  have hpi := pi_pos
  have hs : 0 < (1 + ε) ^ 2 := by positivity
  have hn : 0 ≤ (1 + ε) ^ 2 - 1 := by nlinarith
  constructor
  · positivity
  · rw [div_le_iff₀ hs]
    have h3 : (1 + ε) ^ 2 - 1 ≤ 3 * ε * (1 + ε) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith

/-- **`Φ'` tends to `4π²` at `s = 1⁺`.** For `0 < ε ≤ 1`,
`|∫_{-π}^{π} ons_innerF1 (1 + ε) k dk - 4π²| ≤ 4π² ε + 6π ε (2 log (1 / ε) + 8π + 2)`. -/
theorem ons_integral_innerF1_sub_le (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |(∫ k in (-π)..π, ons_innerF1 (1 + ε) k) - 4 * π ^ 2| ≤
      4 * π ^ 2 * ε + 6 * π * ε * (2 * Real.log (1 / ε) + 8 * π + 2) := by
  rw [ons_integral_innerF1_eq (by linarith)]
  have hpi := pi_pos
  have hs : 0 < 1 + ε := by linarith
  obtain ⟨hJlo, hJhi⟩ := ons_logJ_bounds hε0 hε1
  obtain ⟨hL0, -⟩ := ons_log_inv_bounds hε0 hε1
  obtain ⟨hc0, hc1⟩ := ons_coeffF1_bounds hε0
  have hJ0 : 0 ≤ ons_logJ (1 + ε) := ons_logJ_nonneg
  have he1 : 2 * π / (1 + ε) * (2 * π) - 4 * π ^ 2 = -(4 * π ^ 2 * ε / (1 + ε)) := by
    field_simp
    ring
  have hsplit : 2 * π / (1 + ε) * (2 * π) +
        2 * π * ((1 + ε) ^ 2 - 1) / (1 + ε) ^ 2 * ons_logJ (1 + ε) - 4 * π ^ 2 =
      -(4 * π ^ 2 * ε / (1 + ε)) +
        2 * π * ((1 + ε) ^ 2 - 1) / (1 + ε) ^ 2 * ons_logJ (1 + ε) := by
    rw [← he1]
    ring
  have hA : |-(4 * π ^ 2 * ε / (1 + ε))| ≤ 4 * π ^ 2 * ε := by
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hs]
    have : 0 ≤ 4 * π ^ 2 * ε * ε := by positivity
    nlinarith
  have hB0 := mul_nonneg hc0 hJ0
  have hB : 2 * π * ((1 + ε) ^ 2 - 1) / (1 + ε) ^ 2 * ons_logJ (1 + ε) ≤
      6 * π * ε * (2 * Real.log (1 / ε) + 8 * π + 2) :=
    mul_le_mul hc1 (by linarith) hJ0 (by positivity)
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hB0]
  linarith

/-- **`Φ'` is bounded near `s = 1⁺`**, explicit form: for `0 < ε ≤ 1`,
`|∫_{-π}^{π} ons_innerF1 (1 + ε) k dk - 4π²| ≤ 4π² + 6π (8π + 4)`. -/
theorem ons_integral_innerF1_bound (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |(∫ k in (-π)..π, ons_innerF1 (1 + ε) k) - 4 * π ^ 2| ≤
      4 * π ^ 2 + 6 * π * (8 * π + 4) := by
  have h := ons_integral_innerF1_sub_le hε0 hε1
  obtain ⟨hL0, hεL⟩ := ons_log_inv_bounds hε0 hε1
  have hpi := pi_pos
  have h1 : 4 * π ^ 2 * ε ≤ 4 * π ^ 2 :=
    mul_le_of_le_one_right (by positivity) hε1
  have h2 : ε * (2 * Real.log (1 / ε) + 8 * π + 2) ≤ 8 * π + 4 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 * π)
  have h4 : 6 * π * ε * (2 * Real.log (1 / ε) + 8 * π + 2) =
      6 * π * (ε * (2 * Real.log (1 / ε) + 8 * π + 2)) := by ring
  linarith

/-- **`Φ'` is bounded near `s = 1⁺`**, existential form: there is `C` with
`|∫_{-π}^{π} ons_innerF1 (1 + ε) k dk| ≤ C` for all `0 < ε ≤ 1`. -/
theorem ons_integral_innerF1_bounded :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |∫ k in (-π)..π, ons_innerF1 (1 + ε) k| ≤ C := by
  refine ⟨8 * π ^ 2 + 6 * π * (8 * π + 4), fun ε h0 h1 => ?_⟩
  have h := ons_integral_innerF1_bound h0 h1
  have h2 := abs_sub_abs_le_abs_sub (∫ k in (-π)..π, ons_innerF1 (1 + ε) k) (4 * π ^ 2)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2)] at h2
  linarith

end FirstDerivative

end StatMech.Onsager
