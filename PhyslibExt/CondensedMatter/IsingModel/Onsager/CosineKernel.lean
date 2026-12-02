/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!

# The cosine kernel integrals `∫ 1/(A - cos k)` and `∫ 1/(A - cos k)²`

Closed forms over a full period for `A > 1`:

* `∫_{-π}^{π} dk / (A - cos k) = 2π / √(A² - 1)`,
* `∫_{-π}^{π} dk / (A - cos k)² = 2π A / ((A² - 1) √(A² - 1))`.

## i. Overview

These evaluate the inner momentum integral of the second derivative of Onsager's free energy in
closed form, reducing it to a single integral over the other momentum. That is the first step of
the sharp logarithmic divergence of the specific heat (`α = 0`).

The first identity is proved by the fundamental theorem of calculus with the antiderivative
`(2 / q) (k / 2 + arctan (r sin k / (1 - r cos k)))`, where `q = √(A² - 1)` and
`r = A - q ∈ (0, 1)`. Unlike the textbook `arctan (c tan (k / 2))` it is smooth on all of `ℝ`, so
no endpoint limits are needed. The second follows from
`d/dk [sin k / (A - cos k)] = -A / (A - cos k) + (A² - 1) / (A - cos k)²`.

## ii. Key results

- `ons_integral_inv_sub_cos` : `∫_{-π}^{π} dk / (A - cos k) = 2π / √(A² - 1)`
- `ons_integral_inv_sub_cos_sq` : `∫_{-π}^{π} dk / (A - cos k)² = 2π A / ((A² - 1) √(A² - 1))`
- `ons_integral_innerF2` : the inner integral of the second `s`-derivative in closed form
- `ons_integral_innerF1` : the inner integral of the first `s`-derivative in closed form
  (`0 < s`, `s ≠ 1`, so on both sides of the critical point)

## iii. Table of contents

- A. The smooth antiderivative
- B. The two integrals
- C. The inner momentum integrals of Onsager's derivatives

## iv. References

- I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  Academic Press (2007), 2.553.3 and 3.613.2

-/

@[expose] public section

namespace StatMech.Onsager

open Real intervalIntegral

/-! ## A. The smooth antiderivative -/

/-- The smooth antiderivative `(2 / q) (k / 2 + arctan (r sin k / (1 - r cos k)))` of
`1 / (A - cos k)`, with `q = √(A² - 1)` and `r = A - q`. -/
noncomputable def ons_cosKernelPrim (A k : ℝ) : ℝ :=
  2 / √(A ^ 2 - 1) *
    (k / 2 + Real.arctan ((A - √(A ^ 2 - 1)) * Real.sin k /
      (1 - (A - √(A ^ 2 - 1)) * Real.cos k)))

section Kernel

variable {A : ℝ}

lemma ons_cosKernel_q_pos (hA : 1 < A) : 0 < √(A ^ 2 - 1) :=
  Real.sqrt_pos.mpr (by nlinarith)

lemma ons_cosKernel_q_sq (hA : 1 < A) : √(A ^ 2 - 1) ^ 2 = A ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith)

lemma ons_cosKernel_q_lt (hA : 1 < A) : √(A ^ 2 - 1) < A := by
  rw [Real.sqrt_lt' (by linarith)]
  linarith

lemma ons_cosKernel_q_gt (hA : 1 < A) : A - 1 < √(A ^ 2 - 1) := by
  rw [Real.lt_sqrt (by linarith)]
  nlinarith

lemma ons_sub_cos_pos (hA : 1 < A) (k : ℝ) : 0 < A - Real.cos k := by
  linarith [Real.cos_le_one k]

lemma ons_cosKernel_den_pos (hA : 1 < A) (k : ℝ) :
    0 < 1 - (A - √(A ^ 2 - 1)) * Real.cos k := by
  have hr0 : 0 < A - √(A ^ 2 - 1) := by linarith [ons_cosKernel_q_lt hA]
  have hr1 : A - √(A ^ 2 - 1) < 1 := by linarith [ons_cosKernel_q_gt hA]
  have hc : Real.cos k ≤ 1 := Real.cos_le_one k
  have hc' : -1 ≤ Real.cos k := Real.neg_one_le_cos k
  nlinarith

/-- The antiderivative has derivative `1 / (A - cos k)` everywhere. -/
lemma ons_hasDerivAt_cosKernelPrim (hA : 1 < A) (k : ℝ) :
    HasDerivAt (ons_cosKernelPrim A) (1 / (A - Real.cos k)) k := by
  set q := √(A ^ 2 - 1) with hqdef
  set r := A - q with hrdef
  have hq : 0 < q := ons_cosKernel_q_pos hA
  have hq2 : q ^ 2 = A ^ 2 - 1 := ons_cosKernel_q_sq hA
  have hden : 0 < 1 - r * Real.cos k := ons_cosKernel_den_pos hA k
  have hAc : 0 < A - Real.cos k := ons_sub_cos_pos hA k
  have hf : HasDerivAt (fun x => r * Real.sin x / (1 - r * Real.cos x))
      ((r * Real.cos k * (1 - r * Real.cos k) - r * Real.sin k * (-(r * -Real.sin k))) /
        (1 - r * Real.cos k) ^ 2) k := by
    have h1 := (Real.hasDerivAt_sin k).const_mul r
    have h2 := ((Real.hasDerivAt_cos k).const_mul r).const_sub 1
    exact h1.div h2 hden.ne'
  have hG := (((hasDerivAt_id k).div_const 2).add hf.arctan).const_mul (2 / q)
  unfold ons_cosKernelPrim
  refine hG.congr_deriv ?_
  have hsc : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
  have hden2 : 1 + (r * Real.sin k / (1 - r * Real.cos k)) ^ 2 =
      (1 - 2 * r * Real.cos k + r ^ 2) / (1 - r * Real.cos k) ^ 2 := by
    field_simp
    nlinarith [hsc]
  have hkey : 1 - 2 * r * Real.cos k + r ^ 2 = 2 * r * (A - Real.cos k) := by
    rw [hrdef]; nlinarith [hq2]
  have hr0 : 0 < r := by rw [hrdef]; linarith [ons_cosKernel_q_lt hA]
  rw [hden2, hkey]
  field_simp
  rw [hrdef]
  nlinarith [hq2, hsc]

lemma ons_cosKernelPrim_pi :
    ons_cosKernelPrim A Real.pi - ons_cosKernelPrim A (-Real.pi) =
      2 * Real.pi / √(A ^ 2 - 1) := by
  unfold ons_cosKernelPrim
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, mul_zero, zero_div, Real.arctan_zero,
    add_zero]
  field_simp
  ring

/-! ## B. The two integrals -/

/-- `∫_{-π}^{π} dk / (A - cos k) = 2π / √(A² - 1)` for `A > 1`. -/
theorem ons_integral_inv_sub_cos (hA : 1 < A) :
    ∫ k in (-Real.pi)..Real.pi, 1 / (A - Real.cos k) = 2 * Real.pi / √(A ^ 2 - 1) := by
  rw [integral_eq_sub_of_hasDerivAt (fun k _ => ons_hasDerivAt_cosKernelPrim hA k)]
  · exact ons_cosKernelPrim_pi
  · refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.div (continuous_const.sub Real.continuous_cos)
      fun k => (ons_sub_cos_pos hA k).ne'

/-- The antiderivative `(sin k / (A - cos k) + A G(k)) / (A² - 1)` of `1 / (A - cos k)²`, with `G`
the antiderivative of `1 / (A - cos k)`. -/
noncomputable def ons_cosKernelPrim2 (A k : ℝ) : ℝ :=
  (Real.sin k / (A - Real.cos k) + A * ons_cosKernelPrim A k) / (A ^ 2 - 1)

lemma ons_hasDerivAt_cosKernelPrim2 (hA : 1 < A) (k : ℝ) :
    HasDerivAt (ons_cosKernelPrim2 A) (1 / (A - Real.cos k) ^ 2) k := by
  have hAc : 0 < A - Real.cos k := ons_sub_cos_pos hA k
  have hA2 : 0 < A ^ 2 - 1 := by nlinarith
  have hs := (Real.hasDerivAt_sin k).div ((Real.hasDerivAt_cos k).const_sub A) hAc.ne'
  have hG := (ons_hasDerivAt_cosKernelPrim hA k).const_mul A
  have h := (hs.add hG).div_const (A ^ 2 - 1)
  unfold ons_cosKernelPrim2
  refine h.congr_deriv ?_
  have hsc : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
  field_simp
  nlinarith [hsc]

/-- `∫_{-π}^{π} dk / (A - cos k)² = 2π A / ((A² - 1) √(A² - 1))` for `A > 1`. -/
theorem ons_integral_inv_sub_cos_sq (hA : 1 < A) :
    ∫ k in (-Real.pi)..Real.pi, 1 / (A - Real.cos k) ^ 2 =
      2 * Real.pi * A / ((A ^ 2 - 1) * √(A ^ 2 - 1)) := by
  rw [integral_eq_sub_of_hasDerivAt (fun k _ => ons_hasDerivAt_cosKernelPrim2 hA k)]
  · have hG := ons_cosKernelPrim_pi (A := A)
    have hA2 : 0 < A ^ 2 - 1 := by nlinarith
    have hq := ons_cosKernel_q_pos hA
    unfold ons_cosKernelPrim2
    simp only [Real.sin_pi, Real.sin_neg, neg_zero, zero_div, zero_add]
    rw [← sub_div, ← mul_sub, hG]
    field_simp
  · refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.div ((continuous_const.sub Real.continuous_cos).pow 2)
      fun k => (pow_pos (ons_sub_cos_pos hA k) 2).ne'

end Kernel

/-! ## C. The inner momentum integrals of Onsager's derivatives -/

section Inner

/-- The effective cosine parameter `A = 2 - cos k₁ + (s - 1)² / s` of the inner integral, so that
`(s - 1)² + s (2 - cos k₁ - cos k₂) = s (A - cos k₂)`. -/
noncomputable def ons_innerA (s k₁ : ℝ) : ℝ := 2 - Real.cos k₁ + (s - 1) ^ 2 / s

lemma ons_innerA_gt_one {s : ℝ} (hs : 1 < s) (k₁ : ℝ) : 1 < ons_innerA s k₁ := by
  unfold ons_innerA
  have h1 : 0 < (s - 1) ^ 2 / s := div_pos (pow_pos (by linarith) 2) (by linarith)
  linarith [Real.cos_le_one k₁]

/-- The closed form of the inner `k₂`-integral of the second `s`-derivative of
`log ((s - 1)² + s u)`, `u = 2 - cos k₁ - cos k₂`. -/
noncomputable def ons_innerF2 (s k₁ : ℝ) : ℝ :=
  -(2 * Real.pi) / s ^ 2 +
    ((4 - 2 * s) / s + 2 * (s - 1) ^ 2 / s ^ 2) *
      (2 * Real.pi / (s * √(ons_innerA s k₁ ^ 2 - 1))) +
    (-2 * (s - 1) ^ 2 - (4 - 2 * s) * (s - 1) ^ 2 / s - ((s - 1) ^ 2) ^ 2 / s ^ 2) *
      (2 * Real.pi * ons_innerA s k₁ /
        (s ^ 2 * ((ons_innerA s k₁ ^ 2 - 1) * √(ons_innerA s k₁ ^ 2 - 1))))

/-- **The inner momentum integral in closed form.** For `s > 1`, with `u = 2 - cos k₁ - cos k₂`,
`∫_{-π}^{π} (-2(s - 1)² + (4 - 2s) u - u²) / ((s - 1)² + s u)² dk₂ = ons_innerF2 s k₁`. -/
theorem ons_integral_innerF2 {s : ℝ} (hs : 1 < s) (k₁ : ℝ) :
    ∫ k₂ in (-Real.pi)..Real.pi,
        (-2 * (s - 1) ^ 2 + (4 - 2 * s) * (2 - Real.cos k₁ - Real.cos k₂) -
            (2 - Real.cos k₁ - Real.cos k₂) ^ 2) /
          ((s - 1) ^ 2 + s * (2 - Real.cos k₁ - Real.cos k₂)) ^ 2 =
      ons_innerF2 s k₁ := by
  set A := ons_innerA s k₁ with hAdef
  have hA : 1 < A := ons_innerA_gt_one hs k₁
  have hs0 : 0 < s := by linarith
  set e := (s - 1) ^ 2 with he
  have hpt : ∀ k₂ : ℝ,
      (-2 * e + (4 - 2 * s) * (2 - Real.cos k₁ - Real.cos k₂) -
            (2 - Real.cos k₁ - Real.cos k₂) ^ 2) /
          (e + s * (2 - Real.cos k₁ - Real.cos k₂)) ^ 2 =
        -1 / s ^ 2 + ((4 - 2 * s) / s + 2 * e / s ^ 2) / s * (1 / (A - Real.cos k₂)) +
          (-2 * e - (4 - 2 * s) * e / s - e ^ 2 / s ^ 2) / s ^ 2 *
            (1 / (A - Real.cos k₂) ^ 2) := by
    intro k₂
    have hAc : 0 < A - Real.cos k₂ := ons_sub_cos_pos hA k₂
    have hD : e + s * (2 - Real.cos k₁ - Real.cos k₂) = s * (A - Real.cos k₂) := by
      rw [hAdef, ons_innerA]; field_simp; ring
    rw [hD]
    field_simp
    rw [hAdef, ons_innerA]
    field_simp
    ring
  simp_rw [hpt]
  have hc1 : Continuous fun k₂ : ℝ => 1 / (A - Real.cos k₂) :=
    continuous_const.div (continuous_const.sub Real.continuous_cos)
      fun k => (ons_sub_cos_pos hA k).ne'
  have hc2 : Continuous fun k₂ : ℝ => 1 / (A - Real.cos k₂) ^ 2 :=
    continuous_const.div ((continuous_const.sub Real.continuous_cos).pow 2)
      fun k => (pow_pos (ons_sub_cos_pos hA k) 2).ne'
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ons_integral_inv_sub_cos hA, ons_integral_inv_sub_cos_sq hA, intervalIntegral.integral_const]
  · unfold ons_innerF2
    rw [← hAdef, ← he]
    simp only [smul_eq_mul]
    field_simp
    ring
  all_goals first
    | exact intervalIntegrable_const
    | exact (hc1.const_mul _).intervalIntegrable _ _
    | exact (hc2.const_mul _).intervalIntegrable _ _
    | exact (continuous_const.add (hc1.const_mul _)).intervalIntegrable _ _

/-- `A > 1` on both sides of the critical point: for `0 < s` and `s ≠ 1`. -/
lemma ons_innerA_gt_one_of_ne {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) (k₁ : ℝ) :
    1 < ons_innerA s k₁ := by
  unfold ons_innerA
  have hsq : 0 < (s - 1) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hs1)))
  have h1 : 0 < (s - 1) ^ 2 / s := div_pos hsq hs0
  linarith [Real.cos_le_one k₁]

/-- The closed form `2π / s + 2π (s² - 1) / (s² √(A² - 1))` of the inner `k₂`-integral of the first
`s`-derivative of `log ((s - 1)² + s u)`, `u = 2 - cos k₁ - cos k₂`. -/
noncomputable def ons_innerF1 (s k₁ : ℝ) : ℝ :=
  2 * Real.pi / s + 2 * Real.pi * (s ^ 2 - 1) / (s ^ 2 * √(ons_innerA s k₁ ^ 2 - 1))

/-- **The inner momentum integral of the first derivative in closed form.** For `0 < s`, `s ≠ 1`,
with `u = 2 - cos k₁ - cos k₂`,
`∫_{-π}^{π} (2(s - 1) + u) / ((s - 1)² + s u) dk₂ = ons_innerF1 s k₁`. -/
theorem ons_integral_innerF1 {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) (k₁ : ℝ) :
    ∫ k₂ in (-Real.pi)..Real.pi,
        (2 * (s - 1) + (2 - Real.cos k₁ - Real.cos k₂)) /
          ((s - 1) ^ 2 + s * (2 - Real.cos k₁ - Real.cos k₂)) =
      ons_innerF1 s k₁ := by
  set A := ons_innerA s k₁ with hAdef
  have hA : 1 < A := ons_innerA_gt_one_of_ne hs0 hs1 k₁
  have hpt : ∀ k₂ : ℝ,
      (2 * (s - 1) + (2 - Real.cos k₁ - Real.cos k₂)) /
          ((s - 1) ^ 2 + s * (2 - Real.cos k₁ - Real.cos k₂)) =
        1 / s + (s ^ 2 - 1) / s ^ 2 * (1 / (A - Real.cos k₂)) := by
    intro k₂
    have hAc : 0 < A - Real.cos k₂ := ons_sub_cos_pos hA k₂
    have hD : (s - 1) ^ 2 + s * (2 - Real.cos k₁ - Real.cos k₂) = s * (A - Real.cos k₂) := by
      rw [hAdef, ons_innerA]; field_simp; ring
    have hN : 2 * (s - 1) + (2 - Real.cos k₁ - Real.cos k₂) =
        (A - Real.cos k₂) + (s ^ 2 - 1) / s := by
      rw [hAdef, ons_innerA]; field_simp; ring
    rw [hD, hN]
    field_simp
  simp_rw [hpt]
  have hc1 : Continuous fun k₂ : ℝ => 1 / (A - Real.cos k₂) :=
    continuous_const.div (continuous_const.sub Real.continuous_cos)
      fun k => (ons_sub_cos_pos hA k).ne'
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, ons_integral_inv_sub_cos hA]
  · unfold ons_innerF1
    rw [← hAdef]
    simp only [smul_eq_mul]
    field_simp
    ring
  · exact intervalIntegrable_const
  · exact (hc1.const_mul _).intervalIntegrable _ _

end Inner

end StatMech.Onsager
