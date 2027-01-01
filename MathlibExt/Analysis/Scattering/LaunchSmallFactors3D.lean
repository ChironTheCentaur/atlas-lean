/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# Conjugation, ratio and tensor factors of the box kernel (rung K2B-4c, step 3, item 4, sizes)

Three of the true-versus-frozen factor comparisons are elementary real inequalities, proved here
once in the form `factor_bounds` consumes (absolute difference against a bound):

* **tensors** (`abs_kernelTensorVec_sub_le`, `abs_kernelTensorVec_le`): the launch tensor
  `kernelTensorVec v w₁ w₂` is quadratic, so `|v|, |w_k|, |v′|, |w′_k| ≤ R` and differences
  `≤ η` give `|p_i − p′_i| ≤ 4 R η` and `|p_i| ≤ 2 R²`
  (`v = λ` or `λ + 2κs`, `w = (cos θ, sin θ)`).
* **conjugation** (`abs_inv_add_sub_le`): `|h| ≤ x/2`, `x > 0` give
  `|1/(x + h) − 1/x + h/x²| ≤ 2h²/x³`; so `F/x(y) − F/x(z) = −F h/x² + O(F h²/x³)`, the linear
  part being the frozen `−F_eff Δ₀`. The exponential step is
  `LaunchWeightLip3D.abs_exp_neg_sub_le`.
* **ratio** (`abs_ratio_pow_sub_one_le`): `|h| ≤ x/2` gives
  `|(x/(x + h))^n − 1| ≤ 2^n · n · |h|/x` (the `(x(Z)/x(Y))^{r−2}` factor, `n = r − 2`).

What this does NOT do: the derivative versions, and the identification of `h = x(Y) − x(Z)` in
box units (`= x_j² Δ₀/ρ_j + …`), which belongs to the box chart `boxMapA` and the bridge's `T_j`.
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)

namespace MathlibExt.Analysis.Scattering.LaunchSmallFactors3D

theorem abs_mul_sub_mul_le {a b a' b' R η : ℝ} (hb : |b| ≤ R) (ha' : |a'| ≤ R)
    (hda : |a - a'| ≤ η) (hdb : |b - b'| ≤ η) : |a * b - a' * b'| ≤ 2 * R * η := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hb
  have key : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [key]
  calc _ ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
    _ = |a - a'| * |b| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]
    _ ≤ η * R + R * η := by gcongr; exact (abs_nonneg _).trans hda
    _ = _ := by ring

/-- **Tensor comparison:** entries of `kernelTensorVec` move by at most `4 R η`. -/
theorem abs_kernelTensorVec_sub_le {v w₁ w₂ v' w₁' w₂' R η : ℝ}
    (hv : |v| ≤ R) (hw₁ : |w₁| ≤ R) (hw₂ : |w₂| ≤ R)
    (hv' : |v'| ≤ R) (hw₁' : |w₁'| ≤ R) (hw₂' : |w₂'| ≤ R)
    (hdv : |v - v'| ≤ η) (hd₁ : |w₁ - w₁'| ≤ η) (hd₂ : |w₂ - w₂'| ≤ η) (i : Fin 6) :
    |kernelTensorVec v w₁ w₂ i - kernelTensorVec v' w₁' w₂' i| ≤ 4 * R * η := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hv
  have hη : 0 ≤ η := (abs_nonneg _).trans hdv
  have hs2 : |√2| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have sq : ∀ {a a' : ℝ}, |a| ≤ R → |a'| ≤ R → |a - a'| ≤ η → |a ^ 2 - a' ^ 2| ≤ 4 * R * η :=
    fun {a a'} ha ha' hd => by
      have := abs_mul_sub_mul_le (a := a) (b := a) (a' := a') (b' := a') ha ha' hd hd
      rw [sq, sq]; nlinarith
  have sc : ∀ {a b a' b' : ℝ}, |b| ≤ R → |a'| ≤ R → |a - a'| ≤ η → |b - b'| ≤ η →
      |√2 * (a * b) - √2 * (a' * b')| ≤ 4 * R * η := fun {a b a' b'} hb ha' hda hdb => by
    have h := abs_mul_sub_mul_le hb ha' hda hdb
    rw [← mul_sub, abs_mul]
    calc |√2| * |a * b - a' * b'| ≤ 2 * (2 * R * η) := by gcongr
      _ = _ := by ring
  fin_cases i <;> simp only [kernelTensorVec]
  · exact sq hv hv' hdv
  · exact sq hw₁ hw₁' hd₁
  · exact sq hw₂ hw₂' hd₂
  · exact sc hw₁ hv' hdv hd₁
  · exact sc hw₂ hv' hdv hd₂
  · exact sc hw₂ hw₁' hd₁ hd₂

/-- **Tensor size:** `|p_i| ≤ 2 R²`. -/
theorem abs_kernelTensorVec_le {v w₁ w₂ R : ℝ} (hv : |v| ≤ R) (hw₁ : |w₁| ≤ R)
    (hw₂ : |w₂| ≤ R) (i : Fin 6) : |kernelTensorVec v w₁ w₂ i| ≤ 2 * R ^ 2 := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hv
  have hs2 : |√2| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]; norm_num
  have sq : ∀ {a : ℝ}, |a| ≤ R → |a ^ 2| ≤ 2 * R ^ 2 := fun {a} ha => by
    rw [abs_pow]; nlinarith [pow_le_pow_left₀ (abs_nonneg a) ha 2]
  have sc : ∀ {a b : ℝ}, |a| ≤ R → |b| ≤ R → |√2 * (a * b)| ≤ 2 * R ^ 2 := fun {a b} ha hb => by
    rw [abs_mul, abs_mul]
    calc |√2| * (|a| * |b|) ≤ 2 * (R * R) := by gcongr
      _ = _ := by ring
  fin_cases i <;> simp only [kernelTensorVec]
  · exact sq hv
  · exact sq hw₁
  · exact sq hw₂
  · exact sc hv hw₁
  · exact sc hv hw₂
  · exact sc hw₁ hw₂

/-- **Conjugation exponent:** `|h| ≤ x/2`, `x > 0` give `|1/(x+h) − 1/x + h/x²| ≤ 2h²/x³`. -/
theorem abs_inv_add_sub_le {x h : ℝ} (hx : 0 < x) (hh : |h| ≤ x / 2) :
    |1 / (x + h) - 1 / x + h / x ^ 2| ≤ 2 * h ^ 2 / x ^ 3 := by
  have hxh : x / 2 ≤ x + h := by linarith [neg_abs_le h]
  have hxh0 : 0 < x + h := by linarith
  have key : 1 / (x + h) - 1 / x + h / x ^ 2 = h ^ 2 / (x ^ 2 * (x + h)) := by
    field_simp; ring
  rw [key, abs_div, abs_of_nonneg (sq_nonneg h), abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : x ^ 3 ≤ 2 * (x ^ 2 * (x + h)) := by nlinarith [sq_nonneg x]
  nlinarith [sq_nonneg h]

/-- **Ratio factor:** `|h| ≤ x/2`, `x > 0` give `|(x/(x+h))^n − 1| ≤ 2^n · n · |h|/x`. -/
theorem abs_ratio_pow_sub_one_le {x h : ℝ} (hx : 0 < x) (hh : |h| ≤ x / 2) (n : ℕ) :
    |(x / (x + h)) ^ n - 1| ≤ 2 ^ n * n * |h| / x := by
  have hxh : x / 2 ≤ x + h := by linarith [neg_abs_le h]
  have hxh0 : 0 < x + h := by linarith
  have hq : |x / (x + h)| ≤ 2 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hxh0]; linarith
  have hq1 : |x / (x + h) - 1| ≤ 2 * |h| / x := by
    have : x / (x + h) - 1 = -h / (x + h) := by field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos hxh0, div_le_div_iff₀ hxh0 hx]
    nlinarith [abs_nonneg h]
  have hp := abs_pow_sub_pow_le (x / (x + h)) 1 n
  rw [one_pow] at hp
  have hm : max |x / (x + h)| |(1 : ℝ)| ≤ 2 := max_le hq (by norm_num)
  have hm0 : 0 ≤ max |x / (x + h)| |(1 : ℝ)| := le_max_of_le_right (abs_nonneg _)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  calc _ ≤ |x / (x + h) - 1| * n * max |x / (x + h)| |(1 : ℝ)| ^ (n - 1) := hp
    _ ≤ (2 * |h| / x) * n * 2 ^ (n - 1) := by gcongr
    _ = 2 ^ n * n * |h| / x := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]; field_simp

end MathlibExt.Analysis.Scattering.LaunchSmallFactors3D
