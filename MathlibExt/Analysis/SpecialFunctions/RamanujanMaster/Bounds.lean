/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Vertical decay of `Γ(z) Γ(m + 1 - z)`

For the proof of `MetaMathlibExt.Ramanujan_master_theorem` we need the kernel
`Γ(z) Γ(m + 1 - z)` to decay like `e^{-π |Im z|}` on vertical lines, up to a polynomial factor.
No Stirling formula is needed: by the reflection formula,
`Γ(z) Γ(m + 1 - z) = π / sin(π z) * ∏_{j < m} (j + 1 - z)`, and
`‖sin (x + y i)‖² = sin² x + sinh² y`, so `‖sin(π z)‖ ≥ e^{π |Im z|} / 4` as soon as
`|Im z| ≥ 1/π` or `π Re z` is an odd multiple of `π/2`.

* `norm_sin_sq`: `‖sin (x + y i)‖² = sin² x + sinh² y`.
* `exp_div_four_le_norm_sin`: `e^{|y|}/4 ≤ ‖sin (x + y i)‖` if `1 ≤ |y|` or `sin² x = 1`.
* `Gamma_mul_Gamma_nat_add_one_sub`: the reflection formula with a shift by `m`.
* `norm_Gamma_mul_Gamma_le`: `‖Γ(z) Γ(m + 1 - z)‖ ≤ 4π (m + ‖z‖)^m e^{-π |Im z|}`.
* `exists_pow_mul_exp_le`: `(R + |u|)^m e^{-δ |u|} ≤ M (1 + u²)⁻¹`, an integrable majorant.
-/

open Complex Real Set Finset

@[expose] public section

noncomputable section

namespace MetaMathlibExt.RamanujanMaster

/-- `‖sin (x + y i)‖² = sin² x + sinh² y`. -/
theorem norm_sin_sq (x y : ℝ) :
    ‖Complex.sin (x + y * I)‖ ^ 2 = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_one,
    zero_mul, add_im, mul_im, add_zero, zero_add]
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.cosh_sq y
  linear_combination Real.sin x ^ 2 * h2 + Real.sinh y ^ 2 * h1

/-- `e^{|y|} / 4 ≤ ‖sin (x + y i)‖` when `1 ≤ |y|` or `sin² x = 1`. -/
theorem exp_div_four_le_norm_sin {x y : ℝ} (h : 1 ≤ |y| ∨ Real.sin x ^ 2 = 1) :
    Real.exp |y| / 4 ≤ ‖Complex.sin (x + y * I)‖ := by
  set u := |y| with hu
  have hu0 : 0 ≤ u := abs_nonneg y
  have hsh : Real.sinh y ^ 2 = Real.cosh u ^ 2 - 1 := by
    rw [hu, Real.cosh_abs, Real.cosh_sq]; ring
  have hch : Real.cosh u = (Real.exp u + Real.exp (-u)) / 2 := Real.cosh_eq u
  have hE : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hEpos : 0 < Real.exp u := Real.exp_pos u
  have hEn : 0 < Real.exp (-u) := Real.exp_pos _
  have hsq := norm_sin_sq x y
  have key : (Real.exp u / 4) ^ 2 ≤ ‖Complex.sin (x + y * I)‖ ^ 2 := by
    rw [hsq, hsh, hch]
    rcases h with h | h
    · have hE1 : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.2 h
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      nlinarith [sq_nonneg (Real.sin x), sq_nonneg (Real.exp u - Real.exp (-u))]
    · rw [h]
      nlinarith [sq_nonneg (Real.exp u - Real.exp (-u))]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 key

/-- `π z` split into real and imaginary parts. -/
lemma pi_mul_eq (z : ℂ) : (π : ℂ) * z = ((π * z.re : ℝ) : ℂ) + ((π * z.im : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp

/-- `e^{π |Im z|} / 4 ≤ ‖sin (π z)‖` when `1 ≤ |Im z|`. -/
theorem exp_div_four_le_norm_sin_pi_of_im {z : ℂ} (hz : 1 ≤ |z.im|) :
    Real.exp (π * |z.im|) / 4 ≤ ‖Complex.sin (π * z)‖ := by
  rw [pi_mul_eq]
  have := exp_div_four_le_norm_sin (x := π * z.re) (y := π * z.im) (Or.inl (by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.two_le_pi]))
  rwa [abs_mul, abs_of_pos Real.pi_pos] at this

/-- `e^{π |Im z|} / 4 ≤ ‖sin (π z)‖` on the lines `Re z = -(N + 1/2)`. -/
theorem exp_div_four_le_norm_sin_pi_of_re {z : ℂ} {N : ℕ} (hz : z.re = -(N + 1 / 2)) :
    Real.exp (π * |z.im|) / 4 ≤ ‖Complex.sin (π * z)‖ := by
  rw [pi_mul_eq]
  have hs : Real.sin (π * z.re) ^ 2 = 1 := by
    have hc : Real.cos (π * z.re) = 0 := by
      rw [hz, show π * -((N : ℝ) + 1 / 2) = -((N : ℝ) * π + π / 2) by ring, Real.cos_neg,
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    nlinarith [Real.sin_sq_add_cos_sq (π * z.re)]
  have := exp_div_four_le_norm_sin (x := π * z.re) (y := π * z.im) (Or.inr hs)
  rwa [abs_mul, abs_of_pos Real.pi_pos] at this

/-- Reflection formula shifted by `m`:
`Γ(z) Γ(m + 1 - z) = π / sin(π z) * ∏_{j < m} (j + 1 - z)` for non-integral `z`. -/
theorem Gamma_mul_Gamma_nat_add_one_sub (m : ℕ) {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) :
    Complex.Gamma z * Complex.Gamma (m + 1 - z) =
      π / Complex.sin (π * z) * ∏ j ∈ Finset.range m, ((j : ℂ) + 1 - z) := by
  induction m with
  | zero => simpa using Complex.Gamma_mul_Gamma_one_sub z
  | succ m ih =>
    have hne : (m : ℂ) + 1 - z ≠ 0 := by
      intro h; apply hz (m + 1); push_cast; linear_combination -h
    rw [Finset.prod_range_succ, show ((m + 1 : ℕ) : ℂ) + 1 - z = ((m : ℂ) + 1 - z) + 1 by
      push_cast; ring, Complex.Gamma_add_one _ hne]
    linear_combination ((m : ℂ) + 1 - z) * ih

/-- `‖∏_{j < m} (j + 1 - z)‖ ≤ (m + ‖z‖)^m`. -/
lemma norm_prod_le (m : ℕ) (z : ℂ) :
    ‖∏ j ∈ Finset.range m, ((j : ℂ) + 1 - z)‖ ≤ ((m : ℝ) + ‖z‖) ^ m := by
  rw [norm_prod]
  calc ∏ j ∈ Finset.range m, ‖(j : ℂ) + 1 - z‖ ≤ ∏ _j ∈ Finset.range m, ((m : ℝ) + ‖z‖) := by
        gcongr with j hj
        have hj' : (j : ℝ) + 1 ≤ m := by
          have := Finset.mem_range.1 hj; exact_mod_cast this
        calc ‖(j : ℂ) + 1 - z‖ ≤ ‖(j : ℂ) + 1‖ + ‖z‖ := norm_sub_le _ _
          _ = (j : ℝ) + 1 + ‖z‖ := by
            rw [show (j : ℂ) + 1 = ((j + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
          _ ≤ _ := by linarith
    _ = _ := by simp

/-- **Kernel bound.** If `‖sin(π z)‖ ≥ e^{π |Im z|} / 4` (and `z` is not an integer), then
`‖Γ(z) Γ(m + 1 - z)‖ ≤ 4π (m + ‖z‖)^m e^{-π |Im z|}`. -/
theorem norm_Gamma_mul_Gamma_le (m : ℕ) {z : ℂ} (hz : ∀ n : ℤ, z ≠ n)
    (hs : Real.exp (π * |z.im|) / 4 ≤ ‖Complex.sin (π * z)‖) :
    ‖Complex.Gamma z * Complex.Gamma (m + 1 - z)‖ ≤
      4 * π * ((m : ℝ) + ‖z‖) ^ m * Real.exp (-(π * |z.im|)) := by
  rw [Gamma_mul_Gamma_nat_add_one_sub m hz, norm_mul, norm_div]
  have hE : 0 < Real.exp (π * |z.im|) := Real.exp_pos _
  have hsin : 0 < ‖Complex.sin (π * z)‖ := lt_of_lt_of_le (by positivity) hs
  have hpi : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hpi]
  have h1 : π / ‖Complex.sin (π * z)‖ ≤ 4 * π * Real.exp (-(π * |z.im|)) := by
    rw [div_le_iff₀ hsin, Real.exp_neg]
    calc π = 4 * π * (Real.exp (π * |z.im|))⁻¹ * (Real.exp (π * |z.im|) / 4) := by
          field_simp
      _ ≤ 4 * π * (Real.exp (π * |z.im|))⁻¹ * ‖Complex.sin (π * z)‖ := by
          gcongr
  calc π / ‖Complex.sin (π * z)‖ * ‖∏ j ∈ Finset.range m, ((j : ℂ) + 1 - z)‖
      ≤ 4 * π * Real.exp (-(π * |z.im|)) * ((m : ℝ) + ‖z‖) ^ m :=
        mul_le_mul h1 (norm_prod_le m z) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- An integrable majorant: `(R + |u|)^m e^{-δ |u|} ≤ M (1 + u²)⁻¹`. -/
theorem exists_pow_mul_exp_le (m : ℕ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, (R + |u|) ^ m * Real.exp (-(δ * |u|)) ≤ M * (1 + u ^ 2)⁻¹ := by
  refine ⟨(m + 2).factorial / δ ^ (m + 2) * Real.exp (δ * (R + 1)), by positivity, fun u => ?_⟩
  set v := R + 1 + |u| with hv
  have hv1 : 1 ≤ v := by have := abs_nonneg u; linarith
  have hexp := Real.pow_div_factorial_le_exp (x := δ * v) (by positivity) (m + 2)
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hpos]
  have h1 : (R + |u|) ^ m * (1 + u ^ 2) ≤ v ^ (m + 2) := by
    have ha : R + |u| ≤ v := by linarith
    have hb : 1 + u ^ 2 ≤ v ^ 2 := by
      have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      nlinarith [abs_nonneg u]
    calc (R + |u|) ^ m * (1 + u ^ 2) ≤ v ^ m * v ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) ha m) hb hpos.le (by positivity)
      _ = v ^ (m + 2) := by ring
  have h2 : v ^ (m + 2) ≤ (m + 2).factorial / δ ^ (m + 2) * Real.exp (δ * v) := by
    rw [mul_pow] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hf : (0 : ℝ) < (m + 2).factorial := by positivity
    rw [div_le_iff₀ hf] at hexp
    linarith
  have h3 : Real.exp (δ * v) = Real.exp (δ * (R + 1)) * Real.exp (δ * |u|) := by
    rw [← Real.exp_add]; congr 1; rw [hv]; ring
  have hE := Real.exp_pos (δ * |u|)
  calc (R + |u|) ^ m * Real.exp (-(δ * |u|)) * (1 + u ^ 2)
      = (R + |u|) ^ m * (1 + u ^ 2) * (Real.exp (δ * |u|))⁻¹ := by rw [Real.exp_neg]; ring
    _ ≤ v ^ (m + 2) * (Real.exp (δ * |u|))⁻¹ := by gcongr
    _ ≤ (m + 2).factorial / δ ^ (m + 2) * Real.exp (δ * v) * (Real.exp (δ * |u|))⁻¹ := by gcongr
    _ = _ := by rw [h3]; field_simp

end MetaMathlibExt.RamanujanMaster
