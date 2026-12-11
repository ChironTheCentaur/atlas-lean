/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.LehmerConstant

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section

/-!
# The Mahler measure of Smyth's polynomial

The polynomial `X ^ 3 - X - 1` has one real root `θ₀ = 1.3247…` (the plastic number) and a
pair of complex conjugate roots of modulus `θ₀ ^ (-1/2) < 1`. Hence its Mahler measure is `θ₀`.
This file proves this, together with the bound `|f(0)| ≤ M(f)` and the elementary comparison
used to turn Smyth's inequality `M(f)⁻² + M(f)⁻³ ≤ 1` into `M(X ^ 3 - X - 1) ≤ M(f)`.
-/

namespace MathlibExt.NumberTheory.LehmerConstant

open Polynomial

namespace SmythMeasure

/-- The real root `θ₀ ∈ (1.324, 1.325)` of `X ^ 3 - X - 1`. -/
theorem exists_root : ∃ θ : ℝ, θ ∈ Set.Ioo (1324 / 1000) (1325 / 1000) ∧ θ ^ 3 - θ - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc (1324 / 1000) (1325 / 1000)) :=
    (by fun_prop : Continuous fun x : ℝ => x ^ 3 - x - 1).continuousOn
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  exact ⟨θ, hθ, hθ0⟩

/-- Every root of `X ^ 2 + θ X + (θ ^ 2 - 1)` lies in the closed unit disc when `θ` is the real
root of `X ^ 3 - X - 1`: the two roots are complex conjugates with `|α| ^ 2 = θ ^ 2 - 1`. -/
theorem norm_le_one_of_quadratic {θ : ℝ} (h1 : 1324 / 1000 < θ) (h2 : θ < 1325 / 1000)
    {α : ℂ} (hα : α ^ 2 + (θ : ℂ) * α + ((θ : ℂ) ^ 2 - 1) = 0) : ‖α‖ ≤ 1 := by
  have hre := congrArg Complex.re hα
  have him := congrArg Complex.im hα
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.sub_im, Complex.one_im, Complex.zero_im] at hre him
  set x := α.re
  set y := α.im
  have hy : y * (2 * x + θ) = 0 := by linarith
  have hsq : Complex.normSq α ≤ 1 := by
    rw [Complex.normSq_apply]
    change x * x + y * y ≤ 1
    rcases mul_eq_zero.mp hy with hy0 | hx
    · -- a real root is impossible: the discriminant `4 - 3 θ ^ 2` is negative
      exfalso
      rw [hy0] at hre
      nlinarith [sq_nonneg (x + θ / 2)]
    · have hx' : x = -θ / 2 := by linarith
      rw [hx'] at hre ⊢
      nlinarith
  rw [Complex.norm_def]
  calc √(Complex.normSq α) ≤ √1 := Real.sqrt_le_sqrt hsq
    _ = 1 := Real.sqrt_one

/-- **Mahler measure of Smyth's polynomial.** If `θ ∈ (1.324, 1.325)` is a root of
`X ^ 3 - X - 1`, then `M(X ^ 3 - X - 1) = θ`. -/
theorem intMahlerMeasure_smythPolynomial {θ : ℝ} (h1 : 1324 / 1000 < θ) (h2 : θ < 1325 / 1000)
    (hθ : θ ^ 3 - θ - 1 = 0) : intMahlerMeasure smythPolynomial = θ := by
  set q : ℂ[X] := X ^ 2 + C (θ : ℂ) * X + C ((θ : ℂ) ^ 2 - 1) with hq
  have hθC : (θ : ℂ) ^ 3 - θ - 1 = 0 := by exact_mod_cast hθ
  have hfac : smythPolynomial.map (Int.castRingHom ℂ) = (X - C (θ : ℂ)) * q := by
    have hC : (C (θ : ℂ)) ^ 3 - C (θ : ℂ) - 1 = 0 := by
      rw [← map_pow, ← map_sub, ← map_one C, ← map_sub, hθC, map_zero]
    simp only [smythPolynomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, hq, map_sub, map_pow, map_one]
    linear_combination hC
  have hqm : q.Monic := by
    rw [hq, add_assoc]
    have : (C (θ : ℂ) * X + C ((θ : ℂ) ^ 2 - 1)).degree < 2 := by compute_degree!
    exact monic_X_pow_add this
  have hMq : q.mahlerMeasure = 1 := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hqm.leadingCoeff, norm_one, one_mul]
    apply Multiset.prod_eq_one
    intro m hm
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hm
    have hroot : q.IsRoot α := (mem_roots hqm.ne_zero).mp hα
    have heval : α ^ 2 + (θ : ℂ) * α + ((θ : ℂ) ^ 2 - 1) = 0 := by
      simpa [hq] using hroot
    exact max_eq_left (norm_le_one_of_quadratic h1 h2 heval)
  rw [intMahlerMeasure, Polynomial.mapMahlerMeasure, hfac, mahlerMeasure_mul,
    mahlerMeasure_X_sub_C, hMq, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith), max_eq_right (by linarith)]

/-- The constant coefficient is bounded by the Mahler measure: `|f(0)| ≤ M(f)`. -/
theorem abs_eval_zero_le (f : Polynomial ℤ) : |((f.eval 0 : ℤ) : ℝ)| ≤ intMahlerMeasure f := by
  have := norm_coeff_le_choose_mul_mapMahlerMeasure (v := Int.castRingHom ℂ)
    Complex.isometry_intCast 0 f
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Int.norm_eq_abs] at this
  rw [← coeff_zero_eq_eval_zero]
  exact_mod_cast this

/-- Turning `M⁻² + M⁻³ ≤ 1` into `θ ≤ M`, for `θ` the real root of `X ^ 3 - X - 1`. -/
theorem le_of_inv_bound {θ M : ℝ} (h1 : 1324 / 1000 < θ) (hθ : θ ^ 3 - θ - 1 = 0) (hM : 1 ≤ M)
    (h : (1 / M) ^ 2 + (1 / M) ^ 3 ≤ 1) : θ ≤ M := by
  have hM0 : 0 < M := by linarith
  have h' : M + 1 ≤ M ^ 3 := by
    have e : (1 / M) ^ 2 + (1 / M) ^ 3 = (M + 1) / M ^ 3 := by field_simp
    rw [e, div_le_one (by positivity)] at h
    exact h
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos hM0 hM0, sq_nonneg (θ - M),
    mul_pos (sub_pos.2 hlt) (by linarith : (0:ℝ) < θ + M)]

end SmythMeasure

end MathlibExt.NumberTheory.LehmerConstant
