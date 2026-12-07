/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

/-!
# The volume bound for the discrete Cantor fractal uncertainty principle

For the discrete Cantor sets `C_k` of `FractalUncertaintyOneD` (base `M`, alphabet `A`,
`N = M^k`), the Hilbert–Schmidt norm of `𝟙_{C_k} F_N 𝟙_{C_k}` is `|C_k| / √N`. This gives the
*volume bound*

`r_k = ‖𝟙_{C_k} F_N 𝟙_{C_k}‖ ≤ |A|^k / √(M^k) = N^{δ - 1/2}`, with `δ = log |A| / log M`,

so the fractal uncertainty exponent satisfies `β ≥ 1/2 - δ`. This is the "trivial" exponent that
Dyatlov–Jin improve on, and together with `exists_fupNorm_le_rpow` it gives the standard picture
`β ≥ max(0⁺, 1/2 - δ)`.

* `isFUPBound_volume`: `|A|^k / √(M^k)` is an admissible constant (Cauchy–Schwarz);
* `fupNorm_le_volume`: `r_k ≤ |A|^k / √(M^k)`;
* `fupNorm_le_rpow_volume`: `r_k ≤ N^{δ - 1/2}` with `δ = log |A| / log M`.
-/

@[expose] public section

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

variable {M : ℕ} {A : Finset ℕ}

/-- **Pointwise Cauchy–Schwarz bound.**
`|∑_{x ∈ C_k} e(-xξ/N) u(x)|² ≤ |C_k| ∑_{x ∈ C_k} |u(x)|²`. -/
theorem norm_cantorDFT_sq_le (k : ℕ) (u : ℕ → ℂ) (ξ : ℕ) :
    ‖cantorDFT M A k u ξ‖ ^ 2 ≤
      ((cantorSet M A k).card : ℝ) * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by
  have h1 : ‖cantorDFT M A k u ξ‖ ≤ ∑ x ∈ cantorSet M A k, ‖u x‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, norm_ephase, one_mul]
  have h2 : (∑ x ∈ cantorSet M A k, ‖u x‖) ^ 2 ≤
      ((cantorSet M A k).card : ℝ) * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (cantorSet M A k) (fun _ => (1 : ℝ)) (fun x => ‖u x‖)
    simpa using this
  calc ‖cantorDFT M A k u ξ‖ ^ 2 ≤ (∑ x ∈ cantorSet M A k, ‖u x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- **Volume bound, admissible constant.** `|A|^k / √(M^k)` is an admissible fractal uncertainty
constant at level `k`. -/
theorem isFUPBound_volume (hA : ∀ a ∈ A, a < M) (hM : 1 ≤ M) (k : ℕ) :
    IsFUPBound M A k ((A.card : ℝ) ^ k / Real.sqrt ((M : ℝ) ^ k)) := by
  intro u
  have hMk : (0 : ℝ) < (M : ℝ) ^ k := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hcard : ((cantorSet M A k).card : ℝ) = (A.card : ℝ) ^ k := by
    rw [card_cantorSet hA]; push_cast; ring
  have hc : ((A.card : ℝ) ^ k / Real.sqrt ((M : ℝ) ^ k)) ^ 2 * (M : ℝ) ^ k =
      ((cantorSet M A k).card : ℝ) * ((cantorSet M A k).card : ℝ) := by
    rw [div_pow, Real.sq_sqrt hMk.le, div_mul_cancel₀ _ hMk.ne', hcard]; ring
  rw [hc, mul_assoc]
  calc ∑ ξ ∈ cantorSet M A k, ‖cantorDFT M A k u ξ‖ ^ 2
      ≤ ∑ ξ ∈ cantorSet M A k,
          ((cantorSet M A k).card : ℝ) * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 :=
        Finset.sum_le_sum fun ξ _ => norm_cantorDFT_sq_le k u ξ
    _ = ((cantorSet M A k).card : ℝ) *
          (((cantorSet M A k).card : ℝ) * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Volume bound.** `r_k ≤ |A|^k / √(M^k)`. -/
theorem fupNorm_le_volume (hA : ∀ a ∈ A, a < M) (hM : 1 ≤ M) (k : ℕ) :
    fupNorm M A k ≤ (A.card : ℝ) ^ k / Real.sqrt ((M : ℝ) ^ k) :=
  fupNorm_le (by positivity) (isFUPBound_volume hA hM k)

/-- **Volume bound in exponent form.** With `δ = log |A| / log M`,
`r_k ≤ N^{δ - 1/2}` for `N = M^k`; that is, the fractal uncertainty exponent is at least
`1/2 - δ`. -/
theorem fupNorm_le_rpow_volume (hA : ∀ a ∈ A, a < M) (hM : 2 ≤ M) (hA1 : 1 ≤ A.card) (k : ℕ) :
    fupNorm M A k ≤
      ((M : ℝ) ^ k) ^ (Real.log A.card / Real.log M - 1 / 2) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hlogM : Real.log M ≠ 0 := (Real.log_pos hM1).ne'
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA1
  have hMk : (0 : ℝ) < (M : ℝ) ^ k := by positivity
  have h1 : ((M : ℝ) ^ k) ^ (Real.log A.card / Real.log M) = (A.card : ℝ) ^ k := by
    rw [Real.rpow_def_of_pos hMk, Real.log_pow,
      show (k : ℝ) * Real.log M * (Real.log A.card / Real.log M) = k * Real.log A.card by
        field_simp,
      ← Real.log_pow, Real.exp_log (by positivity)]
  have h2 : ((M : ℝ) ^ k) ^ (1 / 2 : ℝ) = Real.sqrt ((M : ℝ) ^ k) := (Real.sqrt_eq_rpow _).symm
  rw [Real.rpow_sub hMk, h1, h2]
  exact fupNorm_le_volume hA (by omega) k

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
