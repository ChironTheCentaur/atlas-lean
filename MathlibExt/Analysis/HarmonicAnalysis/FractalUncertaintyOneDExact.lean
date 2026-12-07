/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact values and the trivial lower bound for the discrete Cantor FUP norm

Let `r_k = fupNorm M A k = ‖𝟙_{C_k} F_N 𝟙_{C_k}‖` (`N = M^k`) be the fractal uncertainty norm of
the discrete Cantor set `C_k = cantorSet M A k`. We prove:

* `sqrt_card_div_le_fupNorm`: the **trivial lower bound** `√(|A|^k / M^k) ≤ r_k`, obtained by
  testing the restricted Plancherel inequality on a point mass at some `x₀ ∈ C_k`: its Fourier
  transform has modulus `1` at each of the `|C_k| = |A|^k` frequencies;
* `rpow_le_fupNorm`: the same bound in fractal form `N^{(δ - 1)/2} ≤ r_k`, with
  `δ = log |A| / log M` the dimension of the Cantor set;
* `fupNorm_card_eq_one`: if `|A| = 1`, then `r_k = N^{-1/2}`, so the lower bound is sharp;
* `cantorSet_range`, `fupNorm_range_eq_one`: if `A = {0, …, M - 1}`, then `C_k = {0, …, N - 1}`
  and `r_k = 1` (no gain);
* `cantorSet_empty_succ`, `fupNorm_empty`: if `A = ∅` and `k ≥ 1`, then `C_k = ∅` and `r_k = 0`.

Together with `exists_fupNorm_le_rpow` this shows that the exponent `β` in the fractal
uncertainty principle `r_k ≤ C N^{-β}` is at most `(1 - δ) / 2`.

Reference: S. Dyatlov and L. Jin, *Resonances for open quantum maps and a fractal uncertainty
principle*, Comm. Math. Phys. 354 (2017), 269–316.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

open Finset

section Empty

/-- The Cantor set of the empty alphabet is empty at every positive level. -/
theorem cantorSet_empty_succ (M k : ℕ) : cantorSet M ∅ (k + 1) = ∅ := by
  simp [cantorSet]

/-- The fractal uncertainty norm of the empty alphabet vanishes at every positive level. -/
theorem fupNorm_empty {M k : ℕ} (hk : 1 ≤ k) : fupNorm M ∅ k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h : IsFUPBound M ∅ (j + 1) 0 := by
    intro u
    simp [cantorSet_empty_succ]
  exact le_antisymm (fupNorm_le le_rfl h) (fupNorm_nonneg _)

end Empty

section LowerBound

/-- **Trivial lower bound.** `√(|A|^k / M^k) ≤ r_k`: test the restricted Plancherel inequality
on a point mass at some `x₀ ∈ C_k`. -/
theorem sqrt_card_div_le_fupNorm {M : ℕ} {A : Finset ℕ} (hM : 1 ≤ M) (hA : ∀ a ∈ A, a < M)
    (hAne : A.Nonempty) (k : ℕ) :
    Real.sqrt ((A.card : ℝ) ^ k / (M : ℝ) ^ k) ≤ fupNorm M A k := by
  have hcard : (cantorSet M A k).card = A.card ^ k := card_cantorSet hA k
  have hne : (cantorSet M A k).Nonempty := by
    rw [← card_pos, hcard]
    exact pow_pos hAne.card_pos k
  obtain ⟨x₀, hx₀⟩ := hne
  set u : ℕ → ℂ := fun x => if x = x₀ then 1 else 0 with hu
  have hsum : ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 = 1 := by
    rw [sum_eq_single x₀]
    · simp [hu]
    · intro b _ hb
      simp [hu, hb]
    · intro h
      exact absurd hx₀ h
  have hdft : ∀ ξ, ‖cantorDFT M A k u ξ‖ = 1 := by
    intro ξ
    rw [cantorDFT, sum_eq_single x₀]
    · simp [hu, norm_ephase]
    · intro b _ hb
      simp [hu, hb]
    · intro h
      exact absurd hx₀ h
  have h := isFUPBound_fupNorm hA k u
  simp only [hdft, hsum, one_pow, mul_one, sum_const, hcard, nsmul_eq_mul] at h
  have hMk : (0 : ℝ) < (M : ℝ) ^ k := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  refine Real.sqrt_le_iff.mpr ⟨fupNorm_nonneg _, ?_⟩
  rw [div_le_iff₀ hMk]
  exact_mod_cast h

/-- **Trivial lower bound, fractal form.** `N^{(δ - 1)/2} ≤ r_k` with `N = M^k` and
`δ = log |A| / log M`. -/
theorem rpow_le_fupNorm {M : ℕ} {A : Finset ℕ} (hM : 2 ≤ M) (hA : ∀ a ∈ A, a < M)
    (hAne : A.Nonempty) (k : ℕ) :
    ((M : ℝ) ^ k) ^ ((Real.log A.card / Real.log M - 1) / 2) ≤ fupNorm M A k := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hlogM : Real.log M ≠ 0 := (Real.log_pos hM1).ne'
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hMk : (0 : ℝ) < (M : ℝ) ^ k := by positivity
  have hAk : (0 : ℝ) < (A.card : ℝ) ^ k := by positivity
  have heq : ((M : ℝ) ^ k) ^ ((Real.log A.card / Real.log M - 1) / 2) =
      Real.sqrt ((A.card : ℝ) ^ k / (M : ℝ) ^ k) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hMk, Real.rpow_def_of_pos (div_pos hAk hMk),
      Real.log_div hAk.ne' hMk.ne', Real.log_pow, Real.log_pow]
    congr 1
    field_simp
  rw [heq]
  exact sqrt_card_div_le_fupNorm (by omega) hA hAne k

end LowerBound

section Extremal

/-- **Single digit.** If `|A| = 1`, then `r_k = N^{-1/2}` with `N = M^k`: the trivial lower
bound is attained. -/
theorem fupNorm_card_eq_one {M : ℕ} {A : Finset ℕ} (hM : 1 ≤ M) (hA : ∀ a ∈ A, a < M)
    (hcard : A.card = 1) (k : ℕ) :
    fupNorm M A k = (Real.sqrt ((M : ℝ) ^ k))⁻¹ := by
  have hMk : (0 : ℝ) < (M : ℝ) ^ k := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hlow := sqrt_card_div_le_fupNorm hM hA hAne k
  simp only [hcard, Nat.cast_one, one_pow, one_div, Real.sqrt_inv] at hlow
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, cantorSet M A k = {x₀} :=
    card_eq_one.mp (by rw [card_cantorSet hA, hcard, one_pow])
  have hb : IsFUPBound M A k (Real.sqrt ((M : ℝ) ^ k))⁻¹ := by
    intro u
    have hc : (Real.sqrt ((M : ℝ) ^ k))⁻¹ ^ 2 * (M : ℝ) ^ k = 1 := by
      rw [inv_pow, Real.sq_sqrt hMk.le, inv_mul_cancel₀ hMk.ne']
    rw [hc, one_mul]
    simp [cantorDFT, hx₀, norm_ephase]
  exact le_antisymm (fupNorm_le (by positivity) hb) hlow

/-- The Cantor set of the full alphabet `{0, …, M - 1}` is the full interval `{0, …, M^k - 1}`. -/
theorem cantorSet_range (M k : ℕ) : cantorSet M (range M) k = range (M ^ k) := by
  have hA : ∀ a ∈ range M, a < M := fun a ha => mem_range.mp ha
  refine eq_of_subset_of_card_le (fun x hx => mem_range.mpr (lt_of_mem_cantorSet hA hx)) ?_
  rw [card_cantorSet hA, card_range, card_range]

/-- **Full alphabet.** If `A = {0, …, M - 1}`, then `r_k = 1`: there is no gain. -/
theorem fupNorm_range_eq_one {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : fupNorm M (range M) k = 1 := by
  have hA : ∀ a ∈ range M, a < M := fun a ha => mem_range.mp ha
  have hMk : (M : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show M ≠ 0 by omega))
  have hlow := sqrt_card_div_le_fupNorm hM hA ⟨0, mem_range.mpr hM⟩ k
  rw [card_range, div_self hMk, Real.sqrt_one] at hlow
  exact le_antisymm (fupNorm_le_one hA k) hlow

end Extremal

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
