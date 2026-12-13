/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:
`lean/ComparatorChallenges/HadamardCubeFiber.lean` in OpenAI's `openai/math` repository,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The pinned source file records no separate copyright notice or author list.
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Matrix

private lemma row_orthog_of_conjTranspose_mul {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : A.conjTranspose * A = (6 : ℂ) • 1) {i j : Fin 6} (hij : i ≠ j) :
    ∑ k : Fin 6, A i k * star (A j k) = 0 := by
  have h6 : (6 : ℂ) ≠ 0 := by norm_num
  have hleft : ((6 : ℂ)⁻¹ • A.conjTranspose) * A = 1 := by
    rw [Matrix.smul_mul, hA, smul_smul, inv_mul_cancel₀ h6, one_smul]
  have hright : A * ((6 : ℂ)⁻¹ • A.conjTranspose) = 1 := mul_eq_one_comm.mp hleft
  rw [Matrix.mul_smul] at hright
  have hAA : A * A.conjTranspose = (6 : ℂ) • 1 := by
    calc A * A.conjTranspose
        = (6 : ℂ) • ((6 : ℂ)⁻¹ • (A * A.conjTranspose)) := by
            rw [smul_smul, mul_inv_cancel₀ h6, one_smul]
      _ = (6 : ℂ) • 1 := by rw [hright]
  have hij_eq := congr_fun (congr_fun hAA i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_ne hij, smul_zero] at hij_eq
  exact hij_eq

open Classical in
/-- **Cube-fiber cancellation for order-six complex Hadamard matrices.** Suppose a complex
$6\times6$ matrix $H$ and its entrywise square both have unit-modulus entries and satisfy
$A^*A=6I$. Fix two distinct rows $i,j$ and set $r_k=H_{ik}\overline{H_{jk}}$.
If $a,b$ are distinct complex numbers and every $r_k^3$ equals either $a$ or $b$, then
$\sum_{k:r_k^3=a}r_k=0$. Neither fiber is required to be nonempty.

Source: OpenAI, [Hadamard cube-fiber comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HadamardCubeFiber.lean#L9-L34).
-/
public theorem sum_rowRatio_eq_zero_of_two_cube_values
    {H : Matrix (Fin 6) (Fin 6) ℂ}
    (hH : (∀ i k, ‖H i k‖ = 1) ∧ H.conjTranspose * H = (6 : ℂ) • 1)
    (hSq : let S : Matrix (Fin 6) (Fin 6) ℂ := fun i k => H i k ^ 2
           (∀ i k, ‖S i k‖ = 1) ∧ S.conjTranspose * S = (6 : ℂ) • 1)
    {i j : Fin 6} (hij : i ≠ j) (a b : ℂ) (hab : a ≠ b) :
    let r := fun k : Fin 6 => H i k * star (H j k)
    (∀ k, r k ^ 3 = a ∨ r k ^ 3 = b) →
      ∑ k ∈ Finset.univ.filter (fun k => r k ^ 3 = a), r k = 0 := by
  intro r hcube
  have hsum1 : ∑ k : Fin 6, r k = 0 := row_orthog_of_conjTranspose_mul hH.2 hij
  have hsum2 : ∑ k : Fin 6, r k ^ 2 = 0 := by
    have hsq := row_orthog_of_conjTranspose_mul hSq.2 hij
    refine (Finset.sum_congr rfl fun k _ => ?_).trans hsq
    dsimp only [r]
    rw [mul_pow, star_pow]
  have hunit : ∀ k : Fin 6, r k * star (r k) = 1 := fun k => by
    have hnorm : ‖r k‖ = 1 := by
      dsimp only [r]
      rw [Complex.norm_mul, Complex.star_def, Complex.norm_conj, hH.1 i k, hH.1 j k, mul_one]
    have hmul : r k * star (r k) = ((‖r k‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.mul_conj (r k)
    rw [hmul, hnorm]
    norm_num
  have hsq_eq : ∀ k : Fin 6, r k ^ 2 = r k ^ 3 * star (r k) := fun k => by
    calc r k ^ 2 = r k ^ 2 * (r k * star (r k)) := by rw [hunit k, mul_one]
      _ = r k ^ 3 * star (r k) := by ring
  let A : Finset (Fin 6) := Finset.univ.filter (fun k => r k ^ 3 = a)
  have hcompl : ∑ k ∈ Aᶜ, r k = -∑ k ∈ A, r k := by
    have hsplit : ∑ k ∈ A, r k + ∑ k ∈ Aᶜ, r k = 0 := by
      rw [Finset.sum_add_sum_compl, hsum1]
    exact eq_neg_of_add_eq_zero_right hsplit
  have hA_sum : ∑ k ∈ A, r k ^ 2 = a * star (∑ k ∈ A, r k) := by
    calc ∑ k ∈ A, r k ^ 2
        = ∑ k ∈ A, a * star (r k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hka : r k ^ 3 = a := (Finset.mem_filter.mp hk).2
            rw [hsq_eq k, hka]
      _ = a * ∑ k ∈ A, star (r k) := by rw [Finset.mul_sum]
      _ = a * star (∑ k ∈ A, r k) := by rw [star_sum]
  have hAc_sum : ∑ k ∈ Aᶜ, r k ^ 2 = b * star (∑ k ∈ Aᶜ, r k) := by
    calc ∑ k ∈ Aᶜ, r k ^ 2
        = ∑ k ∈ Aᶜ, b * star (r k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hna : r k ^ 3 ≠ a := by
              intro hka
              exact (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hka⟩)
            have hkb : r k ^ 3 = b := (hcube k).resolve_left hna
            rw [hsq_eq k, hkb]
      _ = b * ∑ k ∈ Aᶜ, star (r k) := by rw [Finset.mul_sum]
      _ = b * star (∑ k ∈ Aᶜ, r k) := by rw [star_sum]
  have hcomb : (a - b) * star (∑ k ∈ A, r k) = 0 := by
    have hsplit : ∑ k ∈ A, r k ^ 2 + ∑ k ∈ Aᶜ, r k ^ 2 = 0 := by
      rw [Finset.sum_add_sum_compl, hsum2]
    rw [hA_sum, hAc_sum, hcompl, star_neg] at hsplit
    rw [← hsplit]
    ring
  have hstar : star (∑ k ∈ A, r k) = 0 :=
    (mul_eq_zero.mp hcomb).resolve_left (sub_ne_zero.mpr hab)
  exact star_eq_zero.mp hstar

end Matrix
