/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.SparseRecoveryRIP

open Finset Matrix MathlibExt.Analysis.Approximation.SparseRestrictedIsometry
  MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted

namespace MathlibExtTest.Analysis.Approximation.SparseRecoveryRIP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m s : ℕ} {Φ : Matrix (Fin m) ι ℝ}
  {δ : ℝ} (hs : 1 ≤ s) (hΦ : HasRIP Φ (2 * s) δ) (hδ : δ < √2 - 1)
  {x xhat : ι → ℝ} (hfeas : Φ *ᵥ xhat = Φ *ᵥ x)
  (hmin : ∀ w : ι → ℝ, Φ *ᵥ w = Φ *ᵥ x → ∑ j, |xhat j| ≤ ∑ j, |w j|)
  {S : Finset ι} (hS : #S ≤ s)

-- A single omitted coefficient controls the whole recovery error.
example {k : ι} (hk : k ∉ S) (hx : ∀ j ∉ S, j ≠ k → x j = 0) :
    ∑ j, |xhat j - x j| ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) * |x k| := by
  have htail : ∑ j ∈ Sᶜ, |x j| = |x k| :=
    sum_eq_single_of_mem k (mem_compl.mpr hk) fun j hj hjk => by
      simp [hx j (mem_compl.mp hj) hjk]
  simpa only [htail] using sum_abs_sub_le_of_hasRIP hs hΦ hδ hfeas hmin hS

-- If the tail vanishes, every coordinate of the minimizer agrees with the signal.
example (hx : ∀ j ∉ S, x j = 0) : xhat = x := by
  have htail : ∑ j ∈ Sᶜ, |x j| = 0 :=
    sum_eq_zero fun j hj => by simp [hx j (mem_compl.mp hj)]
  have hbound := sum_abs_sub_le_of_hasRIP hs hΦ hδ hfeas hmin hS
  rw [htail, mul_zero] at hbound
  have hzero := hbound.antisymm (sum_nonneg fun j _ => abs_nonneg (xhat j - x j))
  funext j
  have := (sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (xhat k - x k))).mp hzero j (mem_univ j)
  exact sub_eq_zero.mp (abs_eq_zero.mp this)

-- The noiseless `ℓ₂` bound: if the tail vanishes, the minimizer is the signal.
example (hx : ∀ j ∉ S, x j = 0) : ∑ j, (xhat j - x j) ^ 2 = 0 := by
  have htail : ∑ j ∈ Sᶜ, |x j| = 0 :=
    sum_eq_zero fun j hj => by simp [hx j (mem_compl.mp hj)]
  have hbound := sqrt_sum_sq_sub_le_of_hasRIP hs hΦ hδ hfeas hmin hS
  rw [htail, mul_zero] at hbound
  have h0 := le_antisymm hbound (Real.sqrt_nonneg _)
  exact (Real.sqrt_eq_zero (sum_nonneg fun j _ => sq_nonneg _)).mp h0

-- The noisy bound for an exact isometry on `2 s`-sparse vectors (`δ = 0`): `C₀ = 2`, `C₁ = 4`.
example (hΦ0 : HasRIP Φ (2 * s) 0) {y z : Fin m → ℝ} (hy : y = Φ *ᵥ x + z) {ε : ℝ}
    (hz : √(∑ i, z i ^ 2) ≤ ε) (hfeas : √(∑ i, (y - Φ *ᵥ xhat) i ^ 2) ≤ ε)
    (hmin : ∀ w : ι → ℝ, √(∑ i, (y - Φ *ᵥ w) i ^ 2) ≤ ε → ∑ j, |xhat j| ≤ ∑ j, |w j|) :
    √(∑ j, (xhat j - x j) ^ 2) ≤ 2 / √s * ∑ j ∈ Sᶜ, |x j| + 4 * ε := by
  have h := sqrt_sum_sq_sub_le_of_hasRIP_of_noisy hs hΦ0
    (by norm_num [Real.lt_sqrt]) hy hz hfeas hmin hS
  norm_num at h
  linarith

-- The noisy bound with exact measurements (`z = 0`, `ε = 0`) is the noiseless one.
example : √(∑ j, (xhat j - x j) ^ 2) ≤
    2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) / √s * ∑ j ∈ Sᶜ, |x j| := by
  have hz : ∀ w : ι → ℝ, √(∑ i, (Φ *ᵥ x - Φ *ᵥ w) i ^ 2) ≤ 0 → Φ *ᵥ w = Φ *ᵥ x := by
    intro w hw
    have h0 := (Real.sqrt_eq_zero (sum_nonneg fun i _ => sq_nonneg _)).mp
      (le_antisymm hw (Real.sqrt_nonneg _))
    funext i
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h0 i (mem_univ i)
    rw [Pi.sub_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at this
    exact this.symm
  have h := sqrt_sum_sq_sub_le_of_hasRIP_of_noisy hs hΦ hδ (y := Φ *ᵥ x) (z := 0) (ε := 0)
    (by rw [add_zero]) (by simp) (by rw [hfeas, sub_self]; simp)
    (fun w hw => hmin w (hz w hw)) hS
  simpa using h

end MathlibExtTest.Analysis.Approximation.SparseRecoveryRIP
