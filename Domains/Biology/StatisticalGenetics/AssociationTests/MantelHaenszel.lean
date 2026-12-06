/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Mantel–Haenszel summary chi-square and summary odds ratio

For `K` strata, stratum `k` is a 2 × 2 table with cells `A_k, B_k` (exposed, unexposed cases),
`C_k, D_k` (exposed, unexposed controls), margins `N₁ = A + B`, `N₂ = C + D`, `M₁ = A + C`,
`M₂ = B + D` and total `T`.

## Main statements

* `sub_expectedCount`: `A - E(A) = (A D - B C) / T`.
* `correctedChiSquare_eq`: single-table continuity-corrected chi-square identity.
* `summaryOddsRatio_eq_weighted`: `R` is a weighted average of stratum odds ratios with weights
  `B_k C_k / T_k`.
* `summaryOddsRatio_eq_of_common`: `R = ψ` when all strata share a common odds ratio `ψ`.
* `summaryOddsRatio_eq_one_iff`: `R = 1` iff `∑ A_k = ∑ E(A_k)`.
* `summaryChiSquare_eq_zero_iff`: uncorrected summary chi-square vanishes iff `R = 1`.

## References

* N. Mantel and W. Haenszel, "Statistical aspects of the analysis of data from retrospective
  studies of disease", J. Natl. Cancer Inst. 22 (1959) 719–748, pp. 734–736.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted

/-- The fixed-margin null expectation `E(A) = N₁ M₁ / T = (A + B)(A + C) / (A + B + C + D)` of the
exposed-case count of a 2 × 2 table. It is meaningful when the total `T` is positive; if `T = 0`,
Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def expectedCount (A B C D : ℝ) : ℝ :=
  (A + B) * (A + C) / (A + B + C + D)

/-- The fixed-margin null variance `V(A) = N₁ N₂ M₁ M₂ / (T² (T - 1))` of the exposed-case count of
a 2 × 2 table. It is meaningful when `T > 1`; if `T = 0` or `T = 1`, Lean's convention `x / 0 = 0`
makes the value `0`. -/
noncomputable def countVariance (A B C D : ℝ) : ℝ :=
  (A + B) * (C + D) * (A + C) * (B + D) /
    ((A + B + C + D) ^ 2 * (A + B + C + D - 1))

/-- The Mantel–Haenszel summary odds ratio `R = ∑_k (A_k D_k / T_k) / ∑_k (B_k C_k / T_k)`, a
cross-product estimator of a common odds ratio (not a risk ratio: for one table with
`(A, B, C, D) = (4, 2, 1, 3)` it is `6`, while the risk ratio is `2`). It is meaningful when every
total `T_k` and the denominator `∑_k B_k C_k / T_k` are positive; a zero denominator gives `0` by
Lean's convention `x / 0 = 0`. -/
noncomputable def summaryOddsRatio {K : ℕ} (A B C D : Fin K → ℝ) : ℝ :=
  (∑ k, A k * D k / (A k + B k + C k + D k)) / ∑ k, B k * C k / (A k + B k + C k + D k)

/-- The Mantel–Haenszel summary chi-square `(∑_k A_k - ∑_k E(A_k))² / ∑_k V(A_k)`, without the
continuity correction. It is meaningful when `∑_k V(A_k) > 0`; if that sum is `0`, Lean's convention
`x / 0 = 0` makes the value `0`. -/
noncomputable def summaryChiSquare {K : ℕ} (A B C D : Fin K → ℝ) : ℝ :=
  (∑ k, A k - ∑ k, expectedCount (A k) (B k) (C k) (D k)) ^ 2 /
    ∑ k, countVariance (A k) (B k) (C k) (D k)

/-- **Observed minus expected** (Mantel and Haenszel 1959, pp. 734 and 736). For a 2 × 2 table
with real cells `A, B, C, D` and positive total `T = A + B + C + D`,
`A - (A + B)(A + C) / T = (A D - B C) / T`.

Source: Mantel and Haenszel (1959), p. 736. -/
public theorem sub_expectedCount {A B C D : ℝ} (hT : 0 < A + B + C + D) :
    A - expectedCount A B C D = (A * D - B * C) / (A + B + C + D) := by
  rw [expectedCount, eq_div_iff hT.ne', sub_mul, div_mul_cancel₀ _ hT.ne']
  ring

/-- **Single-table corrected chi-square** (Mantel and Haenszel 1959, p. 734). For a 2 × 2 table
with real cells `A, B, C, D`, positive margins `A + B`, `C + D`, `A + C`, `B + D` and total
`T = A + B + C + D > 1`,
`(|A - E(A)| - 1/2)² / V(A) = (|A D - B C| - T/2)² (T - 1) / ((A + B)(C + D)(A + C)(B + D))`.

Source: Mantel and Haenszel (1959), p. 734. -/
public theorem correctedChiSquare_eq {A B C D : ℝ} (hN₁ : 0 < A + B) (hN₂ : 0 < C + D)
    (hM₁ : 0 < A + C) (hM₂ : 0 < B + D) (hT : 1 < A + B + C + D) :
    (|A - expectedCount A B C D| - 1 / 2) ^ 2 / countVariance A B C D =
      (|A * D - B * C| - (A + B + C + D) / 2) ^ 2 * (A + B + C + D - 1) /
        ((A + B) * (C + D) * (A + C) * (B + D)) := by
  have hT0 : 0 < A + B + C + D := by linarith
  have hT1 : 0 < A + B + C + D - 1 := by linarith
  rw [sub_expectedCount hT0, abs_div, abs_of_pos hT0]
  unfold countVariance
  field_simp [hN₁.ne', hN₂.ne', hM₁.ne', hM₂.ne', hT0.ne', hT1.ne']

/-- **`R` is a weighted average of stratum odds ratios** (Mantel and Haenszel 1959, p. 736). For
`K ≥ 1` strata with real cells, positive totals `T_k` and `B_k C_k > 0` for every `k`, `R` equals
`∑_k w_k (A_k D_k / (B_k C_k)) / ∑_k w_k` with weights `w_k = B_k C_k / T_k`.

Source: Mantel and Haenszel (1959), p. 736. -/
public theorem summaryOddsRatio_eq_weighted {K : ℕ} (hK : 0 < K) (A B C D : Fin K → ℝ)
    (hT : ∀ k, 0 < A k + B k + C k + D k) (hBC : ∀ k, 0 < B k * C k) :
    summaryOddsRatio A B C D =
      (∑ k, B k * C k / (A k + B k + C k + D k) * (A k * D k / (B k * C k))) /
        ∑ k, B k * C k / (A k + B k + C k + D k) := by
  have _ := hK
  unfold summaryOddsRatio
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hTk := (hT k).ne'
  have ⟨hB, hC⟩ := mul_ne_zero_iff.mp (hBC k).ne'
  field_simp [hTk, hB, hC]

/-- **`R` recovers a common odds ratio** (Mantel and Haenszel 1959, p. 736). For `K` strata with
real cells and positive totals `T_k`, if every stratum has `A_k D_k = ψ B_k C_k` for one `ψ` and
`∑_k B_k C_k / T_k > 0`, then `R = ψ`.

Source: Mantel and Haenszel (1959), p. 736. -/
public theorem summaryOddsRatio_eq_of_common {K : ℕ} (A B C D : Fin K → ℝ) (ψ : ℝ)
    (hT : ∀ k, 0 < A k + B k + C k + D k) (hψ : ∀ k, A k * D k = ψ * (B k * C k))
    (hpos : 0 < ∑ k, B k * C k / (A k + B k + C k + D k)) :
    summaryOddsRatio A B C D = ψ := by
  have _ := hT
  unfold summaryOddsRatio
  have hnum : ∑ k, A k * D k / (A k + B k + C k + D k) =
      ψ * ∑ k, B k * C k / (A k + B k + C k + D k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hψ k, mul_div_assoc]
  rw [hnum, mul_div_cancel_right₀ _ hpos.ne']

/-- **`R = 1` exactly when observed equals expected** (Mantel and Haenszel 1959, p. 736). For `K`
strata with real cells, positive totals `T_k` and `∑_k B_k C_k / T_k > 0`, `R = 1` if and only
if `∑_k A_k = ∑_k E(A_k)`.

Source: Mantel and Haenszel (1959), p. 736. -/
public theorem summaryOddsRatio_eq_one_iff {K : ℕ} (A B C D : Fin K → ℝ)
    (hT : ∀ k, 0 < A k + B k + C k + D k)
    (hpos : 0 < ∑ k, B k * C k / (A k + B k + C k + D k)) :
    summaryOddsRatio A B C D = 1 ↔
      ∑ k, A k = ∑ k, expectedCount (A k) (B k) (C k) (D k) := by
  -- By `sub_expectedCount`, `∑ A - ∑ E(A) = ∑ A D / T - ∑ B C / T`.
  have hdiff : ∑ k, A k - ∑ k, expectedCount (A k) (B k) (C k) (D k) =
      ∑ k, A k * D k / (A k + B k + C k + D k) -
        ∑ k, B k * C k / (A k + B k + C k + D k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [sub_expectedCount (hT k), sub_div]
  rw [summaryOddsRatio, div_eq_one_iff_eq hpos.ne', ← sub_eq_zero, ← hdiff, sub_eq_zero]

/-- **The summary chi-square vanishes exactly when `R = 1`** (Mantel and Haenszel 1959,
pp. 735–736). For `K` strata with real cells, positive totals `T_k`, `∑_k B_k C_k / T_k > 0` and
`∑_k V(A_k) > 0`, the uncorrected summary chi-square is `0` if and only if `R = 1`.

Source: Mantel and Haenszel (1959), pp. 735–736. -/
public theorem summaryChiSquare_eq_zero_iff {K : ℕ} (A B C D : Fin K → ℝ)
    (hT : ∀ k, 0 < A k + B k + C k + D k)
    (hpos : 0 < ∑ k, B k * C k / (A k + B k + C k + D k))
    (hV : 0 < ∑ k, countVariance (A k) (B k) (C k) (D k)) :
    summaryChiSquare A B C D = 0 ↔ summaryOddsRatio A B C D = 1 := by
  rw [summaryChiSquare, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero,
    or_iff_left hV.ne', summaryOddsRatio_eq_one_iff A B C D hT hpos]

end WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted
