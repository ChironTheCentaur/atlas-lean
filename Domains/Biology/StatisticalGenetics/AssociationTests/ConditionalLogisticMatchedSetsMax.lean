/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional MLE for 1:1 matched case-control sets

Proves `pairedConditionalLogLik_max` (Breslow and Day 1980, p. 250): for `n₁₀ > 0` and `n₀₁ > 0`
discordant 1:1 matched pairs, the conditional log-likelihood
`n₁₀ log (e^β / (1 + e^β)) + n₀₁ log (1 / (1 + e^β))` attains its unique global maximum at
`β = log (n₁₀ / n₀₁)`.

The proof is purely algebraic via Gibbs' inequality (`Real.log_le_sub_one_of_pos` and
`Real.log_lt_sub_one_of_pos`).
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.ConditionalLogisticMatchedSetsWanted

/-- **Conditional log-likelihood of independent 1:1 pairs.** For `n₁₀` pairs with the case
exposed and the control unexposed and `n₀₁` pairs with the reverse, the binary-exposure conditional
log-likelihood `n₁₀ log (e^β / (1 + e^β)) + n₀₁ log (1 / (1 + e^β))`. Each pair contributes the log
of its conditional probability given one case in the pair, and the sum is the joint conditional
log-likelihood when the pairs are independent of one another. The denominators `1 + e^β` are
always positive, so no division by zero occurs. -/
noncomputable def pairedConditionalLogLik (n₁₀ n₀₁ : ℕ) (β : ℝ) : ℝ :=
  n₁₀ * Real.log (Real.exp β / (1 + Real.exp β)) + n₀₁ * Real.log (1 / (1 + Real.exp β))

/-- **Conditional MLE for 1:1 matching** (Breslow and Day 1980, p. 250). For `n₁₀ > 0` discordant
pairs with the case exposed and `n₀₁ > 0` with the control exposed, the conditional
log-likelihood is maximized exactly at `β = log (n₁₀ / n₀₁)`, that is `ψ = e^β = n₁₀ / n₀₁`: its
value there is at least its value at every `β`, with equality only at that point.

Source: Breslow and Day (1980), p. 250. -/
public theorem pairedConditionalLogLik_max {n₁₀ n₀₁ : ℕ} (h₁₀ : 0 < n₁₀) (h₀₁ : 0 < n₀₁)
    (β : ℝ) :
    pairedConditionalLogLik n₁₀ n₀₁ β ≤
        pairedConditionalLogLik n₁₀ n₀₁ (Real.log (n₁₀ / n₀₁)) ∧
      (pairedConditionalLogLik n₁₀ n₀₁ β =
          pairedConditionalLogLik n₁₀ n₀₁ (Real.log (n₁₀ / n₀₁)) ↔
        β = Real.log (n₁₀ / n₀₁)) := by
  set a : ℝ := (n₁₀ : ℝ)
  set b : ℝ := (n₀₁ : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr h₁₀
  have hb : 0 < b := Nat.cast_pos.mpr h₀₁
  have hab : 0 < a + b := by linarith
  set β₀ : ℝ := Real.log (a / b)
  set eβ : ℝ := Real.exp β
  have heβ : 0 < eβ := Real.exp_pos β
  have hd : 0 < 1 + eβ := by linarith
  set p : ℝ := eβ / (1 + eβ)
  set q : ℝ := a / (a + b)
  have hp : 0 < p := div_pos heβ hd
  have hp1 : 1 - p = 1 / (1 + eβ) := by
    dsimp [p]
    field_simp [hd.ne']
    ring
  have hp1_pos : 0 < 1 - p := by rw [hp1]; exact div_pos one_pos hd
  have hq : 0 < q := div_pos ha hab
  have hq1 : 1 - q = b / (a + b) := by
    dsimp [q]
    field_simp [hab.ne']
    ring
  have hq1_pos : 0 < 1 - q := by rw [hq1]; exact div_pos hb hab
  have heβ₀ : Real.exp β₀ = a / b := Real.exp_log (div_pos ha hb)
  have hval_β : pairedConditionalLogLik n₁₀ n₀₁ β = a * Real.log p + b * Real.log (1 - p) := by
    simp only [pairedConditionalLogLik, a, b, p, hp1, eβ]
  have hval_β₀ : pairedConditionalLogLik n₁₀ n₀₁ β₀ = a * Real.log q + b * Real.log (1 - q) := by
    simp only [pairedConditionalLogLik, a, b, heβ₀]
    have h1 : (a / b) / (1 + a / b) = q := by
      dsimp [q]
      field_simp [hb.ne', hab.ne', (by positivity : 0 < 1 + a / b).ne']
      ring
    have h2 : 1 / (1 + a / b) = 1 - q := by
      rw [hq1]
      field_simp [hb.ne', hab.ne', (by positivity : 0 < 1 + a / b).ne']
      ring
    rw [h1, h2]
  have hdiff : pairedConditionalLogLik n₁₀ n₀₁ β - pairedConditionalLogLik n₁₀ n₀₁ β₀ =
      a * Real.log (p / q) + b * Real.log ((1 - p) / (1 - q)) := by
    rw [hval_β, hval_β₀, Real.log_div hp.ne' hq.ne', Real.log_div hp1_pos.ne' hq1_pos.ne']
    ring
  have hsum_zero : a * (p / q - 1) + b * ((1 - p) / (1 - q) - 1) = 0 := by
    rw [hq1]
    dsimp [q]
    field_simp [ha.ne', hb.ne', hab.ne']
    ring
  have hle1 : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have hle2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp1_pos hq1_pos)
  refine ⟨?_, ⟨?_, fun h => by rw [h]⟩⟩
  · have h1 := mul_le_mul_of_nonneg_left hle1 ha.le
    have h2 := mul_le_mul_of_nonneg_left hle2 hb.le
    linarith
  · intro heq
    by_contra hne
    have hpq_ne : p ≠ q := by
      intro hpq
      have h1 : eβ / (1 + eβ) = a / (a + b) := hpq
      have h2 : eβ = a / b := by
        field_simp [hd.ne', hab.ne', hb.ne'] at h1 ⊢
        linarith
      exact hne (Real.exp_injective (h2.trans heβ₀.symm))
    have hdiv_ne : p / q ≠ 1 := by
      intro h1
      exact hpq_ne ((div_eq_one_iff_eq hq.ne').mp h1)
    have hlt1 : Real.log (p / q) < p / q - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hp hq) hdiv_ne
    have h1 := mul_lt_mul_of_pos_left hlt1 ha
    have h2 := mul_le_mul_of_nonneg_left hle2 hb.le
    linarith

end WantedExt.Biology.StatisticalGenetics.ConditionalLogisticMatchedSetsWanted
