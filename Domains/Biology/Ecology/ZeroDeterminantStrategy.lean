/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic
public import Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
public import Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Press–Dyson zero-determinant strategies

This module defines X's stage payoff vector `payoffX` and proves the remaining three theorems of
Press and Dyson (2012) on memory-one zero-determinant strategies in the iterated Prisoner's
Dilemma:

* `zeroDeterminant_linear_relation`: if `p̃ = α S_X + β S_Y + γ 1`, then every stationary
  distribution `v` satisfies `α (v · S_X) + β (v · S_Y) + γ = 0`.
* `exists_strategy_fixing_score`: for `T > R > P > S` and every `σ ∈ [P, R]`, there exists a
  nondegenerate feasible memory-one equalizer strategy fixing Y's long-run score to `σ`.
* `own_score_singular`: for `T > R > P > S`, any memory-one strategy satisfying `p̃ = α S_X + γ 1`
  has `α = 0` and `p = ![1, 1, 0, 0]`.

## References

* W. H. Press and F. J. Dyson, "Iterated Prisoner's Dilemma contains strategies that dominate any
  evolutionary opponent", Proc. Natl. Acad. Sci. USA 109 (2012) 10409–10413, eqs. (7)–(10).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

open Matrix Set

/-- X's stage payoffs `S_X = (R, S, T, P)` over `cc, cd, dc, dd`. -/
def payoffX (R S T P : ℝ) : Fin 4 → ℝ :=
  ![R, S, T, P]

private lemma stationary_dotProduct_pTilde {p q v : Fin 4 → ℝ}
    (hv : IsStationary (markovMatrix p q) v) :
    v ⬝ᵥ pTilde p = 0 := by
  have h0 : (v ᵥ* markovMatrix p q) 0 = v 0 := by rw [hv.1]
  have h1 : (v ᵥ* markovMatrix p q) 1 = v 1 := by rw [hv.1]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, markovMatrix] at h0 h1
  simp [dotProduct, Fin.sum_univ_four, pTilde]
  linear_combination h0 + h1

private lemma pdDet_zero_one (p : Fin 4 → ℝ) :
    pdDet p (fun _ => 0) 1 = -1 + p 1 - p 3 := by
  unfold pdDet
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, pTilde, qTilde]
  ring

/-- **Zero-determinant strategies** (Press and Dyson 2012, eq. (7)). Let `p` be a memory-one
strategy with `p̃ = α S_X + β S_Y + γ 1` for reals `α, β, γ` and payoffs `R, S, T, P`. Then for
every memory-one strategy `q` of Y and every stationary distribution `v` of `M(p, q)`, the long-run
scores `s_X = v · S_X`, `s_Y = v · S_Y` satisfy `α s_X + β s_Y + γ = 0`. No nondegeneracy assumption
`D(p, q, 1) ≠ 0` is needed: every stationary `v` satisfies `v · p̃ = 0`, since `p̃` is the sum of
the first two columns of `M(p, q) - I`.

Source: Press and Dyson (2012), "Zero-determinant strategies", eq. (7). -/
public theorem zeroDeterminant_linear_relation {R S T P α β γ : ℝ} {p : Fin 4 → ℝ}
    (hp : IsStrategy p)
    (hzd : pTilde p = fun i => α * payoffX R S T P i + β * payoffY R S T P i + γ)
    {q : Fin 4 → ℝ} (hq : IsStrategy q) {v : Fin 4 → ℝ}
    (hv : IsStationary (markovMatrix p q) v) :
    α * (v ⬝ᵥ payoffX R S T P) + β * (v ⬝ᵥ payoffY R S T P) + γ = 0 := by
  have _ := hp
  have _ := hq
  have hcoop := stationary_dotProduct_pTilde hv
  rw [hzd] at hcoop
  have hsum : v 0 + v 1 + v 2 + v 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hv.2.2
  simp [dotProduct, Fin.sum_univ_four] at hcoop ⊢
  linear_combination hcoop - γ * hsum

/-- **In the Prisoner's Dilemma X can fix any score `P ≤ σ ≤ R` of Y** (Press and Dyson 2012,
eqs. (8)–(9)). If `T > R > P > S`, then for every `σ` with `P ≤ σ ≤ R` there is a
memory-one strategy `p` that is an equalizer for `σ`:
`p₂ = (p₁ (T - P) - (1 + p₄)(T - R)) / (R - P)`, `p₃ = ((1 - p₁)(P - S) + p₄ (R - S)) / (R - P)`,
`(1 - p₁) + p₄ ≠ 0` and
`((1 - p₁) P + p₄ R) / ((1 - p₁) + p₄) = σ`; that is nondegenerate, in that some memory-one
strategy `q` has `D(p, q, 1) ≠ 0`; and such that for every memory-one strategy `q` and every
stationary distribution `v` of `M(p, q)`, `v · S_Y = σ`.

Source: Press and Dyson (2012), "X unilaterally sets Y's score", eqs. (8)–(9). -/
public theorem exists_strategy_fixing_score {R S T P : ℝ} (hTR : R < T) (hRP : P < R)
    (hPS : S < P) (σ : ℝ) (hσ : σ ∈ Icc P R) :
    ∃ p : Fin 4 → ℝ, IsStrategy p ∧
      p 1 = (p 0 * (T - P) - (1 + p 3) * (T - R)) / (R - P) ∧
      p 2 = ((1 - p 0) * (P - S) + p 3 * (R - S)) / (R - P) ∧
      (1 - p 0) + p 3 ≠ 0 ∧ ((1 - p 0) * P + p 3 * R) / ((1 - p 0) + p 3) = σ ∧
      (∃ q : Fin 4 → ℝ, IsStrategy q ∧ pdDet p q 1 ≠ 0) ∧
      ∀ q : Fin 4 → ℝ, IsStrategy q → ∀ v : Fin 4 → ℝ,
        IsStationary (markovMatrix p q) v → v ⬝ᵥ payoffY R S T P = σ := by
  let p : Fin 4 → ℝ :=
    ![1 - (R - σ) / (T - S), (σ - S) / (T - S), (σ - S) / (T - S), (σ - P) / (T - S)]
  have hTS : 0 < T - S := by linarith
  have hRP' : 0 < R - P := by linarith
  obtain ⟨hσP, hσR⟩ := hσ
  have hp0 : p 0 = 1 - (R - σ) / (T - S) := by simp [p]
  have hp1v : p 1 = (σ - S) / (T - S) := by simp [p]
  have hp2v : p 2 = (σ - S) / (T - S) := by simp [p]
  have hp3v : p 3 = (σ - P) / (T - S) := by simp [p]
  have hp : IsStrategy p := by
    intro i
    fin_cases i
    · change p 0 ∈ Icc 0 1
      rw [hp0]
      exact ⟨sub_nonneg.mpr ((div_le_one hTS).mpr (by linarith)),
        sub_le_self 1 (div_nonneg (by linarith) hTS.le)⟩
    · change p 1 ∈ Icc 0 1
      rw [hp1v]
      exact ⟨div_nonneg (by linarith) hTS.le, (div_le_one hTS).mpr (by linarith)⟩
    · change p 2 ∈ Icc 0 1
      rw [hp2v]
      exact ⟨div_nonneg (by linarith) hTS.le, (div_le_one hTS).mpr (by linarith)⟩
    · change p 3 ∈ Icc 0 1
      rw [hp3v]
      exact ⟨div_nonneg (by linarith) hTS.le, (div_le_one hTS).mpr (by linarith)⟩
  have hp1 : p 1 = (p 0 * (T - P) - (1 + p 3) * (T - R)) / (R - P) := by
    rw [hp0, hp1v, hp3v]
    field_simp [hTS.ne', hRP'.ne']
    ring
  have hp2 : p 2 = ((1 - p 0) * (P - S) + p 3 * (R - S)) / (R - P) := by
    rw [hp0, hp2v, hp3v]
    field_simp [hTS.ne', hRP'.ne']
    ring
  have hsum_p : (1 - p 0) + p 3 = (R - P) / (T - S) := by
    rw [hp0, hp3v]
    field_simp [hTS.ne']
    ring
  have hden : (1 - p 0) + p 3 ≠ 0 := by
    rw [hsum_p]
    exact (div_pos hRP' hTS).ne'
  have hval : ((1 - p 0) * P + p 3 * R) / ((1 - p 0) + p 3) = σ := by
    rw [hsum_p, hp0, hp3v]
    field_simp [hTS.ne', hRP'.ne']
    ring
  refine ⟨p, hp, hp1, hp2, hden, hval, ?_, ?_⟩
  · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hdet : pdDet p (fun _ => 0) 1 = -(T - P) / (T - S) := by
      rw [pdDet_zero_one, hp1v, hp3v]
      field_simp [hTS.ne']
      ring
    rw [hdet]
    exact div_ne_zero (by linarith) hTS.ne'
  · intro q hq v hv
    rw [equalizer_score hRP.ne' hp hp1 hp2 hden hq hv, hval]

/-- **X cannot fix her own score** (Press and Dyson 2012, eq. (10)). If `T > R > P > S` and a
memory-one strategy `p` satisfies `p̃ = α S_X + γ 1` for reals `α, γ`, then `α = 0` and `p` is
the singular strategy `(1, 1, 0, 0)`.

Source: Press and Dyson (2012), "X tries to set her own score", eq. (10). -/
public theorem own_score_singular {R S T P α γ : ℝ} (hTR : R < T) (hRP : P < R)
    (hPS : S < P) {p : Fin 4 → ℝ} (hp : IsStrategy p)
    (hzd : pTilde p = fun i => α * payoffX R S T P i + γ) :
    α = 0 ∧ p = ![1, 1, 0, 0] := by
  have h0 : -1 + p 0 = α * R + γ := by simpa [pTilde, payoffX] using congrFun hzd 0
  have h1 : -1 + p 1 = α * S + γ := by simpa [pTilde, payoffX] using congrFun hzd 1
  have h2 : p 2 = α * T + γ := by simpa [pTilde, payoffX] using congrFun hzd 2
  have h3 : p 3 = α * P + γ := by simpa [pTilde, payoffX] using congrFun hzd 3
  have hp0 : p 0 ≤ 1 := (hp 0).2
  have hp1 : p 1 ≤ 1 := (hp 1).2
  have hp2 : 0 ≤ p 2 := (hp 2).1
  have hp3 : 0 ≤ p 3 := (hp 3).1
  have hα_le : α ≤ 0 :=
    nonpos_of_mul_nonpos_left (b := R - P) (by linarith) (by linarith)
  have hα_ge : 0 ≤ α :=
    nonneg_of_mul_nonneg_left (b := T - S) (by linarith) (by linarith)
  have hα : α = 0 := le_antisymm hα_le hα_ge
  simp only [hα, zero_mul, zero_add] at h0 h1 h2 h3
  have hγ : γ = 0 := by linarith
  refine ⟨hα, ?_⟩
  ext i
  fin_cases i <;> simp <;> linarith

end WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
