/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
This module moves the statement from
`WantedExt/Analysis/TuranPowerSumLowerBoundErdosProblem519Wanted.lean` and supplies a proof.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Turán's power sum problem (Erdős Problem 519)

For complex `z₀, …, zₙ` with `z₀ = 1`, some `1 ≤ k ≤ n + 1` has `|∑ᵢ zᵢ ^ k| > 1 / 6`
(`exists_one_sixth_lt_norm_powerSum`), so `powerSumMaxBoundedBelow` holds.

## Proof

Let `a_j = (-1) ^ j e_j(z)` be the coefficients of `∏ᵢ (1 - zᵢ X)`, `p_k = ∑ᵢ zᵢ ^ k`, and
`Z_m = a_0 + ⋯ + a_m`. Newton's identities give, for every `m`,
`m Z_m = ∑_{j < m} Z_j - ∑_{j < m} p_{m-j} Z_j` (`partialSum_rec`), with `Z_0 = 1`, and
`Z_{n+1} = ∏ᵢ (1 - zᵢ) = 0` because `z₀ = 1` (`partialSum_card`).

Suppose every `|p_k| ≤ 1 / 6` for `1 ≤ k ≤ n + 1`. With `S_n = ∑_{j < n} Z_j` and
`T_n = ∑_{j < n} |Z_j|`, the error term `F_n = ∑_{j < n} p_{n-j} Z_j` has `|F_n| ≤ T_n / 6`, and
`n Z_n = S_n - F_n`. An induction on `n` shows `T_n ≤ 2 |S_n|`
(`sum_norm_le_two_mul_norm_sum`): it uses `n T_{n+1} ≤ n T_n + |S_n| + T_n / 6` and
`n |S_{n+1}| ≥ (n + 1) |S_n| - T_n / 6`, and closes exactly because `6 · (1 / 6) ≤ 1`. At
`n = N = n + 1`, `T_N ≥ |Z_0| = 1` forces `S_N ≠ 0`, and `|N Z_N| ≥ |S_N| - T_N / 6 ≥ 2 |S_N| / 3`,
so `Z_N ≠ 0` (`ne_zero_of_rec`), a contradiction.
-/

@[expose] public section

open Finset

namespace MathlibExt.Analysis.TuranPowerSumLowerBoundErdosProblem519Wanted

/-! ### The averaging step -/

/-- The averaging step behind the constant `1 / 6`. Let `Z 0 = 1` and
`m * Z m = ∑_{j < m} Z j - ∑_{j < m} s (m - j) * Z j` for `1 ≤ m ≤ N`, where `‖s k‖ ≤ 1 / 6`
for `1 ≤ k ≤ N`. Then `∑_{j < n} ‖Z j‖ ≤ 2 ‖∑_{j < n} Z j‖` for `1 ≤ n ≤ N + 1`. -/
theorem sum_norm_le_two_mul_norm_sum (N : ℕ) (Z s : ℕ → ℂ) (hZ0 : Z 0 = 1)
    (hs : ∀ k, 1 ≤ k → k ≤ N → ‖s k‖ ≤ 1 / 6)
    (hrec : ∀ m, 1 ≤ m → m ≤ N →
      (m : ℂ) * Z m = ∑ j ∈ range m, Z j - ∑ j ∈ range m, s (m - j) * Z j) :
    ∀ n, 1 ≤ n → n ≤ N + 1 → ∑ j ∈ range n, ‖Z j‖ ≤ 2 * ‖∑ j ∈ range n, Z j‖ := by
  intro n hn1 hnN
  induction n, hn1 using Nat.le_induction with
  | base => simp [hZ0]
  | succ n hn ih =>
    have hnN' : n ≤ N := by omega
    have ih := ih (by omega)
    set S := ∑ j ∈ range n, Z j with hS
    set T := ∑ j ∈ range n, ‖Z j‖ with hT
    set F := ∑ j ∈ range n, s (n - j) * Z j with hF
    have hFT : ‖F‖ ≤ T / 6 := by
      calc ‖F‖ ≤ ∑ j ∈ range n, ‖s (n - j) * Z j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ range n, (1 / 6) * ‖Z j‖ := by
          refine sum_le_sum fun j hj => ?_
          rw [norm_mul]
          have hj := mem_range.mp hj
          exact mul_le_mul_of_nonneg_right (hs _ (by omega) (by omega)) (norm_nonneg _)
        _ = T / 6 := by rw [← mul_sum]; ring
    have hZn : (n : ℂ) * Z n = S - F := hrec n hn (by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hT0 : 0 ≤ T := sum_nonneg fun _ _ => norm_nonneg _
    -- `n * ‖Z n‖ ≤ ‖S‖ + T / 6`
    have h1 : (n : ℝ) * ‖Z n‖ ≤ ‖S‖ + T / 6 := by
      have : ‖(n : ℂ) * Z n‖ = n * ‖Z n‖ := by simp
      rw [← this, hZn]
      exact (norm_sub_le _ _).trans (by linarith)
    -- `n * ‖S + Z n‖ ≥ (n + 1) ‖S‖ - T / 6`
    have h2 : ((n : ℝ) + 1) * ‖S‖ - T / 6 ≤ n * ‖S + Z n‖ := by
      have e : (n : ℂ) * (S + Z n) = ((n : ℂ) + 1) * S - F := by rw [mul_add, hZn]; ring
      have : ‖(n : ℂ) * (S + Z n)‖ = n * ‖S + Z n‖ := by simp
      rw [← this, e]
      have h3 : ‖((n : ℂ) + 1) * S‖ = ((n : ℝ) + 1) * ‖S‖ := by
        rw [norm_mul]; congr 1; exact_mod_cast Complex.norm_natCast (n + 1)
      have := norm_sub_norm_le (((n : ℂ) + 1) * S) F
      linarith
    rw [sum_range_succ, sum_range_succ]
    have key : (n : ℝ) * (T + ‖Z n‖) ≤ (n : ℝ) * (2 * ‖S + Z n‖) := by nlinarith
    exact le_of_mul_le_mul_left key hnpos

/-- With the hypotheses of `sum_norm_le_two_mul_norm_sum` and `1 ≤ N`, `Z N ≠ 0`. -/
theorem ne_zero_of_rec (N : ℕ) (hN : 1 ≤ N) (Z s : ℕ → ℂ) (hZ0 : Z 0 = 1)
    (hs : ∀ k, 1 ≤ k → k ≤ N → ‖s k‖ ≤ 1 / 6)
    (hrec : ∀ m, 1 ≤ m → m ≤ N →
      (m : ℂ) * Z m = ∑ j ∈ range m, Z j - ∑ j ∈ range m, s (m - j) * Z j) :
    Z N ≠ 0 := by
  have hinv := sum_norm_le_two_mul_norm_sum N Z s hZ0 hs hrec N hN (by omega)
  set S := ∑ j ∈ range N, Z j
  set T := ∑ j ∈ range N, ‖Z j‖
  set F := ∑ j ∈ range N, s (N - j) * Z j
  have hFT : ‖F‖ ≤ T / 6 := by
    calc ‖F‖ ≤ ∑ j ∈ range N, ‖s (N - j) * Z j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range N, (1 / 6) * ‖Z j‖ := by
        refine sum_le_sum fun j hj => ?_
        rw [norm_mul]
        have hj := mem_range.mp hj
        exact mul_le_mul_of_nonneg_right (hs _ (by omega) (by omega)) (norm_nonneg _)
      _ = T / 6 := by rw [← mul_sum]; ring
  have hT1 : 1 ≤ T := by
    have : ‖Z 0‖ ≤ T :=
      single_le_sum (f := fun j => ‖Z j‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hN)
    simpa [hZ0] using this
  have hZN : (N : ℂ) * Z N = S - F := hrec N hN le_rfl
  intro h0
  rw [h0, mul_zero] at hZN
  have : S = F := (sub_eq_zero.mp hZN.symm)
  rw [this] at hinv
  linarith

/-! ### Newton's identities for the coefficients of `∏ (1 - z i X)` -/

section Coefficients

variable {σ : Type*} [Fintype σ] (z : σ → ℂ)

/-- The coefficient of `X ^ j` in `∏ i, (1 - z i * X)`, namely `(-1) ^ j * e_j(z)`. -/
noncomputable def coeffSeq (j : ℕ) : ℂ :=
  (-1) ^ j * MvPolynomial.eval z (MvPolynomial.esymm σ ℂ j)

/-- The power sums `∑ i, z i ^ k`. -/
def powerSum (k : ℕ) : ℂ := ∑ i, z i ^ k

/-- Partial sums of `coeffSeq`. -/
noncomputable def partialSum (m : ℕ) : ℂ := ∑ j ∈ range (m + 1), coeffSeq z j

lemma eval_esymm (j : ℕ) :
    MvPolynomial.eval z (MvPolynomial.esymm σ ℂ j) =
      ∑ t ∈ powersetCard j (univ : Finset σ), ∏ i ∈ t, z i := by
  simp [MvPolynomial.esymm, map_sum, map_prod]

lemma coeffSeq_zero : coeffSeq z 0 = 1 := by simp [coeffSeq]

/-- Newton's identities: `(m + 1) a_{m+1} = -∑_{j ≤ m} a_j p_{m+1-j}`. -/
lemma newton (m : ℕ) :
    ((m + 1 : ℕ) : ℂ) * coeffSeq z (m + 1) =
      -∑ j ∈ range (m + 1), coeffSeq z j * powerSum z (m + 1 - j) := by
  have h := congrArg (MvPolynomial.eval z) (MvPolynomial.mul_esymm_eq_sum σ ℂ (m + 1))
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hp : ∀ k, MvPolynomial.eval z (MvPolynomial.psum σ ℂ k) = powerSum z k := by
    intro k; simp [MvPolynomial.psum, powerSum]
  simp only [hp] at h
  rw [sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at h
  simp only [lt_self_iff_false, ite_false, add_zero] at h
  have h' : ∑ x ∈ range (m + 1), (if x < m + 1 then (-1) ^ x *
        MvPolynomial.eval z (MvPolynomial.esymm σ ℂ x) * powerSum z (m + 1 - x) else 0) =
      ∑ j ∈ range (m + 1), (-1) ^ j *
        MvPolynomial.eval z (MvPolynomial.esymm σ ℂ j) * powerSum z (m + 1 - j) :=
    sum_congr rfl fun x hx => by simp [mem_range.mp hx]
  rw [h'] at h
  unfold coeffSeq
  rw [show ((m + 1 : ℕ) : ℂ) * ((-1) ^ (m + 1) *
      MvPolynomial.eval z (MvPolynomial.esymm σ ℂ (m + 1))) =
      (-1) ^ (m + 1) * (((m + 1 : ℕ) : ℂ) *
        MvPolynomial.eval z (MvPolynomial.esymm σ ℂ (m + 1))) by ring, h]
  rw [← mul_assoc, ← pow_add, show m + 1 + (m + 1 + 1) = 2 * (m + 1) + 1 by ring, pow_succ,
    pow_mul]
  simp

/-- The recurrence used in the averaging step. -/
lemma partialSum_rec (m : ℕ) :
    (m : ℂ) * partialSum z m = ∑ j ∈ range m, partialSum z j -
      ∑ j ∈ range m, powerSum z (m - j) * partialSum z j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hZ : partialSum z (m + 1) = partialSum z m + coeffSeq z (m + 1) := by
      simp [partialSum, sum_range_succ _ (m + 1)]
    have hN := newton z m
    have hshift : ∑ j ∈ range (m + 1), powerSum z (m + 1 - j) * partialSum z j =
        ∑ j ∈ range m, powerSum z (m - j) * partialSum z j +
          ∑ j ∈ range (m + 1), coeffSeq z j * powerSum z (m + 1 - j) := by
      rw [sum_range_succ', sum_range_succ' (fun j => coeffSeq z j * powerSum z (m + 1 - j))]
      have hj : ∀ j ∈ range m, powerSum z (m + 1 - (j + 1)) * partialSum z (j + 1) =
          powerSum z (m - j) * partialSum z j + coeffSeq z (j + 1) * powerSum z (m - j) := by
        intro j _
        simp only [Nat.add_sub_add_right, partialSum, sum_range_succ _ (j + 1)]
        ring
      rw [sum_congr rfl hj, sum_add_distrib]
      simp [partialSum, coeffSeq_zero, Nat.add_sub_add_right]
      ring
    rw [hZ, sum_range_succ, hshift]
    push_cast at hN ⊢
    linear_combination ih + hN

/-- The partial sum of all coefficients is `∏ i, (1 - z i)`. -/
lemma partialSum_card : partialSum z (Fintype.card σ) = ∏ i, (1 - z i) := by
  have h1 : ∏ i, (1 - z i) = ∑ t ∈ (univ : Finset σ).powerset, ∏ i ∈ t, (-z i) := by
    rw [← prod_one_add]; simp [sub_eq_add_neg]
  rw [h1, sum_powerset, card_univ]
  refine sum_congr rfl fun j _ => ?_
  rw [coeffSeq, eval_esymm, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_neg, (mem_powersetCard.mp ht).2]

end Coefficients

/-! ### Erdős Problem 519 -/

/-- Erdős Problem 519 (Turán): there is an absolute `c > 0` such that for all complex
`z₀, …, zₙ` with `z₀ = 1`, some `1 ≤ k ≤ n + 1` has `|∑ᵢ zᵢ ^ k| > c`. -/
public def powerSumMaxBoundedBelow : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (z : Fin (n + 1) → ℂ), z 0 = 1 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ c < ‖∑ i, z i ^ k‖

/-- Atkinson's constant: if `z 0 = 1`, some `1 ≤ k ≤ n + 1` has `|∑ᵢ zᵢ ^ k| > 1 / 6`. -/
public theorem exists_one_sixth_lt_norm_powerSum (n : ℕ) (z : Fin (n + 1) → ℂ) (hz : z 0 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ (1 / 6 : ℝ) < ‖∑ i, z i ^ k‖ := by
  by_contra! h
  have hne := ne_zero_of_rec (n + 1) (by omega) (partialSum z) (powerSum z)
    (by simp [partialSum, coeffSeq_zero]) (fun k hk1 hk2 => h k hk1 hk2)
    (fun m _ _ => partialSum_rec z m)
  apply hne
  have := partialSum_card z
  rw [Fintype.card_fin] at this
  rw [this]
  exact prod_eq_zero (mem_univ 0) (by simp [hz])

/--
Resolved true: Atkinson proved that `c = 1/6` works; Biró improved this to `1/2` and then to an
absolute constant above `1/2`. Source: T. F. Bloom, Erdős Problems, Problem #519,
https://www.erdosproblems.com/519 (status PROVED (LEAN)); resolution: F. V. Atkinson, On sums of
powers of complex numbers, Acta Math. Acad. Sci. Hungar. (1961), 185-188, erdosproblems.com/519:
solved by Atkinson with c = 1/6; Biró later c = 1/2 and some c > 1/2,
https://www.erdosproblems.com/519.

The proof here takes `c = 1 / 6` (`exists_one_sixth_lt_norm_powerSum`).
-/
public theorem powerSumMaxBoundedBelow_holds : powerSumMaxBoundedBelow :=
  ⟨1 / 6, by norm_num, exists_one_sixth_lt_norm_powerSum⟩

end MathlibExt.Analysis.TuranPowerSumLowerBoundErdosProblem519Wanted
