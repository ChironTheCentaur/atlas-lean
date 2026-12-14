/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.Combinatorics.Enumerative.TotienomialCoefficient
public import MathlibExt.NumberTheory.BinomidIndex
public import MathlibExt.NumberTheory.GeneralizedFibocatalanNumber
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.BinomidIndexBinomidUpperAverageEqISup
import MathlibExt.NumberTheory.BinomidPartialSum
import MathlibExt.NumberTheory.BinomidPrimeDivisibility

/-!
# Closed results on binomid indices and lex-minimal extensions

Proves all 7 remaining wanted results from Caalim and Tanaka (2024) in
`WantedExt.NumberTheory.BinomidIndexWanted`:

1. `isLexMinimalExtensionOf_of_greedy` (Proposition 2)
2. `isLexMinimalExtensionOf_periodic_of_monotoneOn` (Proposition 3)
3. `isLexMinimalExtension_of_periodic` (Proposition 5)
4. `IsLexMinimalExtensionOf.exists_nomid_eq_one` (Corollary 2)
5. `IsLexMinimalExtension.binomidAverageCondition` (Lemma 3)
6. `IsBinomidIndex.isLexMinimalExtension_and_eventually_periodic` (Theorem 1)
7. `infinite_setOf_prime_dvd_fibonomial` (Corollary 4)

## References

* Jonathan Caalim and Yu-ichi Tanaka, *Lexicographically Minimal Extension of a Finite
  Binomid Index*, INTEGERS 24 (2024), Article A53.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **The lex-minimal extension is computed greedily.** Let $m \ge 1$ and let
$f = (f_1, f_2, \dots)$ be a sequence of nonnegative integers whose first $m$ entries form a
finite binomid index, that is, $\sum_{i=n-k+1}^{n} f_i \ge \sum_{i=1}^{k} f_i$ for all
$1 \le k \le n \le m$. Suppose that for every $n > m$ the entry $f_n$ equals the maximum,
over $1 \le k < n$, of the integers $\sum_{i=1}^{k} f_i - \sum_{i=n-k+1}^{n-1} f_i$. Then $f$
is the lex-minimal extension of $(f_1, \dots, f_m)$.

The differences are taken in the integers and may be negative; the condition says that
$f_n + \sum_{i=n-k+1}^{n-1} f_i \ge \sum_{i=1}^{k} f_i$ for every $1 \le k < n$, with equality
for some such $k$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Proposition 2
(`integers-2024-A53-prop-2`). -/
public theorem isLexMinimalExtensionOf_of_greedy {m : ℕ} (hm : 0 < m) {f : ℕ → ℕ}
    (hpre : ∀ k n : ℕ, k ≤ n → n ≤ m →
      ∑ i ∈ Finset.range k, f i ≤ ∑ i ∈ Finset.Ico (n - k) n, f i)
    (hle : ∀ j, m ≤ j → ∀ k, 1 ≤ k → k ≤ j →
      ∑ i ∈ Finset.range k, f i ≤ f j + ∑ i ∈ Finset.Ico (j + 1 - k) j, f i)
    (hex : ∀ j, m ≤ j → ∃ k, 1 ≤ k ∧ k ≤ j ∧
      ∑ i ∈ Finset.range k, f i = f j + ∑ i ∈ Finset.Ico (j + 1 - k) j, f i) :
    IsLexMinimalExtensionOf f m := by
  have _ := hm
  have hbin : IsBinomidIndex f := by
    intro k n hkn
    by_cases hnm : n ≤ m
    · exact hpre k n hkn hnm
    · cases k with
      | zero => simp
      | succ k =>
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · simp
        · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          have hstep := hle j (by omega) (k + 1) (by omega) (by omega)
          rw [Finset.sum_Ico_succ_top (by omega), add_comm _ (f j)]
          exact hstep
  refine ⟨hbin, fun γ hγ hagree => ?_⟩
  classical
  by_cases heq : f = γ
  · exact Or.inl heq
  · right
    have hne := Function.ne_iff.mp heq
    let j := Nat.find hne
    have hj_ne : f j ≠ γ j := Nat.find_spec hne
    have hbefore : ∀ i < j, f i = γ i := fun i hi => by
      by_contra h
      exact Nat.find_min hne hi h
    have hmj : m ≤ j := by
      by_contra hlt
      exact hj_ne (hagree j (by omega)).symm
    obtain ⟨k, hk1, hkj, hkeq⟩ := hex j hmj
    have hγ_le := hγ k (j + 1) (by omega)
    rw [Finset.sum_Ico_succ_top (by omega), add_comm _ (γ j)] at hγ_le
    have hsum1 : ∑ i ∈ Finset.range k, f i = ∑ i ∈ Finset.range k, γ i :=
      Finset.sum_congr rfl fun i hi => hbefore i ((Finset.mem_range.mp hi).trans_le hkj)
    have hsum2 : ∑ i ∈ Finset.Ico (j + 1 - k) j, f i = ∑ i ∈ Finset.Ico (j + 1 - k) j, γ i :=
      Finset.sum_congr rfl fun i hi => hbefore i (Finset.mem_Ico.mp hi).2
    rw [← hsum1, ← hsum2] at hγ_le
    exact ⟨j, hbefore, by omega⟩

private theorem sum_Ico_periodic {f : ℕ → ℕ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ i, f (i + p) = f i) (a : ℕ) :
    ∑ i ∈ Finset.Ico a (a + p), f i = ∑ i ∈ Finset.range p, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : ∑ i ∈ Finset.Ico a (a + p), f i = f a + ∑ i ∈ Finset.Ico (a + 1) (a + p), f i :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) f
    have h2 : ∑ i ∈ Finset.Ico (a + 1) (a + 1 + p), f i =
        (∑ i ∈ Finset.Ico (a + 1) (a + p), f i) + f (a + p) := by
      rw [show a + 1 + p = a + p + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    rw [h2, hper a]
    omega

private theorem sum_Ico_periodic_monotone {m : ℕ} (hm : 0 < m) {e : ℕ → ℕ}
    (he : MonotoneOn e (Set.Iio m)) (a k : ℕ) :
    ∑ i ∈ Finset.range k, e (i % m) ≤ ∑ i ∈ Finset.Ico a (a + k), e (i % m) := by
  have hper : ∀ i, e ((i + m) % m) = e (i % m) := fun i => by rw [Nat.add_mod_right]
  have hrem (b r : ℕ) (hr : r ≤ m) :
      ∑ i ∈ Finset.range r, e (i % m) ≤ ∑ i ∈ Finset.Ico b (b + r), e (i % m) := by
    let b0 := b % m
    have hb0 : b0 < m := Nat.mod_lt b hm
    have hshift : ∑ i ∈ Finset.Ico b (b + r), e (i % m) =
        ∑ i ∈ Finset.Ico b0 (b0 + r), e (i % m) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [b0]
      congr 1
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hshift]
    by_cases hwrap : b0 + r ≤ m
    · rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_le_sum fun t ht => ?_
      have htr : t < r := Finset.mem_range.mp ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact he (show t < m by omega) (show b0 + t < m by omega) (by omega)
    · let r1 := b0 + r - m
      have hsplit_lhs : ∑ i ∈ Finset.range r, e (i % m) =
          (∑ i ∈ Finset.range r1, e (i % m)) + ∑ i ∈ Finset.Ico r1 r, e (i % m) :=
        (Finset.sum_range_add_sum_Ico (fun i => e (i % m)) (by omega)).symm
      have hsplit_rhs : ∑ i ∈ Finset.Ico b0 (b0 + r), e (i % m) =
          (∑ i ∈ Finset.Ico b0 m, e (i % m)) + ∑ i ∈ Finset.Ico m (b0 + r), e (i % m) :=
        (Finset.sum_Ico_consecutive (fun i => e (i % m)) (by omega) (by omega)).symm
      have hwrap_eq : ∑ i ∈ Finset.Ico m (b0 + r), e (i % m) =
          ∑ i ∈ Finset.range r1, e (i % m) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.add_mod_left]
      have htail_le : ∑ i ∈ Finset.Ico r1 r, e (i % m) ≤ ∑ i ∈ Finset.Ico b0 m, e (i % m) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show r - r1 = m - b0 by omega]
        refine Finset.sum_le_sum fun t ht => ?_
        have htt : t < m - b0 := Finset.mem_range.mp ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact he (show r1 + t < m by omega) (show b0 + t < m by omega) (by omega)
      omega
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases hkm : k ≤ m
    · exact hrem a k hkm
    · have h1 : ∑ i ∈ Finset.range k, e (i % m) =
          (∑ i ∈ Finset.range m, e (i % m)) + ∑ i ∈ Finset.Ico m k, e (i % m) :=
        (Finset.sum_range_add_sum_Ico _ (by omega)).symm
      have h1' : ∑ i ∈ Finset.Ico m k, e (i % m) = ∑ i ∈ Finset.range (k - m), e (i % m) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => by rw [Nat.add_mod_left]
      have h2 : ∑ i ∈ Finset.Ico a (a + k), e (i % m) =
          (∑ i ∈ Finset.Ico a (a + m), e (i % m)) + ∑ i ∈ Finset.Ico (a + m) (a + k), e (i % m) :=
        (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
      have hper_eq := sum_Ico_periodic (f := fun i => e (i % m)) hm hper a
      have hrec := ih (k - m) (by omega) (a + m)
      rw [show a + m + (k - m) = a + k by omega] at hrec
      omega

/-- **Monotone finite binomid indices extend periodically.** Let $m \ge 1$ and let
$e_1 \le e_2 \le \cdots \le e_m$ be nonnegative integers. Then the periodic sequence
$(e_1, \dots, e_m, e_1, \dots, e_m, \dots)$ is the lex-minimal extension of $(e_1, \dots, e_m)$.

A non-decreasing finite sequence is automatically a finite binomid index.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Proposition 3
(`integers-2024-A53-prop-3`). -/
public theorem isLexMinimalExtensionOf_periodic_of_monotoneOn {m : ℕ}
    (hm : 0 < m) {e : ℕ → ℕ} (he : MonotoneOn e (Set.Iio m)) :
    IsLexMinimalExtensionOf (fun i => e (i % m)) m := by
  refine isLexMinimalExtensionOf_of_greedy hm ?_ ?_ ?_
  · intro k n hkn _
    simpa only [show n - k + k = n by omega] using sum_Ico_periodic_monotone hm he (n - k) k
  · intro j _ k hk1 hkj
    rw [add_comm, ← Finset.sum_Ico_succ_top (by omega)]
    simpa only [show j + 1 - k + k = j + 1 by omega] using
      sum_Ico_periodic_monotone hm he (j + 1 - k) k
  · intro j hmj
    let k := j % m + 1
    have hk_le : k ≤ j + 1 := by
      have := Nat.mod_lt j hm
      dsimp only [k]
      omega
    refine ⟨k, by omega, by have := Nat.mod_lt j hm; omega, ?_⟩
    rw [add_comm, ← Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.sum_Ico_eq_sum_range, show j + 1 - (j + 1 - k) = k by omega]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hmod_base : (j + 1 - k) % m = 0 := by
      have hdiv := Nat.div_add_mod j m
      have : j + 1 - k = m * (j / m) := by dsimp [k]; omega
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_mod, hmod_base, zero_add, Nat.mod_mod]

/-- **Periodic binomid indices are lex-minimal extensions.** If an infinite binomid index
$e = (e_1, e_2, \dots)$ is periodic, that is, there is $p \ge 1$ with $e_{i+p} = e_i$ for all
$i$, then $e$ is a lex-minimal extension: it is the lex-minimal extension of
$(e_1, \dots, e_m)$ for some $m \ge 0$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Proposition 5
(`integers-2024-A53-prop-5`). -/
public theorem isLexMinimalExtension_of_periodic {η : ℕ → ℕ}
    (hη : IsBinomidIndex η) {p : ℕ} (hp : 0 < p) (hper : ∀ i, η (i + p) = η i) :
    IsLexMinimalExtension η := by
  refine ⟨p, isLexMinimalExtensionOf_of_greedy hp ?_ ?_ ?_⟩
  · intro k n hkn _
    exact hη k n hkn
  · intro j _ k hk1 hkj
    rw [add_comm, ← Finset.sum_Ico_succ_top (by omega)]
    exact hη k (j + 1) (by omega)
  · intro j hpj
    refine ⟨p, hp, hpj, ?_⟩
    rw [add_comm, ← Finset.sum_Ico_succ_top (by omega)]
    simpa only [show j + 1 - p + p = j + 1 by omega] using
      (sum_Ico_periodic hp hper (j + 1 - p)).symm

private theorem generalizedFactorial_pow (η : ℕ → ℕ) (p n : ℕ) :
    generalizedFactorial (fun i => p ^ η (i - 1)) n = p ^ (∑ i ∈ Finset.range n, η i) := by
  rw [generalizedFactorial, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  simp [Nat.add_comm 1, Finset.prod_pow_eq_pow_sum]

/-- **Lex-minimal extensions have a nomid coefficient equal to one.** Let $m \ge 1$, let
$\eta = (e_1, e_2, \dots)$ be the lex-minimal extension of its first $m$ entries, and let $p$ be a
prime. Write $f_i = p^{e_i}$ for $i \ge 1$ and, for $1 \le k \le n$, let
$[n, k]_f = \frac{f_n f_{n-1} \cdots f_{n-k+1}}{f_k f_{k-1} \cdots f_1}$ be the $f$-nomid
coefficient, the generalized binomial coefficient of $f$. Then for every $n > m$ there is some $k$
with $1 \le k < n$ and $[n, k]_f = 1$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Corollary 2
(`integers-2024-A53-cor-2`). -/
public theorem IsLexMinimalExtensionOf.exists_nomid_eq_one {η : ℕ → ℕ} {m : ℕ}
    (hm : 0 < m) (hη : IsLexMinimalExtensionOf η m) {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hn : m < n) :
    ∃ k, 1 ≤ k ∧ k < n ∧
      generalizedBinomialCoefficient (fun i => p ^ η (i - 1)) k (n - k) = 1 := by
  have hsup := (isBinomidIndex_iff_partialSum η).2 m hη n hn
  have hne : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ico 1 n) hne
    (fun k => ∑ i ∈ Finset.range (n - k), η i + ∑ i ∈ Finset.range k, η i)
  obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk_mem
  refine ⟨k, hk1, hkn, ?_⟩
  rw [generalizedBinomialCoefficient, Nat.add_sub_of_le hkn.le,
    generalizedFactorial_pow, generalizedFactorial_pow, generalizedFactorial_pow]
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [Nat.cast_pow, ← pow_add]
  rw [hsup, hk_eq, add_comm]
  exact div_self (pow_ne_zero _ hpq)

/-- **Lex-minimal extensions satisfy the Average Condition.** Every lex-minimal extension
satisfies the Average Condition.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Lemma 3
(`integers-2024-A53-lem-3`). -/
public theorem IsLexMinimalExtension.binomidAverageCondition {η : ℕ → ℕ}
    (hη : IsLexMinimalExtension η) : BinomidAverageCondition η := by
  obtain ⟨m, hm_ext⟩ := hη
  cases m with
  | zero =>
    have hzero : η = fun _ => 0 := by
      rcases hm_ext.2 (fun _ => 0) (isBinomidIndex_const 0) (fun _ hi => by omega) with h | h
      · exact h
      · obtain ⟨j, -, hlt⟩ := h
        omega
    rw [hzero]
    exact binomidAverageCondition_const 0
  | succ m =>
    let S := Finset.Icc 1 (m + 1)
    have hne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨i0, hi0_mem, hi0_max⟩ := Finset.exists_max_image S (binomidAverage η) hne
    have hi0_pos : 1 ≤ i0 := (Finset.mem_Icc.mp hi0_mem).1
    have hbound : ∀ n : ℕ, 1 ≤ n → binomidAverage η n ≤ binomidAverage η i0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn1
        by_cases hnm : n ≤ m + 1
        · exact hi0_max n (Finset.mem_Icc.mpr ⟨hn1, hnm⟩)
        · have hsup := (isBinomidIndex_iff_partialSum η).2 (m + 1) hm_ext n (by omega)
          have hne_ico : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
          obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ico 1 n) hne_ico
            (fun k => ∑ i ∈ Finset.range (n - k), η i + ∑ i ∈ Finset.range k, η i)
          obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk_mem
          have ih1 := ih (n - k) (by omega) (by omega)
          have ih2 := ih k hkn hk1
          have hq1 : (0 : ℚ) < (n - k : ℕ) := by exact_mod_cast (show 0 < n - k by omega)
          have hq2 : (0 : ℚ) < (k : ℕ) := by exact_mod_cast (show 0 < k by omega)
          have hqn : (0 : ℚ) < (n : ℕ) := by exact_mod_cast (show 0 < n by omega)
          rw [binomidAverage, div_le_iff₀ hq1] at ih1
          rw [binomidAverage, div_le_iff₀ hq2] at ih2
          rw [binomidAverage, div_le_iff₀ hqn, hsup, hk_eq, Nat.cast_add]
          have hnk : ((n - k : ℕ) : ℚ) + (k : ℚ) = (n : ℚ) := by
            exact_mod_cast Nat.sub_add_cancel hkn.le
          nlinarith
    refine ⟨i0, hi0_pos, ?_⟩
    rw [hm_ext.1.binomidUpperAverage_eq_iSup]
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun hi => ?_
      exact EReal.coe_le_coe_iff.mpr (Rat.cast_le.mpr (hbound i hi))
    · exact le_iSup_of_le i0 (le_iSup_of_le hi0_pos le_rfl)

/-- **The Average Condition gives eventually periodic lex-minimal extensions.** If an
infinite binomid index $e = (e_1, e_2, \dots)$ satisfies the Average Condition, then $e$ is
a lex-minimal extension, that is, the lex-minimal extension of $(e_1, \dots, e_m)$ for some
$m \ge 0$, and $e$ is eventually periodic: there are $N$ and $p \ge 1$ such that
$e_{n+p} = e_n$ for all $n \ge N$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Theorem 1
(`integers-2024-A53-thm-1`). -/
public theorem IsBinomidIndex.isLexMinimalExtension_and_eventually_periodic
    {η : ℕ → ℕ} (hη : IsBinomidIndex η) (hac : BinomidAverageCondition η) :
    IsLexMinimalExtension η ∧ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → η (n + p) = η n := by
  classical
  obtain ⟨d, hd, hup⟩ := hac
  let s (n : ℕ) := ∑ i ∈ Finset.range n, η i
  have hle_mul (n : ℕ) : d * s n ≤ n * s d := by
    cases n with
    | zero => simp [s]
    | succ n =>
      have havg : binomidAverage η (n + 1) ≤ binomidAverage η d := by
        have h1 : ((binomidAverage η (n + 1) : ℝ) : EReal) ≤ binomidUpperAverage η := by
          rw [hη.binomidUpperAverage_eq_iSup]
          exact le_iSup_of_le (n + 1) (le_iSup_of_le (by omega) le_rfl)
        rw [hup, EReal.coe_le_coe_iff, Rat.cast_le] at h1
        exact h1
      have hqd : (0 : ℚ) < d := by exact_mod_cast hd
      have hqn : (0 : ℚ) < (n + 1 : ℕ) := by positivity
      rw [binomidAverage, binomidAverage, div_le_div_iff₀ hqn hqd] at havg
      have hq : ((s (n + 1) * d : ℕ) : ℚ) ≤ ((s d * (n + 1) : ℕ) : ℚ) := by
        simpa only [s, Nat.cast_mul] using havg
      have hnat : s (n + 1) * d ≤ s d * (n + 1) := by exact_mod_cast hq
      linarith
  let δ (n : ℕ) : ℕ := n * s d - d * s n
  have hδ_add (n : ℕ) : d * s n + δ n = n * s d := Nat.add_sub_of_le (hle_mul n)
  have hsuper (n : ℕ) : s n + s d ≤ s (n + d) := by
    cases n with
    | zero => simp [s]
    | succ n =>
      have h := (isBinomidIndex_iff_partialSum η).1.mp hη d (n + 1 + d) hd (by omega)
      simpa only [s, Nat.add_sub_cancel] using h
  have hδ_anti (n : ℕ) : δ (n + d) ≤ δ n := by
    have h1 := hδ_add n
    have h2 := hδ_add (n + d)
    have h3 := Nat.mul_le_mul_left d (hsuper n)
    rw [Nat.mul_add] at h3
    have h4 : (n + d) * s d = n * s d + d * s d := by ring
    omega
  have hδ_anti_mul (r a b : ℕ) (hab : a ≤ b) : δ (b * d + r) ≤ δ (a * d + r) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction c with
    | zero => simp
    | succ c ih =>
      have heq : (a + (c + 1)) * d + r = (a + c) * d + r + d := by ring
      rw [heq]
      exact (hδ_anti _).trans ih
  have hex_min (r : ℕ) : ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → δ (k' * d + r) = δ (k * d + r) := by
    have hne : ∃ v, ∃ k, δ (k * d + r) = v := ⟨δ r, 0, by simp⟩
    let v := Nat.find hne
    obtain ⟨k, hk⟩ := Nat.find_spec hne
    refine ⟨k, fun k' hk' => ?_⟩
    have hle := hδ_anti_mul r k k' hk'
    have hge : v ≤ δ (k' * d + r) := Nat.find_min' hne ⟨k', rfl⟩
    omega
  choose kmin hkmin using hex_min
  let K := (Finset.range d).sup kmin
  let N := K * d
  have hδ_eq (n : ℕ) (hn : N ≤ n) : δ (n + d) = δ n := by
    let r := n % d
    have hr : r < d := Nat.mod_lt n hd
    let q := n / d
    have hnq : q * d + r = n := by
      have := Nat.div_add_mod n d
      dsimp only [q, r]
      linarith
    have hqK : K ≤ q := by
      have hmul : K * d ≤ q * d + r := by omega
      by_contra hlt
      have : (q + 1) * d ≤ K * d := Nat.mul_le_mul_right d (by omega)
      have : q * d + d ≤ K * d := by linarith
      omega
    have hk_le : kmin r ≤ q := (Finset.le_sup (f := kmin) (Finset.mem_range.mpr hr)).trans hqK
    have h1 := hkmin r q hk_le
    have h2 := hkmin r (q + 1) (by omega)
    have hstep : (q + 1) * d + r = n + d := by linarith
    rw [hstep] at h2
    rw [hnq] at h1
    omega
  have hs_add (n : ℕ) (hn : N ≤ n) : s (n + d) = s n + s d := by
    have h1 := hδ_add n
    have h2 := hδ_add (n + d)
    have h3 := hδ_eq n hn
    have h4 : (n + d) * s d = n * s d + d * s d := by ring
    have hmul : d * s (n + d) = d * (s n + s d) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hd hmul
  have hper (n : ℕ) (hn : N ≤ n) : η (n + d) = η n := by
    have h1 := hs_add n hn
    have h2 := hs_add (n + 1) (by omega)
    have hs1 : s (n + 1) = s n + η n := Finset.sum_range_succ η n
    have hs2 : s (n + 1 + d) = s (n + d) + η (n + d) := by
      rw [show n + 1 + d = n + d + 1 by omega]
      exact Finset.sum_range_succ η (n + d)
    omega
  refine ⟨⟨N + d, isLexMinimalExtensionOf_of_greedy (by omega) ?_ ?_ ?_⟩, N, d, hd, hper⟩
  · intro k n hkn _
    exact hη k n hkn
  · intro j _ k hk1 hkj
    rw [add_comm, ← Finset.sum_Ico_succ_top (by omega)]
    exact hη k (j + 1) (by omega)
  · intro j hj
    refine ⟨d, hd, by omega, ?_⟩
    rw [add_comm, ← Finset.sum_Ico_succ_top (by omega)]
    have hs_eq := hs_add (j + 1 - d) (by omega)
    rw [show j + 1 - d + d = j + 1 by omega] at hs_eq
    have hsplit := Finset.sum_range_add_sum_Ico η (show j + 1 - d ≤ j + 1 by omega)
    change s (j + 1 - d) + ∑ i ∈ Finset.Ico (j + 1 - d) (j + 1), η i = s (j + 1) at hsplit
    change s d = ∑ i ∈ Finset.Ico (j + 1 - d) (j + 1), η i
    omega

private theorem fib_add_shift (a m : ℕ) (hm : 1 ≤ m) :
    Nat.fib (a + m) = Nat.fib a * Nat.fib (m - 1) + Nat.fib (a + 1) * Nat.fib m ∧
    Nat.fib (a + m + 1) =
      Nat.fib a * Nat.fib m + Nat.fib (a + 1) * (Nat.fib m + Nat.fib (m - 1)) := by
  induction a with
  | zero =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [zero_add, Nat.fib_zero, zero_mul, Nat.fib_one, one_mul, Nat.add_sub_cancel,
      true_and]
    rw [Nat.fib_add_two, add_comm]
  | succ a ih =>
    constructor
    · rw [show a + 1 + m = a + m + 1 by omega, ih.2, Nat.fib_add_two]
      ring
    · rw [show a + 1 + m + 1 = (a + m) + 2 by omega, Nat.fib_add_two, ih.1, ih.2, Nat.fib_add_two]
      ring

private theorem exists_prime_dvd_fib {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, 1 ≤ r ∧ p ∣ Nat.fib r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let g : Fin (p * p + 1) → ZMod p × ZMod p :=
    fun k => ((Nat.fib k.val : ZMod p), (Nat.fib (k.val + 1) : ZMod p))
  have hcard : Fintype.card (ZMod p × ZMod p) < Fintype.card (Fin (p * p + 1)) := by
    simp [ZMod.card]
  obtain ⟨u, v, huv, hguv⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hstep : ∀ a d : ℕ, (Nat.fib (a + 1) : ZMod p) = (Nat.fib (a + 1 + d) : ZMod p) →
      (Nat.fib (a + 2) : ZMod p) = (Nat.fib (a + 2 + d) : ZMod p) →
      (Nat.fib a : ZMod p) = (Nat.fib (a + d) : ZMod p) := by
    intro a d h1 h2
    have hf1 : (Nat.fib (a + 2) : ZMod p) = (Nat.fib a : ZMod p) + (Nat.fib (a + 1) : ZMod p) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    have hf2 : (Nat.fib (a + 2 + d) : ZMod p) =
        (Nat.fib (a + d) : ZMod p) + (Nat.fib (a + 1 + d) : ZMod p) := by
      rw [show a + 2 + d = (a + d) + 2 by omega, Nat.fib_add_two, Nat.cast_add,
        show a + d + 1 = a + 1 + d by omega]
    rw [hf1, hf2, h1] at h2
    exact add_right_cancel h2
  have hback : ∀ a d : ℕ, (Nat.fib a : ZMod p) = (Nat.fib (a + d) : ZMod p) →
      (Nat.fib (a + 1) : ZMod p) = (Nat.fib (a + 1 + d) : ZMod p) →
      (Nat.fib 0 : ZMod p) = (Nat.fib d : ZMod p) := by
    intro a
    induction a with
    | zero => intro d h0 _; simpa using h0
    | succ a ih =>
      intro d h1 h2
      exact ih d (hstep a d h1 h2) h1
  have h1 : (Nat.fib u.val : ZMod p) = (Nat.fib v.val : ZMod p) := congrArg Prod.fst hguv
  have h2 : (Nat.fib (u.val + 1) : ZMod p) = (Nat.fib (v.val + 1) : ZMod p) :=
    congrArg Prod.snd hguv
  rcases lt_or_gt_of_ne huv' with hlt | hlt
  · refine ⟨v.val - u.val, by omega, ?_⟩
    have h0 := hback u.val (v.val - u.val) (by rwa [Nat.add_sub_of_le hlt.le])
      (by rwa [show u.val + 1 + (v.val - u.val) = v.val + 1 by omega])
    rw [Nat.fib_zero, Nat.cast_zero] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0.symm
  · refine ⟨u.val - v.val, by omega, ?_⟩
    have h0 := hback v.val (u.val - v.val)
      (by rw [Nat.add_sub_of_le hlt.le]; exact h1.symm)
      (by rw [show v.val + 1 + (u.val - v.val) = u.val + 1 by omega]; exact h2.symm)
    rw [Nat.fib_zero, Nat.cast_zero] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0.symm

private theorem fib_pow_lift {p e m : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m)
    (hdvd : p ^ e ∣ Nat.fib m) :
    p ^ (e + 1) ∣ Nat.fib (p * m) := by
  let R := ZMod (p ^ (e + 1))
  let x : R := (Nat.fib m : R)
  let y : R := (Nat.fib (m - 1) : R)
  have hx2 : x ^ 2 = 0 := by
    have hd : p ^ (e + 1) ∣ Nat.fib m * Nat.fib m := by
      have h2e : p ^ (e + 1) ∣ p ^ (e + e) := Nat.pow_dvd_pow p (by omega)
      rw [pow_add p e e] at h2e
      exact h2e.trans (mul_dvd_mul hdvd hdvd)
    simpa only [x, sq, ← Nat.cast_mul] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpx : (p : R) * x = 0 := by
    have hd : p ^ (e + 1) ∣ p * Nat.fib m := by
      rw [pow_succ']
      exact mul_dvd_mul_left p hdvd
    simpa only [x, ← Nat.cast_mul] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hind : ∀ k : ℕ,
      (Nat.fib ((k + 1) * m) : R) = ((k + 1 : ℕ) : R) * y ^ k * x ∧
      ∃ c : R, (Nat.fib ((k + 1) * m + 1) : R) = y ^ (k + 1) + c * x := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [x], 1, ?_⟩
      have hfib : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
        conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two]
        rw [show m - 1 + 1 = m by omega]
      simp only [zero_add, one_mul, pow_one, hfib, Nat.cast_add, x, y]
    | succ k ih =>
      obtain ⟨hA, c, hB⟩ := ih
      have hsh := fib_add_shift ((k + 1) * m) m hm
      have h1 : (Nat.fib ((k + 2) * m) : R) = ((k + 2 : ℕ) : R) * y ^ (k + 1) * x := by
        have hmul : (k + 2) * m = (k + 1) * m + m := by ring
        rw [hmul, hsh.1, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hA, hB]
        change ((k + 1 : ℕ) : R) * y ^ k * x * y + (y ^ (k + 1) + c * x) * x = _
        have hstep : ((k + 1 : ℕ) : R) * y ^ k * x * y + (y ^ (k + 1) + c * x) * x =
            ((k + 2 : ℕ) : R) * y ^ (k + 1) * x + c * x ^ 2 := by
          push_cast
          ring
        rw [hstep, hx2, mul_zero, add_zero]
      refine ⟨h1, ((k + 1 : ℕ) : R) * y ^ k * x + y ^ (k + 1) + c * y + c * x, ?_⟩
      have hmul : (k + 2) * m + 1 = (k + 1) * m + m + 1 := by ring
      rw [hmul, hsh.2, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, hA, hB]
      change ((k + 1 : ℕ) : R) * y ^ k * x * x + (y ^ (k + 1) + c * x) * (x + y) = _
      ring
  have hp1 : 1 ≤ p := hp.one_le
  have hval := (hind (p - 1)).1
  rw [show p - 1 + 1 = p by omega] at hval
  have hzero : (Nat.fib (p * m) : R) = 0 := by
    rw [hval, mul_right_comm, hpx, zero_mul]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hzero

private theorem exists_fib_pow_dvd {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ p ^ e ∣ Nat.fib m := by
  induction e with
  | zero => exact ⟨1, le_rfl, one_dvd _⟩
  | succ e ih =>
    cases e with
    | zero => simpa using exists_prime_dvd_fib hp
    | succ e =>
      obtain ⟨m, hm, hdvd⟩ := ih
      exact ⟨p * m, by have := hp.one_le; nlinarith, fib_pow_lift hp (by omega) hm hdvd⟩

private theorem fibonacciFactorial_eq_nat_cast (n : ℕ) :
    fibonacciFactorial n = ((∏ i ∈ Finset.range n, Nat.fib (i + 1) : ℕ) : ℚ) := by
  induction n with
  | zero => simp [fibonacciFactorial]
  | succ n ih =>
    rw [fibonacciFactorial, ih, Finset.prod_range_succ, Nat.cast_mul]

/-- **Primes divide all inner Fibonomial coefficients of infinitely many rows.** Let $F_n$ be
the Fibonacci numbers and $F_n! = F_1 F_2 \cdots F_n$ the Fibonacci factorial. For every prime
$p$ there are infinitely many natural numbers $n$ such that for every $k$ with $1 \le k < n$ the
Fibonomial coefficient $F_n! / (F_k! \, F_{n-k}!)$ is an integer multiple of $p$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Corollary 4
(`integers-2024-A53-cor-4`). -/
public theorem infinite_setOf_prime_dvd_fibonomial {p : ℕ} (hp : p.Prime) :
    {n : ℕ | ∀ k, 1 ≤ k → k < n → ∃ z : ℤ,
      fibonacciFactorial n / (fibonacciFactorial k * fibonacciFactorial (n - k))
        = (p : ℚ) * z}.Infinite := by
  let μ (i : ℕ) : ℕ := (Nat.fib (i + 1)).factorization p
  let F (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.fib (i + 1)
  have hF_ne (n : ℕ) : F n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (Nat.fib_pos.mpr (Nat.succ_pos i)).ne'
  have hF_fac (n : ℕ) : (F n).factorization p = ∑ i ∈ Finset.range n, μ i := by
    exact Nat.factorization_prod_apply fun i _ => (Nat.fib_pos.mpr (Nat.succ_pos i)).ne'
  have hfib_int (k n : ℕ) (hkn : k ≤ n) :
      ∃ q : ℕ, 0 < q ∧
        (q : ℚ) = fibonacciFactorial n / (fibonacciFactorial k * fibonacciFactorial (n - k)) ∧
        F n = q * (F k * F (n - k)) := by
    have hfloor : ∀ d : ℕ, 0 < d → k / d + (n - k) / d + 0 / d ≤ n / d + 0 / d := by
      intro d _
      simp only [Nat.zero_div, add_zero]
      have h : k / d + (n - k) / d ≤ (k + (n - k)) / d := Nat.div_add_div_le_add_div
      rwa [Nat.add_sub_of_le hkn] at h
    obtain ⟨q, hq_pos, hq_eq⟩ :=
      fibonacciFactorial_ratio_isPosInt_of_floor_le k (n - k) 0 n 0 hfloor
    simp only [fibonacciFactorial_zero, mul_one] at hq_eq
    have hmul_q : fibonacciFactorial n =
        (q : ℚ) * (fibonacciFactorial k * fibonacciFactorial (n - k)) := by
      have hden : fibonacciFactorial k * fibonacciFactorial (n - k) ≠ 0 :=
        mul_ne_zero (fibonacciFactorial_ne k) (fibonacciFactorial_ne (n - k))
      rw [hq_eq, div_mul_cancel₀ _ hden]
    have hmul_nat : F n = q * (F k * F (n - k)) := by
      simp only [fibonacciFactorial_eq_nat_cast] at hmul_q
      exact_mod_cast hmul_q
    exact ⟨q, hq_pos, hq_eq, hmul_nat⟩
  have hμ : IsBinomidIndex μ := by
    apply (isBinomidIndex_iff_partialSum μ).1.mpr
    intro k n _ hkn
    obtain ⟨q, hq_pos, -, hmul⟩ := hfib_int k n hkn.le
    have hfac := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul hq_pos.ne' (mul_ne_zero (hF_ne k) (hF_ne (n - k))),
      Nat.factorization_mul (hF_ne k) (hF_ne (n - k)),
      Finsupp.add_apply, Finsupp.add_apply, hF_fac, hF_fac, hF_fac] at hfac
    omega
  have hnot_lex : ¬ IsLexMinimalExtension μ := by
    intro hlex
    have hac := hlex.binomidAverageCondition
    obtain ⟨-, N, per, hper_pos, hper⟩ := hμ.isLexMinimalExtension_and_eventually_periodic hac
    let M := (Finset.range (N + per)).sup μ
    obtain ⟨m, hm, hdvd⟩ := exists_fib_pow_dvd hp (M + 1)
    have hval : M + 1 ≤ μ (m - 1) := by
      have hne : Nat.fib (m - 1 + 1) ≠ 0 := (Nat.fib_pos.mpr (Nat.succ_pos _)).ne'
      have hdvd' : p ^ (M + 1) ∣ Nat.fib (m - 1 + 1) := by rwa [show m - 1 + 1 = m by omega]
      exact (Nat.Prime.pow_dvd_iff_le_factorization hp hne).mp hdvd'
    have hle_M : ∀ i : ℕ, μ i ≤ M := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        by_cases hi : i < N + per
        · exact Finset.le_sup (f := μ) (Finset.mem_range.mpr hi)
        · have heq : μ i = μ (i - per) := by
            have := hper (i - per) (by omega)
            rwa [show i - per + per = i by omega] at this
          rw [heq]
          exact ih (i - per) (by omega)
    have := hle_M (m - 1)
    omega
  have hinf := infinite_setOf_prime_dvd_nomid_of_not_isLexMinimalExtension hμ hnot_lex hp
  refine hinf.mono ?_
  intro n hn k hk1 hkn
  obtain ⟨z, hz⟩ := hn k hk1 hkn
  let a := (∑ i ∈ Finset.range k, μ i) + ∑ i ∈ Finset.range (n - k), μ i
  let b := ∑ i ∈ Finset.range n, μ i
  have hab : a < b := by
    rw [generalizedBinomialCoefficient, Nat.add_sub_of_le hkn.le,
      generalizedFactorial_pow, generalizedFactorial_pow, generalizedFactorial_pow] at hz
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hden : (p : ℚ) ^ (∑ i ∈ Finset.range k, μ i) *
        (p : ℚ) ^ (∑ i ∈ Finset.range (n - k), μ i) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hpq) (pow_ne_zero _ hpq)
    simp only [Nat.cast_pow] at hz
    have hclear : (p : ℚ) ^ b = (p : ℚ) * (z : ℚ) * (p : ℚ) ^ a := by
      have h1 := (div_eq_iff hden).mp hz
      rw [← pow_add] at h1
      exact h1
    by_contra hba
    have hle : b ≤ a := by omega
    have h1 : (p : ℚ) ^ b = (p : ℚ) ^ b * ((p : ℚ) ^ (a - b + 1) * (z : ℚ)) := by
      calc
        (p : ℚ) ^ b = (p : ℚ) * (z : ℚ) * (p : ℚ) ^ a := hclear
        _ = (p : ℚ) ^ b * ((p : ℚ) ^ (a - b + 1) * (z : ℚ)) := by
          rw [← mul_assoc, ← pow_add, show b + (a - b + 1) = a + 1 by omega, pow_succ']
          ring
    have h2 : (1 : ℚ) = (p : ℚ) ^ (a - b + 1) * (z : ℚ) :=
      mul_left_cancel₀ (pow_ne_zero b hpq) (by simpa using h1)
    have h3 : (1 : ℤ) = (p : ℤ) ^ (a - b + 1) * z := by exact_mod_cast h2
    have hdvd1 : (p : ℤ) ∣ 1 := by
      rw [h3, pow_succ', mul_assoc]
      exact dvd_mul_right _ _
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd1
    exact hp.not_dvd_one hp1
  obtain ⟨q, hq_pos, hq_eq, hmul⟩ := hfib_int k n hkn.le
  have hfac := congrArg (fun x => x.factorization p) hmul
  rw [Nat.factorization_mul hq_pos.ne' (mul_ne_zero (hF_ne k) (hF_ne (n - k))),
    Nat.factorization_mul (hF_ne k) (hF_ne (n - k)),
    Finsupp.add_apply, Finsupp.add_apply, hF_fac, hF_fac, hF_fac] at hfac
  have hq_dvd : p ∣ q :=
    (Nat.Prime.dvd_iff_one_le_factorization hp hq_pos.ne').mpr (by dsimp [a, b] at hab; omega)
  obtain ⟨r, rfl⟩ := hq_dvd
  refine ⟨(r : ℤ), ?_⟩
  rw [← hq_eq, Nat.cast_mul, Int.cast_natCast]

end

end MetaMathlibExt
