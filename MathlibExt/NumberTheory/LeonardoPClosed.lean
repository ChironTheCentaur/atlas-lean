/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.LeonardoP
public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
public import MathlibExt.NumberTheory.LeonardoPFibonacciSum
import Mathlib.Data.List.GetD
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized Leonardo `p`-numbers: closed results

Proves all nine remaining theorems from Kantaphon Kuhapatanakul and Pongpol Ruankong,
"On Generalized Leonardo `p`-Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.4.6
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/Kuhapatanakul/kuha13.pdf>):

* `sum_leonardoPK_stride` (Theorem 4)
* `fibonacciP_eq_seqAZ_sub` (Theorem 5)
* `seqAZ_eq_sum_fibonacciP` (Corollary 6)
* `seqAZ_recurrence` and `seqBZ_recurrence` (Proposition 7)
* `seqAZ_eq_seqBZ` (Proposition 8)
* `rMatrix_mul_companionQ_pow` (Theorem 10)
* `h_add_eq` (Corollary 11)
* `leonardoPK_honsberger` (Theorem 13)
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.LeonardoPWanted

open MetaMathlibExt

/-- **The Hankel matrix $R_{p,m}$.** For a natural number $p$, a sequence
$H : \mathbb{Z} \to \mathbb{Z}$ and a natural number $m$, $R_{p,m}$ is the $(2p+1) \times (2p+1)$
integer matrix, with rows and columns indexed by $0, 1, \dots, 2p$, whose $(a, b)$ entry is
$H(m - a - b)$. -/
def rMatrix (p : ℕ) (H : ℤ → ℤ) (m : ℕ) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℤ :=
  Matrix.of fun a b => H ((m : ℤ) - a.val - b.val)

/-! ### Forward evaluation helpers for `hSeqZ`, `seqAZ`, and `seqBZ` -/

private theorem length_hSeqForward (seedA : ℤ → ℤ) (p n : ℕ) :
    (hSeqForward seedA p n).length = 2 * p + 1 + n := by
  induction n with
  | zero => simp [hSeqForward]
  | succ n ih => simp [hSeqForward, ih, Nat.add_assoc]

private theorem getD_hSeqForward_le (seedA : ℤ → ℤ) (p m n i : ℕ) (hmn : m ≤ n)
    (hi : i < 2 * p + 1 + m) :
    (hSeqForward seedA p n).getD i 0 = (hSeqForward seedA p m).getD i 0 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have hlen : i < (hSeqForward seedA p n).length := by
      rw [length_hSeqForward]; omega
    rw [hSeqForward, List.getD_append _ _ _ _ hlen]
    exact ih

private theorem hSeqZ_of_mem (seedA : ℤ → ℤ) (p : ℕ) (z : ℤ)
    (hz1 : -(p : ℤ) ≤ z) (hz2 : z ≤ p) : hSeqZ seedA p z = seedA z := by
  unfold hSeqZ
  simp only [hz1, ↓reduceIte]
  have hN : (((z + p).toNat : ℕ) : ℤ) = z + p := Int.toNat_of_nonneg (by omega)
  have hlt : (z + p).toNat < 2 * p + 1 := by omega
  rw [getD_hSeqForward_le seedA p 0 (z + p).toNat (z + p).toNat (Nat.zero_le _) (by omega)]
  have h0 : hSeqForward seedA p 0 =
      (List.range (2 * p + 1)).map fun i => seedA ((i : ℤ) - p) := rfl
  rw [h0, List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp [← List.map_eq_flatMap]
  congr 1
  omega

private theorem forward_succ_getD (seedA : ℤ → ℤ) (p m : ℕ) :
    (hSeqForward seedA p (m + 1)).getD (2 * p + 1 + m) 0 =
      (hSeqForward seedA p m).getD (2 * p + m) 0 +
        (hSeqForward seedA p m).getD (p + 1 + m) 0 -
        (hSeqForward seedA p m).getD m 0 := by
  have hEq : hSeqForward seedA p (m + 1) =
      hSeqForward seedA p m ++
        [(hSeqForward seedA p m).getD (2 * p + m) 0 +
          (hSeqForward seedA p m).getD (p + 1 + m) 0 -
          (hSeqForward seedA p m).getD m 0] := rfl
  rw [hEq, List.getD_append_right _ _ _ _ (by rw [length_hSeqForward])]
  rw [show 2 * p + 1 + m - (hSeqForward seedA p m).length = 0 by
    rw [length_hSeqForward]; omega]
  rfl

private theorem hSeqZ_forward_rec (seedA : ℤ → ℤ) (p : ℕ) (hp : 1 ≤ p)
    (t : ℤ) (ht : (p : ℤ) < t) :
    hSeqZ seedA p t = hSeqZ seedA p (t - 1) + hSeqZ seedA p (t - p) -
      hSeqZ seedA p (t - 2 * p - 1) := by
  have hz0 : -(p : ℤ) ≤ t := by omega
  have hz1 : -(p : ℤ) ≤ t - 1 := by omega
  have hz2 : -(p : ℤ) ≤ t - p := by omega
  have hz3 : -(p : ℤ) ≤ t - 2 * p - 1 := by omega
  unfold hSeqZ
  simp only [hz0, hz1, hz2, hz3, ↓reduceIte]
  set m := (t - 2 * p - 1 + p).toNat with hm_def
  have hN : ((t + p).toNat : ℤ) = t + p := Int.toNat_of_nonneg (by omega)
  have hN1 : ((t - 1 + p).toNat : ℤ) = t - 1 + p := Int.toNat_of_nonneg (by omega)
  have hN2 : ((t - p + p).toNat : ℤ) = t - p + p := Int.toNat_of_nonneg (by omega)
  have hm : (m : ℤ) = t - 2 * p - 1 + p := Int.toNat_of_nonneg (by omega)
  have hN_eq : (t + p).toNat = 2 * p + 1 + m := by omega
  have hN1_eq : (t - 1 + p).toNat = 2 * p + m := by omega
  have hN2_eq : (t - p + p).toNat = p + 1 + m := by omega
  have hHt : (hSeqForward seedA p (t + p).toNat).getD (t + p).toNat 0 =
      (hSeqForward seedA p (m + 1)).getD (2 * p + 1 + m) 0 := by
    rw [getD_hSeqForward_le seedA p (m + 1) (t + p).toNat (t + p).toNat (by omega) (by omega),
      hN_eq]
  have hHt1 : (hSeqForward seedA p (t - 1 + p).toNat).getD (t - 1 + p).toNat 0 =
      (hSeqForward seedA p m).getD (2 * p + m) 0 := by
    rw [← getD_hSeqForward_le seedA p (t - 1 + p).toNat (t + p).toNat (t - 1 + p).toNat
        (by omega) (by omega),
      getD_hSeqForward_le seedA p m (t + p).toNat (t - 1 + p).toNat (by omega) (by omega),
      hN1_eq]
  have hHtp : (hSeqForward seedA p (t - p + p).toNat).getD (t - p + p).toNat 0 =
      (hSeqForward seedA p m).getD (p + 1 + m) 0 := by
    rw [← getD_hSeqForward_le seedA p (t - p + p).toNat (t + p).toNat (t - p + p).toNat
        (by omega) (by omega),
      getD_hSeqForward_le seedA p m (t + p).toNat (t - p + p).toNat (by omega) (by omega),
      hN2_eq]
  rw [hHt, forward_succ_getD, hHt1, hHtp]

private theorem seqAZ_of_mem_zero (p : ℕ) (z : ℤ)
    (hz1 : -(p : ℤ) ≤ z) (hz2 : z ≤ 0) : seqAZ p z = 0 := by
  unfold seqAZ
  rw [hSeqZ_of_mem _ p z hz1 (by omega)]
  simp [hz2]

private theorem seqAZ_of_mem_one (p : ℕ) (z : ℤ)
    (hz1 : 1 ≤ z) (hz2 : z ≤ p) : seqAZ p z = 1 := by
  unfold seqAZ
  rw [hSeqZ_of_mem _ p z (by omega) hz2]
  simp [show ¬(z ≤ 0) by omega]

private theorem seqAZ_forward_rec (p : ℕ) (hp : 1 ≤ p) (t : ℤ) (ht : (p : ℤ) < t) :
    seqAZ p t = seqAZ p (t - 1) + seqAZ p (t - p) - seqAZ p (t - 2 * p - 1) :=
  hSeqZ_forward_rec _ p hp t ht

private theorem seqBZ_of_mem_one (p : ℕ) (z : ℤ)
    (hz1 : 1 ≤ z) (hz2 : z ≤ p) : seqBZ p z = 1 := by
  unfold seqBZ
  rw [hSeqZ_of_mem _ p z (by omega) hz2]
  simp [show ¬(z ≤ 0) by omega]

private theorem seqBZ_of_mem_special (p : ℕ) (hp : 1 ≤ p) :
    seqBZ p (-(p : ℤ) + 1) = 1 := by
  unfold seqBZ
  rw [hSeqZ_of_mem _ p _ (by omega) (by omega)]
  simp [show -(p : ℤ) + 1 ≤ 0 by omega]

private theorem seqBZ_of_mem_zero (p : ℕ) (z : ℤ)
    (hz1 : -(p : ℤ) ≤ z) (hz2 : z ≤ 0) (hne : z ≠ -(p : ℤ) + 1) : seqBZ p z = 0 := by
  unfold seqBZ
  rw [hSeqZ_of_mem _ p z hz1 (by omega)]
  simp [hz2, hne]

private theorem seqBZ_forward_rec (p : ℕ) (hp : 1 ≤ p) (t : ℤ) (ht : (p : ℤ) < t) :
    seqBZ p t = seqBZ p (t - 1) + seqBZ p (t - p) - seqBZ p (t - 2 * p - 1) :=
  hSeqZ_forward_rec _ p hp t ht

/-! ### Theorem 4: Stride sums of generalized Leonardo `p`-numbers -/

/-- **Stride sums of the generalized Leonardo $p$-numbers.** Let $p \ge 1$ and $k \ge 1$ be
natural numbers, and let $\mathcal{L}_{p,k}$ denote the generalized Leonardo $p$-numbers
($\mathcal{L}_{p,k}(j) = 1$ for $0 \le j \le p$ and
$\mathcal{L}_{p,k}(j) = \mathcal{L}_{p,k}(j-1) + \mathcal{L}_{p,k}(j-p-1) + k$ for $j > p$).
Then for all natural numbers $m \le p$ and $n$, the sum
$S = \sum_{i=0}^{n} \mathcal{L}_{p,k}((p+1)i + m)$ satisfies
$S = \mathcal{L}_{p,k}((p+1)n + m + 1) - kn$ if $m < p$, and
$S = \mathcal{L}_{p,k}((p+1)(n+1)) - k(n+1) - 1$ if $m = p$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6, Theorem 4. -/
theorem sum_leonardoPK_stride (p k m n : ℕ)
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hm : m ≤ p) :
    ∑ i ∈ Finset.range (n + 1), leonardoPK p k ((p + 1) * i + m) =
      if m < p then
        leonardoPK p k ((p + 1) * n + m + 1) - (k : ℤ) * n
      else
        leonardoPK p k ((p + 1) * (n + 1)) - (k : ℤ) * (n + 1) - 1 := by
  have _ := hp
  have _ := hk
  induction n with
  | zero =>
    simp only [Finset.sum_range_one, Nat.zero_add, Nat.cast_zero, mul_zero, sub_zero, mul_one]
    by_cases hlt : m < p
    · rw [ite_eq_left hlt, leonardoPK_of_le p k m hm, leonardoPK_of_le p k (m + 1) (by omega)]
    · have hmeq : m = p := by omega
      subst m
      rw [ite_eq_right hlt, leonardoPK_of_le p k p le_rfl]
      have hrec := leonardoPK_recurrence p k 0
      simp only [Nat.add_zero] at hrec
      rw [leonardoPK_of_le p k p le_rfl, leonardoPK_of_le p k 0 (Nat.zero_le p)] at hrec
      omega
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hlt : m < p
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have hrec := leonardoPK_recurrence p k ((p + 1) * n + m + 1)
      have h1 : p + ((p + 1) * n + m + 1) + 1 = (p + 1) * (n + 1) + m + 1 := by ring
      have h2 : p + ((p + 1) * n + m + 1) = (p + 1) * (n + 1) + m := by ring
      rw [h1, h2] at hrec
      push_cast
      linear_combination -hrec
    · have hmeq : m = p := by omega
      subst m
      rw [ite_eq_right hlt, ite_eq_right hlt]
      have hrec := leonardoPK_recurrence p k ((p + 1) * (n + 1))
      have h1 : p + (p + 1) * (n + 1) + 1 = (p + 1) * (n + 1 + 1) := by ring
      have h2 : p + (p + 1) * (n + 1) = (p + 1) * (n + 1) + p := by ring
      rw [h1, h2] at hrec
      push_cast
      linear_combination -hrec

/-! ### Theorem 5 and Corollary 6: `F_p` and `A_p` -/

private theorem fibonacciP_eq_seqAZ_sub_all (p n : ℕ) (hp : 1 ≤ p) :
    (MetaMathlibExt.fibonacciP p n : ℤ) = seqAZ p (n : ℤ) - seqAZ p ((n : ℤ) - p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [fibonacciP_zero, Nat.cast_zero, zero_sub]
      rw [seqAZ_of_mem_zero p 0 (by omega) le_rfl, seqAZ_of_mem_zero p (-(p : ℤ)) le_rfl (by omega),
        sub_self]
    · by_cases hnp : n ≤ p
      · rw [fibonacciP_eq_one p n (by omega) hnp, Nat.cast_one,
          seqAZ_of_mem_one p (n : ℤ) (by omega) (by omega),
          seqAZ_of_mem_zero p ((n : ℤ) - p) (by omega) (by omega), sub_zero]
      · have hgt : p < n := by omega
        have hrec := seqAZ_forward_rec p hp (n : ℤ) (by omega)
        rw [fibonacciP_rec p n hgt, Nat.cast_add, ih (n - 1) (by omega),
          ih (n - p - 1) (by omega)]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
          Nat.cast_sub (by omega : 1 ≤ n - p), Nat.cast_sub (by omega : p ≤ n), Nat.cast_one]
        have h1 : ((n : ℤ) - p - 1) - p = (n : ℤ) - 2 * p - 1 := by ring
        have h2 : ((n : ℤ) - 1) - p = (n : ℤ) - p - 1 := by ring
        rw [h1, h2]
        linear_combination -hrec

/-- **Fibonacci $p$-numbers as differences of $A_p$.** For all natural numbers $p \ge 1$ and
$n \ge 1$, the Fibonacci $p$-number $F_p(n)$ equals $A_p(n) - A_p(n-p)$. Here
$A_p : \mathbb{Z} \to \mathbb{Z}$ is the sequence with $A_p(t) = 0$ for $-p \le t \le 0$,
$A_p(t) = 1$ for $1 \le t \le p$, and $A_p(t) = A_p(t-1) + A_p(t-p) - A_p(t-2p-1)$ for every
integer $t$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6, Theorem 5. -/
theorem fibonacciP_eq_seqAZ_sub (p n : ℕ) (hp : 1 ≤ p)
    (hn : 1 ≤ n) :
    (MetaMathlibExt.fibonacciP p n : ℤ) = seqAZ p (n : ℤ) - seqAZ p ((n : ℤ) - p) := by
  have _ := hn
  exact fibonacciP_eq_seqAZ_sub_all p n hp

/-- **The sequence $A_p$ as a sum of Fibonacci $p$-numbers.** For natural numbers $p$, $j$ and $m$
with $j < p$, the auxiliary sequence $A_p$ and the Fibonacci $p$-numbers $F_p$ satisfy
$A_p(mp + j) = \sum_{i=0}^{m} F_p(ip + j)$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Corollary 6. -/
theorem seqAZ_eq_sum_fibonacciP (p j m : ℕ) (hp : 1 ≤ p)
    (hj : j < p) :
    seqAZ p ((m * p + j : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (m + 1), (MetaMathlibExt.fibonacciP p (i * p + j) : ℤ) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Finset.sum_range_one]
    by_cases hj0 : j = 0
    · subst hj0
      rw [fibonacciP_zero, Nat.cast_zero, seqAZ_of_mem_zero p 0 (by omega) le_rfl]
    · rw [fibonacciP_eq_one p j (by omega) (by omega), Nat.cast_one,
        seqAZ_of_mem_one p j (by omega) (by omega)]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, fibonacciP_eq_seqAZ_sub_all p ((m + 1) * p + j) hp]
    have hsub : (((m + 1) * p + j : ℕ) : ℤ) - p = ((m * p + j : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsub]
    ring

/-! ### Propositions 7 and 8: Recurrences and relation between `A_p` and `B_p` -/

/-- **Recurrence for the sequence $A_p$.** For natural numbers $p \ge 2$ and $n \ge 1$, the
auxiliary sequence $A_p$ satisfies $A_p(n) = A_p(n-1) + A_p(n-p-1) + 1$ if
$n \equiv 1 \pmod p$, and $A_p(n) = A_p(n-1) + A_p(n-p-1)$ otherwise.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Proposition 7. -/
theorem seqAZ_recurrence (p n : ℕ) (hp : 2 ≤ p)
    (hn : 1 ≤ n) :
    seqAZ p (n : ℤ) =
      seqAZ p ((n : ℤ) - 1) + seqAZ p ((n : ℤ) - p - 1) +
        (if n % p = 1 % p then 1 else 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnp : n ≤ p
    · by_cases hn1 : n = 1
      · subst hn1
        simp only [Nat.cast_one, ↓reduceIte, sub_self]
        rw [seqAZ_of_mem_one p 1 le_rfl (by omega), seqAZ_of_mem_zero p 0 (by omega) le_rfl,
          seqAZ_of_mem_zero p (1 - (p : ℤ) - 1) (by omega) (by omega)]
        ring
      · have hmod : n % p ≠ 1 % p := by
          rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
          by_cases hne : n = p
          · subst hne; simp
          · rw [Nat.mod_eq_of_lt (by omega : n < p)]; omega
        rw [ite_eq_right hmod, seqAZ_of_mem_one p (n : ℤ) (by omega) (by omega),
          seqAZ_of_mem_one p ((n : ℤ) - 1) (by omega) (by omega),
          seqAZ_of_mem_zero p ((n : ℤ) - p - 1) (by omega) (by omega)]
        ring
    · have hgt : p < n := by omega
      have hrec := seqAZ_forward_rec p (by omega) (n : ℤ) (by omega)
      have hprev := ih (n - p) (by omega) (by omega)
      have hmod : (n - p) % p = n % p := by
        conv_rhs => rw [show n = (n - p) + p by omega, Nat.add_mod_right]
      rw [hmod, Nat.cast_sub (by omega : p ≤ n)] at hprev
      have h1 : (n : ℤ) - p - p - 1 = (n : ℤ) - 2 * p - 1 := by ring
      rw [h1] at hprev
      linear_combination hrec + hprev

/-- **Recurrence for the sequence $B_p$.** For natural numbers $p \ge 2$ and $n \ge 1$, the
auxiliary sequence $B_p$ satisfies $B_p(n) = B_p(n-1) + B_p(n-p-1) + \varepsilon$, where
$\varepsilon = 1$ if $n \equiv 1 \pmod p$, $\varepsilon = -1$ if $n \equiv 2 \pmod p$, and
$\varepsilon = 0$ otherwise. For $p = 2$ this means $\varepsilon = 1$ for odd $n$ and
$\varepsilon = -1$ for even $n$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Proposition 7. -/
theorem seqBZ_recurrence (p n : ℕ) (hp : 2 ≤ p)
    (hn : 1 ≤ n) :
    seqBZ p (n : ℤ) =
      seqBZ p ((n : ℤ) - 1) + seqBZ p ((n : ℤ) - p - 1) +
        (if n % p = 1 % p then 1 else if n % p = 2 % p then -1 else 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnp : n ≤ p
    · by_cases hn1 : n = 1
      · subst hn1
        simp only [Nat.cast_one, ↓reduceIte, sub_self]
        rw [seqBZ_of_mem_one p 1 le_rfl (by omega),
          seqBZ_of_mem_zero p 0 (by omega) le_rfl (by omega),
          seqBZ_of_mem_zero p (1 - (p : ℤ) - 1) (by omega) (by omega) (by omega)]
        ring
      · by_cases hn2 : n = 2
        · subst hn2
          have hne1 : 2 % p ≠ 1 % p := by
            rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
            by_cases hp2 : p = 2
            · subst hp2; decide
            · rw [Nat.mod_eq_of_lt (by omega : 2 < p)]; omega
          rw [ite_eq_right hne1, ite_eq_left rfl, Nat.cast_ofNat,
            seqBZ_of_mem_one p 2 (by omega) (by omega),
            seqBZ_of_mem_one p ((2 : ℤ) - 1) (by omega) (by omega),
            show (2 : ℤ) - p - 1 = -(p : ℤ) + 1 by ring,
            seqBZ_of_mem_special p (by omega)]
          ring
        · have hne1 : n % p ≠ 1 % p := by
            rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
            by_cases hne : n = p
            · subst n; simp
            · rw [Nat.mod_eq_of_lt (by omega : n < p)]; omega
          have hne2 : n % p ≠ 2 % p := by
            have hp3 : 3 ≤ p := by omega
            rw [Nat.mod_eq_of_lt (by omega : 2 < p)]
            by_cases hne : n = p
            · subst n; simp
            · rw [Nat.mod_eq_of_lt (by omega : n < p)]; omega
          rw [ite_eq_right hne1, ite_eq_right hne2,
            seqBZ_of_mem_one p (n : ℤ) (by omega) (by omega),
            seqBZ_of_mem_one p ((n : ℤ) - 1) (by omega) (by omega),
            seqBZ_of_mem_zero p ((n : ℤ) - p - 1) (by omega) (by omega) (by omega)]
          ring
    · have hgt : p < n := by omega
      have hrec := seqBZ_forward_rec p (by omega) (n : ℤ) (by omega)
      have hprev := ih (n - p) (by omega) (by omega)
      have hmod : (n - p) % p = n % p := by
        conv_rhs => rw [show n = (n - p) + p by omega, Nat.add_mod_right]
      rw [hmod, Nat.cast_sub (by omega : p ≤ n)] at hprev
      have h1 : (n : ℤ) - p - p - 1 = (n : ℤ) - 2 * p - 1 := by ring
      rw [h1] at hprev
      linear_combination hrec + hprev

/-- **Relation between the sequences $A_p$ and $B_p$.** For natural numbers $p \ge 2$ and $n$,
the auxiliary sequences $A_p$ and $B_p$ satisfy $A_p(n) = B_p(n+1) - 1$ if $p$ divides $n$, and
$A_p(n) = B_p(n+1)$ otherwise.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Proposition 8. -/
theorem seqAZ_eq_seqBZ (p n : ℕ) (hp : 2 ≤ p) :
    seqAZ p (n : ℤ) =
      if n % p = 0 then seqBZ p ((n : ℤ) + 1) - 1
      else seqBZ p ((n : ℤ) + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, Nat.zero_mod, ↓reduceIte, zero_add]
      rw [seqAZ_of_mem_zero p 0 (by omega) le_rfl, seqBZ_of_mem_one p 1 le_rfl (by omega)]
      ring
    · by_cases hlt : n < p
      · have hmod : n % p ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
        rw [ite_eq_right hmod, seqAZ_of_mem_one p (n : ℤ) (by omega) (by omega),
          seqBZ_of_mem_one p ((n : ℤ) + 1) (by omega) (by omega)]
      · by_cases hnp : n = p
        · subst n
          simp only [Nat.mod_self, ↓reduceIte]
          have hB := seqBZ_recurrence p (p + 1) hp (by omega)
          have h1 : (p + 1) % p = 1 % p := by rw [Nat.add_comm, Nat.add_mod_right]
          rw [ite_eq_left h1] at hB
          push_cast at hB
          rw [show (p : ℤ) + 1 - 1 = p by ring, show (p : ℤ) + 1 - p - 1 = 0 by ring,
            seqBZ_of_mem_one p p (by omega) le_rfl,
            seqBZ_of_mem_zero p 0 (by omega) le_rfl (by omega)] at hB
          rw [seqAZ_of_mem_one p p (by omega) le_rfl, hB]
          ring
        · have hgt : p + 1 ≤ n := by omega
          have hA := seqAZ_recurrence p n hp (by omega)
          have hB := seqBZ_recurrence p (n + 1) hp (by omega)
          have ih1 := ih (n - 1) (by omega)
          have ih2 := ih (n - p - 1) (by omega)
          push_cast at hB
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at ih1
          rw [Nat.cast_sub (by omega : 1 ≤ n - p), Nat.cast_sub (by omega : p ≤ n),
            Nat.cast_one] at ih2
          rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 - p - 1 = (n : ℤ) - p by ring]
            at hB
          rw [show (n : ℤ) - 1 + 1 = n by ring] at ih1
          rw [show (n : ℤ) - p - 1 + 1 = (n : ℤ) - p by ring] at ih2
          have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
          have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
          have hltp : n % p < p := Nat.mod_lt n (by omega)
          have hm1 : (n - p - 1) % p = (n - 1) % p := by
            conv_rhs => rw [show n - 1 = (n - p - 1) + p by omega, Nat.add_mod_right]
          rw [hm1] at ih2
          by_cases h0 : n % p = 0
          · have hprev : (n - 1) % p ≠ 0 := by
              have hdiv : p ∣ n := Nat.dvd_of_mod_eq_zero h0
              obtain ⟨q, hq⟩ := hdiv
              have hq1 : 1 ≤ q := by
                cases q with
                | zero => simp at hq; omega
                | succ _ => omega
              have : (n - 1) % p = p - 1 := by
                have heq : n - 1 = p * (q - 1) + (p - 1) := by
                  have : p * q = p * (q - 1) + p := by
                    rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
                  omega
                rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              omega
            have hsucc : (n + 1) % p = 1 % p := by
              rw [Nat.add_mod, h0, zero_add, Nat.mod_mod]
            rw [ite_eq_left h0]
            rw [ite_eq_right (by omega : n % p ≠ 1 % p)] at hA
            rw [ite_eq_left hsucc] at hB
            rw [ite_eq_right hprev] at ih1 ih2
            linear_combination hA - hB + ih1 + ih2
          · by_cases h1 : n % p = 1
            · have hprev : (n - 1) % p = 0 := by
                rw [show n - 1 = p * (n / p) by omega, Nat.mul_mod_right]
              have hsucc1 : (n + 1) % p ≠ 1 % p := by
                rw [h1p, Nat.add_mod, h1, h1p]
                by_cases hp2 : p = 2
                · subst hp2; decide
                · rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < p)]; omega
              have hsucc2 : (n + 1) % p = 2 % p := by
                rw [Nat.add_mod, h1, h1p]
              rw [ite_eq_right h0]
              rw [ite_eq_left (by omega : n % p = 1 % p)] at hA
              rw [ite_eq_right hsucc1, ite_eq_left hsucc2] at hB
              rw [ite_eq_left hprev] at ih1 ih2
              linear_combination hA - hB + ih1 + ih2
            · have hp3 : 3 ≤ p := by omega
              have hprev : (n - 1) % p ≠ 0 := by
                rw [show n - 1 = p * (n / p) + (n % p - 1) by omega, Nat.mul_add_mod,
                  Nat.mod_eq_of_lt (by omega)]
                omega
              have hsucc1 : (n + 1) % p ≠ 1 % p := by
                rw [h1p, Nat.add_mod, h1p]
                by_cases htop : n % p + 1 = p
                · rw [htop, Nat.mod_self]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hsucc2 : (n + 1) % p ≠ 2 % p := by
                rw [Nat.mod_eq_of_lt (by omega : 2 < p), Nat.add_mod, h1p]
                by_cases htop : n % p + 1 = p
                · rw [htop, Nat.mod_self]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [ite_eq_right h0]
              rw [ite_eq_right (by omega : n % p ≠ 1 % p)] at hA
              rw [ite_eq_right hsucc1, ite_eq_right hsucc2] at hB
              rw [ite_eq_right hprev] at ih1 ih2
              linear_combination hA - hB + ih1 + ih2

/-! ### Theorem 10 and Corollary 11: Hankel shift and convolution in `H(p)` -/

private theorem rMatrix_mul_companionQ (p : ℕ) (hp : 2 ≤ p) (H : ℤ → ℤ)
    (hH : ∀ n : ℤ, H n = H (n - 1) + H (n - p) - H (n - 2 * p - 1)) (m : ℕ) :
    rMatrix p H m * companionQ p = rMatrix p H (m + 1) := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases hb : b.val = 0
  · let z0 : Fin (2 * p + 1) := ⟨0, by omega⟩
    let zp : Fin (2 * p + 1) := ⟨p - 1, by omega⟩
    let z2 : Fin (2 * p + 1) := ⟨2 * p, by omega⟩
    have hne01 : z0 ≠ zp := by intro h; have := congrArg Fin.val h; dsimp [z0, zp] at this; omega
    have hne02 : z0 ≠ z2 := by intro h; have := congrArg Fin.val h; dsimp [z0, z2] at this; omega
    have hne12 : zp ≠ z2 := by intro h; have := congrArg Fin.val h; dsimp [zp, z2] at this; omega
    have hsub : (∑ k ∈ ({z0, zp, z2} : Finset (Fin (2 * p + 1))),
        rMatrix p H m a k * companionQ p k b) =
        ∑ k : Fin (2 * p + 1), rMatrix p H m a k * companionQ p k b := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hk0 : k.val ≠ 0 := fun h => hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have hkp : k.val ≠ p - 1 := fun h =>
        hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))))
      have hk2 : k.val ≠ 2 * p := fun h =>
        hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr (Fin.ext h))))))
      have hq : companionQ p k b = 0 := by
        simp only [companionQ, Matrix.of_apply, hb, hk0, hkp, hk2, and_false, false_or, ↓reduceIte]
        rw [ite_eq_right (by omega : 0 ≠ k.val + 1)]
      rw [hq, mul_zero]
    rw [← hsub, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    have hq0 : companionQ p z0 b = 1 := by
      simp only [companionQ, Matrix.of_apply, hb, z0, true_and]
      rw [ite_eq_right (by omega)]; simp
    have hqp : companionQ p zp b = 1 := by
      simp only [companionQ, Matrix.of_apply, hb, zp, true_and]
      rw [ite_eq_right (by omega)]; simp
    have hq2 : companionQ p z2 b = -1 := by
      simp only [companionQ, Matrix.of_apply, hb, z2, and_self, ↓reduceIte]
    rw [hq0, hqp, hq2]
    simp only [rMatrix, Matrix.of_apply, z0, zp, z2, hb, Nat.cast_zero, sub_zero, mul_one,
      mul_neg_one]
    have hrec := hH ((m : ℤ) + 1 - a.val)
    have hcast : (((m + 1 : ℕ) : ℤ) - a.val) = (m : ℤ) + 1 - a.val := by push_cast; ring
    have e1 : (m : ℤ) - a.val = (m : ℤ) + 1 - a.val - 1 := by ring
    have e2 : (m : ℤ) - a.val - ((p - 1 : ℕ) : ℤ) = (m : ℤ) + 1 - a.val - p := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    have e3 : (m : ℤ) - a.val - ((2 * p : ℕ) : ℤ) = (m : ℤ) + 1 - a.val - 2 * p - 1 := by
      push_cast; ring
    rw [hcast, e2, e3, e1]
    linear_combination -hrec
  · let k0 : Fin (2 * p + 1) := ⟨b.val - 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · have hq : companionQ p k0 b = 1 := by
        simp only [companionQ, Matrix.of_apply, k0]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hq, mul_one]
      simp only [rMatrix, Matrix.of_apply, k0]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ b.val), Nat.cast_one]
      push_cast
      ring
    · intro k _ hne
      have hk : b.val ≠ k.val + 1 := fun h => hne (Fin.ext (by dsimp [k0]; omega))
      have hq : companionQ p k b = 0 := by
        simp only [companionQ, Matrix.of_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hq, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ k0))

/-- **Powers of $Q_p$ shift the Hankel matrices $R_{p,m}$.** Let $p \ge 2$ be a natural number and
let $H : \mathbb{Z} \to \mathbb{Z}$ satisfy $H(t) = H(t-1) + H(t-p) - H(t-2p-1)$ for every
integer $t$. For a natural number $m$, let $R_{p,m}$ be the $(2p+1) \times (2p+1)$ integer matrix
whose $(a, b)$ entry is $H(m - a - b)$ for $0 \le a, b \le 2p$, and let $Q_p$ be the
$(2p+1) \times (2p+1)$ companion matrix with entries $1$ at $(0, 0)$, at $(p-1, 0)$ and on the
superdiagonal, $-1$ at $(2p, 0)$, and $0$ elsewhere. Then $R_{p,m} Q_p^n = R_{p,m+n}$ for all
natural numbers $m \ge 1$ and $n$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Theorem 10. -/
theorem rMatrix_mul_companionQ_pow (p : ℕ) (hp : 2 ≤ p)
    (H : ℤ → ℤ)
    (hH : ∀ n : ℤ, H n = H (n - 1) + H (n - p) - H (n - 2 * p - 1))
    (m n : ℕ) (hm : 1 ≤ m) :
    rMatrix p H m * companionQ p ^ n = rMatrix p H (m + n) := by
  have _ := hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, rMatrix_mul_companionQ p hp H hH (m + n),
      Nat.add_assoc]

/-- **Convolution identity for sequences in $H(p)$.** Let $p \ge 2$ be a natural number and let
$\mathcal{H} : \mathbb{Z} \to \mathbb{Z}$ be a sequence in $H(p)$, that is,
$\mathcal{H}(t) = \mathcal{H}(t-1) + \mathcal{H}(t-p) - \mathcal{H}(t-2p-1)$ for every integer
$t$. Then for all natural numbers $m \ge 1$ and $n \ge 1$,
$$
\mathcal{H}(m+n) = \mathcal{H}(m)A_p(n+1) + \sum_{i=1}^{p-1} \mathcal{H}(m-i)B_p(n-p+i+1) -
\sum_{i=0}^{p} \mathcal{H}(m-p-i)A_p(n-p+i),
$$
where $A_p, B_p : \mathbb{Z} \to \mathbb{Z}$ are the sequences in $H(p)$ with $A_p(t) = 1$ for
$1 \le t \le p$ and $A_p(t) = 0$ for $-p \le t \le 0$, and with $B_p(t) = 1$ for $1 \le t \le p$
and for $t = -p+1$ and $B_p(t) = 0$ for the other $-p \le t \le 0$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Corollary 11. -/
theorem h_add_eq (p : ℕ) (hp : 2 ≤ p) (H : ℤ → ℤ)
    (hH : ∀ n : ℤ, H n = H (n - 1) + H (n - p) - H (n - 2 * p - 1))
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    H ((m : ℤ) + n) =
      H (m : ℤ) * seqAZ p ((n : ℤ) + 1) +
        ∑ i ∈ Finset.Icc 1 (p - 1), H ((m : ℤ) - i) *
          seqBZ p ((n : ℤ) - p + i + 1) -
        ∑ i ∈ Finset.range (p + 1), H ((m : ℤ) - p - i) *
          seqAZ p ((n : ℤ) - p + i) := by
  have _ := hn
  let z0 : Fin (2 * p + 1) := ⟨0, by omega⟩
  have hentry := congrArg (fun M => M z0 z0)
    (rMatrix_mul_companionQ_pow p hp H hH m n hm)
  rw [Matrix.mul_apply] at hentry
  have hrhs : rMatrix p H (m + n) z0 z0 = H ((m : ℤ) + n) := by
    simp [rMatrix, z0]
  rw [hrhs] at hentry
  rw [← hentry]
  have hsum : (∑ k : Fin (2 * p + 1), rMatrix p H m z0 k * (companionQ p ^ n) k z0) =
      ∑ k ∈ Finset.range (2 * p + 1),
        H ((m : ℤ) - k) *
          (if k = 0 then seqAZ p ((n : ℤ) + 1)
          else if k ≤ p - 1 then seqBZ p ((n : ℤ) - p + k + 1)
          else -seqAZ p ((n : ℤ) - (2 * p - k))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [companionQ_pow_apply p n hp k z0]
    simp only [rMatrix, Matrix.of_apply, qPowEntry, z0, Nat.cast_zero, sub_zero]
    congr 1
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · by_cases hk1 : k.val ≤ p - 1
      · simp only [hk0, hk1, ↓reduceIte]
        congr 1; ring
      · simp only [hk0, hk1, ↓reduceIte]
  rw [hsum, show 2 * p + 1 = p + (p + 1) by omega, Finset.sum_range_add]
  have hfirst :
      (∑ k ∈ Finset.range p,
        H ((m : ℤ) - k) *
          (if k = 0 then seqAZ p ((n : ℤ) + 1)
          else if k ≤ p - 1 then seqBZ p ((n : ℤ) - p + k + 1)
          else -seqAZ p ((n : ℤ) - (2 * p - k)))) =
        H (m : ℤ) * seqAZ p ((n : ℤ) + 1) +
          ∑ i ∈ Finset.Icc 1 (p - 1), H ((m : ℤ) - i) * seqBZ p ((n : ℤ) - p + i + 1) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range (by omega)
    rw [hrg, Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, ↓reduceIte]
    rw [add_comm]
    congr 1
    have hIcc : Finset.Icc 1 (p - 1) =
        (Finset.range (p - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hi; exact ⟨i - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hIcc, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < p - 1 := Finset.mem_range.mp hj
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    rw [ite_eq_right (by omega : j + 1 ≠ 0), ite_eq_left (by omega : j + 1 ≤ p - 1)]
  have hsecond :
      (∑ i ∈ Finset.range (p + 1),
        H ((m : ℤ) - ↑(p + i)) *
          (if p + i = 0 then seqAZ p ((n : ℤ) + 1)
          else if p + i ≤ p - 1 then seqBZ p ((n : ℤ) - p + ↑(p + i) + 1)
          else -seqAZ p ((n : ℤ) - (2 * p - ↑(p + i))))) =
        -∑ i ∈ Finset.range (p + 1), H ((m : ℤ) - p - i) * seqAZ p ((n : ℤ) - p + i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_right (by omega : p + i ≠ 0), ite_eq_right (by omega : ¬p + i ≤ p - 1)]
    push_cast
    rw [show (m : ℤ) - (p + i) = (m : ℤ) - p - i by ring,
      show (n : ℤ) - (2 * p - (p + i)) = (n : ℤ) - p + i by ring]
    ring
  rw [hfirst, hsecond]
  ring

/-! ### Theorem 13: Honsberger-type identity for generalized Leonardo `p`-numbers -/

private theorem fibonacciP_uniform_rec (p : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    fibonacciP p (r + 1) = fibonacciP p r + fibonacciP p (r - p) := by
  by_cases hle : r + 1 ≤ p
  · rw [fibonacciP_eq_one p (r + 1) (by omega) hle,
      fibonacciP_eq_one p r hr (by omega), show r - p = 0 by omega, fibonacciP_zero]
  · rw [fibonacciP_rec p (r + 1) (by omega), show r + 1 - 1 = r by omega,
      show r + 1 - p - 1 = r - p by omega]

private theorem fibonacciP_telescope (p n k : ℕ) :
    fibonacciP p (n + 1) + ∑ j ∈ Finset.range k, fibonacciP p (n + j + 1 - p) =
      fibonacciP p (n + k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih,
      ← fibonacciP_uniform_rec p (n + k + 1) (by omega)]
    congr 1

private theorem fibonacciP_honsberger_all (p m n : ℕ) (hp : 1 ≤ p) :
    fibonacciP p (m + 1) * fibonacciP p (n + 2) +
        ∑ j ∈ Finset.range p, fibonacciP p (m + 1 - (j + 1)) * fibonacciP p (n + (j + 1) + 1 - p) =
      fibonacciP p (m + n + 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ p
    · have hfm1 : fibonacciP p (m + 1) = 1 := by
        by_cases hlt : m < p
        · exact fibonacciP_eq_one p (m + 1) (by omega) (by omega)
        · have hmeq : m = p := by omega
          subst m
          rw [fibonacciP_uniform_rec p p hp, fibonacciP_eq_one p p hp le_rfl,
            Nat.sub_self, fibonacciP_zero]
      have hsum :
          (∑ j ∈ Finset.range p,
              fibonacciP p (m + 1 - (j + 1)) * fibonacciP p (n + (j + 1) + 1 - p)) =
            ∑ j ∈ Finset.range m, fibonacciP p (n + 1 + j + 1 - p) := by
        calc
          _ = ∑ j ∈ Finset.range m,
                fibonacciP p (m + 1 - (j + 1)) * fibonacciP p (n + (j + 1) + 1 - p) := by
            symm
            refine Finset.sum_subset (Finset.range_mono hm) fun j _ hjm => ?_
            have hjm' : m ≤ j := by simpa [Finset.mem_range] using hjm
            rw [show m + 1 - (j + 1) = 0 by omega, fibonacciP_zero, zero_mul]
          _ = _ := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < m := Finset.mem_range.mp hj
            rw [fibonacciP_eq_one p (m + 1 - (j + 1)) (by omega) (by omega), one_mul]
            congr 1; omega
      rw [hfm1, one_mul, hsum]
      have ht := fibonacciP_telescope p (n + 1) m
      rwa [show n + 1 + 1 = n + 2 by omega, show n + 1 + m + 1 = m + n + 2 by omega] at ht
    · have hprev := ih (m - 1) (by omega)
      have hback := ih (m - p - 1) (by omega)
      have hfm := fibonacciP_uniform_rec p m (by omega)
      have hsum :
          (∑ j ∈ Finset.range p,
              fibonacciP p (m + 1 - (j + 1)) * fibonacciP p (n + (j + 1) + 1 - p)) =
            (∑ j ∈ Finset.range p,
              fibonacciP p ((m - 1) + 1 - (j + 1)) * fibonacciP p (n + (j + 1) + 1 - p)) +
            ∑ j ∈ Finset.range p,
              fibonacciP p ((m - p - 1) + 1 - (j + 1)) * fibonacciP p (n + (j + 1) + 1 - p) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < p := Finset.mem_range.mp hj
        rw [show m + 1 - (j + 1) = (m - 1 - j) + 1 by omega,
          fibonacciP_uniform_rec p (m - 1 - j) (by omega), add_mul,
          show (m - 1) + 1 - (j + 1) = m - 1 - j by omega,
          show (m - p - 1) + 1 - (j + 1) = m - 1 - j - p by omega]
      have hfinal := fibonacciP_uniform_rec p (m + n + 1) (by omega)
      rw [show m + n + 1 + 1 = m + n + 2 by omega] at hfinal
      rw [show (m - 1) + 1 = m by omega, show (m - 1) + n + 2 = m + n + 1 by omega] at hprev
      rw [show (m - p - 1) + 1 = m - p by omega,
        show (m - p - 1) + n + 2 = m + n + 1 - p by omega] at hback
      rw [show (m - 1) + 1 = m by omega, show (m - p - 1) + 1 = m - p by omega] at hsum
      rw [hfm, hsum, add_mul]
      omega

private theorem leonardoPKZ_sub_eq (p k m i : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    leonardoPKZ p k ((m : ℤ) - i) =
      ((k : ℤ) + 1) * (fibonacciP p (m + 1 - i) : ℤ) - k := by
  unfold leonardoPKZ
  by_cases h : i ≤ m
  · have hnn : (0 : ℤ) ≤ (m : ℤ) - i := by omega
    rw [ite_eq_left hnn, leonardoPK_eq p k _ hp hk,
      show ((m : ℤ) - i).toNat + 1 = m + 1 - i by omega]
  · have hneg : ¬((0 : ℤ) ≤ (m : ℤ) - i) := by omega
    rw [ite_eq_right hneg, show m + 1 - i = 0 by omega, fibonacciP_zero]
    simp

private theorem leonardoPKZ_sub_add_eq (p k n i : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    leonardoPKZ p k ((n : ℤ) - p + i) =
      ((k : ℤ) + 1) * (fibonacciP p (n + i + 1 - p) : ℤ) - k := by
  unfold leonardoPKZ
  by_cases h : p ≤ n + i
  · have hnn : (0 : ℤ) ≤ (n : ℤ) - p + i := by omega
    rw [ite_eq_left hnn, leonardoPK_eq p k _ hp hk,
      show ((n : ℤ) - p + i).toNat + 1 = n + i + 1 - p by omega]
  · have hneg : ¬((0 : ℤ) ≤ (n : ℤ) - p + i) := by omega
    rw [ite_eq_right hneg, show n + i + 1 - p = 0 by omega, fibonacciP_zero]
    simp

/-- **Honsberger-type identity for generalized Leonardo $p$-numbers.** Let $p$, $k$, $m$ and $n$
be natural numbers with $p, k, m, n \ge 1$. Write $\mathcal{L}$ for the generalized Leonardo
$p$-numbers $\mathcal{L}_{p,k}$, extended to negative integers by $\mathcal{L}(t) = -k$ for
$t < 0$. Then
$$
\mathcal{L}(m)\mathcal{L}(n+1) + \sum_{i=1}^{p} \mathcal{L}(m-i)\mathcal{L}(n-p+i) =
(k+1)\mathcal{L}(m+n+1) - k\bigl(\mathcal{L}(m+p) + \mathcal{L}(n+p+1)\bigr) + pk^2 + k.
$$

The arguments that occur are at least $-p$, and on $[-p, -1]$ the value $-k$ is the one forced by
the recurrence $\mathcal{L}(t) = \mathcal{L}(t-1) + \mathcal{L}(t-p-1) + k$ read backwards. The
paper prints the summation index as $j$ in $\mathcal{L}(m-j)$; it is corrected to $i$ here.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Theorem 13. -/
theorem leonardoPK_honsberger (p k m n : ℕ)
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    leonardoPK p k m * leonardoPK p k (n + 1) +
        ∑ i ∈ Finset.Icc 1 p, leonardoPKZ p k ((m : ℤ) - i) *
          leonardoPKZ p k ((n : ℤ) - p + i) =
      ((k : ℤ) + 1) * leonardoPK p k (m + n + 1) -
        (k : ℤ) * (leonardoPK p k (m + p) +
          leonardoPK p k (n + p + 1)) +
        (p : ℤ) * k ^ 2 + (k : ℤ) := by
  have _ := hm
  have _ := hn
  have hIcc : Finset.Icc 1 p = (Finset.range p).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hi; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one,
    leonardoPK_eq p k _ hp hk, leonardoPKZ_sub_eq p k m _ hp hk,
    leonardoPKZ_sub_add_eq p k n _ hp hk]
  have hquad :
      (∑ j ∈ Finset.range p,
        (((k : ℤ) + 1) * (fibonacciP p (m + 1 - (j + 1)) : ℤ) - k) *
          (((k : ℤ) + 1) * (fibonacciP p (n + (j + 1) + 1 - p) : ℤ) - k)) =
        ((k : ℤ) + 1) ^ 2 * ∑ j ∈ Finset.range p,
            (fibonacciP p (m + 1 - (j + 1)) : ℤ) * (fibonacciP p (n + (j + 1) + 1 - p) : ℤ) -
          (k : ℤ) * ((k : ℤ) + 1) * ∑ j ∈ Finset.range p, (fibonacciP p (m + 1 - (j + 1)) : ℤ) -
          (k : ℤ) * ((k : ℤ) + 1) * ∑ j ∈ Finset.range p, (fibonacciP p (n + (j + 1) + 1 - p) : ℤ) +
          (p : ℤ) * (k : ℤ) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpk : (p : ℤ) * (k : ℤ) ^ 2 = ∑ _j ∈ Finset.range p, (k : ℤ) ^ 2 := by
      simp [Finset.sum_const]
    rw [hpk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hhons : (fibonacciP p (m + 1) : ℤ) * (fibonacciP p (n + 2) : ℤ) +
      ∑ j ∈ Finset.range p,
        (fibonacciP p (m + 1 - (j + 1)) : ℤ) * (fibonacciP p (n + (j + 1) + 1 - p) : ℤ) =
      (fibonacciP p (m + n + 2) : ℤ) := by
    exact_mod_cast fibonacciP_honsberger_all p m n hp
  have hsumM : (fibonacciP p (m + 1) : ℤ) +
      ∑ j ∈ Finset.range p, (fibonacciP p (m + 1 - (j + 1)) : ℤ) =
      (fibonacciP p (m + p + 1) : ℤ) := by
    have ht : fibonacciP p (m + 1) + ∑ j ∈ Finset.range p, fibonacciP p (m + 1 - (j + 1)) =
        fibonacciP p (m + p + 1) := by
      rw [← fibonacciP_telescope p m p]
      congr 1
      refine Finset.sum_bij (fun j _ => p - 1 - j) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_)
        (fun j hj => ?_) (fun j hj => ?_)
      · have := Finset.mem_range.mp hj; exact Finset.mem_range.mpr (by omega)
      · have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
      · have := Finset.mem_range.mp hj
        exact ⟨p - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · have := Finset.mem_range.mp hj; congr 1; omega
    exact_mod_cast ht
  have hsumN : (fibonacciP p (n + 2) : ℤ) +
      ∑ j ∈ Finset.range p, (fibonacciP p (n + (j + 1) + 1 - p) : ℤ) =
      (fibonacciP p (n + p + 2) : ℤ) := by
    have ht : fibonacciP p (n + 2) + ∑ j ∈ Finset.range p, fibonacciP p (n + (j + 1) + 1 - p) =
        fibonacciP p (n + p + 2) := by
      have h := fibonacciP_telescope p (n + 1) p
      rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + p + 1 = n + p + 2 by omega] at h
      rw [← h]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; omega
    exact_mod_cast ht
  rw [hquad]
  have e1 : n + 1 + 1 = n + 2 := by omega
  have e2 : m + n + 1 + 1 = m + n + 2 := by omega
  have e3 : n + p + 1 + 1 = n + p + 2 := by omega
  rw [e1, e2, e3]
  linear_combination ((k : ℤ) + 1) ^ 2 * hhons - (k : ℤ) * ((k : ℤ) + 1) * hsumM -
    (k : ℤ) * ((k : ℤ) + 1) * hsumN

end MathlibExt.NumberTheory.LeonardoPWanted
