/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.NColorCompositionBinomialSum
public import MathlibExt.Combinatorics.Enumerative.NColorCompositions
public import MathlibExt.Combinatorics.Enumerative.TribonacciAlternateTail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Allowing or prohibiting two consecutive colors in `n`-color compositions

Closes all remaining statements from Brian Hopkins and Hua Wang, "Allowing or Prohibiting Two
Consecutive Colors in `n`-Color Compositions", *Journal of Integer Sequences* 27 (2024),
Article 24.7.8:

* Propositions 1, 6, 10, 11 (`ccoAllowedZ_recurrence`, `ccoAllowed_eq_sum`, `trib_eq_add_sum`,
  `ccoAllowed_three_add`, `ccoProhibitedZ_recurrence`);
* Theorems 2, 4, 5, 12, 13, 14 (`nonempty_equiv_colorCompAllowed_ternary`,
  `nonempty_equiv_colorCompAllowed_two_composition_mod_three`,
  `nonempty_equiv_colorCompAllowed_two_twoTypeComp`,
  `nonempty_equiv_colorCompProhibited_one_composition_mod_four`,
  `nonempty_equiv_colorCompProhibited_one_palindromic`,
  `ccoProhibited_one_three_mul`).

A unified weighted-composition formal power series engine `F * (1 - W) = 1` in `PowerSeries ℤ`
handles the generating functions for colored and restricted compositions, together with an explicit
bijection for Theorem 2 and a three-step recurrence for Theorems 5 and 14.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-- **n-color compositions with two prohibited consecutive colors.** For natural numbers $b$ and
$n$, $\mathrm{CCo}_{\widehat{b,b+1}}(n)$ is the set of $n$-color compositions of $n$ in which no
part has color $b$ or $b+1$: finite sequences of pairs $(k_1, c_1), \dots, (k_m, c_m)$ of natural
numbers (part $k_i$ with color $c_i$) such that $1 \le c_i \le k_i$, $c_i \ne b$ and
$c_i \ne b+1$ for every $i$, and $k_1 + \dots + k_m = n$. -/
def ColorCompProhibited (b n : ℕ) : Type :=
  { l : List (ℕ × ℕ) //
    (∀ pc ∈ l, 1 ≤ pc.2 ∧ pc.2 ≤ pc.1 ∧ pc.2 ≠ b ∧ pc.2 ≠ b + 1) ∧
      (l.map Prod.fst).sum = n }

/-- **n-color compositions without color 2.** For a natural number $n$, $\mathrm{CCo}_{\hat 2}(n)$
is the set of $n$-color compositions of $n$ in which no part has color $2$: finite sequences of
pairs $(k_1, c_1), \dots, (k_m, c_m)$ of natural numbers (part $k_i$ with color $c_i$) such that
$1 \le c_i \le k_i$ and $c_i \ne 2$ for every $i$, and $k_1 + \dots + k_m = n$. -/
def ColorCompProhibit2 (n : ℕ) : Type :=
  { l : List (ℕ × ℕ) //
    (∀ pc ∈ l, 1 ≤ pc.2 ∧ pc.2 ≤ pc.1 ∧ pc.2 ≠ 2) ∧
      (l.map Prod.fst).sum = n }

/-- **Number of n-color compositions with two prohibited consecutive colors.** For natural numbers
$b$ and $n$, $\mathrm{cco}_{\widehat{b,b+1}}(n)$ is the number of elements of
$\mathrm{CCo}_{\widehat{b,b+1}}(n)$, that is, the number of $n$-color compositions of $n$ in which
no part has color $b$ or $b+1$. -/
noncomputable def ccoProhibited (b n : ℕ) : ℕ :=
  Nat.card (ColorCompProhibited b n)

/-- **Count of n-color compositions avoiding color 2.** An $n$-color composition of a natural
number $n$ is a finite sequence of parts, each a positive integer $k$ carrying a color $c$ with
$1 \le c \le k$, whose sizes sum to $n$. For a natural number $n$, $\operatorname{cco}_{\hat 2}(n)$
is the number of $n$-color compositions of $n$ in which no part has color $2$. -/
noncomputable def ccoProhibit2 (n : ℕ) : ℕ :=
  Nat.card (ColorCompProhibit2 n)

/-- **Integer extension of the count of n-color compositions with two consecutive colors.** For
a natural number $b$, this is the function from the integers to the integers that sends
$n \ge 0$ to $\operatorname{cco}_{b,b+1}(n)$, the number of $n$-color compositions of $n$ in
which every part has color $b$ or $b+1$, and sends every $n < 0$ to $0$. -/
noncomputable def ccoAllowedZ (b : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (ccoAllowed b n.toNat : ℤ) else 0

/-- **Integer extension of the count of n-color compositions avoiding two consecutive colors.**
For a natural number $b$, this is the function from the integers to the integers that sends
$n \ge 0$ to $\operatorname{cco}_{\widehat{b,b+1}}(n)$, the number of $n$-color compositions of
$n$ in which no part has color $b$ or $b+1$, and sends every $n < 0$ to $0$. -/
noncomputable def ccoProhibitedZ (b : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (ccoProhibited b n.toNat : ℤ) else 0

/-- **Splitting a ternary string at its zeros, with a prefix.** For strings $w$ and $a$ over
$\{0, 1, 2\}$, write $w = s_0 \, 0 \, s_1 \, 0 \cdots 0 \, s_m$ where $m$ is the number of $0$s
in $w$ and each $s_i$ is a (possibly empty) string without $0$. The result is the list of strings
$a s_0, s_1, \dots, s_m$, in this order, where $a s_0$ is the concatenation of $a$ and $s_0$. -/
def splitZerosAux : List (Fin 3) → List (Fin 3) → List (List (Fin 3))
  | [], acc => [acc]
  | x :: xs, acc =>
      if x = 0 then acc :: splitZerosAux xs [] else
        splitZerosAux xs (acc ++ [x])

/-- **Splitting a ternary string at its zeros.** For a string $w$ over $\{0, 1, 2\}$, the list of
the segments of $w$ obtained by cutting at every $0$: the part before the first $0$, the parts
between consecutive $0$s and the part after the last $0$, in order and including empty parts.
A string with $m$ zeros gives $m + 1$ segments; the empty string gives one empty segment. -/
def splitZeros (w : List (Fin 3)) : List (List (Fin 3)) :=
  splitZerosAux w []

/-- **Admissible ternary strings.** For natural numbers $b$ and $n$, the strings $w$ over
$\{0, 1, 2\}$ of length $n - 1$ (truncated subtraction, so length $0$ when $n = 0$) such that
every segment of $w$ obtained by cutting at its zeros (before the first zero, between
consecutive zeros and after the last zero, empty segments included) either consists only of
$1$s and has length at least $b - 1$, or consists only of $2$s and has length at least $b$.
In particular an empty segment is allowed exactly when $b \le 1$.

This is the segment form of the conditions in Theorem 2 of Hopkins and Wang (no $12$ or $21$
subwords, run-length bounds, and separation of successive zeros). -/
def TernaryAdmissible (b n : ℕ) : Type :=
  { w : List (Fin 3) // w.length = n - 1 ∧
    ∀ seg ∈ splitZeros w,
      ((∀ x ∈ seg, x = 1) ∧ b - 1 ≤ seg.length) ∨
        ((∀ x ∈ seg, x = 2) ∧ b ≤ seg.length) }

/-- **Compositions with two types of part 1 and no equal adjacent 1s.** For a natural
number $n$, $C^*_{1,2}(n)$ is the set of compositions of $n$ whose parts are $1_1$, $1_2$
(two types of part of size $1$) and $2$, such that no two adjacent parts are parts $1$ of
the same type.

A composition is encoded as a list over the symbols $0$, $1$, $2$, where $0$ and $1$ stand
for $1_1$ and $1_2$ and the symbol $2$ stands for the part $2$. -/
def TwoTypeComp (n : ℕ) : Type :=
  { l : List (Fin 3) //
    (l.map (fun s => if s.val < 2 then 1 else 2)).sum = n ∧
      l.IsChain (fun x y => 2 ≤ x.val ∨ 2 ≤ y.val ∨ x ≠ y) }

namespace NColorCompositionsClosed

open PowerSeries

/-! ### Part 1: Finite cardinality and formal power series helpers -/

private theorem nonempty_equiv_of_nat_card_eq {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α = Nat.card β) : Nonempty (α ≃ β) := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  exact ⟨Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)⟩

private theorem eq_of_mul_eq_of_constantCoeff_one {F G Q : PowerSeries ℤ}
    (hQ : PowerSeries.constantCoeff Q = 1) (h : F * Q = G * Q) : F = G := by
  have hsub : (F - G) * Q = 0 := by rw [sub_mul, h, sub_self]
  suffices h0 : F - G = 0 from sub_eq_zero.mp h0
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hc : coeff n ((F - G) * Q) = 0 := by rw [hsub, map_zero]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at hc
    have hprev : ∑ k ∈ Finset.range n, coeff k (F - G) * coeff (n - k) Q = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [ih k (Finset.mem_range.mp hk), map_zero, zero_mul]
    rw [hprev, zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff, hQ, mul_one] at hc
    simpa using hc

private theorem coeff_X_pow_mul_ite (F : PowerSeries ℤ) (k n : ℕ) :
    coeff n ((X : PowerSeries ℤ) ^ k * F) = if k ≤ n then coeff (n - k) F else 0 :=
  coeff_X_pow_mul' F k n

private theorem coeff_mul_X_pow_ite (F : PowerSeries ℤ) (k n : ℕ) :
    coeff n (F * (X : PowerSeries ℤ) ^ k) = if k ≤ n then coeff (n - k) F else 0 := by
  rw [mul_comm]
  exact coeff_X_pow_mul_ite F k n

private theorem coeff_X_mul_ite (F : PowerSeries ℤ) (n : ℕ) :
    coeff n ((X : PowerSeries ℤ) * F) = if 1 ≤ n then coeff (n - 1) F else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul_ite F 1 n

private theorem coeff_mul_X_ite (F : PowerSeries ℤ) (n : ℕ) :
    coeff n (F * (X : PowerSeries ℤ)) = if 1 ≤ n then coeff (n - 1) F else 0 := by
  rw [mul_comm]
  exact coeff_X_mul_ite F n

private def geomSeries : PowerSeries ℤ := PowerSeries.mk fun _ => 1

private theorem one_sub_X_mul_geomSeries :
    (1 - (X : PowerSeries ℤ)) * geomSeries = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_mul_ite]
  cases n with
  | zero => simp [geomSeries]
  | succ n => simp [geomSeries]

private theorem one_sub_X_mul_tailStep (b : ℕ) (hb : 1 ≤ b) :
    (1 - (X : PowerSeries ℤ)) * PowerSeries.mk (fun k => if b ≤ k then (1 : ℤ) else 0) =
      (X : PowerSeries ℤ) ^ b := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_mul_ite, coeff_mk, coeff_mk, coeff_X_pow]
  by_cases hn : n = b
  · rw [hn, ite_eq_left rfl, ite_eq_left le_rfl, ite_eq_left hb,
      ite_eq_right (by omega : ¬ b ≤ b - 1), sub_zero]
  · rw [ite_eq_right hn]
    by_cases hlt : n < b
    · have h1 : ¬ b ≤ n := by omega
      have h2 : ¬ b ≤ n - 1 := by omega
      simp [h1, h2]
    · have h1 : b ≤ n := by omega
      have h2 : 1 ≤ n := by omega
      have h3 : b ≤ n - 1 := by omega
      simp [h1, h2, h3]

private theorem one_sub_X_sq_mul_idSeries :
    (1 - (X : PowerSeries ℤ)) ^ 2 * PowerSeries.mk (fun k => (k : ℤ)) =
      (X : PowerSeries ℤ) := by
  have h1 : (1 - (X : PowerSeries ℤ)) * PowerSeries.mk (fun k => (k : ℤ)) =
      PowerSeries.mk (fun k => if 1 ≤ k then (1 : ℤ) else 0) := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_mul_ite, coeff_mk, coeff_mk, coeff_mk]
    cases n with
    | zero => simp
    | succ n => push_cast; ring
  rw [sq, mul_assoc, h1, one_sub_X_mul_tailStep 1 le_rfl, pow_one]

private theorem coeff_geomSeries_pow (m i : ℕ) (hm : 1 ≤ m) :
    coeff i (geomSeries ^ m) = ((i + m - 1).choose (m - 1) : ℤ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [show i + r.succ - 1 = i + r by omega, show r.succ - 1 = r by omega]
  clear hm
  induction r generalizing i with
  | zero =>
    rw [pow_one, geomSeries, coeff_mk, Nat.choose_zero_right]
    rfl
  | succ r ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hg : ∀ k : ℕ, coeff k geomSeries = 1 := fun k => by simp [geomSeries]
    simp only [hg, mul_one]
    have hsum : ∑ j ∈ Finset.range (i + 1), coeff j (geomSeries ^ (r + 1)) =
        ∑ j ∈ Finset.range (i + 1), ((j + r).choose r : ℤ) :=
      Finset.sum_congr rfl fun j _ => ih j
    rw [hsum]
    norm_cast
    clear hsum ih
    induction i with
    | zero => simp
    | succ i ihi =>
      rw [Finset.sum_range_succ, ihi]
      have h1 : i + 1 + (r + 1) = (i + r + 1) + 1 := by omega
      have h2 : i + 1 + r = i + r + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ', add_comm, Nat.add_assoc]

private theorem coeff_one_add_X_pow (m j : ℕ) :
    coeff j ((1 + (X : PowerSeries ℤ)) ^ m) = (m.choose j : ℤ) := by
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ k : ℕ,
      coeff j ((X : PowerSeries ℤ) ^ k * 1 ^ (m - k) * (m.choose k : PowerSeries ℤ)) =
        if j = k then (m.choose k : ℤ) else 0 := by
    intro k
    rw [one_pow, mul_one, mul_comm,
      show (m.choose k : PowerSeries ℤ) = C (m.choose k : ℤ) by simp,
      coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hjm : j ≤ m
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      exact ite_eq_right (Ne.symm hkj)
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]
    exact Finset.sum_eq_zero fun k hk => by
      have hklt : k < m + 1 := Finset.mem_range.mp hk
      exact ite_eq_right (by omega)

/-! ### Part 2: Unified weighted compositions and their generating functions -/

private def WeightedComp (P : ℕ → ℕ → Prop) (n : ℕ) : Type :=
  { l : List (ℕ × ℕ) // (∀ pc ∈ l, P pc.1 pc.2) ∧ (l.map Prod.fst).sum = n }

private def weightedCompZeroEquiv (P : ℕ → ℕ → Prop) (hpos : ∀ k c, P k c → 1 ≤ k) :
    WeightedComp P 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], by simp⟩
  left_inv := by
    rintro ⟨l, hP, hsum⟩
    cases l with
    | nil => rfl
    | cons pc l =>
      have h1 := hpos pc.1 pc.2 (hP pc List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons] at hsum
      omega
  right_inv u := by cases u; rfl

private def weightedCompSplitEquiv (P : ℕ → ℕ → Prop) (hpos : ∀ k c, P k c → 1 ≤ k)
    (n : ℕ) (hn : 1 ≤ n) :
    WeightedComp P n ≃
      Σ i : Fin n, { c : ℕ // P (i.val + 1) c } × WeightedComp P (n - (i.val + 1)) where
  toFun
    | ⟨[], _, hsum⟩ => False.elim (by simp at hsum; omega)
    | ⟨(k, c) :: l, hP, hsum⟩ =>
      have hkc : P k c := hP (k, c) List.mem_cons_self
      have hk1 : 1 ≤ k := hpos k c hkc
      have hkl : ∀ pc ∈ l, P pc.1 pc.2 := fun pc hpc => hP pc (List.mem_cons_of_mem _ hpc)
      have hks : k + (l.map Prod.fst).sum = n := by simpa using hsum
      ⟨⟨k - 1, by omega⟩,
        ⟨⟨c, by rwa [Nat.sub_add_cancel hk1]⟩, ⟨l, hkl, by dsimp only; omega⟩⟩⟩
  invFun
    | ⟨i, ⟨c, hc⟩, ⟨l, hP, hsum⟩⟩ =>
      ⟨(i.val + 1, c) :: l,
        ⟨by
          intro pc hpc
          rcases List.mem_cons.mp hpc with rfl | hpc
          · exact hc
          · exact hP pc hpc,
         by
          simp only [List.map_cons, List.sum_cons]
          have hi : i.val + 1 ≤ n := i.isLt
          omega⟩⟩
  left_inv := by
    rintro ⟨l, hP, hsum⟩
    cases l with
    | nil => simp at hsum; omega
    | cons pc l =>
      obtain ⟨k, c⟩ := pc
      have hk1 : 1 ≤ k := hpos k c (hP (k, c) List.mem_cons_self)
      apply Subtype.ext
      simp [Nat.sub_add_cancel hk1]
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨c, hc⟩, ⟨l, hP, hsum⟩⟩
    ext <;> simp

private theorem weightedComp_finite (P : ℕ → ℕ → Prop)
    (hpos : ∀ k c, P k c → 1 ≤ k) (hfin : ∀ k, Finite { c : ℕ // P k c }) (n : ℕ) :
    Finite (WeightedComp P n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact Finite.of_equiv Unit (weightedCompZeroEquiv P hpos).symm
    | succ m =>
      have : ∀ i : Fin (m + 1),
          Finite ({ c : ℕ // P (i.val + 1) c } × WeightedComp P (m + 1 - (i.val + 1))) := by
        intro i
        have := hfin (i.val + 1)
        have := ih (m + 1 - (i.val + 1)) (by omega)
        infer_instance
      exact Finite.of_equiv _ (weightedCompSplitEquiv P hpos (m + 1) (by omega)).symm

private theorem weightedComp_card_zero (P : ℕ → ℕ → Prop) (hpos : ∀ k c, P k c → 1 ≤ k) :
    Nat.card (WeightedComp P 0) = 1 := by
  rw [Nat.card_congr (weightedCompZeroEquiv P hpos), Nat.card_unique]

private theorem weightedComp_card_pos (P : ℕ → ℕ → Prop)
    (hpos : ∀ k c, P k c → 1 ≤ k) (hfin : ∀ k, Finite { c : ℕ // P k c })
    (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (WeightedComp P n) =
      ∑ k ∈ Finset.Icc 1 n,
        Nat.card { c : ℕ // P k c } * Nat.card (WeightedComp P (n - k)) := by
  have : ∀ i : Fin n,
      Finite ({ c : ℕ // P (i.val + 1) c } × WeightedComp P (n - (i.val + 1))) := by
    intro i
    have := hfin (i.val + 1)
    have := weightedComp_finite P hpos hfin (n - (i.val + 1))
    infer_instance
  rw [Nat.card_congr (weightedCompSplitEquiv P hpos n hn), Nat.card_sigma]
  simp only [Nat.card_prod]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    Nat.card { c : ℕ // P (i + 1) c } * Nat.card (WeightedComp P (n - (i + 1))))]
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    dsimp only at h
    omega
  · intro k hk
    have ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro i _; rfl

private theorem weightedComp_genFun (P : ℕ → ℕ → Prop)
    (hpos : ∀ k c, P k c → 1 ≤ k) (hfin : ∀ k, Finite { c : ℕ // P k c }) :
    PowerSeries.mk (fun n => (Nat.card (WeightedComp P n) : ℤ)) *
      (1 - PowerSeries.mk (fun k => (Nat.card { c : ℕ // P k c } : ℤ))) = 1 := by
  have hw0 : Nat.card { c : ℕ // P 0 c } = 0 := by
    have : IsEmpty { c : ℕ // P 0 c } := ⟨fun ⟨c, hc⟩ => by have := hpos 0 c hc; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases n with
  | zero =>
    simp [weightedComp_card_zero P hpos, hw0]
  | succ m =>
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, coeff_mk, hw0, Nat.cast_zero, mul_zero, add_zero]
    rw [weightedComp_card_pos P hpos hfin (m + 1) (by omega)]
    have hsum : ∑ k ∈ Finset.range (m + 1),
        (Nat.card (WeightedComp P k) : ℤ) * (Nat.card { c : ℕ // P (m + 1 - k) c } : ℤ) =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (Nat.card { c : ℕ // P j c } : ℤ) * (Nat.card (WeightedComp P (m + 1 - j)) : ℤ) := by
      refine Finset.sum_nbij (fun k => m + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        have := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k1 hk1 k2 hk2 h
        have := Finset.mem_range.mp hk1
        have := Finset.mem_range.mp hk2
        dsimp only at h
        omega
      · intro j hj
        have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
        exact ⟨m + 1 - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro k hk
        have := Finset.mem_range.mp hk
        rw [show m + 1 - (m + 1 - k) = k by omega, mul_comm]
    rw [hsum]
    push_cast
    ring

private theorem card_subtype_of_mem_Icc {k : ℕ} {Q : ℕ → Prop} [DecidablePred Q]
    (hQ : ∀ c, Q c → 1 ≤ c ∧ c ≤ k) :
    Finite { c : ℕ // Q c } ∧
      Nat.card { c : ℕ // Q c } = ((Finset.Icc 1 k).filter Q).card := by
  let e : { c : ℕ // Q c } ≃ { c : ℕ // c ∈ (Finset.Icc 1 k).filter Q } :=
    { toFun := fun ⟨c, hc⟩ => ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hQ c hc), hc⟩⟩
      invFun := fun ⟨c, hc⟩ => ⟨c, (Finset.mem_filter.mp hc).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_eq_finsetCard]⟩

private theorem card_filter_eq_Icc (k m : ℕ) :
    ((Finset.Icc 1 k).filter (fun c => c = m)).card = if 1 ≤ m ∧ m ≤ k then 1 else 0 := by
  by_cases hm : 1 ≤ m ∧ m ≤ k
  · have hmem : m ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr hm
    rw [ite_eq_left hm, Finset.filter_eq' (Finset.Icc 1 k) m, ite_eq_left hmem,
      Finset.card_singleton]
  · have hmem : m ∉ Finset.Icc 1 k := fun h => hm (Finset.mem_Icc.mp h)
    rw [ite_eq_right hm, Finset.filter_eq' (Finset.Icc 1 k) m, ite_eq_right hmem,
      Finset.card_empty]

private def restrictedCompEquiv (Q : ℕ → Prop) (n : ℕ) :
    { c : Composition n // ∀ k ∈ c.blocks, Q k } ≃
      WeightedComp (fun k c => 1 ≤ k ∧ Q k ∧ c = 0) n where
  toFun c :=
    ⟨c.val.blocks.map (fun k => (k, 0)),
      ⟨by
        intro pc hpc
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpc
        exact ⟨c.val.blocks_pos hk, c.property k hk, rfl⟩,
       by
        rw [List.map_map]
        have hcomp : Prod.fst ∘ (fun k : ℕ => (k, 0)) = id := rfl
        rw [hcomp, List.map_id, c.val.blocks_sum]⟩⟩
  invFun l :=
    ⟨⟨l.val.map Prod.fst,
      by
        intro k hk
        obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hk
        exact (l.property.1 pc hpc).1,
      l.property.2⟩,
      by
        intro k hk
        obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hk
        exact (l.property.1 pc hpc).2.1⟩
  left_inv c := by
    apply Subtype.ext
    apply Composition.ext
    change (c.val.blocks.map (fun k => (k, 0))).map Prod.fst = c.val.blocks
    rw [List.map_map]
    have hcomp : Prod.fst ∘ (fun k : ℕ => (k, 0)) = id := rfl
    rw [hcomp, List.map_id]
  right_inv l := by
    apply Subtype.ext
    change (l.val.map Prod.fst).map (fun k => (k, 0)) = l.val
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l.val]
    exact List.map_congr_left fun pc hpc => by
      have h0 := (l.property.1 pc hpc).2.2
      exact Prod.ext rfl h0.symm

private theorem restrictedComp_genFun (Q : ℕ → Prop) [DecidablePred Q] :
    PowerSeries.mk (fun n => (Nat.card { c : Composition n // ∀ k ∈ c.blocks, Q k } : ℤ)) *
      (1 - PowerSeries.mk (fun k => if 1 ≤ k ∧ Q k then (1 : ℤ) else 0)) = 1 := by
  let P (k c : ℕ) : Prop := 1 ≤ k ∧ Q k ∧ c = 0
  have hpos : ∀ k c, P k c → 1 ≤ k := fun _ _ h => h.1
  have hfin : ∀ k, Finite { c : ℕ // P k c } := fun k => by
    by_cases hk : 1 ≤ k ∧ Q k
    · exact Finite.of_equiv Unit
        { toFun := fun _ => ⟨0, hk.1, hk.2, rfl⟩
          invFun := fun _ => ()
          left_inv := fun u => by cases u; rfl
          right_inv := fun ⟨c, hc⟩ => Subtype.ext hc.2.2.symm }
    · have : IsEmpty { c : ℕ // P k c } := ⟨fun ⟨_, hc⟩ => hk ⟨hc.1, hc.2.1⟩⟩
      infer_instance
  have hcard : (fun n => (Nat.card { c : Composition n // ∀ k ∈ c.blocks, Q k } : ℤ)) =
      (fun n => (Nat.card (WeightedComp P n) : ℤ)) :=
    funext fun n => congrArg Nat.cast (Nat.card_congr (restrictedCompEquiv Q n))
  have hw : (fun k => (Nat.card { c : ℕ // P k c } : ℤ)) =
      (fun k => if 1 ≤ k ∧ Q k then (1 : ℤ) else 0) := by
    funext k
    by_cases hk : 1 ≤ k ∧ Q k
    · have e : { c : ℕ // P k c } ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, hk.1, hk.2, rfl⟩
          left_inv := fun ⟨c, hc⟩ => Subtype.ext hc.2.2.symm
          right_inv := fun u => by cases u; rfl }
      rw [Nat.card_congr e, Nat.card_unique, ite_eq_left hk]
      rfl
    · have : IsEmpty { c : ℕ // P k c } := ⟨fun ⟨_, hc⟩ => hk ⟨hc.1, hc.2.1⟩⟩
      rw [Nat.card_eq_zero.mpr (Or.inl this), ite_eq_right hk]
      rfl
  rw [hcard, ← hw]
  exact weightedComp_genFun P hpos hfin

/-! ### Part 3: Allowed two consecutive colors (Propositions 1, 10 and Theorem 4) -/

private def AllowedP (b k c : ℕ) : Prop :=
  1 ≤ c ∧ c ≤ k ∧ (c = b ∨ c = b + 1)

private theorem allowedP_weight (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    Finite { c : ℕ // AllowedP b k c } ∧
      (Nat.card { c : ℕ // AllowedP b k c } : ℤ) =
        (if b ≤ k then (1 : ℤ) else 0) + (if b + 1 ≤ k then 1 else 0) := by
  have : DecidablePred (AllowedP b k) := fun _ => Classical.propDecidable _
  have ⟨hfin, hcard⟩ := card_subtype_of_mem_Icc (k := k) (Q := AllowedP b k) fun c hc =>
    ⟨hc.1, hc.2.1⟩
  refine ⟨hfin, ?_⟩
  rw [hcard]
  have hfilt : (Finset.Icc 1 k).filter (AllowedP b k) =
      (Finset.Icc 1 k).filter (fun c => c = b) ∪
        (Finset.Icc 1 k).filter (fun c => c = b + 1) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, AllowedP]
    tauto
  have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun c => c = b))
      ((Finset.Icc 1 k).filter (fun c => c = b + 1)) := by
    rw [Finset.disjoint_filter]
    intro c _ h1 h2
    omega
  rw [hfilt, Finset.card_union_of_disjoint hdisj, card_filter_eq_Icc, card_filter_eq_Icc]
  have h1 : (1 ≤ b ∧ b ≤ k) ↔ b ≤ k := ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
  have h2 : (1 ≤ b + 1 ∧ b + 1 ≤ k) ↔ b + 1 ≤ k := ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  simp only [h1, h2]
  split_ifs <;> rfl

private theorem colorCompAllowed_finite (b : ℕ) (hb : 1 ≤ b) (n : ℕ) :
    Finite (ColorCompAllowed b n) :=
  weightedComp_finite (AllowedP b) (fun _ _ h => le_trans h.1 h.2.1)
    (fun k => (allowedP_weight b hb k).1) n

private noncomputable def ccoAllowedSeries (b : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (ccoAllowed b n : ℤ)

private theorem ccoAllowedSeries_mul_one_sub_W (b : ℕ) (hb : 1 ≤ b) :
    ccoAllowedSeries b *
      (1 - PowerSeries.mk (fun k =>
        (if b ≤ k then (1 : ℤ) else 0) + (if b + 1 ≤ k then 1 else 0))) = 1 := by
  have hw : (fun k => (Nat.card { c : ℕ // AllowedP b k c } : ℤ)) =
      (fun k => (if b ≤ k then (1 : ℤ) else 0) + (if b + 1 ≤ k then 1 else 0)) :=
    funext fun k => (allowedP_weight b hb k).2
  rw [← hw]
  exact weightedComp_genFun (AllowedP b) (fun _ _ h => le_trans h.1 h.2.1)
    (fun k => (allowedP_weight b hb k).1)

private theorem ccoAllowedSeries_eq (b : ℕ) (hb : 1 ≤ b) :
    ccoAllowedSeries b * (1 - X - X ^ b - X ^ (b + 1)) = 1 - X := by
  let W : PowerSeries ℤ := PowerSeries.mk fun k =>
    (if b ≤ k then (1 : ℤ) else 0) + (if b + 1 ≤ k then 1 else 0)
  have hW : (1 - (X : PowerSeries ℤ)) * W = X ^ b + X ^ (b + 1) := by
    have hsplit : W = PowerSeries.mk (fun k => if b ≤ k then (1 : ℤ) else 0) +
        PowerSeries.mk (fun k => if b + 1 ≤ k then (1 : ℤ) else 0) := by
      ext k; simp [W]
    rw [hsplit, mul_add, one_sub_X_mul_tailStep b hb,
      one_sub_X_mul_tailStep (b + 1) (by omega)]
  have hfactor : (1 - (X : PowerSeries ℤ)) * (1 - W) = 1 - X - X ^ b - X ^ (b + 1) := by
    rw [mul_sub, mul_one, hW]
    ring
  rw [← hfactor, mul_comm (1 - X) (1 - W), ← mul_assoc,
    ccoAllowedSeries_mul_one_sub_W b hb, one_mul]

private theorem ccoAllowedZ_of_nat (b n : ℕ) :
    ccoAllowedZ b (n : ℤ) = (ccoAllowed b n : ℤ) := by
  simp [ccoAllowedZ]

private theorem ccoAllowedZ_of_neg (b : ℕ) {n : ℤ} (hn : n < 0) :
    ccoAllowedZ b n = 0 := by
  simp [ccoAllowedZ, show ¬ 0 ≤ n by omega]

private theorem ccoAllowed_zero (b : ℕ) : ccoAllowed b 0 = 1 :=
  weightedComp_card_zero (AllowedP b) (fun _ _ h => le_trans h.1 h.2.1)

private theorem ccoAllowed_of_lt (b n : ℕ) (_hb : 1 ≤ b) (hn1 : 1 ≤ n) (hnb : n < b) :
    ccoAllowed b n = 0 := by
  have : IsEmpty (ColorCompAllowed b n) := by
    refine ⟨fun ⟨l, hP, hsum⟩ => ?_⟩
    cases l with
    | nil => simp at hsum; omega
    | cons pc l =>
      have h1 := hP pc List.mem_cons_self
      simp only [List.map_cons, List.sum_cons] at hsum
      omega
  exact Nat.card_eq_zero.mpr (Or.inl this)

private theorem ccoAllowed_self (b : ℕ) (hb : 1 ≤ b) : ccoAllowed b b = 1 := by
  have heq := congrArg (coeff b) (ccoAllowedSeries_eq b hb)
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_ite, coeff_mul_X_pow_ite,
    ccoAllowedSeries, coeff_mk, coeff_one, coeff_X] at heq
  by_cases hb1 : b = 1
  · subst hb1
    have h1 := ccoAllowed_one_eq_sum 1 le_rfl
    simpa using h1
  · have hlt1 : b - 1 < b := by omega
    have hpos1 : 1 ≤ b - 1 := by omega
    have h0 : ccoAllowed b 0 = 1 := ccoAllowed_zero b
    have hm1 : ccoAllowed b (b - 1) = 0 := ccoAllowed_of_lt b (b - 1) hb hpos1 hlt1
    have hne0 : b ≠ 0 := by omega
    have hne1 : b ≠ 1 := hb1
    have hnb1 : ¬ b + 1 ≤ b := by omega
    simp only [hb, le_rfl, hnb1, ite_true, ite_false, h0, hm1, hne0, hne1,
      Nat.sub_self, Nat.cast_zero, Nat.cast_one] at heq
    omega

private theorem ccoAllowed_succ_self_of_two_le (b : ℕ) (hb : 2 ≤ b) :
    ccoAllowed b (b + 1) = 2 := by
  have heq := congrArg (coeff (b + 1)) (ccoAllowedSeries_eq b (by omega))
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_ite, coeff_mul_X_pow_ite,
    ccoAllowedSeries, coeff_mk, coeff_one, coeff_X] at heq
  have h0 : ccoAllowed b 0 = 1 := ccoAllowed_zero b
  have hb0 : ccoAllowed b b = 1 := ccoAllowed_self b (by omega)
  have h1 : ccoAllowed b 1 = 0 := ccoAllowed_of_lt b 1 (by omega) le_rfl (by omega)
  have hne0 : b + 1 ≠ 0 := by omega
  have hne1 : b + 1 ≠ 1 := by omega
  have h1le : 1 ≤ b + 1 := by omega
  have hble : b ≤ b + 1 := by omega
  simp only [h1le, hble, le_rfl, ite_true, ite_false, hne0, hne1,
    Nat.add_sub_cancel, Nat.sub_self, show b + 1 - b = 1 by omega,
    h0, hb0, h1, Nat.cast_zero, Nat.cast_one] at heq
  omega

private theorem ccoAllowed_recurrence_nat (b : ℕ) (hb : 1 ≤ b) (n : ℕ) (hn : 2 ≤ n) :
    (ccoAllowed b n : ℤ) = (ccoAllowed b (n - 1) : ℤ) +
      (if b ≤ n then (ccoAllowed b (n - b) : ℤ) else 0) +
      (if b + 1 ≤ n then (ccoAllowed b (n - (b + 1)) : ℤ) else 0) := by
  have heq := congrArg (coeff n) (ccoAllowedSeries_eq b hb)
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_ite, coeff_mul_X_pow_ite,
    ccoAllowedSeries, coeff_mk, coeff_one, coeff_X] at heq
  have h1 : 1 ≤ n := by omega
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  simp only [h1, hne0, hne1, ite_true, ite_false] at heq
  linarith

/-! ### Part 4: Ternary string bijection (Theorem 2) -/

private theorem splitZerosAux_append (w acc pre : List (Fin 3)) :
    splitZerosAux w (pre ++ acc) =
      match splitZerosAux w acc with
      | [] => []
      | s :: ss => (pre ++ s) :: ss := by
  induction w generalizing acc with
  | nil => simp [splitZerosAux]
  | cons x xs ih =>
    simp only [splitZerosAux]
    split_ifs with hx
    · rfl
    · rw [List.append_assoc, ih (acc ++ [x])]

private theorem splitZerosAux_zero_free (seg : List (Fin 3)) (h0 : (0 : Fin 3) ∉ seg)
    (acc : List (Fin 3)) :
    splitZerosAux seg acc = [acc ++ seg] := by
  induction seg generalizing acc with
  | nil => simp [splitZerosAux]
  | cons x xs ih =>
    have hx : x ≠ 0 := fun h => h0 (by simp [h])
    have hxs : (0 : Fin 3) ∉ xs := fun h => h0 (List.mem_cons_of_mem x h)
    simp only [splitZerosAux, ite_eq_right hx]
    rw [ih hxs (acc ++ [x]), List.append_assoc]
    rfl

private theorem splitZerosAux_append_zero (seg rest : List (Fin 3)) (h0 : (0 : Fin 3) ∉ seg)
    (acc : List (Fin 3)) :
    splitZerosAux (seg ++ (0 : Fin 3) :: rest) acc = (acc ++ seg) :: splitZerosAux rest [] := by
  induction seg generalizing acc with
  | nil => simp [splitZerosAux]
  | cons x xs ih =>
    have hx : x ≠ 0 := fun h => h0 (by simp [h])
    have hxs : (0 : Fin 3) ∉ xs := fun h => h0 (List.mem_cons_of_mem x h)
    simp only [List.cons_append, splitZerosAux, ite_eq_right hx]
    rw [ih hxs (acc ++ [x]), List.append_assoc]
    rfl

private theorem splitZeros_intercalate (segs : List (List (Fin 3)))
    (hne : segs ≠ []) (h0 : ∀ s ∈ segs, (0 : Fin 3) ∉ s) :
    splitZeros (List.intercalate [0] segs) = segs := by
  induction segs with
  | nil => exact False.elim (hne rfl)
  | cons s ss ih =>
    cases ss with
    | nil =>
      simp only [List.intercalate, List.intersperse, List.flatten_cons, List.flatten_nil,
        List.append_nil, splitZeros]
      rw [splitZerosAux_zero_free s (h0 s List.mem_cons_self) [], List.nil_append]
    | cons t ts =>
      have hrec : List.intercalate [0] (s :: t :: ts) =
          s ++ (0 : Fin 3) :: List.intercalate [0] (t :: ts) := by
        simp [List.intercalate, List.intersperse]
      rw [hrec, splitZeros, splitZerosAux_append_zero s _ (h0 s List.mem_cons_self) [],
        List.nil_append]
      congr 1
      exact ih (List.cons_ne_nil t ts) (fun u hu => h0 u (List.mem_cons_of_mem s hu))

private theorem splitZerosAux_ne_nil (w acc : List (Fin 3)) : splitZerosAux w acc ≠ [] := by
  induction w generalizing acc with
  | nil => simp [splitZerosAux]
  | cons x xs ih =>
    simp only [splitZerosAux]
    split_ifs
    · exact List.cons_ne_nil _ _
    · exact ih (acc ++ [x])

private theorem intercalate_splitZerosAux (w acc : List (Fin 3)) :
    List.intercalate [0] (splitZerosAux w acc) = acc ++ w := by
  induction w generalizing acc with
  | nil => simp [splitZerosAux, List.intercalate]
  | cons x xs ih =>
    simp only [splitZerosAux]
    split_ifs with hx
    · subst hx
      cases h : splitZerosAux xs [] with
      | nil => exact False.elim (splitZerosAux_ne_nil xs [] h)
      | cons s ss =>
        have hrec : List.intercalate [0] (acc :: s :: ss) =
            acc ++ (0 : Fin 3) :: List.intercalate [0] (s :: ss) := by
          simp [List.intercalate, List.intersperse]
        rw [hrec, ← h, ih []]
        simp
    · rw [ih (acc ++ [x]), List.append_assoc]
      rfl

private theorem intercalate_splitZeros (w : List (Fin 3)) :
    List.intercalate [0] (splitZeros w) = w := by
  simpa [splitZeros] using intercalate_splitZerosAux w []

private theorem length_intercalate_add_one (segs : List (List (Fin 3))) (hne : segs ≠ []) :
    (List.intercalate [0] segs).length + 1 = (segs.map (fun s => s.length + 1)).sum := by
  induction segs with
  | nil => exact False.elim (hne rfl)
  | cons s ss ih =>
    cases ss with
    | nil => simp [List.intercalate]
    | cons t ts =>
      have hrec : List.intercalate [0] (s :: t :: ts) =
          s ++ (0 : Fin 3) :: List.intercalate [0] (t :: ts) := by
        simp [List.intercalate, List.intersperse]
      rw [hrec, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      have htail := ih (List.cons_ne_nil t ts)
      omega

private def partToSeg (b : ℕ) (pc : ℕ × ℕ) : List (Fin 3) :=
  if pc.2 = b then List.replicate (pc.1 - 1) 1 else List.replicate (pc.1 - 1) 2

private def segToPart (b : ℕ) (seg : List (Fin 3)) : ℕ × ℕ :=
  (seg.length + 1, if seg.all (fun x => decide (x = 1)) then b else b + 1)

private def colorCompToTernary (b n : ℕ) (_hb : 1 ≤ b) (hn : 1 ≤ n)
    (p : ColorCompAllowed b n) : TernaryAdmissible b n := by
  let segs := p.val.map (partToSeg b)
  have hne_p : p.val ≠ [] := by
    intro h
    have hs := p.property.2
    rw [h] at hs
    simp at hs
    omega
  have hne : segs ≠ [] := by simp [segs, hne_p]
  have h0 : ∀ s ∈ segs, (0 : Fin 3) ∉ s := by
    intro s hs
    obtain ⟨pc, _, rfl⟩ := List.mem_map.mp hs
    simp only [partToSeg]
    split_ifs <;> intro hm <;>
      have hval := List.eq_of_mem_replicate hm <;>
      exact (by decide : (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2) |> fun h => by
        first | exact h.1 hval | exact h.2 hval
  have hlen : (List.intercalate [0] segs).length = n - 1 := by
    have h1 := length_intercalate_add_one segs hne
    have h2 : (segs.map (fun s => s.length + 1)).sum = n := by
      dsimp only [segs]
      rw [List.map_map]
      have hcongr : p.val.map ((fun s : List (Fin 3) => s.length + 1) ∘ partToSeg b) =
          p.val.map Prod.fst := by
        refine List.map_congr_left fun pc hpc => ?_
        have hpc1 := p.property.1 pc hpc
        have hk1 : 1 ≤ pc.1 := le_trans hpc1.1 hpc1.2.1
        simp only [Function.comp_apply, partToSeg]
        split_ifs <;> simp [Nat.sub_add_cancel hk1]
      rw [hcongr, p.property.2]
    omega
  refine ⟨List.intercalate [0] segs, hlen, ?_⟩
  rw [splitZeros_intercalate segs hne h0]
  intro seg hseg
  obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hseg
  have ⟨hc1, hck, hcol⟩ := p.property.1 pc hpc
  simp only [partToSeg]
  by_cases hcb : pc.2 = b
  · rw [ite_eq_left hcb]
    left
    refine ⟨fun x hx => List.eq_of_mem_replicate hx, ?_⟩
    simp only [List.length_replicate]
    omega
  · rw [ite_eq_right hcb]
    right
    have hcb1 : pc.2 = b + 1 := hcol.resolve_left hcb
    refine ⟨fun x hx => List.eq_of_mem_replicate hx, ?_⟩
    simp only [List.length_replicate]
    omega

private def ternaryToColorComp (b n : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (w : TernaryAdmissible b n) : ColorCompAllowed b n := by
  let segs := splitZeros w.val
  have hne : segs ≠ [] := splitZerosAux_ne_nil w.val []
  refine ⟨segs.map (segToPart b), ?_, ?_⟩
  · intro pc hpc
    obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hpc
    have hadm := w.property.2 seg hseg
    simp only [segToPart]
    split_ifs with hall
    · have h1 : ∀ x ∈ seg, x = 1 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using hall
      rcases hadm with ⟨_, hlen⟩ | ⟨h2, hlen⟩
      · exact ⟨hb, by omega, Or.inl rfl⟩
      · cases seg with
        | nil => simp at hlen; omega
        | cons x xs =>
          have hx1 := h1 x List.mem_cons_self
          have hx2 := h2 x List.mem_cons_self
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) (hx1.symm.trans hx2))
    · rcases hadm with ⟨h1, _⟩ | ⟨_, hlen⟩
      · exfalso
        apply hall
        rw [List.all_eq_true]
        intro x hx
        exact decide_eq_true (h1 x hx)
      · exact ⟨by omega, by omega, Or.inr rfl⟩
  · rw [List.map_map]
    have h1 := length_intercalate_add_one segs hne
    rw [intercalate_splitZeros w.val, w.property.1] at h1
    have hcongr : segs.map (Prod.fst ∘ segToPart b) = segs.map (fun s => s.length + 1) := by
      refine List.map_congr_left fun s _ => rfl
    rw [hcongr]
    omega

private def colorCompTernaryEquiv (b n : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ColorCompAllowed b n ≃ TernaryAdmissible b n where
  toFun := colorCompToTernary b n hb hn
  invFun := ternaryToColorComp b n hb hn
  left_inv p := by
    apply Subtype.ext
    change (splitZeros (List.intercalate [0] (p.val.map (partToSeg b)))).map (segToPart b) =
      p.val
    have hne_p : p.val ≠ [] := by
      intro h; have hs := p.property.2; rw [h] at hs; simp at hs; omega
    have h0 : ∀ s ∈ p.val.map (partToSeg b), (0 : Fin 3) ∉ s := by
      intro s hs
      obtain ⟨pc, _, rfl⟩ := List.mem_map.mp hs
      simp only [partToSeg]
      split_ifs <;> intro hm <;>
        have hval := List.eq_of_mem_replicate hm <;>
        exact (by decide : (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2) |> fun h => by
          first | exact h.1 hval | exact h.2 hval
    rw [splitZeros_intercalate _ (by simp [hne_p]) h0, List.map_map]
    conv_rhs => rw [← List.map_id p.val]
    refine List.map_congr_left fun pc hpc => ?_
    obtain ⟨k, c⟩ := pc
    have ⟨hc1, hck, hcol⟩ := p.property.1 (k, c) hpc
    simp only [Function.comp_apply, segToPart, partToSeg, id_eq]
    by_cases hcb : c = b
    · rw [ite_eq_left hcb]
      have hall : (List.replicate (k - 1) (1 : Fin 3)).all (fun x => decide (x = 1)) = true := by
        rw [List.all_eq_true]
        intro x hx
        exact decide_eq_true (List.eq_of_mem_replicate hx)
      simp only [hall, ite_true, List.length_replicate]
      exact Prod.ext (by omega) hcb.symm
    · rw [ite_eq_right hcb]
      have hcb1 : c = b + 1 := hcol.resolve_left hcb
      have hk2 : 2 ≤ k := by omega
      have hnotall :
          (List.replicate (k - 1) (2 : Fin 3)).all (fun x => decide (x = 1)) = false := by
        rw [Bool.eq_false_iff]
        intro hall
        rw [List.all_eq_true] at hall
        have hmem : (2 : Fin 3) ∈ List.replicate (k - 1) (2 : Fin 3) :=
          List.mem_replicate.mpr ⟨by omega, rfl⟩
        exact (by decide : (2 : Fin 3) ≠ 1) (of_decide_eq_true (hall 2 hmem))
      simp only [hnotall, Bool.false_eq_true, ite_false, List.length_replicate]
      exact Prod.ext (by omega) hcb1.symm
  right_inv w := by
    apply Subtype.ext
    change List.intercalate [0] ((splitZeros w.val).map (segToPart b) |>.map (partToSeg b)) =
      w.val
    rw [List.map_map]
    have hcongr : (splitZeros w.val).map (partToSeg b ∘ segToPart b) = splitZeros w.val := by
      conv_rhs => rw [← List.map_id (splitZeros w.val)]
      refine List.map_congr_left fun seg hseg => ?_
      have hadm := w.property.2 seg hseg
      simp only [Function.comp_apply, partToSeg, segToPart, Nat.add_sub_cancel, id_eq]
      split_ifs with hall hEq hEq2
      · rcases hadm with ⟨h1, _⟩ | ⟨h2, hlen⟩
        · exact (List.eq_replicate_iff.mpr ⟨rfl, h1⟩).symm
        · cases seg with
          | nil => simp at hlen; omega
          | cons x xs =>
            have hx1 : x = 1 := of_decide_eq_true (List.all_eq_true.mp hall x List.mem_cons_self)
            have hx2 := h2 x List.mem_cons_self
            exact False.elim ((by decide : (1 : Fin 3) ≠ 2) (hx1.symm.trans hx2))
      · exact False.elim (hEq rfl)
      · exact False.elim ((by omega : b + 1 ≠ b) hEq2)
      · rcases hadm with ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso
          apply hall
          rw [List.all_eq_true]
          intro x hx
          exact decide_eq_true (h1 x hx)
        · exact (List.eq_replicate_iff.mpr ⟨rfl, h2⟩).symm
    rw [hcongr, intercalate_splitZeros]

/-! ### Part 5: Compositions with two types of part 1 (Theorem 5) -/

private abbrev twoTypeWt (s : Fin 3) : ℕ := if s.val < 2 then 1 else 2

private abbrev twoTypeAdj (x y : Fin 3) : Prop := 2 ≤ x.val ∨ 2 ≤ y.val ∨ x ≠ y

private theorem twoTypeComp_finite (n : ℕ) : Finite (TwoTypeComp n) := by
  let f : TwoTypeComp n → Σ k : Fin (n + 1), Fin k.val → Fin 3 := fun l =>
    have hle : l.val.length ≤ n := by
      have h2 : ∀ xs : List (Fin 3), xs.length ≤ (xs.map twoTypeWt).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, twoTypeWt]
          split_ifs <;> omega
      exact (h2 l.val).trans_eq l.property.1
    ⟨⟨l.val.length, by omega⟩, fun i => l.val[i.val]'i.isLt⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hlen : a.val.length = b.val.length := congrArg (fun p => p.1.val) hab
    have heq : HEq (fun j : Fin a.val.length => a.val[j.val]'j.isLt)
        (fun j : Fin b.val.length => b.val[j.val]'j.isLt) :=
      (Sigma.mk.inj_iff.mp hab).2
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    have hfun : ∀ (m k : ℕ) (hm : m = k) (u : Fin m → Fin 3) (v : Fin k → Fin 3),
        HEq u v → ∀ (j : ℕ) (hj1 : j < m) (hj2 : j < k), u ⟨j, hj1⟩ = v ⟨j, hj2⟩ := by
      intro m k hm u v huv j hj1 hj2
      subst hm
      cases huv
      rfl
    exact hfun _ _ hlen _ _ heq i hi1 hi2
  exact Finite.of_injective f hinj

private def StartWith (a : Fin 3) (n : ℕ) : Type :=
  { l : TwoTypeComp n // l.val.head? = some a }

private instance (a : Fin 3) (n : ℕ) : Finite (StartWith a n) := by
  have := twoTypeComp_finite n
  unfold StartWith
  infer_instance

private def twoTypeSplitEquiv (n : ℕ) (hn : 1 ≤ n) :
    TwoTypeComp n ≃ StartWith 0 n ⊕ (StartWith 1 n ⊕ StartWith 2 n) where
  toFun l :=
    match h : l.val with
    | [] => False.elim (by have hs := l.property.1; rw [h] at hs; simp at hs; omega)
    | x :: xs =>
      if hx0 : x = 0 then .inl ⟨l, by simp [h, hx0]⟩
      else if hx1 : x = 1 then .inr (.inl ⟨l, by simp [h, hx1]⟩)
      else .inr (.inr ⟨l, by
        have hx2 : x = 2 := by fin_cases x <;> simp_all
        simp [h, hx2]⟩)
  invFun
    | .inl l => l.val
    | .inr (.inl l) => l.val
    | .inr (.inr l) => l.val
  left_inv l := by
    rcases l with ⟨xs, hxs⟩
    cases xs with
    | nil => simp at hxs; omega
    | cons x xs =>
      dsimp only
      split_ifs <;> rfl
  right_inv
    | .inl ⟨⟨xs, hxs⟩, hh⟩ => by
      cases xs with
      | nil => simp at hh
      | cons x xs =>
        have hx : x = 0 := by simpa using hh
        subst hx
        simp
    | .inr (.inl ⟨⟨xs, hxs⟩, hh⟩) => by
      cases xs with
      | nil => simp at hh
      | cons x xs =>
        have hx : x = 1 := by simpa using hh
        subst hx
        simp
    | .inr (.inr ⟨⟨xs, hxs⟩, hh⟩) => by
      cases xs with
      | nil => simp at hh
      | cons x xs =>
        have hx : x = 2 := by simpa using hh
        subst hx
        simp

private def swap01 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2

private theorem swap01_invol (x : Fin 3) : swap01 (swap01 x) = x := by
  fin_cases x <;> rfl

private theorem swap01_wt (x : Fin 3) :
    (if (swap01 x).val < 2 then 1 else 2) = (if x.val < 2 then 1 else 2) := by
  fin_cases x <;> rfl

private theorem swap01_adj (x y : Fin 3) :
    twoTypeAdj (swap01 x) (swap01 y) ↔ twoTypeAdj x y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem isChain_map_swap01 (l : List (Fin 3)) :
    (l.map swap01).IsChain twoTypeAdj ↔ l.IsChain twoTypeAdj := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.isChain_cons_cons]
      rw [swap01_adj, ← List.map_cons (f := swap01), ih]

private def start0EquivStart1 (n : ℕ) : StartWith 0 n ≃ StartWith 1 n where
  toFun l :=
    ⟨⟨l.val.val.map swap01,
      ⟨by
        rw [List.map_map]
        have hcongr : l.val.val.map ((fun s : Fin 3 => if s.val < 2 then 1 else 2) ∘ swap01) =
            l.val.val.map (fun s : Fin 3 => if s.val < 2 then 1 else 2) :=
          List.map_congr_left fun x _ => swap01_wt x
        rw [hcongr, l.val.property.1],
       (isChain_map_swap01 l.val.val).mpr l.val.property.2⟩⟩,
      by
        rcases l with ⟨⟨xs, _⟩, hh⟩
        cases xs with
        | nil => simp at hh
        | cons x xs =>
          have hx : x = 0 := by simpa using hh
          simp [hx, swap01]⟩
  invFun l :=
    ⟨⟨l.val.val.map swap01,
      ⟨by
        rw [List.map_map]
        have hcongr : l.val.val.map ((fun s : Fin 3 => if s.val < 2 then 1 else 2) ∘ swap01) =
            l.val.val.map (fun s : Fin 3 => if s.val < 2 then 1 else 2) :=
          List.map_congr_left fun x _ => swap01_wt x
        rw [hcongr, l.val.property.1],
       (isChain_map_swap01 l.val.val).mpr l.val.property.2⟩⟩,
      by
        rcases l with ⟨⟨xs, _⟩, hh⟩
        cases xs with
        | nil => simp at hh
        | cons x xs =>
          have hx : x = 1 := by simpa using hh
          simp [hx, swap01]⟩
  left_inv l := by
    apply Subtype.ext; apply Subtype.ext
    change (l.val.val.map swap01).map swap01 = l.val.val
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l.val.val]
    exact List.map_congr_left fun x _ => swap01_invol x
  right_inv l := by
    apply Subtype.ext; apply Subtype.ext
    change (l.val.val.map swap01).map swap01 = l.val.val
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l.val.val]
    exact List.map_congr_left fun x _ => swap01_invol x

private def start2Equiv (n : ℕ) : StartWith 2 (n + 2) ≃ TwoTypeComp n where
  toFun l :=
    match h : l.val.val with
    | [] => False.elim (by have := l.property; rw [h] at this; simp at this)
    | x :: xs =>
      ⟨xs,
        ⟨by
          have hx : x = 2 := by have := l.property; rw [h] at this; simpa using this
          have hs := l.val.property.1
          rw [h, hx] at hs
          simp only [List.map_cons, List.sum_cons] at hs
          have h2 : (if (2 : Fin 3).val < 2 then 1 else 2) = 2 := by decide
          rw [h2] at hs
          omega,
         by
          have hc := l.val.property.2
          rw [h] at hc
          exact List.IsChain.tail hc⟩⟩
  invFun l :=
    ⟨⟨(2 : Fin 3) :: l.val,
      ⟨by
        simp only [List.map_cons, List.sum_cons, l.property.1]
        have h2 : (if (2 : Fin 3).val < 2 then 1 else 2) = 2 := by decide
        rw [h2]
        omega,
       by
        cases h : l.val with
        | nil => simp
        | cons y ys =>
          rw [List.isChain_cons_cons]
          exact ⟨Or.inl (by decide), h ▸ l.property.2⟩⟩⟩,
      rfl⟩
  left_inv l := by
    rcases l with ⟨⟨xs, hxs⟩, hh⟩
    cases xs with
    | nil => simp at hh
    | cons x xs =>
      have hx : x = 2 := by simpa using hh
      subst hx
      rfl
  right_inv l := by rfl

private def start0StepEquiv (n : ℕ) (hn : 1 ≤ n) :
    StartWith 0 (n + 1) ≃ StartWith 1 n ⊕ StartWith 2 n where
  toFun
    | ⟨⟨[], _⟩, hh⟩ => False.elim (by simp at hh)
    | ⟨⟨x :: xs, hsum, hch⟩, hh⟩ =>
      have hx : x = 0 := by simpa using hh
      have hxs_sum : (xs.map (fun s : Fin 3 => if s.val < 2 then 1 else 2)).sum = n := by
        rw [hx] at hsum
        simp only [List.map_cons, List.sum_cons] at hsum
        have h0 : (if (0 : Fin 3).val < 2 then 1 else 2) = 1 := by decide
        rw [h0] at hsum
        omega
      have hxs_chain : xs.IsChain twoTypeAdj := List.IsChain.tail hch
      match xs, hxs_sum, hxs_chain, hch with
      | [], hxs_sum, _, _ => False.elim (by simp at hxs_sum; omega)
      | y :: ys, hxs_sum, hxs_chain, hch =>
        have hxy : twoTypeAdj 0 y := by
          rw [hx, List.isChain_cons_cons] at hch
          exact hch.1
        have hy0 : y ≠ 0 := by
          intro h0
          subst h0
          exact (by decide : ¬ twoTypeAdj 0 0) hxy
        if hy1 : y = 1 then
          .inl ⟨⟨y :: ys, hxs_sum, hxs_chain⟩, by simp [hy1]⟩
        else
          .inr ⟨⟨y :: ys, hxs_sum, hxs_chain⟩, by
            have hy2 : y = 2 := by fin_cases y <;> simp_all
            simp [hy2]⟩
  invFun
    | .inl l =>
      ⟨⟨(0 : Fin 3) :: l.val.val,
        ⟨by
          simp only [List.map_cons, List.sum_cons, l.val.property.1]
          have h0 : (if (0 : Fin 3).val < 2 then 1 else 2) = 1 := by decide
          rw [h0]
          omega,
         by
          rcases l with ⟨⟨xs, _, hch⟩, hh⟩
          cases xs with
          | nil => simp at hh
          | cons y ys =>
            have hy : y = 1 := by simpa using hh
            rw [List.isChain_cons_cons]
            exact ⟨Or.inr (Or.inr (by subst hy; decide)), hch⟩⟩⟩,
        rfl⟩
    | .inr l =>
      ⟨⟨(0 : Fin 3) :: l.val.val,
        ⟨by
          simp only [List.map_cons, List.sum_cons, l.val.property.1]
          have h0 : (if (0 : Fin 3).val < 2 then 1 else 2) = 1 := by decide
          rw [h0]
          omega,
         by
          rcases l with ⟨⟨xs, _, hch⟩, hh⟩
          cases xs with
          | nil => simp at hh
          | cons y ys =>
            have hy : y = 2 := by simpa using hh
            rw [List.isChain_cons_cons]
            exact ⟨Or.inr (Or.inl (by subst hy; decide)), hch⟩⟩⟩,
        rfl⟩
  left_inv l := by
    rcases l with ⟨⟨xs, hxs⟩, hh⟩
    cases xs with
    | nil => simp at hh
    | cons x xs =>
      have hx : x = 0 := by simpa using hh
      subst hx
      cases xs with
      | nil =>
        have hs := hxs.1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
        have h0 : (if (0 : Fin 3).val < 2 then 1 else 2) = 1 := by decide
        rw [h0] at hs
        omega
      | cons y ys =>
        dsimp only
        split_ifs <;> rfl
  right_inv
    | .inl ⟨⟨xs, hxs⟩, hh⟩ => by
      cases xs with
      | nil => simp at hh
      | cons y ys =>
        have hy : y = 1 := by simpa using hh
        subst hy
        simp
    | .inr ⟨⟨xs, hxs⟩, hh⟩ => by
      cases xs with
      | nil => simp at hh
      | cons y ys =>
        have hy : y = 2 := by simpa using hh
        subst hy
        simp

private theorem card_twoTypeComp_zero : Nat.card (TwoTypeComp 0) = 1 := by
  have e : TwoTypeComp 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨[], by simp⟩
      left_inv := fun ⟨l, hsum, _⟩ => by
        cases l with
        | nil => rfl
        | cons x xs =>
          simp only [List.map_cons, List.sum_cons] at hsum
          split_ifs at hsum <;> omega
      right_inv := fun u => by cases u; rfl }
  rw [Nat.card_congr e, Nat.card_unique]

private theorem card_twoTypeComp_one : Nat.card (TwoTypeComp 1) = 2 := by
  have e : TwoTypeComp 1 ≃ Bool :=
    { toFun := fun l =>
        match l.val with
        | [0] => true
        | _ => false
      invFun := fun b =>
        if b then ⟨[0], by simp⟩ else ⟨[1], by simp⟩
      left_inv := fun ⟨l, hsum, _⟩ => by
        cases l with
        | nil => simp at hsum
        | cons x xs =>
          cases xs with
          | nil =>
            fin_cases x <;> simp at hsum ⊢ <;> rfl
          | cons y ys =>
            simp only [List.map_cons, List.sum_cons] at hsum
            split_ifs at hsum <;> omega
      right_inv := fun b => by cases b <;> rfl }
  rw [Nat.card_congr e]
  simp

private theorem card_twoTypeComp_two : Nat.card (TwoTypeComp 2) = 3 := by
  have e : TwoTypeComp 2 ≃ Fin 3 :=
    { toFun := fun l =>
        match l.val with
        | [0, 1] => 0
        | [1, 0] => 1
        | _ => 2
      invFun := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨[0, 1], by decide⟩
        | ⟨1, _⟩ => ⟨[1, 0], by decide⟩
        | ⟨2, _⟩ => ⟨[2], by decide⟩
      left_inv := fun ⟨l, hsum, hch⟩ => by
        cases l with
        | nil => simp at hsum
        | cons x xs =>
          cases xs with
          | nil =>
            fin_cases x <;> simp at hsum ⊢; rfl
          | cons y ys =>
            cases ys with
            | nil =>
              fin_cases x <;> fin_cases y <;> simp at hsum hch ⊢ <;> rfl
            | cons z zs =>
              simp only [List.map_cons, List.sum_cons] at hsum
              split_ifs at hsum <;> omega
      right_inv := fun i => by fin_cases i <;> rfl }
  rw [Nat.card_congr e]
  simp

private theorem card_twoTypeComp_step (m : ℕ) :
    Nat.card (TwoTypeComp (m + 3)) =
      Nat.card (TwoTypeComp (m + 2)) + Nat.card (TwoTypeComp (m + 1)) +
        Nat.card (TwoTypeComp m) := by
  have hsplit3 : Nat.card (TwoTypeComp (m + 3)) =
      Nat.card (StartWith 0 (m + 3)) +
        (Nat.card (StartWith 1 (m + 3)) + Nat.card (StartWith 2 (m + 3))) := by
    rw [Nat.card_congr (twoTypeSplitEquiv (m + 3) (by omega)), Nat.card_sum, Nat.card_sum]
  have hsplit2 : Nat.card (TwoTypeComp (m + 2)) =
      Nat.card (StartWith 0 (m + 2)) +
        (Nat.card (StartWith 1 (m + 2)) + Nat.card (StartWith 2 (m + 2))) := by
    rw [Nat.card_congr (twoTypeSplitEquiv (m + 2) (by omega)), Nat.card_sum, Nat.card_sum]
  have hs01_3 : Nat.card (StartWith 0 (m + 3)) = Nat.card (StartWith 1 (m + 3)) :=
    Nat.card_congr (start0EquivStart1 (m + 3))
  have hs01_2 : Nat.card (StartWith 0 (m + 2)) = Nat.card (StartWith 1 (m + 2)) :=
    Nat.card_congr (start0EquivStart1 (m + 2))
  have hs2_3 : Nat.card (StartWith 2 (m + 3)) = Nat.card (TwoTypeComp (m + 1)) :=
    Nat.card_congr (start2Equiv (m + 1))
  have hs2_2 : Nat.card (StartWith 2 (m + 2)) = Nat.card (TwoTypeComp m) :=
    Nat.card_congr (start2Equiv m)
  have hs0_3 : Nat.card (StartWith 0 (m + 3)) =
      Nat.card (StartWith 1 (m + 2)) + Nat.card (StartWith 2 (m + 2)) := by
    rw [Nat.card_congr (start0StepEquiv (m + 2) (by omega)), Nat.card_sum]
  omega

private theorem ccoAllowed_two_eq_card_twoTypeComp (n : ℕ) :
    ccoAllowed 2 (n + 2) = Nat.card (TwoTypeComp n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [card_twoTypeComp_zero]
      exact ccoAllowed_self 2 (by decide)
    | 1 =>
      rw [card_twoTypeComp_one]
      exact ccoAllowed_succ_self_of_two_le 2 le_rfl
    | 2 =>
      rw [card_twoTypeComp_two, show 2 + 2 = 4 by decide]
      have h4 := ccoAllowed_recurrence_nat 2 (by decide) 4 (by decide)
      have h3 := ccoAllowed_succ_self_of_two_le 2 le_rfl
      have h2 := ccoAllowed_self 2 (by decide)
      have h1 := ccoAllowed_of_lt 2 1 (by decide) le_rfl (by decide)
      simp only [show (2 : ℕ) ≤ 4 by decide, show (2 : ℕ) + 1 ≤ 4 by decide, ite_true] at h4
      rw [show 4 - 1 = 3 by decide, show 4 - 2 = 2 by decide, show 4 - (2 + 1) = 1 by decide,
        h3, h2, h1] at h4
      omega
    | m + 3 =>
      rw [show m + 3 + 2 = m + 5 by omega]
      have hrec := ccoAllowed_recurrence_nat 2 (by decide) (m + 5) (by omega)
      simp only [show 2 ≤ m + 5 by omega, show 2 + 1 ≤ m + 5 by omega, ite_true] at hrec
      have h4 : (m + 5) - 1 = (m + 2) + 2 := by omega
      have h3 : (m + 5) - 2 = (m + 1) + 2 := by omega
      have h2 : (m + 5) - (2 + 1) = m + 2 := by omega
      rw [h4, h3, h2] at hrec
      rw [card_twoTypeComp_step m, ← ih (m + 2) (by omega), ← ih (m + 1) (by omega),
        ← ih m (by omega)]
      omega

/-! ### Part 6: Prohibited consecutive colors (Proposition 11, Theorems 12–14) -/

private def ProhibitedP (b k c : ℕ) : Prop :=
  1 ≤ c ∧ c ≤ k ∧ c ≠ b ∧ c ≠ b + 1

private theorem prohibitedP_weight (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    Finite { c : ℕ // ProhibitedP b k c } ∧
      (Nat.card { c : ℕ // ProhibitedP b k c } : ℤ) =
        (k : ℤ) - (if b ≤ k then 1 else 0) - (if b + 1 ≤ k then 1 else 0) := by
  have : DecidablePred (ProhibitedP b k) := fun _ => Classical.propDecidable _
  have ⟨hfin, hcard⟩ := card_subtype_of_mem_Icc (k := k) (Q := ProhibitedP b k) fun c hc =>
    ⟨hc.1, hc.2.1⟩
  refine ⟨hfin, ?_⟩
  rw [hcard]
  have hcompl : ((Finset.Icc 1 k).filter (ProhibitedP b k)).card +
      ((Finset.Icc 1 k).filter (fun c => c = b ∨ c = b + 1)).card =
      (Finset.Icc 1 k).card := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (ProhibitedP b k))
        ((Finset.Icc 1 k).filter (fun c => c = b ∨ c = b + 1)) := by
      rw [Finset.disjoint_filter]
      intro c _ h1 h2
      rcases h2 with rfl | rfl
      · exact h1.2.2.1 rfl
      · exact h1.2.2.2 rfl
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, ProhibitedP]
    tauto
  have hbad : ((Finset.Icc 1 k).filter (fun c => c = b ∨ c = b + 1)).card =
      (if b ≤ k then 1 else 0) + (if b + 1 ≤ k then 1 else 0) := by
    have hfilt : (Finset.Icc 1 k).filter (fun c => c = b ∨ c = b + 1) =
        (Finset.Icc 1 k).filter (fun c => c = b) ∪
          (Finset.Icc 1 k).filter (fun c => c = b + 1) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun c => c = b))
        ((Finset.Icc 1 k).filter (fun c => c = b + 1)) := by
      rw [Finset.disjoint_filter]; intro c _ h1 h2; omega
    rw [hfilt, Finset.card_union_of_disjoint hdisj, card_filter_eq_Icc, card_filter_eq_Icc]
    have h1 : (1 ≤ b ∧ b ≤ k) ↔ b ≤ k := ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
    have h2 : (1 ≤ b + 1 ∧ b + 1 ≤ k) ↔ b + 1 ≤ k := ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    simp only [h1, h2]
  have hIcc : (Finset.Icc 1 k).card = k := by simp
  rw [hbad, hIcc] at hcompl
  split_ifs at hcompl ⊢ <;> omega

private theorem colorCompProhibited_finite (b : ℕ) (hb : 1 ≤ b) (n : ℕ) :
    Finite (ColorCompProhibited b n) :=
  weightedComp_finite (ProhibitedP b) (fun _ _ h => le_trans h.1 h.2.1)
    (fun k => (prohibitedP_weight b hb k).1) n

private noncomputable def ccoProhibitedSeries (b : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (ccoProhibited b n : ℤ)

private theorem ccoProhibitedSeries_mul_one_sub_W (b : ℕ) (hb : 1 ≤ b) :
    ccoProhibitedSeries b *
      (1 - PowerSeries.mk (fun k =>
        (k : ℤ) - (if b ≤ k then 1 else 0) - (if b + 1 ≤ k then 1 else 0))) = 1 := by
  have hw : (fun k : ℕ => (Nat.card { c : ℕ // ProhibitedP b k c } : ℤ)) =
      (fun k : ℕ => (k : ℤ) - (if b ≤ k then 1 else 0) - (if b + 1 ≤ k then 1 else 0)) :=
    funext fun k => (prohibitedP_weight b hb k).2
  rw [← hw]
  exact weightedComp_genFun (ProhibitedP b) (fun _ _ h => le_trans h.1 h.2.1)
    (fun k => (prohibitedP_weight b hb k).1)

private theorem ccoProhibitedSeries_eq (b : ℕ) (hb : 1 ≤ b) :
    ccoProhibitedSeries b * (1 - 3 * X + X ^ 2 + X ^ b - X ^ (b + 2)) =
      1 - 2 * X + X ^ 2 := by
  let W : PowerSeries ℤ := PowerSeries.mk fun k =>
    (k : ℤ) - (if b ≤ k then 1 else 0) - (if b + 1 ≤ k then 1 else 0)
  have hW : (1 - (X : PowerSeries ℤ)) ^ 2 * W = X - X ^ b + X ^ (b + 2) := by
    have hsplit : W = PowerSeries.mk (fun k => (k : ℤ)) -
        PowerSeries.mk (fun k => if b ≤ k then (1 : ℤ) else 0) -
        PowerSeries.mk (fun k => if b + 1 ≤ k then (1 : ℤ) else 0) := by
      ext k; simp [W]
    have h2 : (1 - (X : PowerSeries ℤ)) ^ 2 *
        PowerSeries.mk (fun k => if b ≤ k then (1 : ℤ) else 0) =
        (1 - X) * X ^ b := by
      rw [sq, mul_assoc, one_sub_X_mul_tailStep b hb]
    have h3 : (1 - (X : PowerSeries ℤ)) ^ 2 *
        PowerSeries.mk (fun k => if b + 1 ≤ k then (1 : ℤ) else 0) =
        (1 - X) * X ^ (b + 1) := by
      rw [sq, mul_assoc, one_sub_X_mul_tailStep (b + 1) (by omega)]
    rw [hsplit, mul_sub, mul_sub, one_sub_X_sq_mul_idSeries, h2, h3]
    have hp1 : (X : PowerSeries ℤ) ^ (b + 1) = X * X ^ b := pow_succ' X b
    have hp2 : (X : PowerSeries ℤ) ^ (b + 2) = X * X ^ (b + 1) := pow_succ' X (b + 1)
    linear_combination -hp1 - hp2
  have hfactor : (1 - (X : PowerSeries ℤ)) ^ 2 * (1 - W) =
      1 - 3 * X + X ^ 2 + X ^ b - X ^ (b + 2) := by
    rw [mul_sub, mul_one, hW]
    ring
  rw [← hfactor, mul_comm ((1 - X) ^ 2) (1 - W), ← mul_assoc,
    ccoProhibitedSeries_mul_one_sub_W b hb, one_mul]
  ring

private theorem ccoProhibitedSeries_one_sub_one :
    (ccoProhibitedSeries 1 - 1) * (1 - 2 * X + X ^ 2 - X ^ 3) = X ^ 3 := by
  have h := ccoProhibitedSeries_eq 1 le_rfl
  rw [pow_one] at h
  have hq : (1 - 3 * (X : PowerSeries ℤ) + X ^ 2 + X - X ^ 3) =
      1 - 2 * X + X ^ 2 - X ^ 3 := by ring
  rw [hq] at h
  linear_combination h

private def Prohibit2P (k c : ℕ) : Prop :=
  1 ≤ c ∧ c ≤ k ∧ c ≠ 2

private theorem prohibit2P_weight (k : ℕ) :
    Finite { c : ℕ // Prohibit2P k c } ∧
      (Nat.card { c : ℕ // Prohibit2P k c } : ℤ) = (k : ℤ) - (if 2 ≤ k then 1 else 0) := by
  have : DecidablePred (Prohibit2P k) := fun _ => Classical.propDecidable _
  have ⟨hfin, hcard⟩ := card_subtype_of_mem_Icc (k := k) (Q := Prohibit2P k) fun c hc =>
    ⟨hc.1, hc.2.1⟩
  refine ⟨hfin, ?_⟩
  rw [hcard]
  have hcompl : ((Finset.Icc 1 k).filter (Prohibit2P k)).card +
      ((Finset.Icc 1 k).filter (fun c => c = 2)).card = (Finset.Icc 1 k).card := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (Prohibit2P k))
        ((Finset.Icc 1 k).filter (fun c => c = 2)) := by
      rw [Finset.disjoint_filter]
      intro c _ h1 h2
      exact h1.2.2 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Prohibit2P]
    tauto
  rw [card_filter_eq_Icc] at hcompl
  have h2 : (1 ≤ 2 ∧ 2 ≤ k) ↔ 2 ≤ k := ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩
  have hIcc : (Finset.Icc 1 k).card = k := by simp
  simp only [h2, hIcc] at hcompl
  split_ifs at hcompl ⊢ <;> omega

private noncomputable def ccoProhibit2Series : PowerSeries ℤ :=
  PowerSeries.mk fun n => (ccoProhibit2 n : ℤ)

private theorem ccoProhibit2Series_eq :
    ccoProhibit2Series * (1 - 3 * X + 2 * X ^ 2 - X ^ 3) = 1 - 2 * X + X ^ 2 := by
  let W : PowerSeries ℤ := PowerSeries.mk fun k => (k : ℤ) - (if 2 ≤ k then 1 else 0)
  have hbase : ccoProhibit2Series * (1 - W) = 1 := by
    have hw : (fun k : ℕ => (Nat.card { c : ℕ // Prohibit2P k c } : ℤ)) =
        (fun k : ℕ => (k : ℤ) - (if 2 ≤ k then 1 else 0)) :=
      funext fun k => (prohibit2P_weight k).2
    change PowerSeries.mk (fun n => (Nat.card (WeightedComp Prohibit2P n) : ℤ)) * (1 - W) = 1
    dsimp only [W]
    rw [← hw]
    exact weightedComp_genFun Prohibit2P (fun _ _ h => le_trans h.1 h.2.1)
      (fun k => (prohibit2P_weight k).1)
  have hW : (1 - (X : PowerSeries ℤ)) ^ 2 * W = X - X ^ 2 + X ^ 3 := by
    have hsplit : W = PowerSeries.mk (fun k => (k : ℤ)) -
        PowerSeries.mk (fun k => if 2 ≤ k then (1 : ℤ) else 0) := by
      ext k; simp [W]
    have h2 : (1 - (X : PowerSeries ℤ)) ^ 2 *
        PowerSeries.mk (fun k => if 2 ≤ k then (1 : ℤ) else 0) = (1 - X) * X ^ 2 := by
      rw [sq, mul_assoc, one_sub_X_mul_tailStep 2 (by decide)]
    rw [hsplit, mul_sub, one_sub_X_sq_mul_idSeries, h2]
    ring
  have hfactor : (1 - (X : PowerSeries ℤ)) ^ 2 * (1 - W) =
      1 - 3 * X + 2 * X ^ 2 - X ^ 3 := by
    rw [mul_sub, mul_one, hW]
    ring
  rw [← hfactor, mul_comm ((1 - X) ^ 2) (1 - W), ← mul_assoc, hbase, one_mul]
  ring

/-! ### Part 7: Palindromic decomposition for Theorem 13 -/

private abbrev PalComp (n : ℕ) :=
  { c : Composition (2 * n - 5) //
    (∀ k ∈ c.blocks, k ≠ 2) ∧ c.blocks = c.blocks.reverse ∧ Odd c.blocks.length }

private theorem pal_split_aux (l : List ℕ) (hrev : l = l.reverse) (hodd : Odd l.length) :
    ∃ m : ℕ, m ∈ l ∧ l = l.take (l.length / 2) ++ [m] ++ (l.take (l.length / 2)).reverse := by
  obtain ⟨j, hj⟩ := hodd
  have hdiv : l.length / 2 = j := by rw [hj]; omega
  have hjlt : j < l.length := by omega
  refine ⟨l[j]'hjlt, List.getElem_mem hjlt, ?_⟩
  rw [hdiv]
  have hdrop : l.drop (j + 1) = (l.take j).reverse := by
    have h1 : (l.drop (j + 1)).reverse = l.reverse.take (l.length - (j + 1)) := List.reverse_drop
    rw [← hrev, show l.length - (j + 1) = j by omega] at h1
    simpa only [List.reverse_reverse] using congrArg List.reverse h1
  have h1 : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  have h2 : l.drop j = l[j]'hjlt :: l.drop (j + 1) := List.drop_eq_getElem_cons hjlt
  rw [h2, hdrop] at h1
  simpa only [List.append_assoc, List.singleton_append] using h1

private def palWingEquiv (n : ℕ) (hn : 3 ≤ n) :
    PalComp n ≃ Σ s : Fin (n - 2), { c : Composition s.val // ∀ k ∈ c.blocks, k ≠ 2 } where
  toFun c :=
    let w := c.val.blocks.take (c.val.blocks.length / 2)
    have hw_lt : w.sum < n - 2 := by
      obtain ⟨m, hm, hsplit⟩ := pal_split_aux c.val.blocks c.property.2.1 c.property.2.2
      have hmid_pos : 0 < m := c.val.blocks_pos hm
      have hs := c.val.blocks_sum
      rw [hsplit] at hs
      simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_reverse] at hs
      dsimp only [w]
      omega
    ⟨⟨w.sum, hw_lt⟩,
      ⟨⟨w, fun ha => c.val.blocks_pos (List.mem_of_mem_take ha), rfl⟩,
       fun k hk => c.property.1 k (List.mem_of_mem_take hk)⟩⟩
  invFun p :=
    let s := p.1.val
    let w := p.2.val.blocks
    let m := 2 * (n - 3 - s) + 1
    have hs : s ≤ n - 3 := by have := p.1.isLt; omega
    ⟨⟨w ++ [m] ++ w.reverse,
      by
        intro k hk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_reverse] at hk
        rcases hk with (hk | rfl) | hk
        · exact p.2.val.blocks_pos hk
        · dsimp only [m]; omega
        · exact p.2.val.blocks_pos hk,
      by
        simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_reverse]
        have hws : w.sum = s := p.2.val.blocks_sum
        dsimp only [m]
        omega⟩,
      ⟨by
        intro k hk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_reverse] at hk
        rcases hk with (hk | rfl) | hk
        · exact p.2.property k hk
        · dsimp only [m]; omega
        · exact p.2.property k hk,
       by simp [List.append_assoc],
       ⟨w.length, by simp; omega⟩⟩⟩
  left_inv c := by
    apply Subtype.ext
    apply Composition.ext
    let w := c.val.blocks.take (c.val.blocks.length / 2)
    obtain ⟨m, _, hsplit⟩ := pal_split_aux c.val.blocks c.property.2.1 c.property.2.2
    have hs := c.val.blocks_sum
    rw [hsplit] at hs
    simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_reverse] at hs
    have hmid : 2 * (n - 3 - w.sum) + 1 = m := by dsimp only [w]; omega
    change w ++ [2 * (n - 3 - w.sum) + 1] ++ w.reverse = c.val.blocks
    rw [hmid, ← hsplit]
  right_inv p := by
    rcases p with ⟨⟨s, hs⟩, ⟨c, hc⟩⟩
    have hlen : (c.blocks ++ [2 * (n - 3 - s) + 1] ++ c.blocks.reverse).length / 2 =
        c.blocks.length := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
      omega
    have htake : (c.blocks ++ [2 * (n - 3 - s) + 1] ++ c.blocks.reverse).take
        ((c.blocks ++ [2 * (n - 3 - s) + 1] ++ c.blocks.reverse).length / 2) = c.blocks := by
      rw [hlen, List.append_assoc, List.take_left]
    have hsum : ((c.blocks ++ [2 * (n - 3 - s) + 1] ++ c.blocks.reverse).take
        ((c.blocks ++ [2 * (n - 3 - s) + 1] ++ c.blocks.reverse).length / 2)).sum = s := by
      rw [htake, c.blocks_sum]
    apply Sigma.ext
    · exact Fin.ext hsum
    · have hcomp : ∀ (t : ℕ) (ht : t = s) (l : List ℕ) (hlp : ∀ {a}, a ∈ l → 0 < a)
          (hls : l.sum = t) (hl2 : ∀ k ∈ l, k ≠ 2),
          l = c.blocks →
          HEq (⟨⟨l, hlp, hls⟩, hl2⟩ : { d : Composition t // ∀ k ∈ d.blocks, k ≠ 2 })
            (⟨c, hc⟩ : { d : Composition s // ∀ k ∈ d.blocks, k ≠ 2 }) := by
        intro t ht l hlp hls hl2 hlc
        subst ht
        rw [heq_iff_eq]
        exact Subtype.ext (Composition.ext hlc)
      exact hcomp _ hsum _ _ rfl _ htake

end NColorCompositionsClosed

open NColorCompositionsClosed PowerSeries

/-- **Recurrence for n-color compositions with two consecutive colors.** Fix a natural number
$b \ge 1$. For an integer $m$, let $c(m)$ be the number of $n$-color compositions of $m$ in
which every part has color $b$ or $b+1$ when $m \ge 0$, and $c(m) = 0$ when $m < 0$. Then for
every integer $n \ge 2$,
$$c(n) = c(n-1) + c(n-b) + c(n-b-1).$$

The source states the recurrence for positive $n$, but it fails at $n = 1$: for $b = 1$ the
left side is $1$ and the right side is $2$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Proposition 1. -/
theorem ccoAllowedZ_recurrence (b : ℕ) (hb : 1 ≤ b)
    (n : ℤ) (hn : 2 ≤ n) :
    ccoAllowedZ b n = ccoAllowedZ b (n - 1) +
      ccoAllowedZ b (n - b) + ccoAllowedZ b (n - b - 1) := by
  lift n to ℕ using (by omega : 0 ≤ n)
  have hn2 : 2 ≤ n := by omega
  rw [ccoAllowedZ_of_nat, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, ccoAllowedZ_of_nat]
  have hrec := ccoAllowed_recurrence_nat b hb n hn2
  have hb0 : ccoAllowedZ b ((n : ℤ) - b) =
      if b ≤ n then (ccoAllowed b (n - b) : ℤ) else 0 := by
    by_cases h : b ≤ n
    · rw [ite_eq_left h, show (n : ℤ) - b = ((n - b : ℕ) : ℤ) by omega, ccoAllowedZ_of_nat]
    · rw [ite_eq_right h, ccoAllowedZ_of_neg b (by omega)]
  have hb1 : ccoAllowedZ b ((n : ℤ) - b - 1) =
      if b + 1 ≤ n then (ccoAllowed b (n - (b + 1)) : ℤ) else 0 := by
    by_cases h : b + 1 ≤ n
    · rw [ite_eq_left h, show (n : ℤ) - b - 1 = ((n - (b + 1) : ℕ) : ℤ) by omega,
        ccoAllowedZ_of_nat]
    · rw [ite_eq_right h, ccoAllowedZ_of_neg b (by omega)]
  rw [hb0, hb1]
  exact hrec

/-- **Double-sum formula for n-color compositions with two consecutive colors.** Let $b \ge 1$
and $n \ge 1$ be natural numbers, and let $\operatorname{cco}_{b,b+1}(n)$ be the number of
$n$-color compositions of $n$ in which every part has color $b$ or $b+1$. Then
$$\operatorname{cco}_{b,b+1}(n) = \sum_{m=1}^{n} \sum_{i=0}^{n-bm}
\binom{i+m-1}{m-1} \binom{m}{n-bm-i},$$
where the upper limit $n - bm$ is read as $0$ when $bm > n$, and every term with $bm + i > n$
is $0$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Proposition 1. -/
theorem ccoAllowed_eq_sum (b n : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ccoAllowed b n =
      ∑ m ∈ Finset.Icc 1 n,
        ∑ i ∈ Finset.Icc 0 (n - b * m),
          if b * m + i ≤ n then
            Nat.choose (i + m - 1) (m - 1) *
              Nat.choose m (n - b * m - i)
          else 0 := by
  let W : PowerSeries ℤ := PowerSeries.mk fun k =>
    (if b ≤ k then (1 : ℤ) else 0) + (if b + 1 ≤ k then 1 else 0)
  have hFW : ccoAllowedSeries b * (1 - W) = 1 := ccoAllowedSeries_mul_one_sub_W b hb
  have hW_eq : W = X ^ b * (1 + X) * geomSeries := by
    have h1 : (1 - (X : PowerSeries ℤ)) * W = X ^ b * (1 + X) := by
      have hsplit : W = PowerSeries.mk (fun k => if b ≤ k then (1 : ℤ) else 0) +
          PowerSeries.mk (fun k => if b + 1 ≤ k then (1 : ℤ) else 0) := by
        ext k; simp [W]
      rw [hsplit, mul_add, one_sub_X_mul_tailStep b hb,
        one_sub_X_mul_tailStep (b + 1) (by omega), mul_add, mul_one, pow_succ]
    have h2 : geomSeries * ((1 - X) * W) = geomSeries * (X ^ b * (1 + X)) :=
      congrArg (geomSeries * ·) h1
    rw [← mul_assoc, mul_comm geomSeries (1 - X), one_sub_X_mul_geomSeries, one_mul,
      mul_comm] at h2
    exact h2
  have hW_pow_coeff_lt : ∀ m k, k < b * m → coeff k (W ^ m) = 0 := by
    intro m k hk
    rw [hW_eq, mul_pow, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul_ite,
      ite_eq_right (by omega : ¬ b * m ≤ k)]
  have hF_geom : ccoAllowedSeries b * (1 - W ^ (n + 1)) =
      ∑ m ∈ Finset.range (n + 1), W ^ m := by
    have hgs : (1 - W) * ∑ m ∈ Finset.range (n + 1), W ^ m = 1 - W ^ (n + 1) := by
      clear hW_pow_coeff_lt hW_eq hFW hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
        ring
    rw [← hgs, ← mul_assoc, hFW, one_mul]
  have hcoeff_F : (ccoAllowed b n : ℤ) = ∑ m ∈ Finset.Icc 1 n, coeff n (W ^ m) := by
    have hc := congrArg (coeff n) hF_geom
    rw [mul_sub, mul_one, map_sub, map_sum] at hc
    have hvan : coeff n (ccoAllowedSeries b * W ^ (n + 1)) = 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hlt : n - k < b * (n + 1) := by
        have : n + 1 ≤ b * (n + 1) := Nat.le_mul_of_pos_left (n + 1) (by omega)
        omega
      rw [hW_pow_coeff_lt (n + 1) (n - k) hlt, mul_zero]
    rw [hvan, sub_zero, ccoAllowedSeries, coeff_mk] at hc
    rw [hc, Finset.sum_range_succ']
    simp only [pow_zero, coeff_one, ite_eq_right (by omega : n ≠ 0), add_zero]
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro m hm
      have := Finset.mem_range.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m1 _ m2 _ h
      dsimp only at h
      omega
    · intro m hm
      have ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro m _; rfl
  have hcoeff_Wm : ∀ m ∈ Finset.Icc 1 n,
      coeff n (W ^ m) =
        ∑ i ∈ Finset.Icc 0 (n - b * m),
          if b * m + i ≤ n then
            ((i + m - 1).choose (m - 1) : ℤ) * (m.choose (n - b * m - i) : ℤ)
          else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [hW_eq, mul_pow, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul_ite]
    by_cases hbm : b * m ≤ n
    · rw [ite_eq_left hbm, mul_comm ((1 + X) ^ m), coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [show Finset.range (n - b * m + 1) = Finset.Icc 0 (n - b * m) by
        ext i; simp only [Finset.mem_range, Finset.mem_Icc]; omega]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n - b * m := (Finset.mem_Icc.mp hi).2
      rw [ite_eq_left (by omega : b * m + i ≤ n), coeff_geomSeries_pow m i hm1,
        coeff_one_add_X_pow]
    · rw [ite_eq_right hbm]
      symm
      refine Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  suffices hZ : (ccoAllowed b n : ℤ) =
      ((∑ m ∈ Finset.Icc 1 n,
        ∑ i ∈ Finset.Icc 0 (n - b * m),
          if b * m + i ≤ n then
            Nat.choose (i + m - 1) (m - 1) * Nat.choose m (n - b * m - i)
          else 0 : ℕ) : ℤ) from Int.ofNat.inj hZ
  rw [hcoeff_F]
  push_cast
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hcoeff_Wm m hm]

/-- **Bijection between n-color compositions with colors b, b+1 and ternary strings.** For all
natural numbers $b \ge 1$ and $n \ge 1$, there is a bijection between $\mathrm{CCo}_{b,b+1}(n)$,
the $n$-color compositions of $n$ using only the colors $b$ and $b+1$, and the set of strings of
length $n-1$ over the alphabet $\{0, 1, 2\}$ such that, when the string is cut at each of its
$0$s, every resulting segment (including the possibly empty segments before the first $0$, after
the last $0$, and between adjacent $0$s) either consists only of $1$s and has length at least
$b-1$, or consists only of $2$s and has length at least $b$.

The paper states the condition as: no subword $12$ or $21$, runs of $1$s of length at least
$b-1$, runs of $2$s of length at least $b$, and successive $0$s separated by at least $b-1$
digits. The segment form above also constrains the segments before the first and after the last
$0$; without that, the string $0$ would be a counterexample at $n = 2$, $b = 3$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 2. -/
theorem nonempty_equiv_colorCompAllowed_ternary
    (b n : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    Nonempty (ColorCompAllowed b n ≃ TernaryAdmissible b n) :=
  ⟨colorCompTernaryEquiv b n hb hn⟩

/-- **n-color compositions with colors 2, 3 and compositions with parts not divisible by 3.** For
every natural number $n \ge 1$, there is a bijection between $\mathrm{CCo}_{2,3}(n+1)$, the
$n$-color compositions of $n+1$ using only the colors $2$ and $3$, and the compositions of $n$ all
of whose parts are congruent to $1$ or $2$ modulo $3$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 4. -/
theorem nonempty_equiv_colorCompAllowed_two_composition_mod_three
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (ColorCompAllowed 2 (n + 1) ≃
      { c : Composition n // ∀ k ∈ c.blocks, k % 3 = 1 ∨ k % 3 = 2 }) := by
  have := colorCompAllowed_finite 2 (by decide) (n + 1)
  refine nonempty_equiv_of_nat_card_eq ?_
  let Q (k : ℕ) : Prop := k % 3 = 1 ∨ k % 3 = 2
  let B : PowerSeries ℤ := PowerSeries.mk fun m =>
    (Nat.card { c : Composition m // ∀ k ∈ c.blocks, Q k } : ℤ)
  let W : PowerSeries ℤ := PowerSeries.mk fun k => if 1 ≤ k ∧ Q k then (1 : ℤ) else 0
  have hBW : B * (1 - W) = 1 := restrictedComp_genFun Q
  have hW : (1 - (X : PowerSeries ℤ) ^ 3) * W = X + X ^ 2 := by
    ext k
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_ite, coeff_mk, coeff_mk,
      map_add, coeff_X, coeff_X_pow]
    by_cases hk3 : 3 ≤ k
    · rw [ite_eq_left hk3, ite_eq_right (by omega : k ≠ 1), ite_eq_right (by omega : k ≠ 2),
        add_zero]
      have h1 : 1 ≤ k := by omega
      have h2 : 1 ≤ k - 3 ↔ 4 ≤ k := by omega
      have hmod : (k - 3) % 3 = k % 3 := by omega
      by_cases hk4 : 4 ≤ k
      · simp only [h1, h2, hk4, Q, hmod, true_and]
        split_ifs <;> ring
      · have hk3' : k = 3 := by omega
        subst hk3'
        decide
    · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl <;> decide
  have hB_eq : (B - 1) * (1 - X - X ^ 2 - X ^ 3) = X + X ^ 2 := by
    have hfactor : (1 - (X : PowerSeries ℤ) ^ 3) * (1 - W) = 1 - X - X ^ 2 - X ^ 3 := by
      rw [mul_sub, mul_one, hW]; ring
    have hB1 : B * (1 - X - X ^ 2 - X ^ 3) = 1 - X ^ 3 := by
      rw [← hfactor, mul_comm (1 - X ^ 3) (1 - W), ← mul_assoc, hBW, one_mul]
    linear_combination hB1
  have hA_eq : (ccoAllowedSeries 2 - 1) * (1 - X - X ^ 2 - X ^ 3) = X ^ 2 + X ^ 3 := by
    have hA := ccoAllowedSeries_eq 2 (by decide)
    linear_combination hA
  have hAB : ccoAllowedSeries 2 - 1 = X * (B - 1) := by
    refine eq_of_mul_eq_of_constantCoeff_one (Q := 1 - X - X ^ 2 - X ^ 3) (by simp) ?_
    rw [hA_eq, mul_assoc, hB_eq]
    ring
  have hc := congrArg (coeff (n + 1)) hAB
  rw [map_sub, coeff_X_mul_ite, ite_eq_left (by omega : 1 ≤ n + 1), Nat.add_sub_cancel,
    map_sub, coeff_one, coeff_one, ite_eq_right (by omega : n + 1 ≠ 0),
    ite_eq_right (by omega : n ≠ 0), sub_zero, sub_zero] at hc
  exact Int.ofNat.inj (by simpa [ccoAllowedSeries, B, ccoAllowed] using hc)

/-- **n-color compositions with colors 2, 3 and compositions with two kinds of 1.** For every
natural number $n$, there is a bijection between $\mathrm{CCo}_{2,3}(n+2)$, the $n$-color
compositions of $n+2$ using only the colors $2$ and $3$, and the compositions of $n$ whose parts
are $2$ or one of two types of part $1$, with no two adjacent parts $1$ of the same type.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 5. -/
theorem nonempty_equiv_colorCompAllowed_two_twoTypeComp
    (n : ℕ) :
    Nonempty (ColorCompAllowed 2 (n + 2) ≃ TwoTypeComp n) := by
  have := colorCompAllowed_finite 2 (by decide) (n + 2)
  have := twoTypeComp_finite n
  exact nonempty_equiv_of_nat_card_eq (ccoAllowed_two_eq_card_twoTypeComp n)

/-- **Tribonacci numbers from $t(n-2)$ and a partial sum.** Let $t$ be the tribonacci numbers
with $t(0) = 1$, $t(1) = 0$, $t(2) = 1$ and $t(n) = t(n-1) + t(n-2) + t(n-3)$ for $n \ge 3$,
extended by $t(n) = 0$ for $n < 0$. For every integer $n \ge 3$,
$$t(n) = t(n-2) + 2 \sum_{i=3}^{n} t(n-i).$$

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Proposition 6. -/
theorem trib_eq_add_sum (n : ℤ) (hn : 3 ≤ n) :
    trib n = trib (n - 2) +
      2 * ∑ i ∈ Finset.Icc 3 n, trib (n - i) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) + 3 := ⟨(n - 3).toNat, by omega⟩
  rw [hm]
  have hsum : ∑ i ∈ Finset.Icc (3 : ℤ) ((m : ℤ) + 3), trib ((m : ℤ) + 3 - i) =
      ∑ j ∈ Finset.range (m + 1), tribNat j := by
    refine Finset.sum_nbij (fun i => ((m : ℤ) + 3 - i).toNat) ?_ ?_ ?_ ?_
    · intro i hi
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 h
      have ⟨_, h1b⟩ := Finset.mem_Icc.mp hi1
      have ⟨_, h2b⟩ := Finset.mem_Icc.mp hi2
      dsimp only at h
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨(m : ℤ) + 3 - (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
        dsimp only; omega⟩
    · intro i hi
      have ⟨_, h2⟩ := Finset.mem_Icc.mp hi
      rw [trib, ite_eq_left (by omega : 0 ≤ (m : ℤ) + 3 - i)]
  rw [hsum, show (m : ℤ) + 3 - 2 = ((m + 1 : ℕ) : ℤ) by omega,
    show (m : ℤ) + 3 = ((m + 3 : ℕ) : ℤ) by omega]
  simp only [trib, Nat.cast_nonneg, ite_true, Int.toNat_natCast]
  clear hsum hm hn n
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hrec : tribNat (m + 4) = tribNat (m + 3) + tribNat (m + 2) + tribNat (m + 1) := rfl
    linear_combination hrec + ih

/-- **Fibonacci identity for n-color compositions with colors 3 and 4.** For a natural number
$m$, let $\operatorname{cco}_{3,4}(m)$ be the number of $n$-color compositions of $m$ in which
every part has color $3$ or $4$, and let $F_k$ be the Fibonacci numbers with $F_0 = 0$ and
$F_1 = 1$. Then for every natural number $n \ge 3$,
$\operatorname{cco}_{3,4}(n) + \operatorname{cco}_{3,4}(n-2) = F_{n-1}$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Proposition 10. -/
theorem ccoAllowed_three_add (n : ℕ) (hn : 3 ≤ n) :
    ccoAllowed 3 n + ccoAllowed 3 (n - 2) = Nat.fib (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [ccoAllowed_self 3 (by decide), ccoAllowed_of_lt 3 1 (by decide) le_rfl (by decide)]
    decide
  | one =>
    rw [ccoAllowed_succ_self_of_two_le 3 (by decide),
      ccoAllowed_of_lt 3 2 (by decide) (by decide) (by decide)]
    decide
  | more k ih0 ih1 =>
    have hrec := ccoAllowed_recurrence_nat 3 (by decide) (k + 5) (by omega)
    simp only [show 3 ≤ k + 5 by omega, show 3 + 1 ≤ k + 5 by omega, ite_true,
      show k + 5 - 1 = k + 4 by omega, show k + 5 - 3 = k + 2 by omega,
      show k + 5 - (3 + 1) = k + 1 by omega] at hrec
    have hfib : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
      rw [Nat.fib_add_two]
    rw [show k + 2 + 3 = k + 5 by omega, show k + 2 + 1 = k + 3 by omega,
      show k + 2 + 2 = k + 4 by omega]
    rw [show k + 1 + 3 = k + 4 by omega, show k + 1 + 1 = k + 2 by omega,
      show k + 1 + 2 = k + 3 by omega] at ih1
    omega

/-- **Recurrence for n-color compositions avoiding two consecutive colors.** Fix a natural number
$b \ge 1$. For an integer $m$, let $c(m)$ be the number of $n$-color compositions of $m$ in
which no part has color $b$ or $b+1$ when $m \ge 0$, and $c(m) = 0$ when $m < 0$. Then for
every integer $n \ge 3$,
$$c(n) = 3\,c(n-1) - c(n-2) - c(n-b) + c(n-b-2).$$

The source states the recurrence without a range, but it fails at $n = 0$, $1$ and $2$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Proposition 11. -/
theorem ccoProhibitedZ_recurrence (b : ℕ) (hb : 1 ≤ b)
    (n : ℤ) (hn : 3 ≤ n) :
    ccoProhibitedZ b n = 3 * ccoProhibitedZ b (n - 1) -
      ccoProhibitedZ b (n - 2) - ccoProhibitedZ b (n - b) +
      ccoProhibitedZ b (n - b - 2) := by
  lift n to ℕ using (by omega : 0 ≤ n)
  have hn3 : 3 ≤ n := by omega
  have heq := congrArg (coeff n) (ccoProhibitedSeries_eq b hb)
  have hmul : ccoProhibitedSeries b * (1 - 3 * X + X ^ 2 + X ^ b - X ^ (b + 2)) =
      ccoProhibitedSeries b - C (3 : ℤ) * (ccoProhibitedSeries b * X) +
        ccoProhibitedSeries b * X ^ 2 + ccoProhibitedSeries b * X ^ b -
        ccoProhibitedSeries b * X ^ (b + 2) := by
    have h3 : (3 : PowerSeries ℤ) = C 3 := by simp
    rw [h3]
    ring
  have hrhs : (1 - 2 * (X : PowerSeries ℤ) + X ^ 2) = 1 - C (2 : ℤ) * X + X ^ 2 := by
    have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
    rw [h2]
  rw [hmul, hrhs, map_sub, map_add, map_add, map_sub, map_add, map_sub,
    coeff_C_mul, coeff_C_mul, coeff_mul_X_ite, coeff_mul_X_pow_ite, coeff_mul_X_pow_ite,
    coeff_mul_X_pow_ite, coeff_one, coeff_X, coeff_X_pow] at heq
  simp only [ccoProhibitedSeries, coeff_mk, show 1 ≤ n by omega, show 2 ≤ n by omega,
    show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, ite_true, ite_false,
    mul_zero, sub_zero, add_zero] at heq
  have hnat (m : ℕ) : ccoProhibitedZ b (m : ℤ) = (ccoProhibited b m : ℤ) := by
    simp [ccoProhibitedZ]
  have hneg {z : ℤ} (hz : z < 0) : ccoProhibitedZ b z = 0 := by
    simp [ccoProhibitedZ, show ¬ 0 ≤ z by omega]
  rw [hnat, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, hnat,
    show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, hnat]
  have hb0 : ccoProhibitedZ b ((n : ℤ) - b) =
      if b ≤ n then (ccoProhibited b (n - b) : ℤ) else 0 := by
    by_cases h : b ≤ n
    · rw [ite_eq_left h, show (n : ℤ) - b = ((n - b : ℕ) : ℤ) by omega, hnat]
    · rw [ite_eq_right h, hneg (by omega)]
  have hb2 : ccoProhibitedZ b ((n : ℤ) - b - 2) =
      if b + 2 ≤ n then (ccoProhibited b (n - (b + 2)) : ℤ) else 0 := by
    by_cases h : b + 2 ≤ n
    · rw [ite_eq_left h, show (n : ℤ) - b - 2 = ((n - (b + 2) : ℕ) : ℤ) by omega, hnat]
    · rw [ite_eq_right h, hneg (by omega)]
  rw [hb0, hb2]
  linarith

/-- **n-color compositions without colors 1, 2 and compositions with parts 1, 2 mod 4.** For
every natural number $n \ge 1$, there is a bijection between $\mathrm{CCo}_{\widehat{1,2}}(n+2)$,
the $n$-color compositions of $n+2$ in which no part has color $1$ or $2$, and the compositions of
$n$ all of whose parts are congruent to $1$ or $2$ modulo $4$.

The hypothesis $n \ge 1$ is needed: at $n = 0$ the two sets have $0$ and $1$ elements.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 12. -/
theorem nonempty_equiv_colorCompProhibited_one_composition_mod_four
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (ColorCompProhibited 1 (n + 2) ≃
      { c : Composition n // ∀ k ∈ c.blocks, k % 4 = 1 ∨ k % 4 = 2 }) := by
  have := colorCompProhibited_finite 1 le_rfl (n + 2)
  refine nonempty_equiv_of_nat_card_eq ?_
  let Q (k : ℕ) : Prop := k % 4 = 1 ∨ k % 4 = 2
  let G : PowerSeries ℤ := PowerSeries.mk fun m =>
    (Nat.card { c : Composition m // ∀ k ∈ c.blocks, Q k } : ℤ)
  let W : PowerSeries ℤ := PowerSeries.mk fun k => if 1 ≤ k ∧ Q k then (1 : ℤ) else 0
  have hGW : G * (1 - W) = 1 := restrictedComp_genFun Q
  have hW : (1 - (X : PowerSeries ℤ) ^ 4) * W = X + X ^ 2 := by
    ext k
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_ite, coeff_mk, coeff_mk,
      map_add, coeff_X, coeff_X_pow]
    by_cases hk4 : 4 ≤ k
    · rw [ite_eq_left hk4, ite_eq_right (by omega : k ≠ 1), ite_eq_right (by omega : k ≠ 2),
        add_zero]
      have h1 : 1 ≤ k := by omega
      have h2 : 1 ≤ k - 4 ↔ 5 ≤ k := by omega
      have hmod : (k - 4) % 4 = k % 4 := by omega
      by_cases hk5 : 5 ≤ k
      · simp only [h1, h2, hk5, Q, hmod, true_and]
        split_ifs <;> ring
      · have hk4' : k = 4 := by omega
        subst hk4'
        decide
    · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl <;> decide
  have hG1 : (G - 1) * (1 - 2 * X + X ^ 2 - X ^ 3) * (1 + X) = X * (1 + X) := by
    have hfactor : (1 - (X : PowerSeries ℤ) ^ 4) * (1 - W) =
        (1 - 2 * X + X ^ 2 - X ^ 3) * (1 + X) := by
      rw [mul_sub, mul_one, hW]; ring
    have hG0 : G * ((1 - 2 * X + X ^ 2 - X ^ 3) * (1 + X)) = 1 - X ^ 4 := by
      rw [← hfactor, mul_comm (1 - X ^ 4) (1 - W), ← mul_assoc, hGW, one_mul]
    linear_combination hG0
  have hG_eq : (G - 1) * (1 - 2 * X + X ^ 2 - X ^ 3) = X :=
    eq_of_mul_eq_of_constantCoeff_one (Q := 1 + X) (by simp) hG1
  have hFG : ccoProhibitedSeries 1 - 1 = X ^ 2 * (G - 1) := by
    refine eq_of_mul_eq_of_constantCoeff_one (Q := 1 - 2 * X + X ^ 2 - X ^ 3) (by simp) ?_
    rw [ccoProhibitedSeries_one_sub_one, mul_assoc, hG_eq]
    ring
  have hc := congrArg (coeff (n + 2)) hFG
  rw [map_sub, coeff_X_pow_mul_ite, ite_eq_left (by omega : 2 ≤ n + 2), Nat.add_sub_cancel,
    map_sub, coeff_one, coeff_one, ite_eq_right (by omega : n + 2 ≠ 0),
    ite_eq_right (by omega : n ≠ 0), sub_zero, sub_zero] at hc
  exact Int.ofNat.inj (by simpa [ccoProhibitedSeries, G, ccoProhibited] using hc)

/-- **n-color compositions without colors 1, 2 and palindromic compositions.** For every natural
number $n \ge 1$, there is a bijection between $\mathrm{CCo}_{\widehat{1,2}}(n)$, the $n$-color
compositions of $n$ in which no part has color $1$ or $2$, and the palindromic compositions of
$\max(2n-5, 0)$ that have no part equal to $2$ and an odd number of parts.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 13. -/
theorem nonempty_equiv_colorCompProhibited_one_palindromic
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (ColorCompProhibited 1 n ≃
      { c : Composition (2 * n - 5) //
        (∀ k ∈ c.blocks, k ≠ 2) ∧ c.blocks = c.blocks.reverse ∧
          Odd c.blocks.length }) := by
  have := colorCompProhibited_finite 1 le_rfl n
  refine nonempty_equiv_of_nat_card_eq ?_
  by_cases hn3 : n < 3
  · have hleft : IsEmpty (ColorCompProhibited 1 n) := by
      refine ⟨fun ⟨l, hP, hsum⟩ => ?_⟩
      cases l with
      | nil => simp at hsum; omega
      | cons pc l =>
        have h1 := hP pc List.mem_cons_self
        simp only [List.map_cons, List.sum_cons] at hsum
        omega
    have hright : IsEmpty (PalComp n) := by
      refine ⟨fun ⟨c, _, _, hodd⟩ => ?_⟩
      have h0 : 2 * n - 5 = 0 := by omega
      have hnil : c.blocks = [] := by
        cases hb : c.blocks with
        | nil => rfl
        | cons x xs =>
          have hx : 0 < x := c.blocks_pos (by simp [hb])
          have hs := c.blocks_sum
          rw [hb, h0] at hs
          simp only [List.sum_cons] at hs
          omega
      rw [hnil] at hodd
      simp at hodd
    rw [Nat.card_eq_zero.mpr (Or.inl hleft), Nat.card_eq_zero.mpr (Or.inl hright)]
  · have hn3' : 3 ≤ n := by omega
    let Q (k : ℕ) : Prop := k ≠ 2
    let N : PowerSeries ℤ := PowerSeries.mk fun s =>
      (Nat.card { c : Composition s // ∀ k ∈ c.blocks, Q k } : ℤ)
    let W : PowerSeries ℤ := PowerSeries.mk fun k => if 1 ≤ k ∧ Q k then (1 : ℤ) else 0
    have hNW : N * (1 - W) = 1 := restrictedComp_genFun Q
    have hW : (1 - (X : PowerSeries ℤ)) * W = X - X ^ 2 + X ^ 3 := by
      ext k
      rw [sub_mul, one_mul, map_sub, coeff_X_mul_ite, coeff_mk, coeff_mk,
        map_add, map_sub, coeff_X, coeff_X_pow, coeff_X_pow]
      by_cases hk4 : 4 ≤ k
      · dsimp only [Q]
        rw [ite_eq_left (by omega : 1 ≤ k ∧ k ≠ 2), ite_eq_left (by omega : 1 ≤ k),
          ite_eq_left (by omega : 1 ≤ k - 1 ∧ k - 1 ≠ 2),
          ite_eq_right (by omega : k ≠ 1), ite_eq_right (by omega : k ≠ 2),
          ite_eq_right (by omega : k ≠ 3)]
        ring
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl <;> decide
    have hN_eq : N * (1 - 2 * X + X ^ 2 - X ^ 3) = 1 - X := by
      have hfactor : (1 - (X : PowerSeries ℤ)) * (1 - W) = 1 - 2 * X + X ^ 2 - X ^ 3 := by
        rw [mul_sub, mul_one, hW]; ring
      rw [← hfactor, mul_comm (1 - X) (1 - W), ← mul_assoc, hNW, one_mul]
    have hFP : ccoProhibitedSeries 1 - 1 = X ^ 3 * (geomSeries * N) := by
      refine eq_of_mul_eq_of_constantCoeff_one (Q := 1 - 2 * X + X ^ 2 - X ^ 3) (by simp) ?_
      rw [ccoProhibitedSeries_one_sub_one, mul_assoc, mul_assoc, hN_eq,
        mul_comm geomSeries (1 - X), one_sub_X_mul_geomSeries, mul_one]
    have hc := congrArg (coeff n) hFP
    rw [map_sub, coeff_one, ite_eq_right (by omega : n ≠ 0), sub_zero,
      coeff_X_pow_mul_ite, ite_eq_left hn3', coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    have hcard_pal : Nat.card (PalComp n) =
        ∑ s ∈ Finset.range (n - 2),
          Nat.card { c : Composition s // ∀ k ∈ c.blocks, Q k } := by
      rw [Nat.card_congr (palWingEquiv n hn3'), Nat.card_sigma,
        Fin.sum_univ_eq_sum_range (fun s => Nat.card { c : Composition s // ∀ k ∈ c.blocks, Q k })]
    have hsum_eq : ∑ x ∈ Finset.range (n - 3 + 1),
        coeff x geomSeries * coeff (n - 3 - x) N =
        ∑ s ∈ Finset.range (n - 2),
          (Nat.card { c : Composition s // ∀ k ∈ c.blocks, Q k } : ℤ) := by
      rw [show n - 3 + 1 = n - 2 by omega]
      refine Finset.sum_nbij (fun x => n - 3 - x) ?_ ?_ ?_ ?_
      · intro x hx
        have := Finset.mem_range.mp hx
        exact Finset.mem_range.mpr (by omega)
      · intro x1 hx1 x2 hx2 h
        have := Finset.mem_range.mp hx1
        have := Finset.mem_range.mp hx2
        dsimp only at h
        omega
      · intro s hs
        have := Finset.mem_range.mp hs
        exact ⟨n - 3 - s, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro x _
        simp [geomSeries, N]
    rw [hsum_eq] at hc
    rw [hcard_pal]
    exact Int.ofNat.inj (by simpa [ccoProhibitedSeries, ccoProhibited] using hc)

/-- **n-color compositions avoiding colors 1 and 2 versus avoiding color 2.** For a natural number
$m$, let $\operatorname{cco}_{\widehat{1,2}}(m)$ be the number of $n$-color compositions of $m$ in
which no part has color $1$ or $2$, and let $\operatorname{cco}_{\hat 2}(m)$ be the number in which
no part has color $2$. Then for every natural number $k \ge 1$,
$\operatorname{cco}_{\widehat{1,2}}(3k) = \operatorname{cco}_{\hat 2}(2k-1)$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 14. -/
theorem ccoProhibited_one_three_mul (k : ℕ) (hk : 1 ≤ k) :
    ccoProhibited 1 (3 * k) = ccoProhibit2 (2 * k - 1) := by
  let a : ℕ → ℤ := fun m => (ccoProhibited 1 m : ℤ)
  let h : ℕ → ℤ := fun m => (ccoProhibit2 m : ℤ)
  have ha_eq : ccoProhibitedSeries 1 * (1 - 2 * X + X ^ 2 - X ^ 3) = 1 - 2 * X + X ^ 2 := by
    have h1 := ccoProhibitedSeries_one_sub_one
    linear_combination h1
  have ha_rec : ∀ m : ℕ, a (m + 3) - 2 * a (m + 2) + a (m + 1) - a m = 0 := by
    intro m
    have hc := congrArg (coeff (m + 3)) ha_eq
    have hmul : ccoProhibitedSeries 1 * (1 - 2 * X + X ^ 2 - X ^ 3) =
        ccoProhibitedSeries 1 - C (2 : ℤ) * (ccoProhibitedSeries 1 * X) +
          ccoProhibitedSeries 1 * X ^ 2 - ccoProhibitedSeries 1 * X ^ 3 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]; ring
    have hrhs : (1 - 2 * (X : PowerSeries ℤ) + X ^ 2) = 1 - C (2 : ℤ) * X + X ^ 2 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]
    rw [hmul, hrhs, map_sub, map_add, map_sub, map_add, map_sub,
      coeff_C_mul, coeff_C_mul, coeff_mul_X_ite, coeff_mul_X_pow_ite, coeff_mul_X_pow_ite,
      coeff_one, coeff_X, coeff_X_pow] at hc
    simp only [ccoProhibitedSeries, coeff_mk, show 1 ≤ m + 3 by omega,
      show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega,
      show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel,
      ite_true, ite_false, mul_zero, sub_zero, add_zero] at hc
    exact hc
  have hh_rec : ∀ m : ℕ, h (m + 3) - 3 * h (m + 2) + 2 * h (m + 1) - h m = 0 := by
    intro m
    have hc := congrArg (coeff (m + 3)) ccoProhibit2Series_eq
    have hmul : ccoProhibit2Series * (1 - 3 * X + 2 * X ^ 2 - X ^ 3) =
        ccoProhibit2Series - C (3 : ℤ) * (ccoProhibit2Series * X) +
          C (2 : ℤ) * (ccoProhibit2Series * X ^ 2) - ccoProhibit2Series * X ^ 3 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      have h3 : (3 : PowerSeries ℤ) = C 3 := by simp
      rw [h2, h3]; ring
    have hrhs : (1 - 2 * (X : PowerSeries ℤ) + X ^ 2) = 1 - C (2 : ℤ) * X + X ^ 2 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]
    rw [hmul, hrhs, map_sub, map_add, map_sub, map_add, map_sub,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_X_ite, coeff_mul_X_pow_ite,
      coeff_mul_X_pow_ite, coeff_one, coeff_X, coeff_X_pow] at hc
    simp only [ccoProhibit2Series, coeff_mk, show 1 ≤ m + 3 by omega,
      show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega,
      show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel,
      ite_true, ite_false, mul_zero, sub_zero, add_zero] at hc
    exact hc
  have ha0 : a 0 = 1 := by
    change (Nat.card (WeightedComp (ProhibitedP 1) 0) : ℤ) = 1
    rw [weightedComp_card_zero (ProhibitedP 1) (fun _ _ hp => le_trans hp.1 hp.2.1)]
    rfl
  have ha1 : a 1 = 0 := by
    have hc := congrArg (coeff 1) ha_eq
    have hmul : ccoProhibitedSeries 1 * (1 - 2 * X + X ^ 2 - X ^ 3) =
        ccoProhibitedSeries 1 - C (2 : ℤ) * (ccoProhibitedSeries 1 * X) +
          ccoProhibitedSeries 1 * X ^ 2 - ccoProhibitedSeries 1 * X ^ 3 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]; ring
    have hrhs : (1 - 2 * (X : PowerSeries ℤ) + X ^ 2) = 1 - C (2 : ℤ) * X + X ^ 2 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]
    rw [hmul, hrhs, map_sub, map_add, map_sub, map_add, map_sub,
      coeff_C_mul, coeff_C_mul, coeff_mul_X_ite, coeff_mul_X_pow_ite, coeff_mul_X_pow_ite,
      coeff_one, coeff_X, coeff_X_pow] at hc
    simp only [ccoProhibitedSeries, coeff_mk] at hc
    change a 1 - 2 * a 0 + 0 - 0 = 0 - 2 * 1 + 0 at hc
    linarith
  have ha2 : a 2 = 0 := by
    have hc := congrArg (coeff 2) ha_eq
    have hmul : ccoProhibitedSeries 1 * (1 - 2 * X + X ^ 2 - X ^ 3) =
        ccoProhibitedSeries 1 - C (2 : ℤ) * (ccoProhibitedSeries 1 * X) +
          ccoProhibitedSeries 1 * X ^ 2 - ccoProhibitedSeries 1 * X ^ 3 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]; ring
    have hrhs : (1 - 2 * (X : PowerSeries ℤ) + X ^ 2) = 1 - C (2 : ℤ) * X + X ^ 2 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]
    rw [hmul, hrhs, map_sub, map_add, map_sub, map_add, map_sub,
      coeff_C_mul, coeff_C_mul, coeff_mul_X_ite, coeff_mul_X_pow_ite, coeff_mul_X_pow_ite,
      coeff_one, coeff_X, coeff_X_pow] at hc
    simp only [ccoProhibitedSeries, coeff_mk] at hc
    change a 2 - 2 * a 1 + a 0 - 0 = 0 - 2 * 0 + 1 at hc
    linarith
  have hh0 : h 0 = 1 := by
    change (Nat.card (WeightedComp Prohibit2P 0) : ℤ) = 1
    rw [weightedComp_card_zero Prohibit2P (fun _ _ hp => le_trans hp.1 hp.2.1)]
    rfl
  have hh1 : h 1 = 1 := by
    have hc := congrArg (coeff 1) ccoProhibit2Series_eq
    have hmul : ccoProhibit2Series * (1 - 3 * X + 2 * X ^ 2 - X ^ 3) =
        ccoProhibit2Series - C (3 : ℤ) * (ccoProhibit2Series * X) +
          C (2 : ℤ) * (ccoProhibit2Series * X ^ 2) - ccoProhibit2Series * X ^ 3 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      have h3 : (3 : PowerSeries ℤ) = C 3 := by simp
      rw [h2, h3]; ring
    have hrhs : (1 - 2 * (X : PowerSeries ℤ) + X ^ 2) = 1 - C (2 : ℤ) * X + X ^ 2 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]
    rw [hmul, hrhs, map_sub, map_add, map_sub, map_add, map_sub,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_X_ite, coeff_mul_X_pow_ite,
      coeff_mul_X_pow_ite, coeff_one, coeff_X, coeff_X_pow] at hc
    simp only [ccoProhibit2Series, coeff_mk] at hc
    change h 1 - 3 * h 0 + 2 * 0 - 0 = 0 - 2 * 1 + 0 at hc
    linarith
  have hh2 : h 2 = 2 := by
    have hc := congrArg (coeff 2) ccoProhibit2Series_eq
    have hmul : ccoProhibit2Series * (1 - 3 * X + 2 * X ^ 2 - X ^ 3) =
        ccoProhibit2Series - C (3 : ℤ) * (ccoProhibit2Series * X) +
          C (2 : ℤ) * (ccoProhibit2Series * X ^ 2) - ccoProhibit2Series * X ^ 3 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      have h3 : (3 : PowerSeries ℤ) = C 3 := by simp
      rw [h2, h3]; ring
    have hrhs : (1 - 2 * (X : PowerSeries ℤ) + X ^ 2) = 1 - C (2 : ℤ) * X + X ^ 2 := by
      have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
      rw [h2]
    rw [hmul, hrhs, map_sub, map_add, map_sub, map_add, map_sub,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_X_ite, coeff_mul_X_pow_ite,
      coeff_mul_X_pow_ite, coeff_one, coeff_X, coeff_X_pow] at hc
    simp only [ccoProhibit2Series, coeff_mk] at hc
    change h 2 - 3 * h 1 + 2 * h 0 - 0 = 0 - 2 * 0 + 1 at hc
    linarith
  have ha_step : ∀ m : ℕ,
      a (m + 9) = 5 * a (m + 6) + 2 * a (m + 3) + a m := by
    intro m
    have e0 := ha_rec m
    have e1 := ha_rec (m + 1)
    have e2 := ha_rec (m + 2)
    have e4 := ha_rec (m + 4)
    have e5 := ha_rec (m + 5)
    have e6 := ha_rec (m + 6)
    linear_combination e6 + 2 * e5 + 3 * e4 - e2 + e1 + e0
  have hh_step : ∀ m : ℕ,
      h (m + 6) = 5 * h (m + 4) + 2 * h (m + 2) + h m := by
    intro m
    have f0 := hh_rec m
    have f1 := hh_rec (m + 1)
    have f2 := hh_rec (m + 2)
    have f3 := hh_rec (m + 3)
    linear_combination f3 + 3 * f2 + 2 * f1 + f0
  suffices hmain : ∀ j : ℕ, a (3 * (j + 1)) = h (2 * (j + 1) - 1) by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Int.ofNat.inj (hmain j)
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 =>
      have r0 := ha_rec 0
      linarith
    | 1 =>
      have r0 := ha_rec 0
      have r1 := ha_rec 1
      have r2 := ha_rec 2
      have r3 := ha_rec 3
      have s0 := hh_rec 0
      linarith
    | 2 =>
      have r0 := ha_rec 0
      have r1 := ha_rec 1
      have r2 := ha_rec 2
      have r3 := ha_rec 3
      have r4 := ha_rec 4
      have r5 := ha_rec 5
      have r6 := ha_rec 6
      have s0 := hh_rec 0
      have s1 := hh_rec 1
      have s2 := hh_rec 2
      linarith
    | r + 3 =>
      have hL : 3 * (r + 3 + 1) = 3 * (r + 1) + 9 := by omega
      have hR : 2 * (r + 3 + 1) - 1 = (2 * (r + 1) - 1) + 6 := by omega
      rw [hL, ha_step (3 * (r + 1)), hR, hh_step (2 * (r + 1) - 1)]
      have ih0 := ih r (by omega)
      have ih1 := ih (r + 1) (by omega)
      have ih2 := ih (r + 2) (by omega)
      rw [show 3 * (r + 1) + 6 = 3 * (r + 2 + 1) by omega,
        show 3 * (r + 1) + 3 = 3 * (r + 1 + 1) by omega,
        show 2 * (r + 1) - 1 + 4 = 2 * (r + 2 + 1) - 1 by omega,
        show 2 * (r + 1) - 1 + 2 = 2 * (r + 1 + 1) - 1 by omega]
      rw [ih0, ih1, ih2]

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted
