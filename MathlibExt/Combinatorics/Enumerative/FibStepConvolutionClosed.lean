/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionTetranacciPentanacci
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionTribonacciTetranacci
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Convolution sums involving Fibonacci `m`-step numbers

Closes the statements of `WantedExt.Combinatorics.Enumerative.FibStepConvolutionWanted`, from
Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci `m`-Step
Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.tex>).

Every identity is proved through the ordinary generating functions `fibStepGF m` over `ℚ`.
The denominator identity `(1 - ∑_{j=1}^m X^j) F^{(m)}(X) = X` gives the difference identities
`F^{(m+p)} - F^{(m)} = X^m (1 + ⋯ + X^{p-1}) F^{(m)} F^{(m+p)}`; the identities for fixed step
orders (tribonacci, tetranacci, pentanacci, Pell and Jacobsthal numbers) are polynomial
consequences of the denominator identities, checked by `linear_combination` after clearing a
denominator, and every convolution or composition sum is read off as a coefficient.

The statements are those of the Wanted file, with its corrections of the printed source: Theorem
8's inner coefficients are `m-1-k`, not `k`; Corollary 13's fourth identity has `Q_{n+2-j}`, not
`Q_{n-j}`; Theorem 34's printed `F^{(m+3)}_{k_3}` is `F^{(m+3)}_{k_4}`. Displayed fractions `1/2`,
`1/5`, `1/(m-1)` are cleared by multiplication to stay in `ℤ`. Corollary 16 repeats Corollary 9's
first identity and maps to the same declaration. `jacobsthalSeq` moved here from the Wanted file.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- **Jacobsthal numbers.** The Jacobsthal numbers are the integers $J_n$ defined by $J_0 = 0$,
$J_1 = 1$ and $J_{n+2} = J_{n+1} + 2 J_n$ for all $n \ge 0$. -/
def jacobsthalSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n

open PowerSeries

/-! ### The Fibonacci step recurrence -/

private lemma length_fibStepSeq (m n : ℕ) : (fibStepSeq m n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp [fibStepSeq, ih]

private lemma getD_fibStepSeq (m n k : ℕ) (hk : k ≤ n) :
    (fibStepSeq m n).getD k 0 = fibStep m k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    obtain h | rfl := lt_or_eq_of_le hk
    · cases n with
      | zero =>
        obtain rfl : k = 0 := by omega
        rfl
      | succ n =>
        rw [fibStepSeq, List.getD_append _ _ _ _ (by simpa [length_fibStepSeq] using h)]
        exact ih (by omega)
    · rfl

private lemma fibStep_add_two (m n : ℕ) :
    fibStep m (n + 2) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 - j) := by
  rw [fibStep, fibStepSeq, List.getD_append_right _ _ _ _ (by simp [length_fibStepSeq])]
  simp only [length_fibStepSeq, Nat.sub_self, List.getD_cons_zero]
  exact Finset.sum_congr rfl fun j hj =>
    getD_fibStepSeq m (n + 1) _ (by have := (Finset.mem_Icc.mp hj).1; omega)

private lemma fibStep_zero (m : ℕ) : fibStep m 0 = 0 := rfl

private lemma fibStep_one (m : ℕ) : fibStep m 1 = 1 := rfl

/-! ### Generating functions -/

private lemma coeff_shift (m j n : ℕ) :
    coeff n (X ^ j * fibStepGF m) = (fibStep m (n - j) : ℚ) := by
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · exact coeff_mk ..
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    rfl

private lemma fibStepGF_denom (m : ℕ) :
    (1 - ∑ j ∈ Finset.Icc 1 m, X ^ j) * fibStepGF m = X := by
  ext n
  simp only [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_shift, coeff_X]
  rw [fibStepGF, coeff_mk]
  have h0 : fibStep m 0 = 0 := rfl
  match n with
  | 0 => simp [h0]
  | 1 =>
    have hz (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : (fibStep m (1 - j) : ℚ) = 0 := by
      simp [Nat.sub_eq_zero_of_le (Finset.mem_Icc.mp hj).1, h0]
    simp [Finset.sum_eq_zero hz, show fibStep m 1 = 1 from rfl]
  | n + 2 => simp [fibStep_add_two m n]

private lemma sum_Icc_add (m p : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m + p), (X : PowerSeries ℚ) ^ j =
      ∑ j ∈ Finset.Icc 1 m, X ^ j + X ^ (m + 1) * ∑ k ∈ Finset.range p, X ^ k := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    ring

/-- The difference identity `F^{(m+p)} - F^{(m)} = X^m (1 + ⋯ + X^{p-1}) F^{(m)} F^{(m+p)}`. -/
private lemma fibStepGF_sub (m p : ℕ) :
    fibStepGF (m + p) - fibStepGF m =
      X ^ m * (∑ k ∈ Finset.range p, X ^ k) * fibStepGF m * fibStepGF (m + p) := by
  have hm := fibStepGF_denom m
  have hs := fibStepGF_denom (m + p)
  rw [sum_Icc_add] at hs
  apply X_mul_cancel
  linear_combination fibStepGF m * hs - fibStepGF (m + p) * hm

private lemma fibStepGF_sub_succ (m : ℕ) :
    fibStepGF (m + 1) - fibStepGF m = X ^ m * fibStepGF m * fibStepGF (m + 1) := by
  have h := fibStepGF_sub m 1
  simpa using h

/-- The denominator identity times `1 - X`: `(1 - 2X + X^{m+1}) F^{(m)} = X (1 - X)`. -/
private lemma fibStepGF_denom' (m : ℕ) :
    (1 - 2 * X + X ^ (m + 1)) * fibStepGF m = X * (1 - X) := by
  have hg : (1 - X) * ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℚ) ^ j = X - X ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  have h := fibStepGF_denom m
  linear_combination (1 - X) * h + fibStepGF m * hg

/-! ### Coefficients of products -/

private lemma coeff_mul_mk (a b : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk (fun k => (a k : ℚ)) * PowerSeries.mk (fun k => (b k : ℚ))) =
      ((∑ j ∈ Finset.range (n + 1), a j * b (n - j) : ℤ) : ℚ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  simp [coeff_mk]

private lemma coeff_X_pow_mul_of_le (f : PowerSeries ℚ) (i n : ℕ) (h : i ≤ n) :
    coeff n (X ^ i * f) = coeff (n - i) f := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, add_comm, coeff_X_pow_mul]

private lemma coeff_prod_mk_aux (r : ℕ) :
    ∀ (g : Fin r → ℕ → ℚ) (n N : ℕ), n ≤ N →
      coeff n (∏ j, PowerSeries.mk (g j)) =
        ∑ k ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
          (fun k => ∑ i, (k i).val = n), ∏ i, g i (k i).val := by
  induction r with
  | zero =>
    intro g n N hN
    have hU := Finset.univ_unique (α := Fin 0 → Fin (N + 1))
    rw [hU]
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn' : ¬ (0 = n) := fun h => hn h.symm
      simp [hn, hn']
  | succ r ih =>
    intro g n N hN
    have hProd : (∏ j, PowerSeries.mk (g j)) =
        PowerSeries.mk (g 0) * ∏ j : Fin r, PowerSeries.mk (g j.succ) :=
      Fin.prod_univ_succ _
    rw [hProd]
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk]
    have hMid : ∀ (t : Fin (N + 1)) (s : Fin r → Fin (N + 1)),
        (if ∑ i, (((Fin.consEquiv (fun _ : Fin (r + 1) => Fin (N + 1))) (t, s)) i).val
            = n then
          ∏ i, g i ((((Fin.consEquiv (fun _ : Fin (r + 1) => Fin (N + 1))) (t, s))) i).val
          else (0 : ℚ)) =
        (if t.val + ∑ i, (s i).val = n then
          g 0 t.val * ∏ i : Fin r, g i.succ (s i).val else 0) := by
      intro t s
      rw [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero]
      have hS : (∑ i : Fin r, ((Fin.cons
            (α := fun _ : Fin (r + 1) => Fin (N + 1)) (t, s).1 (t, s).2 i.succ).val : ℕ)) =
          ∑ i : Fin r, (((t, s).2 i).val : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.cons_succ]
      have hP : (∏ i : Fin r, g i.succ ((Fin.cons
            (α := fun _ : Fin (r + 1) => Fin (N + 1)) (t, s).1 (t, s).2 i.succ).val : ℕ)) =
          ∏ i : Fin r, g i.succ (((t, s).2 i).val : ℕ) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Fin.cons_succ]
      rw [hS, hP]
    have hInner : ∀ (t : Fin (N + 1)),
        (∑ s : Fin r → Fin (N + 1), (if t.val + ∑ i, (s i).val = n then
          g 0 t.val * ∏ i : Fin r, g i.succ (s i).val else (0 : ℚ))) =
        (if t.val ≤ n then g 0 t.val *
          (∑ s ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
            (fun s => ∑ i, (s i).val = n - t.val),
            ∏ i : Fin r, g i.succ (s i).val) else 0) := by
      intro t
      by_cases ht : t.val ≤ n
      · rw [ite_eq_left ht, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : ∑ i, (s i).val = n - t.val
        · have hP : t.val + ∑ i, (s i).val = n := by omega
          rw [ite_eq_left hP, ite_eq_left hs]
        · have hP : ¬ (t.val + ∑ i, (s i).val = n) := by omega
          rw [ite_eq_right hP, ite_eq_right hs]
      · rw [ite_eq_right ht]
        apply Finset.sum_eq_zero
        intro s _
        have hP : ¬ (t.val + ∑ i, (s i).val = n) := by omega
        exact ite_eq_right hP
    have hRHS : (∑ k ∈ (Finset.univ : Finset (Fin (r + 1) → Fin (N + 1))).filter
          (fun k => ∑ i, (k i).val = n), ∏ i, g i (k i).val) =
        ∑ k ∈ Finset.range n.succ,
          g 0 k * (∑ s ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
            (fun s => ∑ i, (s i).val = n - k), ∏ i : Fin r, g i.succ (s i).val) := by
      rw [Finset.sum_filter]
      have hRe := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Fin (N + 1)))
        (fun k => if ∑ i, (k i).val = n then ∏ i, g i (k i).val else (0 : ℚ))).symm
      rw [hRe, Fintype.sum_prod_type]
      simp only [hMid, hInner]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ n then g 0 k *
        (∑ s ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
          (fun s => ∑ i, (s i).val = n - k), ∏ i : Fin r, g i.succ (s i).val) else 0)]
      have hSub : Finset.range n.succ ⊆ Finset.range (N + 1) :=
        Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega))
      have hVan : ∀ k ∈ Finset.range (N + 1), k ∉ Finset.range n.succ →
          (if k ≤ n then g 0 k * (∑ s ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
            (fun s => ∑ i, (s i).val = n - k), ∏ i : Fin r, g i.succ (s i).val) else (0 : ℚ)) =
              0 := by
        intro k _ hk
        have hk' : ¬ k ≤ n := by
          rw [Finset.mem_range, not_lt] at hk
          omega
        rw [ite_eq_right hk']
      rw [(Finset.sum_subset hSub hVan).symm]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by
        have hkm := Finset.mem_range.mp hk
        omega
      rw [ite_eq_left hkn]
    rw [hRHS]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : n - k ≤ N := by
      have hkm := Finset.mem_range.mp hk
      omega
    congr 1
    exact ih (fun j t => g j.succ t) (n - k) N hle

/-- A composition sum is the coefficient of the product of the generating functions. -/
private lemma coeff_compProdSum {r : ℕ} (s : Fin r → ℕ → ℤ) (t : ℕ) :
    ((compProdSum s t : ℤ) : ℚ) =
      coeff t (∏ j : Fin r, PowerSeries.mk (fun k => (s j k : ℚ))) := by
  have h := coeff_prod_mk_aux r (fun j k => ((s j k : ℤ) : ℚ)) t t le_rfl
  unfold compProdSum
  push_cast
  exact h.symm

private lemma mk_fibStep (m : ℕ) :
    PowerSeries.mk (fun k => ((fibStep m k : ℤ) : ℚ)) = fibStepGF m := rfl

private lemma coeff_fibStepGF (m n : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) :=
  coeff_mk ..

private lemma mk_sub (a b : ℕ → ℤ) :
    PowerSeries.mk (fun k => ((a k - b k : ℤ) : ℚ)) =
      PowerSeries.mk (fun k => (a k : ℚ)) - PowerSeries.mk (fun k => (b k : ℚ)) := by
  ext k
  simp

private lemma coeff_mul_fibStepGF (a b n : ℕ) :
    coeff n (fibStepGF a * fibStepGF b) =
      ((∑ j ∈ Finset.range (n + 1), fibStep a j * fibStep b (n - j) : ℤ) : ℚ) :=
  coeff_mul_mk _ _ _

/-- The convolution of two Fibonacci step sequences, shifted by `X ^ k`; the truncated form is
valid for every index because `F^{(a)}_0 = 0`. -/
private lemma coeff_X_pow_mul_conv (a b k N : ℕ) :
    coeff N (X ^ k * (fibStepGF a * fibStepGF b)) =
      ((∑ j ∈ Finset.range (N - k + 1), fibStep a j * fibStep b (N - k - j) : ℤ) : ℚ) := by
  by_cases h : k ≤ N
  · rw [coeff_X_pow_mul_of_le _ _ _ h]
    exact coeff_mul_mk _ _ _
  · rw [coeff_X_pow_mul', ite_eq_right h, Nat.sub_eq_zero_of_le (by omega)]
    simp [fibStep_zero]

private lemma prod_fin_three (a b c : ℕ → ℤ) :
    ∏ j : Fin 3, PowerSeries.mk (fun k => (((fun i k => ![a, b, c] i k) j k : ℤ) : ℚ)) =
      PowerSeries.mk (fun k => (a k : ℚ)) * PowerSeries.mk (fun k => (b k : ℚ)) *
        PowerSeries.mk (fun k => (c k : ℚ)) := by
  rw [Fin.prod_univ_three]
  rfl

private lemma prod_fin_four (a b c d : ℕ → ℤ) :
    ∏ j : Fin 4, PowerSeries.mk (fun k => (((fun i k => ![a, b, c, d] i k) j k : ℤ) : ℚ)) =
      PowerSeries.mk (fun k => (a k : ℚ)) * PowerSeries.mk (fun k => (b k : ℚ)) *
        PowerSeries.mk (fun k => (c k : ℚ)) * PowerSeries.mk (fun k => (d k : ℚ)) := by
  rw [Fin.prod_univ_four]
  rfl

private lemma fibStep_one_of_pos (j : ℕ) (hj : 1 ≤ j) : fibStep 1 j = 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · rfl
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj'
      rw [show 1 + i + 1 = i + 2 by omega, fibStep_add_two]
      simp only [Finset.Icc_self, Finset.sum_singleton]
      rw [show i + 2 - 1 = 1 + i by omega]
      exact ih (by omega)

/-! ### Identities for general step orders -/

-- The hypotheses of the source statement are not needed for the proof.
set_option linter.unusedVariables false in
/-- **Truncated convolution of the $m$-step and $(m+1)$-step Fibonacci numbers.** Write
$F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later
term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all natural
numbers $m \ge 1$ and $n \ge m$,
$$\sum_{j=0}^{n-m} F^{(m)}_j F^{(m+1)}_{n-m-j} = F^{(m+1)}_n - F^{(m)}_n.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 1. -/
theorem sum_fibStep_mul_succ (m n : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ n) :
    ∑ j ∈ Finset.range (n - m + 1),
        fibStep m j * fibStep (m + 1) (n - m - j) =
      fibStep (m + 1) n - fibStep m n := by
  have h := congrArg (coeff n) (fibStepGF_sub_succ m)
  rw [mul_assoc, coeff_X_pow_mul_conv, map_sub, coeff_fibStepGF, coeff_fibStepGF] at h
  exact_mod_cast h.symm

-- The hypotheses of the source statement are not needed for the proof.
set_option linter.unusedVariables false in
/-- **Iterated convolution of Fibonacci $m$-step and $(m+p)$-step numbers.** Let $F^{(k)}_j$ be
the $j$-th Fibonacci $k$-step number: the sequence starts $F^{(k)}_0 = 0$, $F^{(k)}_1 = 1$, and each
later term is the sum of the $k$ terms before it (terms of negative index being $0$). For all
natural numbers $m$, $p$ and $n$ with $m \ge 1$ and $n \ge m$,

$$\sum_{k=0}^{p-1} \sum_{j=0}^{n-m-k} F^{(m)}_j \, F^{(m+p)}_{n-m-k-j} =
F^{(m+p)}_n - F^{(m)}_n,$$

where an inner sum whose upper limit $n - m - k$ is negative counts as $0$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 3. -/
theorem sum_sum_fibStep_mul (m p n : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ n) :
    ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (n - m - k + 1),
        fibStep m j * fibStep (m + p) (n - m - k - j) =
      fibStep (m + p) n - fibStep m n := by
  have h := congrArg (coeff n) (fibStepGF_sub m p)
  rw [show X ^ m * (∑ k ∈ Finset.range p, X ^ k) * fibStepGF m * fibStepGF (m + p) =
      X ^ m * ((∑ k ∈ Finset.range p, X ^ k) * (fibStepGF m * fibStepGF (m + p))) by ring,
    Finset.sum_mul, coeff_X_pow_mul_of_le _ _ _ hn, map_sum, map_sub, coeff_fibStepGF,
    coeff_fibStepGF] at h
  simp only [coeff_X_pow_mul_conv] at h
  exact_mod_cast h.symm

/-- **Convolution of the $m$-step Fibonacci numbers with consecutive sums of the
$(m+2)$-step ones.** Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$,
$F^{(m)}_1 = 1$, and each later term is the sum of the $m$ terms before it, terms at negative
indices being $0$). For all natural numbers $m \ge 1$ and $n \ge m$,
$$\sum_{j=0}^{n-m-1} F^{(m)}_j \bigl(F^{(m+2)}_{n-m-j} + F^{(m+2)}_{n-m-j-1}\bigr) =
F^{(m+2)}_n - F^{(m)}_n.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 4. -/
theorem sum_fibStep_mul_add (m n : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ n) :
    ∑ j ∈ Finset.range (n - m), fibStep m j *
        (fibStep (m + 2) (n - m - j) +
          fibStep (m + 2) (n - m - j - 1)) =
      fibStep (m + 2) n - fibStep m n := by
  rw [← sum_sum_fibStep_mul m 2 n hm hn, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Nat.sub_zero, Nat.sub_self, fibStep_zero, mul_zero, add_zero]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rcases Nat.eq_zero_or_pos (n - m) with h0 | hpos
  · rw [h0]
    simp [fibStep_zero]
  · rw [show n - m - 1 + 1 = n - m by omega]
    apply Finset.sum_congr rfl
    intro j _
    rw [show n - m - 1 - j = n - m - j - 1 by omega]

/-- **Double partial sums of Fibonacci step numbers.** For natural numbers $p$ and $n$ with
$1 \le p \le n$, the Fibonacci $(p+1)$-step numbers $F^{(p+1)}_j$ satisfy
$$F^{(p+1)}_n - 1 = \sum_{k=0}^{p-1} \sum_{j=0}^{n-2-k} F^{(p+1)}_j,$$
where an inner sum whose upper limit is $-1$ is empty.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 7. -/
theorem fibStep_sub_one_eq_sum_sum (p n : ℕ)
    (hp : 1 ≤ p) (hn : p ≤ n) :
    fibStep (p + 1) n - 1 =
      ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (n - 1 - k),
        fibStep (p + 1) j := by
  have h := sum_sum_fibStep_mul 1 p n le_rfl (by omega)
  rw [fibStep_one_of_pos n (by omega), add_comm 1 p] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_range_succ', fibStep_zero, zero_mul, add_zero,
    ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [fibStep_one_of_pos _ (by omega), one_mul]
  congr 1
  omega

/-- **Exchange identity for convolutions of $(m-2)$-, $(m-1)$- and $m$-step Fibonacci numbers.**
Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each
later term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all
natural numbers $m \ge 3$ and $n \ge 1$,
$$\sum_{j=0}^{n} F^{(m-2)}_j \bigl(F^{(m)}_{n-j} - F^{(m-1)}_{n-j}\bigr) =
\sum_{j=0}^{n-1} F^{(m)}_j \bigl(F^{(m-1)}_{n-1-j} - F^{(m-2)}_{n-1-j}\bigr).$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 10. -/
theorem sum_fibStep_sub_eq (m n : ℕ) (hm : 3 ≤ m)
    (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), fibStep (m - 2) j *
        (fibStep m (n - j) - fibStep (m - 1) (n - j)) =
      ∑ j ∈ Finset.range n, fibStep m j *
        (fibStep (m - 1) (n - 1 - j) - fibStep (m - 2) (n - 1 - j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  have hgf : fibStepGF k * (fibStepGF (k + 2) - fibStepGF (k + 1)) =
      X * (fibStepGF (k + 2) * (fibStepGF (k + 1) - fibStepGF k)) := by
    have h1 := fibStepGF_sub_succ k
    have h2 := fibStepGF_sub_succ (k + 1)
    rw [pow_succ] at h2
    linear_combination fibStepGF k * h2 - X * fibStepGF (k + 2) * h1
  have h := congrArg (coeff n) hgf
  rw [← mk_fibStep, ← mk_fibStep (k + 2), ← mk_fibStep (k + 1), ← mk_sub, ← mk_sub,
    coeff_mul_mk, show n = n - 1 + 1 by omega, coeff_succ_X_mul, coeff_mul_mk,
    show n - 1 + 1 = n by omega] at h
  exact_mod_cast h

-- The hypotheses of the source statement are not needed for the proof.
set_option linter.unusedVariables false in
/-- **A product identity for Fibonacci step generating functions of orders $m$, $m+p$,
$m+p+q$.** Let $m, p, q \ge 1$ be natural numbers. For each $k$, let
$F^{(k)} = \sum_{n \ge 0} F^{(k)}_n X^n$ in $\mathbb{Q}[[X]]$ be the ordinary generating function
of the Fibonacci $k$-step numbers $F^{(k)}_n$. Then
$$X^{2m+p} (1-X^p)(1-X^q) F^{(m)} F^{(m+p)} F^{(m+p+q)} =
X^m (1-X)(1-X^p) F^{(m)} F^{(m+p+q)} - (1-X)^2 \left(F^{(m+p)} - F^{(m)}\right).$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 24. -/
theorem fibStepGF_triple_identity (m p q : ℕ)
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    PowerSeries.X ^ (2 * m + p) *
        (1 - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) *
        fibStepGF m * fibStepGF (m + p) * fibStepGF (m + p + q) =
      PowerSeries.X ^ m * (1 - PowerSeries.X) *
          (1 - PowerSeries.X ^ p) * fibStepGF m *
          fibStepGF (m + p + q) -
        (1 - PowerSeries.X) ^ 2 *
          (fibStepGF (m + p) - fibStepGF m) := by
  have hgeo (r : ℕ) : (1 - X) * ∑ k ∈ Finset.range r, (X : PowerSeries ℚ) ^ k = 1 - X ^ r := by
    have := geom_sum_mul (X : PowerSeries ℚ) r
    linear_combination -this
  have h1 := fibStepGF_sub m p
  have h2 := fibStepGF_sub (m + p) q
  have g1 := hgeo p
  have g2 := hgeo q
  linear_combination (1 - X) ^ 2 * h1 -
      X ^ m * (1 - X ^ p) * fibStepGF m * (1 - X) * h2 +
      (X ^ m * fibStepGF m * fibStepGF (m + p)) * (1 - X) * g1 -
      X ^ m * X ^ (m + p) * (1 - X ^ p) * fibStepGF m * fibStepGF (m + p) *
        fibStepGF (m + p + q) * g2

-- The hypotheses of the source statement are not needed for the proof.
set_option linter.unusedVariables false in
/-- **Generating-function form of the triple convolution with two consecutive step sequences.**
For a natural number $s$ let $F^{(s)}(X) = \sum_{n \ge 0} F^{(s)}_n X^n$ be the ordinary
generating function, with rational coefficients, of the Fibonacci $s$-step numbers
$F^{(s)}_n$. For all natural numbers $m \ge 1$ and $p \ge 1$, the formal power series over
$\mathbb{Q}$ satisfy
$$
X^m F^{(m)}(X) F^{(m+1)}(X) F^{(p)}(X) = F^{(p)}(X) F^{(m+1)}(X) - F^{(p)}(X) F^{(m)}(X).
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 25. -/
theorem fibStepGF_mixed_triple (m p : ℕ) (hm : 1 ≤ m)
    (hp : 1 ≤ p) :
    PowerSeries.X ^ m * fibStepGF m * fibStepGF (m + 1) *
        fibStepGF p =
      fibStepGF p * fibStepGF (m + 1) - fibStepGF p * fibStepGF m := by
  linear_combination -(fibStepGF p) * fibStepGF_sub_succ m

-- The hypotheses of the source statement are not needed for the proof.
set_option linter.unusedVariables false in
/-- **Triple convolution of two consecutive Fibonacci step sequences with a third.** Write
$F^{(s)}_k$ for the Fibonacci $s$-step numbers, and write $\sum_{K(3,N)}$ for a sum over all
$(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = N$. For all natural numbers $m \ge 1$,
$p \ge 1$ and $n \ge m$,
$$
\sum_{K(3, n - m)} F^{(m)}_{k_1} F^{(m+1)}_{k_2} F^{(p)}_{k_3} =
\sum_{j=0}^{n} F^{(p)}_j F^{(m+1)}_{n-j} - \sum_{j=0}^{n} F^{(p)}_j F^{(m)}_{n-j}.
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 25. -/
theorem compProdSum_fibStep_triple (m p n : ℕ)
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hn : m ≤ n) :
    compProdSum (fun i k => ![fibStep m, fibStep (m + 1),
        fibStep p] i k) (n - m) =
      ∑ j ∈ Finset.range (n + 1),
          fibStep p j * fibStep (m + 1) (n - j) -
        ∑ j ∈ Finset.range (n + 1),
          fibStep p j * fibStep m (n - j) := by
  apply Int.cast_injective (α := ℚ)
  rw [coeff_compProdSum, prod_fin_three, mk_fibStep, mk_fibStep, mk_fibStep,
    ← coeff_X_pow_mul_of_le _ _ _ hn]
  have h := congrArg (coeff n) (fibStepGF_mixed_triple m p hm hp)
  rw [map_sub, coeff_mul_fibStepGF, coeff_mul_fibStepGF] at h
  rw [show X ^ m * (fibStepGF m * fibStepGF (m + 1) * fibStepGF p) =
    X ^ m * fibStepGF m * fibStepGF (m + 1) * fibStepGF p by ring, h]
  push_cast
  ring

/-! ### Further generating functions -/

private lemma ne_zero_of_constantCoeff_eq_one (f : PowerSeries ℚ) (h : constantCoeff f = 1) :
    f ≠ 0 := by
  intro hf
  rw [hf, map_zero] at h
  exact zero_ne_one h

/-- Generating function of the Jacobsthal numbers. -/
private noncomputable def jacobsthalGF : PowerSeries ℚ :=
  PowerSeries.mk fun k => (jacobsthalSeq k : ℚ)

private lemma jacobsthalGF_denom : (1 - X - 2 * X ^ 2) * jacobsthalGF = X := by
  ext n
  rw [sub_mul, sub_mul, one_mul, mul_assoc, map_sub, map_sub, coeff_X]
  match n with
  | 0 => simp [jacobsthalGF, jacobsthalSeq]
  | 1 => simp [jacobsthalGF, jacobsthalSeq, coeff_X_pow_mul', coeff_succ_X_mul]
  | n + 2 =>
    rw [coeff_succ_X_mul, show (2 : PowerSeries ℚ) = C (2 : ℚ) from rfl, coeff_C_mul,
      coeff_X_pow_mul]
    simp only [jacobsthalGF, coeff_mk, jacobsthalSeq]
    push_cast
    simp

/-- Generating function of the Pell numbers. -/
private noncomputable def pellGF : PowerSeries ℚ :=
  PowerSeries.mk fun k => (((MetaMathlibExt.pellNumber k : ℤ)) : ℚ)

private lemma pellGF_denom : (1 - 2 * X - X ^ 2) * pellGF = X := by
  ext n
  rw [sub_mul, sub_mul, one_mul, mul_assoc, map_sub, map_sub, coeff_X]
  match n with
  | 0 => simp [pellGF, MetaMathlibExt.pellNumber]
  | 1 =>
    rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from rfl, coeff_C_mul, coeff_succ_X_mul]
    simp [pellGF, MetaMathlibExt.pellNumber, coeff_X_pow_mul']
  | n + 2 =>
    rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from rfl, coeff_C_mul, coeff_succ_X_mul,
      coeff_X_pow_mul]
    simp only [pellGF, coeff_mk, MetaMathlibExt.pellNumber]
    push_cast
    simp

/-- Generating function of the powers of two. -/
private noncomputable def twoPowGF : PowerSeries ℚ :=
  PowerSeries.mk fun k => (((2 : ℤ) ^ k : ℤ) : ℚ)

private lemma twoPowGF_denom : (1 - 2 * X) * twoPowGF = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, show (2 : PowerSeries ℚ) = C (2 : ℚ) from rfl,
    coeff_C_mul, coeff_one]
  match n with
  | 0 => simp [twoPowGF]
  | n + 1 =>
    rw [coeff_succ_X_mul]
    simp only [twoPowGF, coeff_mk]
    push_cast
    simp [pow_succ]
    ring

/-- `(1 - 2X) F^{(k)} F^{(k+1)} = X F^{(k)} - X^2 F^{(k+1)}`. -/
private lemma one_sub_two_mul_fibStepGF (k : ℕ) :
    (1 - 2 * X) * fibStepGF k * fibStepGF (k + 1) =
      X * fibStepGF k - X ^ 2 * fibStepGF (k + 1) := by
  have hd := fibStepGF_denom' k
  have hs := fibStepGF_sub_succ k
  rw [pow_succ] at hd
  linear_combination fibStepGF (k + 1) * hd + X * hs

/-! ### More identities for general step orders -/

/-- **Convolution of the $(m-1)$-step and $m$-step Fibonacci numbers against powers of two.**
Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each
later term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all
natural numbers $m \ge 2$ and $n \ge 2$,
$$\sum_{j=0}^{n} F^{(m-1)}_j F^{(m)}_{n-j} =
\sum_{j=0}^{n-2} 2^j \bigl(F^{(m-1)}_{n-1-j} - F^{(m)}_{n-2-j}\bigr).$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 12. -/
theorem sum_fibStep_pred_mul (m n : ℕ) (hm : 2 ≤ m)
    (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        fibStep (m - 1) j * fibStep m (n - j) =
      ∑ j ∈ Finset.range (n - 1), 2 ^ j *
        (fibStep (m - 1) (n - 1 - j) - fibStep m (n - 2 - j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 - 1 = k by omega, show t + 2 - 1 = t + 1 by omega]
  have hmk : X ^ 1 * fibStepGF k - X ^ 2 * fibStepGF (k + 1) =
      PowerSeries.mk fun i => ((fibStep k (i - 1) - fibStep (k + 1) (i - 2) : ℤ) : ℚ) := by
    ext i
    rw [map_sub, coeff_shift, coeff_shift, coeff_mk]
    push_cast
    rfl
  have hgf : fibStepGF k * fibStepGF (k + 1) =
      twoPowGF * (X ^ 1 * fibStepGF k - X ^ 2 * fibStepGF (k + 1)) := by
    have h1 := one_sub_two_mul_fibStepGF k
    have h2 := twoPowGF_denom
    linear_combination twoPowGF * h1 - fibStepGF k * fibStepGF (k + 1) * h2
  have h := congrArg (coeff (t + 2)) hgf
  rw [coeff_mul_fibStepGF, hmk, twoPowGF, coeff_mul_mk] at h
  have h' := Int.cast_injective (α := ℚ) h
  rw [h', Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [show t + 2 - (t + 1) - 1 = 0 by omega, show t + 2 - (t + 1) - 2 = 0 by omega,
    show t + 2 - (t + 2) - 1 = 0 by omega, show t + 2 - (t + 2) - 2 = 0 by omega,
    fibStep_zero, sub_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show t + 2 - j - 1 = t + 1 - j by omega, show t + 2 - j - 2 = t + 2 - 2 - j by omega]

/-- Alternating sums of a sequence of the form `b_j + b_{j-1}` telescope. -/
private lemma sum_neg_one_pow_telescope (b : ℕ → ℤ) (hb : b 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (b j + b (j - 1)) = (-1) ^ (n + 1) * b (n - 1) := by
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hb]
    · ring

/-- For `k ≥ 1`, the difference `F^{(k+2)} - F^{(k)}` has coefficients `b_j + b_{j-1}`, where
`b_j` is the convolution of `F^{(k+2)}` and `F^{(k)}` shifted by `k`. -/
private lemma fibStep_add_two_sub_eq (k j : ℕ) :
    fibStep (k + 2) j - fibStep k j =
      (∑ i ∈ Finset.range (j - k + 1), fibStep (k + 2) i * fibStep k (j - k - i)) +
        (∑ i ∈ Finset.range (j - 1 - k + 1), fibStep (k + 2) i * fibStep k (j - 1 - k - i)) := by
  apply Int.cast_injective (α := ℚ)
  have hgf : fibStepGF (k + 2) - fibStepGF k =
      X ^ k * (fibStepGF (k + 2) * fibStepGF k) +
        X * (X ^ k * (fibStepGF (k + 2) * fibStepGF k)) := by
    have h := fibStepGF_sub k 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
    linear_combination h
  have h := congrArg (coeff j) hgf
  rw [map_sub, map_add, coeff_fibStepGF, coeff_fibStepGF, coeff_X_pow_mul_conv] at h
  rw [Int.cast_sub, Int.cast_add, h]
  congr 1
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [coeff_zero_X_mul]
    simp [fibStep_zero]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [coeff_succ_X_mul, coeff_X_pow_mul_conv, Nat.add_sub_cancel]

/-- **Alternating sum of differences of $2m$-step and $(2m-2)$-step Fibonacci numbers.** Write
$F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later
term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all natural
numbers $m \ge 2$ and $n \ge 2m - 1$,
$$\sum_{j=0}^{n-1} (-1)^j \bigl(F^{(2m)}_j - F^{(2m-2)}_j\bigr) =
(-1)^{n+1} \sum_{j=0}^{n-2m+1} F^{(2m)}_j F^{(2m-2)}_{n-2m+1-j}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 15. -/
theorem sum_neg_one_pow_sub_even (m n : ℕ)
    (hm : 2 ≤ m) (hn : 2 * m - 1 ≤ n) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
        (fibStep (2 * m) j - fibStep (2 * m - 2) j) =
      (-1 : ℤ) ^ (n + 1) *
        ∑ j ∈ Finset.range (n - 2 * m + 2),
          fibStep (2 * m) j * fibStep (2 * m - 2) (n - 2 * m + 1 - j) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 2 := ⟨2 * m - 2, by omega⟩
  rw [hk, show k + 2 - 2 = k by omega]
  simp only [fibStep_add_two_sub_eq k]
  rw [sum_neg_one_pow_telescope (fun j => ∑ i ∈ Finset.range (j - k + 1),
      fibStep (k + 2) i * fibStep k (j - k - i)) (by simp [fibStep_zero])]
  rcases Nat.lt_or_ge n (k + 2) with h | h
  · obtain rfl : n = k + 1 := by omega
    simp [Finset.sum_range_succ, fibStep_zero]
  rw [show n - 1 - k + 1 = n - (k + 2) + 2 by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  omega

/-- **Alternating sums of differences of odd-order Fibonacci step numbers.** Let $F^{(k)}_j$ be
the $j$-th Fibonacci $k$-step number: the sequence starts $F^{(k)}_0 = 0$, $F^{(k)}_1 = 1$, and each
later term is the sum of the $k$ terms before it (terms of negative index being $0$). For all
natural numbers $m$ and $n$ with $m \ge 1$ and $n \ge 2m$,

$$\sum_{j=0}^{n-1} (-1)^{j+1} \bigl(F^{(2m+1)}_j - F^{(2m-1)}_j\bigr) =
(-1)^n \sum_{j=0}^{n-2m} F^{(2m+1)}_j \, F^{(2m-1)}_{n-2m-j}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 17. -/
theorem sum_neg_one_pow_sub_odd (m n : ℕ)
    (hm : 1 ≤ m) (hn : 2 * m ≤ n) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ (j + 1) *
        (fibStep (2 * m + 1) j - fibStep (2 * m - 1) j) =
      (-1 : ℤ) ^ n *
        ∑ j ∈ Finset.range (n - 2 * m + 1),
          fibStep (2 * m + 1) j * fibStep (2 * m - 1) (n - 2 * m - j) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk, show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega]
  simp only [fibStep_add_two_sub_eq k, pow_succ, mul_neg_one, neg_mul,
    Finset.sum_neg_distrib]
  rw [sum_neg_one_pow_telescope (fun j => ∑ i ∈ Finset.range (j - k + 1),
      fibStep (k + 2) i * fibStep k (j - k - i)) (by simp [fibStep_zero])]
  rw [pow_succ, show n - 1 - k + 1 = n - (k + 1) + 1 by omega]
  simp only [mul_neg_one, neg_mul, neg_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  omega

/-- **Convolution of the $m$-step and $(m-2)$-step Fibonacci numbers via Jacobsthal numbers.**
Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each
later term is the sum of the $m$ terms before it, terms at negative indices being $0$), and $J_n$
for the Jacobsthal numbers ($J_0 = 0$, $J_1 = 1$, $J_{n+2} = J_{n+1} + 2 J_n$). For all natural
numbers $m \ge 3$ and $n \ge 2$,
$$\sum_{j=0}^{n} F^{(m)}_j F^{(m-2)}_{n-j} =
J_{n-1} + \sum_{j=0}^{n-2} J_j \bigl(F^{(m-2)}_{n-j} - F^{(m)}_{n-2-j}\bigr).$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 19. -/
theorem sum_fibStep_mul_sub_two (m n : ℕ) (hm : 3 ≤ m)
    (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        fibStep m j * fibStep (m - 2) (n - j) =
      jacobsthalSeq (n - 1) +
        ∑ j ∈ Finset.range (n - 1), jacobsthalSeq j *
          (fibStep (m - 2) (n - j) - fibStep m (n - 2 - j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 2 = k by omega, show t + 2 - 1 = t + 1 by omega]
  have hmk : X ^ 0 * fibStepGF k - X ^ 2 * fibStepGF (k + 2) =
      PowerSeries.mk fun i => ((fibStep k (i - 0) - fibStep (k + 2) (i - 2) : ℤ) : ℚ) := by
    ext i
    rw [map_sub, coeff_shift, coeff_shift, coeff_mk]
    push_cast
    rfl
  have hL : (1 - X - 2 * X ^ 2) * (fibStepGF (k + 2) * fibStepGF k) =
      X * (X ^ 0 * fibStepGF k - X ^ 2 * fibStepGF (k + 2)) := by
    have hd := fibStepGF_denom' k
    have hs := fibStepGF_sub k 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      zero_add] at hs
    rw [pow_succ] at hd
    linear_combination (1 + X) * fibStepGF (k + 2) * hd + X * hs
  have hgf : fibStepGF (k + 2) * fibStepGF k =
      jacobsthalGF * (X ^ 0 * fibStepGF k - X ^ 2 * fibStepGF (k + 2)) := by
    apply X_mul_cancel
    linear_combination jacobsthalGF * hL - fibStepGF (k + 2) * fibStepGF k * jacobsthalGF_denom
  have h := congrArg (coeff (t + 2)) hgf
  rw [coeff_mul_fibStepGF, hmk, jacobsthalGF, coeff_mul_mk] at h
  have h' := Int.cast_injective (α := ℚ) h
  rw [h', Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [show t + 2 - (t + 1) - 0 = 1 by omega, show t + 2 - (t + 1) - 2 = 0 by omega,
    show t + 2 - (t + 2) - 0 = 0 by omega, show t + 2 - (t + 2) - 2 = 0 by omega,
    fibStep_zero, fibStep_one, sub_zero, mul_zero, add_zero, mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show t + 2 - j - 2 = t + 2 - 2 - j by omega, Nat.sub_zero]

/-- `X P F^{(k)} F^{(k+1)} = F^{(k)} (P - F^{(k+1)}) - X P F^{(k+1)}` for the Pell generating
function `P`. -/
private lemma pellGF_fibStepGF (k : ℕ) :
    X * (pellGF * fibStepGF k * fibStepGF (k + 1)) =
      fibStepGF k * (pellGF - fibStepGF (k + 1)) - X * (pellGF * fibStepGF (k + 1)) := by
  have hP := pellGF_denom
  have h1 := one_sub_two_mul_fibStepGF k
  have hne : (1 - 2 * X - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    apply ne_zero_of_constantCoeff_eq_one
    simp
  apply mul_left_cancel₀ hne
  linear_combination (X * fibStepGF k * fibStepGF (k + 1) - fibStepGF k +
      X * fibStepGF (k + 1)) * hP + h1

/-- **Triple convolution of Pell numbers with two consecutive Fibonacci step sequences.** Write
$P_k$ for the Pell numbers ($P_0 = 0$, $P_1 = 1$, $P_{k+2} = 2P_{k+1} + P_k$), $F^{(s)}_k$ for
the Fibonacci $s$-step numbers, and $\sum_{K(3,N)}$ for a sum over all
$(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = N$. For all natural numbers $m \ge 2$
and $n \ge 1$,
$$
\sum_{K(3, n - 1)} P_{k_1} F^{(m-1)}_{k_2} F^{(m)}_{k_3} =
\sum_{j=0}^{n} F^{(m-1)}_j \left(P_{n-j} - F^{(m)}_{n-j}\right) -
\sum_{j=0}^{n-1} P_j F^{(m)}_{n-1-j}.
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 21. -/
theorem compProdSum_pell_fibStep (m n : ℕ)
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    compProdSum
        (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ),
          fibStep (m - 1), fibStep m] i k) (n - 1) =
      ∑ j ∈ Finset.range (n + 1), fibStep (m - 1) j *
          ((MetaMathlibExt.pellNumber (n - j) : ℤ) -
            fibStep m (n - j)) -
        ∑ j ∈ Finset.range n,
          (MetaMathlibExt.pellNumber j : ℤ) * fibStep m (n - 1 - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 - 1 = k by omega, Nat.add_sub_cancel]
  apply Int.cast_injective (α := ℚ)
  rw [coeff_compProdSum, prod_fin_three, mk_fibStep, mk_fibStep]
  have h := congrArg (coeff (t + 1)) (pellGF_fibStepGF k)
  rw [coeff_succ_X_mul, map_sub, coeff_succ_X_mul] at h
  rw [show PowerSeries.mk (fun k => (((fun t => (MetaMathlibExt.pellNumber t : ℤ)) k : ℤ) : ℚ)) =
    pellGF from rfl, h, pellGF, ← mk_fibStep, ← mk_fibStep, ← mk_sub, coeff_mul_mk,
    coeff_mul_mk]
  push_cast
  rfl

-- The hypotheses of the source statement are not needed for the proof.
set_option linter.unusedVariables false in
/-- **Convolution of four consecutive Fibonacci step sequences.** Write $F^{(s)}_k$ for the
Fibonacci $s$-step numbers, and write $\sum_{K(4,N)}$ for a sum over all
$(k_1, k_2, k_3, k_4) \in \mathbb{N}^4$ with $k_1 + k_2 + k_3 + k_4 = N$. For all natural numbers
$m \ge 1$ and $n \ge 2m + 2$,
$$
\sum_{K(4, n - 2m - 2)} F^{(m)}_{k_1} F^{(m+1)}_{k_2} F^{(m+2)}_{k_3} F^{(m+3)}_{k_4} =
\sum_{j=0}^{n} \left(F^{(m+3)}_j - F^{(m+2)}_j\right) \left(F^{(m+1)}_{n-j} - F^{(m)}_{n-j}\right).
$$

The paper prints the index of the last factor on the left as $k_3$; it is corrected to $k_4$
here.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 34. -/
theorem compProdSum_four_consecutive (m n : ℕ)
    (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) :
    compProdSum (fun i k => ![fibStep m, fibStep (m + 1),
        fibStep (m + 2), fibStep (m + 3)] i k) (n - 2 * m - 2) =
      ∑ j ∈ Finset.range (n + 1),
        (fibStep (m + 3) j - fibStep (m + 2) j) *
          (fibStep (m + 1) (n - j) - fibStep m (n - j)) := by
  apply Int.cast_injective (α := ℚ)
  have hgf : (fibStepGF (m + 3) - fibStepGF (m + 2)) * (fibStepGF (m + 1) - fibStepGF m) =
      X ^ (2 * m + 2) *
        (fibStepGF m * fibStepGF (m + 1) * fibStepGF (m + 2) * fibStepGF (m + 3)) := by
    rw [fibStepGF_sub_succ (m + 2), fibStepGF_sub_succ m]
    ring
  have h := congrArg (coeff n) hgf
  rw [← mk_fibStep, ← mk_fibStep (m + 2), ← mk_fibStep (m + 1), ← mk_fibStep m, ← mk_sub,
    ← mk_sub, coeff_mul_mk, coeff_X_pow_mul_of_le _ _ _ hn] at h
  rw [coeff_compProdSum, prod_fin_four, show n - 2 * m - 2 = n - (2 * m + 2) by omega]
  exact h.symm

private lemma diff_single (t : ℕ) :
    fibStepGF (t + 1) - fibStepGF t = X ^ t * fibStepGF t * fibStepGF (t + 1) :=
  fibStepGF_sub_succ t

private lemma shift_succ (l m : ℕ) :
    (l + 1) * (m + (l + 1) - 1) = l * (m + l - 1) + (m + 2 * l) := by
  cases l with
  | zero => simp
  | succ l =>
    have e1 : m + (l + 1 + 1) - 1 = m + l + 1 := by omega
    have e2 : m + (l + 1) - 1 = m + l := by omega
    rw [e1, e2]
    ring

private lemma prod_diff_eq (l m : ℕ) :
    ∏ j : Fin l, (fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val)) =
      X ^ (l * (m + l - 1)) * ∏ j : Fin (2 * l), fibStepGF (m + j.val) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hLHS : (∏ j : Fin (l + 1),
          (fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val))) =
        (∏ j : Fin l, (fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val))) *
          (fibStepGF (m + 2 * l + 1) - fibStepGF (m + 2 * l)) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
    have hRHS : (∏ j : Fin (2 * (l + 1)), fibStepGF (m + j.val)) =
        (∏ j : Fin (2 * l), fibStepGF (m + j.val)) *
          fibStepGF (m + 2 * l) * fibStepGF (m + 2 * l + 1) := by
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Fin.prod_univ_castSucc,
        Fin.prod_univ_castSucc]
      congr 1
    rw [hLHS, hRHS, ih, diff_single, shift_succ, pow_add]
    ring

-- Coefficient comparison gives the result without using the positivity hypotheses.
set_option linter.unusedVariables false in
/-- **Convolution of an odd number of consecutive Fibonacci step sequences.** Write $F^{(s)}_k$
for the Fibonacci $s$-step numbers, and write $\sum_{K(r,N)}$ for a sum over all
$(k_1, \dots, k_r) \in \mathbb{N}^r$ with $k_1 + \dots + k_r = N$. For all natural numbers
$\ell \ge 1$, $m \ge 1$ and $n \ge \ell(m + \ell - 1)$,
$$
\sum_{K(2\ell+1, n - \ell(m + \ell - 1))} \prod_{j=0}^{2\ell} F^{(m+j)}_{k_{j+1}} =
\sum_{K(\ell+1, n)} F^{(m+2\ell)}_{k_{\ell+1}} \prod_{j=0}^{\ell-1}
\left(F^{(m+2j+1)}_{k_{j+1}} - F^{(m+2j)}_{k_{j+1}}\right).
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 35. -/
theorem compProdSum_odd (l m n : ℕ) (hl : 1 ≤ l)
    (hm : 1 ≤ m) (hn : l * (m + l - 1) ≤ n) :
    @compProdSum (2 * l + 1) (fun (j : Fin (2 * l + 1)) k =>
        fibStep (m + j.val) k) (n - l * (m + l - 1)) =
      @compProdSum (l + 1) (fun (j : Fin (l + 1)) k =>
        if (j.val : ℕ) = l then fibStep (m + 2 * l) k
        else fibStep (m + 2 * j.val + 1) k -
          fibStep (m + 2 * j.val) k) n := by
  apply Int.cast_injective (α := ℚ)
  rw [coeff_compProdSum, coeff_compProdSum]
  have h1 : ∏ j : Fin (2 * l + 1), PowerSeries.mk (fun k => ((fibStep (m + j.val) k : ℤ) : ℚ)) =
      (∏ j : Fin (2 * l), fibStepGF (m + j.val)) * fibStepGF (m + 2 * l) := by
    rw [Fin.prod_univ_castSucc]
    rfl
  have h2 : ∏ j : Fin (l + 1), PowerSeries.mk (fun k => (((if (j.val : ℕ) = l then
        fibStep (m + 2 * l) k else fibStep (m + 2 * j.val + 1) k -
          fibStep (m + 2 * j.val) k) : ℤ) : ℚ)) =
      (∏ j : Fin l, (fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val))) *
        fibStepGF (m + 2 * l) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      rw [← mk_fibStep, ← mk_fibStep, ← mk_sub]
      congr 1
      funext k
      simp [Fin.val_castSucc, j.isLt.ne]
    · simp only [Fin.val_last, ite_true]
      rfl
  rw [h1, h2, prod_diff_eq, mul_assoc, coeff_X_pow_mul_of_le _ _ _ hn]

/-- The Fibonacci step recurrence written forward: `F_{N+m} = ∑_{k<m} F_{N+k}`. -/
private lemma fibStep_add_eq_sum (m N : ℕ) (h : 2 ≤ N + m) :
    fibStep m (N + m) = ∑ k ∈ Finset.range m, fibStep m (N + k) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' h
  rw [ht, fibStep_add_two]
  apply Finset.sum_nbij' (fun j => m - j) (fun k => m - k)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    congr 1
    omega

/-- **Sum of $2m + 2$ consecutive Fibonacci $m$-step numbers.** Write $F^{(m)}_n$ for the
Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later term is the sum of
the $m$ terms before it, terms at negative indices being $0$). For every natural number $m \ge 2$
and every natural number $n$,
$$\sum_{k=0}^{2m+1} F^{(m)}_{n+k} = 4 F^{(m)}_{n+2m}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Lemma 39. -/
theorem sum_fibStep_window (m n : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range (2 * m + 2), fibStep m (n + k) =
      4 * fibStep m (n + 2 * m) := by
  have r1 := fibStep_add_eq_sum m n (by omega)
  have r2 := fibStep_add_eq_sum m (n + m + 1) (by omega)
  have e1 : ∑ k ∈ Finset.range (m + 1), fibStep m (n + m + k) =
      ∑ k ∈ Finset.range m, fibStep m (n + m + k) + fibStep m (n + 2 * m) := by
    rw [Finset.sum_range_succ, show n + m + m = n + 2 * m by ring]
  have e2 : ∑ k ∈ Finset.range (m + 1), fibStep m (n + m + k) =
      ∑ k ∈ Finset.range m, fibStep m (n + m + 1 + k) + fibStep m (n + m) := by
    rw [Finset.sum_range_succ']
    simp only [add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ring
  have r3 := fibStep_add_eq_sum m (n + m) (by omega)
  rw [show n + m + m = n + 2 * m by ring] at r3
  rw [show n + m + 1 + m = n + 2 * m + 1 by ring] at r2
  rw [show 2 * m + 2 = m + (m + 2) by ring, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_succ]
  simp only [← add_assoc]
  rw [show n + m + m = n + 2 * m by ring]
  linarith

private lemma sum_range_sum_range_sub (f : ℕ → ℤ) (P : ℕ) :
    ∑ k ∈ Finset.range P, ∑ j ∈ Finset.range (P - k), f j =
      ∑ j ∈ Finset.range P, ((P - j : ℕ) : ℤ) * f j := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    simp only [show ∀ k, P + 1 - (k + 1) = P - k from fun k => by omega]
    rw [ih, Finset.sum_range_succ (fun j => f j), Finset.sum_range_succ,
      show P + 1 - P = 1 by omega, Nat.cast_one, one_mul, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show P + 1 - j = (P - j) + 1 by omega]
    push_cast
    ring

private lemma sum_Icc_one_eq (g : ℕ → ℤ) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, g k = ∑ j ∈ Finset.range M, g (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Summation by parts with the weights `M - j`. -/
private lemma sum_weight_sub (a : ℕ → ℤ) (M : ℕ) :
    ∑ j ∈ Finset.range M, ((M - j : ℕ) : ℤ) * (a (j + 2) - a (j + 1)) =
      ∑ j ∈ Finset.range M, a (j + 2) - M * a 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have htel : ∑ j ∈ Finset.range M, (a (j + 2) - a (j + 1)) = a (M + 1) - a 1 := by
      have := Finset.sum_range_sub (fun j => a (j + 1)) M
      simpa using this
    have hsplit : ∑ j ∈ Finset.range M, ((M + 1 - j : ℕ) : ℤ) * (a (j + 2) - a (j + 1)) =
        ∑ j ∈ Finset.range M, ((M - j : ℕ) : ℤ) * (a (j + 2) - a (j + 1)) +
          ∑ j ∈ Finset.range M, (a (j + 2) - a (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      rw [show M + 1 - j = (M - j) + 1 by omega]
      push_cast
      ring
    rw [Finset.sum_range_succ, hsplit, ih, htel, Finset.sum_range_succ,
      show M + 1 - M = 1 by omega]
    push_cast
    ring

/-- The weighted sum `∑_{j<M} (M - j) F_{n+j+1}` appearing in Theorem 8, with integer weights. -/
private lemma weight_cast (M j : ℕ) (hj : j ∈ Finset.range M) :
    ((M - j : ℕ) : ℤ) = (M : ℤ) - j := by
  have := Finset.mem_range.mp hj
  push_cast [show j ≤ M by omega]
  ring

private lemma sum_weight_cast (M : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range M, ((M - j : ℕ) : ℤ) * f j = ∑ j ∈ Finset.range M, ((M : ℤ) - j) * f j :=
  Finset.sum_congr rfl fun j hj => by rw [weight_cast M j hj]

/-- **Partial sums of the Fibonacci $m$-step numbers.** For natural numbers $m \ge 2$ and $n$,
the Fibonacci $m$-step numbers $F^{(m)}_k$ satisfy
$$(m-1) \sum_{k=0}^{n} F^{(m)}_k =
F^{(m)}_{n+m} - \sum_{k=1}^{m-2} (m-1-k) F^{(m)}_{n+k} - 1.$$

The source prints this identity divided by $m - 1$ and with coefficients $k$ in place of
$m-1-k$; its proof gives $m-1-k$, and the printed form already fails at $m = 4$, $n = 1$, where
it gives $2/3$ instead of $1$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 8. -/
theorem mul_sum_fibStep (m n : ℕ) (hm : 2 ≤ m) :
    ((m : ℤ) - 1) * ∑ k ∈ Finset.range (n + 1), fibStep m k =
      fibStep m (n + m) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          ((m - 1 - k : ℕ) : ℤ) * fibStep m (n + k) - 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show M + 2 - 2 = M by omega, sum_Icc_one_eq]
  simp only [show ∀ j, M + 2 - 1 - (j + 1) = M - j from fun j => by omega]
  rw [sum_weight_cast M (fun j => fibStep (M + 2) (n + (j + 1)))]
  push_cast
  induction n with
  | zero =>
    -- The base case is Corollary 7 with `p = M + 1`, after exchanging the double sum.
    have h := fibStep_sub_one_eq_sum_sum (M + 1) (M + 2) (by omega) (by omega)
    rw [show M + 2 - 1 = M + 1 by omega, show M + 1 + 1 = M + 2 by omega] at h
    rw [sum_range_sum_range_sub, Finset.sum_range_succ', fibStep_zero, mul_zero,
      add_zero] at h
    rw [Finset.sum_range_one, fibStep_zero, mul_zero, zero_add]
    have e : ∑ j ∈ Finset.range M, ((M + 1 - (j + 1) : ℕ) : ℤ) * fibStep (M + 2) (j + 1) =
        ∑ j ∈ Finset.range M, ((M : ℤ) - j) * fibStep (M + 2) (0 + (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show M + 1 - (j + 1) = M - j by omega, zero_add, weight_cast M j hj]
    linear_combination -h - e
  | succ n ih =>
    have hrec := fibStep_add_eq_sum (M + 2) (n + 1) (by omega)
    rw [Finset.sum_range_succ', Finset.sum_range_succ, add_zero] at hrec
    have hparts := sum_weight_sub (fun i => fibStep (M + 2) (n + i)) M
    rw [sum_weight_cast M] at hparts
    rw [Finset.sum_range_succ]
    have i1 : ∀ j, n + 1 + (j + 1) = n + (j + 2) := fun j => by ring
    simp only [i1] at hrec ⊢
    have hs : ∑ j ∈ Finset.range M, ((M : ℤ) - j) * fibStep (M + 2) (n + (j + 2)) -
        ∑ j ∈ Finset.range M, ((M : ℤ) - j) * fibStep (M + 2) (n + (j + 1)) =
        ∑ j ∈ Finset.range M, ((M : ℤ) - j) *
          (fibStep (M + 2) (n + (j + 2)) - fibStep (M + 2) (n + (j + 1))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    linear_combination ih - hrec + hs + hparts

/-! ### Explicit denominators for the fixed step orders -/

private lemma fibStepGF_denom_two : (1 - X - X ^ 2) * fibStepGF 2 = X := by
  have h := fibStepGF_denom 2
  rw [show Finset.Icc 1 2 = {1, 2} from rfl] at h
  simpa [Finset.sum_insert, sub_sub] using h

private lemma fibStepGF_denom_three : (1 - X - X ^ 2 - X ^ 3) * fibStepGF 3 = X := by
  have h := fibStepGF_denom 3
  rw [show Finset.Icc 1 3 = {1, 2, 3} from rfl] at h
  simpa [Finset.sum_insert, sub_sub, add_assoc] using h

private lemma fibStepGF_denom_four : (1 - X - X ^ 2 - X ^ 3 - X ^ 4) * fibStepGF 4 = X := by
  have h := fibStepGF_denom 4
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from rfl] at h
  simpa [Finset.sum_insert, sub_sub, add_assoc] using h

private lemma fibStepGF_denom_five :
    (1 - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) * fibStepGF 5 = X := by
  have h := fibStepGF_denom 5
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} from rfl] at h
  simpa [Finset.sum_insert, sub_sub, add_assoc] using h

private lemma coeff_shift_pell (j n : ℕ) :
    coeff n (X ^ j * pellGF) = (((MetaMathlibExt.pellNumber (n - j) : ℤ)) : ℚ) := by
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · exact coeff_mk ..
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp [MetaMathlibExt.pellNumber]

private lemma coeff_shift_jacobsthal (j n : ℕ) :
    coeff n (X ^ j * jacobsthalGF) = ((jacobsthalSeq (n - j) : ℤ) : ℚ) := by
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · exact coeff_mk ..
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp [jacobsthalSeq]

private lemma coeff_X_pow_lt (N i T : ℕ) (h : i < T) :
    coeff (N + T) (X ^ i : PowerSeries ℚ) = 0 := by
  rw [coeff_X_pow]
  split_ifs with h'
  · omega
  · rfl

private lemma coeff_two_mul (f : PowerSeries ℚ) (n : ℕ) : coeff n (2 * f) = 2 * coeff n f := by
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from rfl, coeff_C_mul]

private lemma coeff_mul_pellGF (b n : ℕ) :
    coeff n (pellGF * fibStepGF b) =
      ((∑ j ∈ Finset.range (n + 1),
        (MetaMathlibExt.pellNumber j : ℤ) * fibStep b (n - j) : ℤ) : ℚ) :=
  coeff_mul_mk _ _ _

private lemma coeff_mul_jacobsthalGF (b n : ℕ) :
    coeff n (jacobsthalGF * fibStepGF b) =
      ((∑ j ∈ Finset.range (n + 1), jacobsthalSeq j * fibStep b (n - j) : ℤ) : ℚ) :=
  coeff_mul_mk _ _ _

/-! ### Identities for fixed step orders -/

private lemma mk_pell :
    PowerSeries.mk (fun k => (((fun t => (MetaMathlibExt.pellNumber t : ℤ)) k : ℤ) : ℚ)) =
      pellGF := rfl

/-- **Convolution of the Fibonacci and tetranacci numbers.** Write $F_n$ and $Q_n$ for the
Fibonacci and tetranacci numbers, that is, the Fibonacci $m$-step numbers $F^{(m)}_n$ for
$m = 2, 4$ ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later term is the sum of the $m$ terms
before it, terms at negative indices being $0$). For every natural number $n$,
$$\sum_{j=0}^{n} F_j Q_{n-j} = Q_{n+1} + Q_{n-1} - F_{n+1},$$
where for $n = 0$ the term $Q_{n-1}$ is $Q_0 = 0$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollaries 9 and 16. -/
theorem sum_fib_mul_tetra (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), fibStep 2 j * fibStep 4 (n - j) =
      fibStep 4 (n + 1) + fibStep 4 (n - 1) - fibStep 2 (n + 1) := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : X ^ 1 * (fibStepGF 2 * fibStepGF 4) =
      X ^ 0 * fibStepGF 4 + X ^ 2 * fibStepGF 4 - X ^ 0 * fibStepGF 2 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4) ^ 1) (by simp))
    linear_combination
        (-(fibStepGF 4) * X ^ 5 - (fibStepGF 4) * X ^ 4 - (fibStepGF 4) * X ^ 3
            - (fibStepGF 4) * X ^ 2
            + (fibStepGF 4) * X - X ^ 4 - X ^ 3 - X ^ 2 - X + 1) * hG2 +
        (X ^ 4 + X ^ 3 + X ^ 2 + X - 1) * hG4
  have h := congrArg (coeff (n + 1)) key
  simp only [map_add, map_sub, coeff_shift] at h
  rw [coeff_X_pow_mul] at h
  rw [coeff_mul_fibStepGF] at h
  simp only [show n + 1 - 0 = n + 1 by omega, show n + 1 - 2 = n - 1 by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  linarith

/-- **Convolution of the Fibonacci and pentanacci numbers.** Write $F_n$ for the Fibonacci numbers
and $P_n$ for the pentanacci numbers (the Fibonacci $m$-step numbers $F^{(m)}_n$ with $m = 2$ and
$m = 5$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} F_j P_{n-j} = P_{n+2} + P_{n-1} - F_{n+2}$, where $P_{n-1}$ is read as
$P_0 = 0$ when $n = 0$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 9. -/
theorem two_mul_sum_fib_mul_penta (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        fibStep 2 j * fibStep 5 (n - j) =
      fibStep 5 (n + 2) + fibStep 5 (n - 1) - fibStep 2 (n + 2) := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 2 * (fibStepGF 2 * fibStepGF 5)) =
      X ^ 0 * fibStepGF 5 + X ^ 3 * fibStepGF 5 - X ^ 0 * fibStepGF 2 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) ^ 1) (by simp))
    linear_combination
        (-2 * (fibStepGF 5) * X ^ 7 - 2 * (fibStepGF 5) * X ^ 6 - 2 * (fibStepGF 5) * X ^ 5
            - 2 * (fibStepGF 5) * X ^ 4
            - 2 * (fibStepGF 5) * X ^ 3 + 2 * (fibStepGF 5) * X ^ 2 - X ^ 5 - X ^ 4 - X ^ 3 - X ^ 2
            - X + 1) * hG2 +
        (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X - 1) * hG5
  have h := congrArg (coeff (n + 2)) key
  simp only [map_add, map_sub, coeff_two_mul, coeff_shift] at h
  rw [coeff_X_pow_mul] at h
  rw [coeff_mul_fibStepGF] at h
  simp only [show n + 2 - 0 = n + 2 by omega, show n + 2 - 3 = n - 1 by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  linarith

/-- **Convolution of the pentanacci and tribonacci numbers.** Write $P_n$ for the pentanacci
numbers and $T_n$ for the tribonacci numbers (the Fibonacci $m$-step numbers $F^{(m)}_n$ with
$m = 5$ and $m = 3$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} P_j T_{n-j} = P_{n+3} + P_{n+1} + P_{n-1} - T_{n+3} - T_{n+1}$, where
$P_{n-1}$ is read as $P_0 = 0$ when $n = 0$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 9. -/
theorem two_mul_sum_penta_mul_trib (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        fibStep 5 j * fibStep 3 (n - j) =
      fibStep 5 (n + 3) + fibStep 5 (n + 1) + fibStep 5 (n - 1) -
        fibStep 3 (n + 3) - fibStep 3 (n + 1) := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 3 * (fibStepGF 5 * fibStepGF 3)) =
      X ^ 0 * fibStepGF 5 + X ^ 2 * fibStepGF 5 + X ^ 4 * fibStepGF 5 - X ^ 0 * fibStepGF 3
          - X ^ 2 * fibStepGF 3 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) ^ 1) (by simp))
    linear_combination
        (-2 * (fibStepGF 5) * X ^ 8 - 2 * (fibStepGF 5) * X ^ 7 - 2 * (fibStepGF 5) * X ^ 6
            - 2 * (fibStepGF 5) * X ^ 5
            - 2 * (fibStepGF 5) * X ^ 4 + 2 * (fibStepGF 5) * X ^ 3 - X ^ 7 - X ^ 6 - 2 * X ^ 5
                - 2 * X ^ 4
            - 2 * X ^ 3 - X + 1) * hG3 +
        (X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X - 1) * hG5
  have h := congrArg (coeff (n + 3)) key
  simp only [map_add, map_sub, coeff_two_mul, coeff_shift] at h
  rw [coeff_X_pow_mul] at h
  rw [coeff_mul_fibStepGF] at h
  simp only [show n + 3 - 0 = n + 3 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 4 = n - 1 by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  linarith

/-- **Convolution of the pentanacci and tribonacci numbers, second closed form.** Write $P_n$ for
the pentanacci numbers and $T_n$ for the tribonacci numbers (the Fibonacci $m$-step numbers
$F^{(m)}_n$ with $m = 5$ and $m = 3$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} P_j T_{n-j} = -P_{n+7} + 2P_{n+6} - P_{n+5} + 2P_{n+4} + P_{n+3} - T_{n+4} +
T_{n+2}$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 18. -/
theorem two_mul_sum_penta_mul_trib' (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        fibStep 5 j * fibStep 3 (n - j) =
      -fibStep 5 (n + 7) + 2 * fibStep 5 (n + 6) -
        fibStep 5 (n + 5) + 2 * fibStep 5 (n + 4) +
        fibStep 5 (n + 3) - fibStep 3 (n + 4) + fibStep 3 (n + 2) := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 7 * (fibStepGF 5 * fibStepGF 3)) =
      -(X ^ 0 * fibStepGF 5) + 2 * (X ^ 1 * fibStepGF 5) - X ^ 2 * fibStepGF 5
          + 2 * (X ^ 3 * fibStepGF 5)
          + X ^ 4 * fibStepGF 5 - X ^ 3 * fibStepGF 3 + X ^ 5 * fibStepGF 3 + X ^ 1 - X ^ 2
              + X ^ 3 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) ^ 1) (by simp))
    linear_combination
        (-2 * (fibStepGF 5) * X ^ 12 - 2 * (fibStepGF 5) * X ^ 11 - 2 * (fibStepGF 5) * X ^ 10
            - 2 * (fibStepGF 5) * X ^ 9
            - 2 * (fibStepGF 5) * X ^ 8 + 2 * (fibStepGF 5) * X ^ 7 + X ^ 10 + X ^ 9 - 2 * X ^ 5
                - X ^ 4
            + X ^ 3) * hG3 +
        (2 * X ^ 8 + X ^ 7 + 3 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 3 * X
            + 1) * hG5
  have h := congrArg (coeff (n + 7)) key
  simp only [map_add, map_sub, map_neg, coeff_two_mul, coeff_shift,
      coeff_X_pow_lt n 1 7 (by norm_num), coeff_X_pow_lt n 2 7 (by norm_num),
      coeff_X_pow_lt n 3 7 (by norm_num)] at h
  rw [coeff_X_pow_mul] at h
  rw [coeff_mul_fibStepGF] at h
  simp only [show n + 7 - 0 = n + 7 by omega, show n + 7 - 1 = n + 6 by omega,
      show n + 7 - 2 = n + 5 by omega, show n
      + 7 - 3 = n + 4 by omega, show n + 7 - 4 = n + 3 by omega,
          show n + 7 - 5 = n + 2 by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  linarith

/-- **Convolution of the Jacobsthal and tribonacci numbers.** Write $J_n$ for the Jacobsthal
numbers ($J_0 = 0$, $J_1 = 1$, $J_{n+2} = J_{n+1} + 2J_n$) and $T_n$ for the tribonacci numbers
(the Fibonacci $3$-step numbers $F^{(3)}_n$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} J_j T_{n-j} = 2J_{n+1} + J_{n+2} - T_{n+3} - T_{n+1}$.

The source prints this identity with a factor $1/2$ on part of the right-hand side; it is stated
here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 20. -/
theorem two_mul_sum_jacobsthal_mul_trib (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        jacobsthalSeq j * fibStep 3 (n - j) =
      2 * jacobsthalSeq (n + 1) + jacobsthalSeq (n + 2) -
        fibStep 3 (n + 3) - fibStep 3 (n + 1) := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 3 * (jacobsthalGF * fibStepGF 3)) =
      2 * (X ^ 2 * jacobsthalGF) + X ^ 1 * jacobsthalGF - X ^ 0 * fibStepGF 3 - X ^ 2 * fibStepGF 3
          + X ^ 1 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - X - 2 * X ^ 2) ^ 1) (by simp))
    linear_combination
        (-4 * (jacobsthalGF) * X ^ 5 - 2 * (jacobsthalGF) * X ^ 4 + 2 * (jacobsthalGF) * X ^ 3
            - 2 * X ^ 4
            - X ^ 3 - X ^ 2 - X + 1) * hG3 +
        (2 * X ^ 5 + 5 * X ^ 4 + 3 * X ^ 3 - X ^ 2 - X) * jacobsthalGF_denom
  have h := congrArg (coeff (n + 3)) key
  simp only [map_add, map_sub, coeff_two_mul, coeff_shift, coeff_shift_jacobsthal,
      coeff_X_pow_lt n 1 3 (by norm_num)] at h
  rw [coeff_X_pow_mul] at h
  rw [coeff_mul_jacobsthalGF] at h
  simp only [show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 0 = n + 3 by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  linarith

/-- **Convolution of the Pell numbers with the Fibonacci numbers.** Let $\mathcal{P}_j$ be the
Pell numbers ($\mathcal{P}_0 = 0$, $\mathcal{P}_1 = 1$,
$\mathcal{P}_{j+2} = 2\mathcal{P}_{j+1} + \mathcal{P}_j$) and $F_j$ the Fibonacci numbers
($F_0 = 0$, $F_1 = 1$, $F_{j+2} = F_{j+1} + F_j$), that is, the Fibonacci $2$-step numbers. For
every natural number $n$,

$$\sum_{j=0}^{n} \mathcal{P}_j \, F_{n-j} = \mathcal{P}_n - F_n.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 22. -/
theorem sum_pell_mul_fib (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (MetaMathlibExt.pellNumber j : ℤ) * fibStep 2 (n - j) =
      (MetaMathlibExt.pellNumber n : ℤ) - fibStep 2 n := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : X ^ 0 * (pellGF * fibStepGF 2) =
      X ^ 0 * pellGF - X ^ 0 * fibStepGF 2 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - 2 * X - X ^ 2) ^ 1) (by simp))
    linear_combination
        (-(pellGF) * X ^ 2 - 2 * (pellGF) * X + (pellGF) - X ^ 2 - 2 * X + 1) * hG2 +
        (X ^ 2 + 2 * X - 1) * pellGF_denom
  have h := congrArg (coeff (n + 0)) key
  simp only [map_sub, coeff_shift, coeff_shift_pell] at h
  rw [coeff_X_pow_mul] at h
  rw [coeff_mul_pellGF] at h
  simp only [show n + 0 - 0 = n by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  linarith

/-- **Pell–Fibonacci–tribonacci triple sum via a Pell–tribonacci convolution.** Write $P_k$ for
the Pell numbers ($P_0 = 0$, $P_1 = 1$, $P_{k+2} = 2P_{k+1} + P_k$), $F_k$ and $T_k$ for the
Fibonacci $2$- and $3$-step numbers, and $\sum_{K(3,n)}$ for a sum over all
$(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = n$. For every natural number $n$,
$$
\sum_{K(3,n)} P_{k_1} F_{k_2} T_{k_3} = P_{n+1} + F_{n+2} - T_{n+3} - \sum_{j=0}^{n} P_j T_{n-j}.
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 23. -/
theorem compProdSum_pell_fib_trib (n : ℕ) :
    compProdSum
        (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ),
          fibStep 2, fibStep 3] i k) n =
      (MetaMathlibExt.pellNumber (n + 1) : ℤ) + fibStep 2 (n + 2) -
        fibStep 3 (n + 3) -
        ∑ j ∈ Finset.range (n + 1),
          (MetaMathlibExt.pellNumber j : ℤ) * fibStep 3 (n - j) := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : X ^ 3 * (pellGF * fibStepGF 2 * fibStepGF 3) =
      X ^ 2 * pellGF + X ^ 1 * fibStepGF 2 - X ^ 0 * fibStepGF 3 - X ^ 3 * (pellGF * fibStepGF 3)
          + X ^ 1 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - 2 * X - X ^ 2) ^ 1) (by simp))
    linear_combination
        ((fibStepGF 3) * (pellGF) * X ^ 8 + 3 * (fibStepGF 3) * (pellGF) * X ^ 7
            + 2 * (fibStepGF 3) * (pellGF) * X ^ 6
            - 3 * (fibStepGF 3) * (pellGF) * X ^ 4 + (fibStepGF 3) * (pellGF) * X ^ 3 - X ^ 6
                - 3 * X ^ 5
            - 2 * X ^ 4 + 3 * X ^ 2 - X) * hG2 +
        ((pellGF) * X ^ 7 + 2 * (pellGF) * X ^ 6 - 2 * (pellGF) * X ^ 5 - 2 * (pellGF) * X ^ 4
            + (pellGF) * X ^ 3
            + X ^ 4 + 3 * X ^ 3 - 3 * X + 1) * hG3 +
        (-X ^ 7 - 3 * X ^ 6 - X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 - X ^ 2) * pellGF_denom
  have h := congrArg (coeff (n + 3)) key
  simp only [map_add, map_sub, coeff_shift, coeff_shift_pell,
    coeff_X_pow_lt n 1 3 (by norm_num)] at h
  rw [coeff_X_pow_mul, coeff_X_pow_mul] at h
  rw [coeff_mul_pellGF] at h
  simp only [show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 0 = n + 3 by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  rw [coeff_compProdSum, prod_fin_three, mk_pell, mk_fibStep, mk_fibStep]
  linarith

/-- **Closed form for the Pell–Fibonacci–tribonacci triple convolution.** Write $\mathcal{P}_n$
for the Pell numbers, $F_n$ for the Fibonacci numbers and $T_n$ for the tribonacci numbers (the
Fibonacci $m$-step numbers $F^{(m)}_n$ with $m = 2$ and $m = 3$). For every integer $n \ge 0$,
$2 \sum \mathcal{P}_{k_1} F_{k_2} T_{k_3} = \mathcal{P}_{n+1} - T_{n+3} - T_{n+2} + 2F_{n+2}$,
where the sum runs over all triples $(k_1, k_2, k_3)$ of nonnegative integers with
$k_1 + k_2 + k_3 = n$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 23. -/
theorem two_mul_compProdSum_pell_fib_trib (n : ℕ) :
    2 * compProdSum
        (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ),
          fibStep 2, fibStep 3] i k) n =
      (MetaMathlibExt.pellNumber (n + 1) : ℤ) - fibStep 3 (n + 3) -
        fibStep 3 (n + 2) + 2 * fibStep 2 (n + 2) := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 3 * (pellGF * fibStepGF 2 * fibStepGF 3)) =
      X ^ 2 * pellGF - X ^ 0 * fibStepGF 3 - X ^ 1 * fibStepGF 3 + 2 * (X ^ 1 * fibStepGF 2)
          + X ^ 1 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - 2 * X - X ^ 2) ^ 1) (by simp))
    linear_combination
        (2 * (fibStepGF 3) * (pellGF) * X ^ 8 + 6 * (fibStepGF 3) * (pellGF) * X ^ 7
            + 4 * (fibStepGF 3) * (pellGF) * X ^ 6
            - 6 * (fibStepGF 3) * (pellGF) * X ^ 4 + 2 * (fibStepGF 3) * (pellGF) * X ^ 3
                - 2 * X ^ 6
            - 6 * X ^ 5 - 4 * X ^ 4 + 6 * X ^ 2 - 2 * X) * hG2 +
        (-2 * (pellGF) * X ^ 6 - 4 * (pellGF) * X ^ 5 + 2 * (pellGF) * X ^ 4 + X ^ 5 + 4 * X ^ 4
            + 3 * X ^ 3
            - 3 * X ^ 2 - 2 * X + 1) * hG3 +
        (-X ^ 7 - 2 * X ^ 6 + X ^ 5 + X ^ 4 + 2 * X ^ 3 - X ^ 2) * pellGF_denom
  have h := congrArg (coeff (n + 3)) key
  simp only [map_add, map_sub, coeff_two_mul, coeff_shift, coeff_shift_pell,
    coeff_X_pow_lt n 1 3 (by norm_num)] at h
  rw [coeff_X_pow_mul] at h
  simp only [show n + 3 - 2 = n + 1 by omega, show n + 3 - 0 = n + 3 by omega,
      show n + 3 - 1 = n + 2 by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  rw [coeff_compProdSum, prod_fin_three, mk_pell, mk_fibStep, mk_fibStep]
  linarith

/-- **Closed form of the Fibonacci–tribonacci–tetranacci triple sum.** Write $F_k$, $T_k$ and
$Q_k$ for the Fibonacci $2$-, $3$- and $4$-step numbers, and write $\sum_{K(3,n)}$ for a sum over
all $(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = n$. For every natural number $n$,
$$
\sum_{K(3,n)} F_{k_1} T_{k_2} Q_{k_3} = Q_{n+4} + Q_{n+2} - T_{n+5} + F_{n+3}.
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 26. -/
theorem compProdSum_fib_trib_tetra (n : ℕ) :
    compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) n =
      fibStep 4 (n + 4) + fibStep 4 (n + 2) - fibStep 3 (n + 5) +
        fibStep 2 (n + 3) := by
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : X ^ 5 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 4) =
      X ^ 1 * fibStepGF 4 + X ^ 3 * fibStepGF 4 - X ^ 0 * fibStepGF 3 + X ^ 2 * fibStepGF 2
          + X ^ 1 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - X - X ^ 2 - X ^ 3
          - X ^ 4) ^ 1) (by simp))
    linear_combination
        ((fibStepGF 3) * (fibStepGF 4) * X ^ 12 + 2 * (fibStepGF 3) * (fibStepGF 4) * X ^ 11
            + 3 * (fibStepGF 3) * (fibStepGF 4) * X ^ 10
            + 2 * (fibStepGF 3) * (fibStepGF 4) * X ^ 9 - (fibStepGF 3) * (fibStepGF 4) * X ^ 7
                - 2 * (fibStepGF 3) * (fibStepGF 4) * X ^ 6
            + (fibStepGF 3) * (fibStepGF 4) * X ^ 5 - X ^ 9 - 2 * X ^ 8 - 3 * X ^ 7 - 2 * X ^ 6
                + X ^ 4
            + 2 * X ^ 3 - X ^ 2) * hG2 +
        (-(fibStepGF 4) * X ^ 10 - (fibStepGF 4) * X ^ 9 - (fibStepGF 4) * X ^ 8
            - (fibStepGF 4) * X ^ 7
            + (fibStepGF 4) * X ^ 6 + X ^ 6 + 2 * X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - 2 * X + 1) * hG3 +
        (-X ^ 8 - X ^ 7 - 2 * X ^ 6 - X ^ 5 + X ^ 4 + 2 * X ^ 2 - X) * hG4
  have h := congrArg (coeff (n + 5)) key
  simp only [map_add, map_sub, coeff_shift, coeff_X_pow_lt n 1 5 (by norm_num)] at h
  rw [coeff_X_pow_mul] at h
  simp only [show n + 5 - 1 = n + 4 by omega, show n + 5 - 3 = n + 2 by omega,
      show n + 5 - 0 = n + 5 by omega, show n
      + 5 - 2 = n + 3 by omega] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  rw [coeff_compProdSum, prod_fin_three, mk_fibStep, mk_fibStep, mk_fibStep]
  linarith

/-- **Triple convolution of the tribonacci, tetranacci and pentanacci numbers.** Write $T_n$,
$Q_n$ and $P_n$ for the Fibonacci $m$-step numbers $F^{(m)}_n$ with $m = 3, 4, 5$ respectively.
For every integer $n \ge 7$,
$2 \sum T_{k_1} Q_{k_2} P_{k_3} = P_n + P_{n-2} + P_{n-4} + T_n - T_{n-2} - 2Q_n$, where the sum
runs over all triples $(k_1, k_2, k_3)$ of nonnegative integers with $k_1 + k_2 + k_3 = n - 7$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 27. -/
theorem two_mul_compProdSum_trib_tetra_penta (n : ℕ)
    (hn : 7 ≤ n) :
    2 * compProdSum
        (fun i k => ![fibStep 3, fibStep 4, fibStep 5] i k) (n - 7) =
      fibStep 5 n + fibStep 5 (n - 2) + fibStep 5 (n - 4) +
        fibStep 3 n - fibStep 3 (n - 2) - 2 * fibStep 4 n := by
  obtain ⟨N, hN⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 7 * (fibStepGF 3 * fibStepGF 4 * fibStepGF 5)) =
      X ^ 0 * fibStepGF 5 + X ^ 2 * fibStepGF 5 + X ^ 4 * fibStepGF 5 + X ^ 0 * fibStepGF 3
          - X ^ 2 * fibStepGF 3
          - 2 * (X ^ 0 * fibStepGF 4) := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4) ^ 1 * (1 - X - X ^ 2 - X ^ 3
          - X ^ 4
          - X ^ 5) ^ 1) (by simp))
    linear_combination
        (2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 16 + 4 * (fibStepGF 4) * (fibStepGF 5) * X ^ 15
            + 6 * (fibStepGF 4) * (fibStepGF 5) * X ^ 14
            + 8 * (fibStepGF 4) * (fibStepGF 5) * X ^ 13
                + 6 * (fibStepGF 4) * (fibStepGF 5) * X ^ 12
            + 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 11 - 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 9
            - 4 * (fibStepGF 4) * (fibStepGF 5) * X ^ 8 + 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 7
            + X ^ 11 + 2 * X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 - 3 * X ^ 6 - 3 * X ^ 5 - 2 * X ^ 4
                - 2 * X ^ 3
            + 2 * X ^ 2 + 2 * X - 1) * hG3 +
        (-2 * (fibStepGF 5) * X ^ 13 - 2 * (fibStepGF 5) * X ^ 12 - 2 * (fibStepGF 5) * X ^ 11
            - 2 * (fibStepGF 5) * X ^ 10
            - 2 * (fibStepGF 5) * X ^ 9 + 2 * (fibStepGF 5) * X ^ 8 + 2 * X ^ 8 + 4 * X ^ 7
                + 6 * X ^ 6
            + 4 * X ^ 5 + 4 * X ^ 4 - 2 * X ^ 2 - 4 * X + 2) * hG4 +
        (-X ^ 11 - 2 * X ^ 10 - 2 * X ^ 9 - 4 * X ^ 8 - 4 * X ^ 7 - 3 * X ^ 6 - X ^ 5 - 2 * X ^ 4
            + 2 * X ^ 3
            + 2 * X - 1) * hG5
  have h := congrArg (coeff (N + 7)) key
  simp only [map_add, map_sub, coeff_two_mul, coeff_shift] at h
  rw [coeff_X_pow_mul] at h
  simp only [show N + 7 - 0 = n by omega, show N + 7 - 2 = n - 2 by omega,
      show N + 7 - 4 = n - 4 by omega] at h
  apply Int.cast_injective (α := ℚ)
  rw [show n - 7 = N by omega]
  push_cast at h ⊢
  rw [coeff_compProdSum, prod_fin_three, mk_fibStep, mk_fibStep, mk_fibStep]
  linarith

/-- **Triple convolution of the Fibonacci 2-, 4- and 5-step numbers.** Let $F_j$, $Q_j$ and $P_j$
be the Fibonacci $2$-, $4$- and $5$-step numbers, where the Fibonacci $k$-step numbers start
$0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative index being
$0$). For every natural number $n \ge 5$,

$$2 \sum_{k_1 + k_2 + k_3 = n - 5} F_{k_1} Q_{k_2} P_{k_3}
= -2Q_n - 2Q_{n-2} + P_{n+1} + P_{n-2} - F_{n+1} + 2F_n,$$

where the sum runs over all triples $(k_1, k_2, k_3)$ of natural numbers with
$k_1 + k_2 + k_3 = n - 5$.

The paper prints this identity with a factor $\tfrac{1}{2}$ on part of the right side.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 28. -/
theorem two_mul_compProdSum_fib_tetra_penta (n : ℕ)
    (hn : 5 ≤ n) :
    2 * compProdSum
        (fun i k => ![fibStep 2, fibStep 4, fibStep 5] i k) (n - 5) =
      -2 * fibStep 4 n - 2 * fibStep 4 (n - 2) +
        fibStep 5 (n + 1) + fibStep 5 (n - 2) - fibStep 2 (n + 1) +
        2 * fibStep 2 n := by
  obtain ⟨N, hN⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 6 * (fibStepGF 2 * fibStepGF 4 * fibStepGF 5)) =
      -(2 * (X ^ 1 * fibStepGF 4)) - 2 * (X ^ 3 * fibStepGF 4) + X ^ 0 * fibStepGF 5
          + X ^ 3 * fibStepGF 5
          - X ^ 0 * fibStepGF 2 + 2 * (X ^ 1 * fibStepGF 2) := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4
          - X ^ 5) ^ 1) (by simp))
    linear_combination
        (2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 15 + 4 * (fibStepGF 4) * (fibStepGF 5) * X ^ 14
            + 6 * (fibStepGF 4) * (fibStepGF 5) * X ^ 13
            + 8 * (fibStepGF 4) * (fibStepGF 5) * X ^ 12
                + 6 * (fibStepGF 4) * (fibStepGF 5) * X ^ 11
            + 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 10 - 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 8
            - 4 * (fibStepGF 4) * (fibStepGF 5) * X ^ 7 + 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 6
            - 2 * X ^ 10 - 3 * X ^ 9 - 4 * X ^ 8 - 5 * X ^ 7 - 2 * X ^ 6 + X ^ 5 + X ^ 4 + 2 * X ^ 3
            + 3 * X ^ 2 - 4 * X + 1) * hG2 +
        (-2 * (fibStepGF 5) * X ^ 12 - 2 * (fibStepGF 5) * X ^ 11 - 2 * (fibStepGF 5) * X ^ 10
            - 2 * (fibStepGF 5) * X ^ 9
            - 2 * (fibStepGF 5) * X ^ 8 + 2 * (fibStepGF 5) * X ^ 7 + 2 * X ^ 10 + 4 * X ^ 9
                + 4 * X ^ 8
            + 6 * X ^ 7 + 4 * X ^ 6 - 2 * X ^ 4 - 4 * X ^ 2 + 2 * X) * hG4 +
        (-X ^ 9 - X ^ 7 - 2 * X ^ 6 - X ^ 5 + X ^ 4 - 2 * X ^ 3 + X ^ 2 + 2 * X - 1) * hG5
  have h := congrArg (coeff (N + 6)) key
  simp only [map_add, map_sub, map_neg, coeff_two_mul, coeff_shift] at h
  rw [coeff_X_pow_mul] at h
  simp only [show N + 6 - 1 = n by omega, show N + 6 - 3 = n - 2 by omega,
      show N + 6 - 0 = n + 1 by omega] at h
  apply Int.cast_injective (α := ℚ)
  rw [show n - 5 = N by omega]
  push_cast at h ⊢
  rw [coeff_compProdSum, prod_fin_three, mk_fibStep, mk_fibStep, mk_fibStep]
  linarith

/-- **Triple convolution of the Fibonacci 2-, 3- and 5-step numbers.** Let $F_j$, $T_j$ and $P_j$
be the Fibonacci $2$-, $3$- and $5$-step numbers, where the Fibonacci $k$-step numbers start
$0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative index being
$0$). For every natural number $n \ge 5$,

$$2 \sum_{k_1 + k_2 + k_3 = n - 5} F_{k_1} T_{k_2} P_{k_3} =
P_n - P_{n-1} + P_{n-2} - T_n - T_{n-2} + F_{n-1},$$

where the sum runs over all triples $(k_1, k_2, k_3)$ of natural numbers with
$k_1 + k_2 + k_3 = n - 5$.

The paper prints this identity with a factor $\tfrac{1}{2}$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 29. -/
theorem two_mul_compProdSum_fib_trib_penta (n : ℕ)
    (hn : 5 ≤ n) :
    2 * compProdSum
        (fun i k => ![fibStep 2, fibStep 3, fibStep 5] i k) (n - 5) =
      fibStep 5 n - fibStep 5 (n - 1) + fibStep 5 (n - 2) -
        fibStep 3 n - fibStep 3 (n - 2) + fibStep 2 (n - 1) := by
  obtain ⟨N, hN⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 5 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 5)) =
      X ^ 0 * fibStepGF 5 - X ^ 1 * fibStepGF 5 + X ^ 2 * fibStepGF 5 - X ^ 0 * fibStepGF 3
          - X ^ 2 * fibStepGF 3
          + X ^ 1 * fibStepGF 2 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4
          - X ^ 5) ^ 1) (by simp))
    linear_combination
        (2 * (fibStepGF 3) * (fibStepGF 5) * X ^ 13 + 4 * (fibStepGF 3) * (fibStepGF 5) * X ^ 12
            + 6 * (fibStepGF 3) * (fibStepGF 5) * X ^ 11
            + 4 * (fibStepGF 3) * (fibStepGF 5) * X ^ 10 + 4 * (fibStepGF 3) * (fibStepGF 5) * X ^ 9
            - 2 * (fibStepGF 3) * (fibStepGF 5) * X ^ 7 - 4 * (fibStepGF 3) * (fibStepGF 5) * X ^ 6
            + 2 * (fibStepGF 3) * (fibStepGF 5) * X ^ 5 - X ^ 9 - 2 * X ^ 8 - 3 * X ^ 7 - 2 * X ^ 6
            - 2 * X ^ 5 + X ^ 3 + 2 * X ^ 2 - X) * hG2 +
        (-2 * (fibStepGF 5) * X ^ 11 - 2 * (fibStepGF 5) * X ^ 10 - 2 * (fibStepGF 5) * X ^ 9
            - 2 * (fibStepGF 5) * X ^ 8
            - 2 * (fibStepGF 5) * X ^ 7 + 2 * (fibStepGF 5) * X ^ 6 + X ^ 9 + 2 * X ^ 8 + 2 * X ^ 7
            + 3 * X ^ 6 + 2 * X ^ 5 - X ^ 3 - 2 * X + 1) * hG3 +
        (X ^ 7 - X ^ 6 - 2 * X ^ 2 + 3 * X - 1) * hG5
  have h := congrArg (coeff (N + 5)) key
  simp only [map_add, map_sub, coeff_two_mul, coeff_shift] at h
  rw [coeff_X_pow_mul] at h
  simp only [show N + 5 - 0 = n by omega, show N + 5 - 1 = n - 1 by omega,
      show N + 5 - 2 = n - 2 by omega] at h
  apply Int.cast_injective (α := ℚ)
  rw [show n - 5 = N by omega]
  push_cast at h ⊢
  rw [coeff_compProdSum, prod_fin_three, mk_fibStep, mk_fibStep, mk_fibStep]
  linarith

/-- **Four-fold convolution of the Fibonacci, tribonacci, tetranacci and pentanacci numbers.**
Write $F_n$, $T_n$, $Q_n$ and $P_n$ for the Fibonacci $m$-step numbers $F^{(m)}_n$ with
$m = 2, 3, 4, 5$ respectively. For every integer $n \ge 5$,
$2 \sum F_{k_1} T_{k_2} Q_{k_3} P_{k_4} = P_{n+4} - P_{n+3} + P_{n+2} + T_{n+3} + T_{n+1} -
F_n - 2Q_{n+3} - 2Q_{n+1}$, where the sum runs over all $4$-tuples $(k_1, k_2, k_3, k_4)$ of
nonnegative integers with $k_1 + k_2 + k_3 + k_4 = n - 5$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 32. -/
theorem two_mul_compProdSum_four (n : ℕ) (hn : 5 ≤ n) :
    2 * compProdSum (fun i k => ![fibStep 2, fibStep 3,
        fibStep 4, fibStep 5] i k) (n - 5) =
      fibStep 5 (n + 4) - fibStep 5 (n + 3) + fibStep 5 (n + 2) +
        fibStep 3 (n + 3) + fibStep 3 (n + 1) - fibStep 2 n -
        2 * fibStep 4 (n + 3) - 2 * fibStep 4 (n + 1) := by
  obtain ⟨N, hN⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have hG2 := fibStepGF_denom_two
  have hG3 := fibStepGF_denom_three
  have hG4 := fibStepGF_denom_four
  have hG5 := fibStepGF_denom_five
  have key : 2 * (X ^ 9 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 4 * fibStepGF 5)) =
      X ^ 0 * fibStepGF 5 - X ^ 1 * fibStepGF 5 + X ^ 2 * fibStepGF 5 + X ^ 1 * fibStepGF 3
          + X ^ 3 * fibStepGF 3
          - X ^ 4 * fibStepGF 2 - 2 * (X ^ 1 * fibStepGF 4) - 2 * (X ^ 3 * fibStepGF 4) - X ^ 1
              + X ^ 2
          - X ^ 3 := by
    apply mul_left_cancel₀ (ne_zero_of_constantCoeff_eq_one
      ((1 - X - X ^ 2) ^ 1 * (1 - X - X ^ 2 - X ^ 3) ^ 1 * (1 - X - X ^ 2 - X ^ 3 - X ^ 4) ^ 1 * (1
          - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) ^ 1) (by simp))
    linear_combination
        (-2 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 21
            - 6 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 20
            - 12 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 19
                - 16 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 18
            - 16 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 17
                - 10 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 16
            + 6 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 14
                + 8 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 13
            + 4 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 12
                - 6 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 10
            + 2 * (fibStepGF 3) * (fibStepGF 4) * (fibStepGF 5) * X ^ 9 - X ^ 16 - 3 * X ^ 15
                - 6 * X ^ 14
            - 8 * X ^ 13 - 8 * X ^ 12 - 5 * X ^ 11 + 3 * X ^ 9 + 4 * X ^ 8 + 2 * X ^ 7 - 3 * X ^ 5
                + X ^ 4) * hG2
            +
        (2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 19 + 4 * (fibStepGF 4) * (fibStepGF 5) * X ^ 18
            + 6 * (fibStepGF 4) * (fibStepGF 5) * X ^ 17
            + 8 * (fibStepGF 4) * (fibStepGF 5) * X ^ 16
                + 6 * (fibStepGF 4) * (fibStepGF 5) * X ^ 15
            + 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 14
                - 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 12
            - 4 * (fibStepGF 4) * (fibStepGF 5) * X ^ 11
                + 2 * (fibStepGF 4) * (fibStepGF 5) * X ^ 10
            + X ^ 14 + 3 * X ^ 13 + 5 * X ^ 12 + 8 * X ^ 11 + 8 * X ^ 10 + 5 * X ^ 9 + 2 * X ^ 8
                - 2 * X ^ 7
            - 5 * X ^ 6 - 2 * X ^ 5 - X ^ 3 + 3 * X ^ 2 - X) * hG3 +
        (-2 * (fibStepGF 5) * X ^ 16 - 2 * (fibStepGF 5) * X ^ 15 - 2 * (fibStepGF 5) * X ^ 14
            - 2 * (fibStepGF 5) * X ^ 13
            - 2 * (fibStepGF 5) * X ^ 12 + 2 * (fibStepGF 5) * X ^ 11 - 2 * X ^ 13 - 6 * X ^ 12
                - 10 * X ^ 11
            - 12 * X ^ 10 - 10 * X ^ 9 - 6 * X ^ 8 + 4 * X ^ 7 + 6 * X ^ 6 + 6 * X ^ 5 + 2 * X ^ 3
                - 6 * X ^ 2
            + 2 * X) * hG4 +
        (2 * X ^ 12 + X ^ 11 + 2 * X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 + X ^ 6 - X ^ 5 - 4 * X ^ 2
            + 4 * X
            - 1) * hG5
  have h := congrArg (coeff (N + 9)) key
  simp only [map_add, map_sub, coeff_two_mul, coeff_shift, coeff_X_pow_lt N 1 9 (by norm_num),
      coeff_X_pow_lt N 2 9 (by norm_num), coeff_X_pow_lt N 3 9 (by norm_num)] at h
  rw [coeff_X_pow_mul] at h
  simp only [show N + 9 - 0 = n + 4 by omega, show N + 9 - 1 = n + 3 by omega,
      show N + 9 - 2 = n + 2 by omega, show N
      + 9 - 3 = n + 1 by omega, show N + 9 - 4 = n by omega] at h
  apply Int.cast_injective (α := ℚ)
  rw [show n - 5 = N by omega]
  push_cast at h ⊢
  rw [coeff_compProdSum, prod_fin_four, mk_fibStep, mk_fibStep, mk_fibStep, mk_fibStep]
  linarith

/-- **Convolution of the Fibonacci 3-step and 4-step numbers as a sum weighted by powers of 2.**
Let $T_j$ and $Q_j$ be the Fibonacci $3$-step and $4$-step numbers, where the Fibonacci $k$-step
numbers start $0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative
index being $0$). For every natural number $n$,

$$\sum_{j=0}^{n+2} T_j \, Q_{n+2-j} = \sum_{j=0}^{n} 2^j \bigl(T_{n+1-j} - Q_{n-j}\bigr).$$

This is the case $m = 4$ of the paper's Theorem 12 with $n$ replaced by $n + 2$. The paper prints
$Q_{n-j}$ in place of $Q_{n+2-j}$ on the left; as printed, the identity fails at $n = 0$, where
the left side is $0$ and the right side is $1$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 13. -/
theorem sum_trib_mul_tetra_eq (n : ℕ) :
    ∑ j ∈ Finset.range (n + 3), fibStep 3 j * fibStep 4 (n + 2 - j) =
      ∑ j ∈ Finset.range (n + 1), 2 ^ j *
        (fibStep 3 (n + 1 - j) - fibStep 4 (n - j)) := by
  have h := sum_fibStep_pred_mul 4 (n + 2) (by norm_num) (by omega)
  rw [show (4 : ℕ) - 1 = 3 from rfl, show n + 2 + 1 = n + 3 from rfl,
    show n + 2 - 1 = n + 1 by omega] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  rw [show n + 2 - 2 - j = n - j by omega]

/-- **Two convolution forms of the Fibonacci–tribonacci–tetranacci triple sum.** Write $F_k$,
$T_k$ and $Q_k$ for the Fibonacci $2$-, $3$- and $4$-step numbers, and write $\sum_{K(3,N)}$ for
a sum over all $(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = N$. For every natural
number $n \ge 2$,
$$
\sum_{K(3, n - 2)} F_{k_1} T_{k_2} Q_{k_3} = \sum_{j=0}^{n} (T_j - F_j) Q_{n-j} =
\sum_{j=0}^{n+1} F_{n+1-j} (Q_j - T_j).
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 36. -/
theorem compProdSum_fib_trib_tetra_eq (n : ℕ)
    (hn : 2 ≤ n) :
    compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k)
          (n - 2) =
        ∑ j ∈ Finset.range (n + 1),
          (fibStep 3 j - fibStep 2 j) * fibStep 4 (n - j) ∧
      compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k)
          (n - 2) =
        ∑ j ∈ Finset.range (n + 2),
          fibStep 2 (n + 1 - j) * (fibStep 4 j - fibStep 3 j) := by
  have hP : ((compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) (n - 2) : ℤ) :
      ℚ) = coeff (n - 2) (fibStepGF 2 * fibStepGF 3 * fibStepGF 4) := by
    rw [coeff_compProdSum, prod_fin_three, mk_fibStep, mk_fibStep, mk_fibStep]
  constructor
  · apply Int.cast_injective (α := ℚ)
    have hgf : (fibStepGF 3 - fibStepGF 2) * fibStepGF 4 =
        X ^ 2 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 4) := by
      rw [fibStepGF_sub_succ 2]
      ring
    have h := congrArg (coeff n) hgf
    rw [coeff_X_pow_mul_of_le _ _ _ hn, ← mk_fibStep 3, ← mk_fibStep 2, ← mk_fibStep 4,
      ← mk_sub, coeff_mul_mk] at h
    rw [hP]
    exact h.symm
  · apply Int.cast_injective (α := ℚ)
    have hgf : (fibStepGF 4 - fibStepGF 3) * fibStepGF 2 =
        X ^ 3 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 4) := by
      rw [fibStepGF_sub_succ 3]
      ring
    have h := congrArg (coeff (n + 1)) hgf
    rw [coeff_X_pow_mul_of_le _ _ _ (by omega), ← mk_fibStep 4, ← mk_fibStep 3,
      ← mk_fibStep 2, ← mk_sub, coeff_mul_mk, show n + 1 - 3 = n - 2 by omega] at h
    rw [hP]
    refine h.symm.trans ?_
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    ring

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
