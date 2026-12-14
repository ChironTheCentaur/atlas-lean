/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.NumberTheory.TwoComplexity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddOneIff
import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddTwoOfForm
import MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow
import MathlibExt.NumberTheory.TwoComplexityLowerBound
import MathlibExt.NumberTheory.TwoComplexityMax

/-!
# Closed results on the $l$-complexity and 2-complexity of even integers

Proves all 7 remaining wanted results from Pengcheng Zhang (2024) in
`WantedExt.NumberTheory.TwoComplexityWanted`:

1. `logb_le_complexityL_le` (Proposition 1)
2. `complexityL_eq_add_two_iff` (Proposition 4 and Theorem 1)
3. `logb_two_add_two_le_of_five_powers` (Corollary 4, five-power case)
4. `complexityL_two_pow_mul_six_pow_eq` (Proposition 5 and Theorem 2, $1 \le r \le 7$)
5. `complexityL_two_pow_mul_six_pow_bounds` (Proposition 5 and Theorem 2, $8 \le r \le 9$)
6. `complexityL_two_pow_mul_ten_pow_eq` (Proposition 6 and Theorem 2, $1 \le r \le 4$)
7. `complexityL_two_pow_mul_ten_pow_five_bounds` (Proposition 6 and Theorem 2, $r = 5$)

## References

* Pengcheng Zhang, *The 2-Complexity of Even Positive Integers*, INTEGERS 24 (2024),
  Article A109.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.TwoComplexityWanted

private theorem canBuild_mul_base {l : ℕ} (a : ℕ) (ha : 1 ≤ a) :
    CanBuild l a (a * l) := by
  induction a, ha using Nat.le_induction with
  | base => simpa using (CanBuild.base (l := l))
  | succ k _ ih =>
    simpa [Nat.succ_mul] using ih.add CanBuild.base

private theorem exists_canBuild_le_logb (l n : ℕ) (hl : 1 < l) (hln : l ∣ n) (hn : 1 ≤ n) :
    ∃ k : ℕ, CanBuild l k n ∧ (k : ℝ) ≤ (l : ℝ) * Real.logb l n - 1 := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < l ^ 2
    · obtain ⟨a, rfl⟩ := hln
      have ha1 : 1 ≤ a := by
        by_contra h0
        have : a = 0 := by omega
        subst this
        omega
      have hal : a < l := by
        rw [sq] at hsmall
        exact Nat.lt_of_mul_lt_mul_left hsmall
      refine ⟨a, by simpa [mul_comm] using canBuild_mul_base (l := l) a ha1, ?_⟩
      have hlog_ge : (1 : ℝ) ≤ Real.logb l (l * a : ℕ) := by
        rw [← Real.logb_self_eq_one hl1]
        apply Real.logb_le_logb_of_le hl1 (by positivity)
        have : l ≤ l * a := Nat.le_mul_of_pos_right l (by omega)
        exact_mod_cast this
      have hal' : (a : ℝ) ≤ (l : ℝ) - 1 := by
        have : a + 1 ≤ l := hal
        have : (a : ℝ) + 1 ≤ l := by exact_mod_cast this
        linarith
      nlinarith
    · have hge : l ^ 2 ≤ n := by omega
      let q := n / l ^ 2
      have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
      let m := l * q
      have hm1 : 1 ≤ m := by
        have : 1 * 1 ≤ l * q := Nat.mul_le_mul (by omega) hq1
        omega
      have hlm : l ∣ m := dvd_mul_right l q
      have hmul_le : l * m ≤ n := by
        have : l ^ 2 * q ≤ n := Nat.mul_div_le n (l ^ 2)
        have heq : l * m = l ^ 2 * q := by dsimp [m]; ring
        omega
      have hm_lt : m < n := by
        have : 2 * m ≤ l * m := Nat.mul_le_mul_right m hl
        omega
      obtain ⟨k, hk, hbound⟩ := ih m hm_lt hlm hm1
      have hlog_step : 1 + Real.logb l m ≤ Real.logb l n := by
        calc
          1 + Real.logb l m = Real.logb l ((l : ℝ) * m) := by
            rw [Real.logb_mul hl0 (by exact_mod_cast (show m ≠ 0 by omega)),
              Real.logb_self_eq_one hl1]
          _ ≤ Real.logb l n := by
            apply Real.logb_le_logb_of_le hl1 (by positivity)
            exact_mod_cast hmul_le
      have hrem_dvd : l ∣ n - l * m := Nat.dvd_sub hln (dvd_mul_right l m)
      obtain ⟨a, ha_eq⟩ := hrem_dvd
      have hrem_lt : n - l * m < l ^ 2 := by
        have hdiv : l ^ 2 * q + n % l ^ 2 = n := Nat.div_add_mod n (l ^ 2)
        have hmod := Nat.mod_lt n (show 0 < l ^ 2 by positivity)
        have heq : l * m = l ^ 2 * q := by dsimp [m]; ring
        omega
      have hal : a < l := by
        rw [ha_eq, sq] at hrem_lt
        exact Nat.lt_of_mul_lt_mul_left hrem_lt
      by_cases ha0 : a = 0
      · have hn_eq : l * m = n := by
          rw [ha0, mul_zero] at ha_eq
          omega
        refine ⟨1 + k, by simpa only [hn_eq] using CanBuild.base.mul hk, ?_⟩
        push_cast
        nlinarith
      · have ha1 : 1 ≤ a := by omega
        have hn_eq : l * m + a * l = n := by
          rw [mul_comm a l, ← ha_eq]
          omega
        refine ⟨1 + k + a, by
          simpa only [hn_eq] using (CanBuild.base.mul hk).add (canBuild_mul_base (l := l) a ha1),
          ?_⟩
        have ha_le : (1 : ℝ) + a ≤ l := by
          have : 1 + a ≤ l := by omega
          exact_mod_cast this
        push_cast
        nlinarith

/-- **Logarithmic bounds for the $l$-complexity.** Write $\|n\|_l$ for the $l$-complexity of
$n$. Let $l > 1$ be a natural number and let $n$ be a positive multiple of $l$. Then
$\log_l n \le \|n\|_l \le l \log_l n - 1$, where $\log_l$ is the real logarithm to base $l$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 1. -/
public theorem logb_le_complexityL_le (l n : ℕ) (hl : 1 < l)
    (hln : l ∣ n) (hn : 1 ≤ n) :
    Real.logb l n ≤ (complexityL l n : ℝ) ∧
      (complexityL l n : ℝ) ≤ l * Real.logb l n - 1 := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨k, hk, hbound⟩ := exists_canBuild_le_logb l n hl hln hn
  refine ⟨?_, (show (complexityL l n : ℝ) ≤ k by exact_mod_cast complexityL_min_le hk).trans hbound⟩
  have hmin := complexityL_spec ⟨k, hk⟩
  have hmax := (canBuild_max l (complexityL l n) hl hmin.one_le).2 n hmin
  calc
    Real.logb l n ≤ Real.logb l ((l : ℝ) ^ complexityL l n) :=
      Real.logb_le_logb_of_le hl1 (by exact_mod_cast hn) (by exact_mod_cast hmax)
    _ = (complexityL l n : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one hl1, mul_one]

/-- **Even numbers in $(2^m, 2^{m+1}]$ with 2-complexity $m + 2$.** Write $\|n\|_2$ for the
2-complexity of $n$. Let $m \ge 3$ and let $n$ be an even natural number with
$2^m < n \le 2^{m+1}$. Then $\|n\|_2 = m + 2$ if and only if $n$ has one of the following
forms, where all exponents are natural numbers:
(a) $n = 2^m + 2^{m_2} + 2^{m_3}$ with $m > m_2 > m_3 \ge 1$;
(b) $n = 2^m + 2^{m_2} + 2^{m_3} + 2^{m_4}$ with $m > m_2 > m_3 > m_4 \ge 2$ and
$m + m_4 = m_2 + m_3$;
(c) $n = 2^m + 2^{m-3} + 2^{m_2} + 2^{m_2-1}$ with $m \ge m_2 + 3 \ge 6$;
(d) $n = 2^m + 2^{m-5} + 2^{m-6} + 2^{m-7}$ with $m \ge 10$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 4 and Theorem 1. -/
public theorem complexityL_eq_add_two_iff (m n : ℕ)
    (hm : 3 ≤ m) (h2n : 2 ∣ n) (hn1 : 2 ^ m < n)
    (hn2 : n ≤ 2 ^ (m + 1)) :
    complexityL 2 n = m + 2 ↔ twoComplexityAddTwoForm m n := by
  constructor
  · intro hc
    by_contra hform
    by_cases hpow : ∃ a b : ℕ, a ≤ b ∧ n = 2 ^ a + 2 ^ b
    · obtain ⟨a, b, hab, rfl⟩ := hpow
      have hb := largest_exponent_of_two_pow_add_two_pow m _ a b hab hn1 hn2 rfl
      subst b
      have ha : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        have hd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
        rw [ha0, pow_zero] at h2n
        omega
      have hc1 := (complexityL_eq_add_one_iff m _ (by omega) h2n hn1 hn2).2
        ⟨a, ha, hab, add_comm _ _⟩
      omega
    · have hlow := logb_two_add_two_le m n h2n (by omega) hn1 hn2 hpow hform
      have hlog : (m : ℝ) < Real.logb 2 n := by
        calc
          (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ m) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
          _ < Real.logb 2 n :=
            Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast hn1)
      rw [hc] at hlow
      push_cast at hlow
      linarith
  · exact complexityL_eq_add_two_of_form m n hm h2n hn1 hn2

private def bitWeight (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + bitWeight (n / 2)

private theorem bitWeight_zero : bitWeight 0 = 0 := by
  rw [bitWeight]; rfl

private theorem bitWeight_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    bitWeight n = n % 2 + bitWeight (n / 2) := by
  rw [bitWeight, ite_eq_right hn]

private theorem bitWeight_two_pow (e : ℕ) : bitWeight (2 ^ e) = 1 := by
  induction e with
  | zero => rw [pow_zero, bitWeight_of_ne_zero (by omega)]; simp [bitWeight_zero]
  | succ e ih =>
    rw [bitWeight_of_ne_zero (by positivity), pow_succ, Nat.mul_mod_left, Nat.mul_div_left _
      (by decide), zero_add, ih]

private theorem bitWeight_add_le (a b : ℕ) : bitWeight (a + b) ≤ bitWeight a + bitWeight b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    subst s
    by_cases ha : a = 0
    · subst ha; simp [bitWeight_zero]
    by_cases hb : b = 0
    · subst hb; simp [bitWeight_zero]
    have hab : a + b ≠ 0 := by omega
    rw [bitWeight_of_ne_zero hab, bitWeight_of_ne_zero ha, bitWeight_of_ne_zero hb]
    by_cases hodd : a % 2 = 1 ∧ b % 2 = 1
    · have hmod : (a + b) % 2 = 0 := by omega
      have hdiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
      rw [hmod, zero_add, hdiv, hodd.1, hodd.2]
      have h1 := ih (a / 2 + b / 2 + 1) (by omega) (a / 2 + b / 2) 1 rfl
      have h2 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      have hbw1 : bitWeight 1 = 1 := by simpa using bitWeight_two_pow 0
      omega
    · have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
      have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [hmod, hdiv]
      have h2 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      omega

private theorem bitWeight_sum_two_pow (s : Finset ℕ) :
    bitWeight (∑ e ∈ s, 2 ^ e) = s.card := by
  induction h : ∑ e ∈ s, 2 ^ e using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hs : s = ∅
    · subst hs; simp only [Finset.sum_empty] at h; rw [← h, bitWeight_zero]; rfl
    have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    have hn_pos : 0 < n := by
      obtain ⟨e, he⟩ := hne
      have hle : 2 ^ e ≤ ∑ x ∈ s, 2 ^ x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
      have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
      omega
    let s' := (s.erase 0).image (· - 1)
    have hinj : Set.InjOn (· - 1) (s.erase 0 : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_erase] at hx hy
      dsimp only at hxy
      omega
    have hcard_s' : s'.card = (s.erase 0).card := Finset.card_image_of_injOn hinj
    have hsum_erase : ∑ e ∈ s.erase 0, 2 ^ e = 2 * ∑ d ∈ s', 2 ^ d := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have he0 : e ≠ 0 := (Finset.mem_erase.mp he).1
      rw [← pow_succ', show e - 1 + 1 = e by omega]
    by_cases h0 : (0 : ℕ) ∈ s
    · have hsplit : n = 1 + 2 * ∑ d ∈ s', 2 ^ d := by
        rw [← h, ← Finset.add_sum_erase s _ h0, pow_zero, hsum_erase]
      rw [← h, bitWeight_of_ne_zero (by omega)]
      have hmod : n % 2 = 1 := by omega
      have hdiv : n / 2 = ∑ d ∈ s', 2 ^ d := by omega
      rw [h, hmod, hdiv, ih _ (by omega) s' rfl, hcard_s']
      have := Finset.card_erase_add_one h0
      omega
    · have herase : s.erase 0 = s := Finset.erase_eq_of_notMem h0
      have hsplit : n = 2 * ∑ d ∈ s', 2 ^ d := by
        rw [← h, ← herase, hsum_erase]
      rw [← h, bitWeight_of_ne_zero (by omega)]
      have hmod : n % 2 = 0 := by omega
      have hdiv : n / 2 = ∑ d ∈ s', 2 ^ d := by omega
      rw [h, hmod, zero_add, hdiv, ih _ (by omega) s' rfl, hcard_s', herase]

/-- **Lower bound for the 2-complexity of even sums of five or more distinct powers of two.**
Write $\|n\|_2$ for the 2-complexity of $n$. Let $n \ge 1$ be an even natural number and let $S$
be a finite set of natural numbers with at least five elements such that $n = \sum_{e \in S} 2^e$.
Then $\log_2 n + 2 \le \|n\|_2$, where $\log_2$ is the real base-2 logarithm.

This is a particular case of Corollary 4 of the source.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Corollary 4. -/
public theorem logb_two_add_two_le_of_five_powers (n : ℕ)
    (s : Finset ℕ) (h2n : 2 ∣ n) (hn : 1 ≤ n)
    (hs : n = ∑ e ∈ s, 2 ^ e) (hcard : 5 ≤ s.card) :
    Real.logb 2 n + 2 ≤ (complexityL 2 n : ℝ) := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  let m := s.max' hne
  have hm_mem : m ∈ s := Finset.max'_mem s hne
  have hn1 : 2 ^ m < n := by
    have hcard_er : 0 < (s.erase m).card := by
      have := Finset.card_erase_add_one hm_mem
      omega
    obtain ⟨e', he'⟩ := Finset.card_pos.mp hcard_er
    have hsum : n = 2 ^ m + ∑ x ∈ s.erase m, 2 ^ x := by
      rw [hs, ← Finset.add_sum_erase s _ hm_mem]
    have hle : 2 ^ e' ≤ ∑ x ∈ s.erase m, 2 ^ x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) he'
    have hpos : 0 < 2 ^ e' := Nat.two_pow_pos e'
    omega
  have hn2 : n ≤ 2 ^ (m + 1) := by
    have hsub : s ⊆ Finset.range (m + 1) := fun e he =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s e he))
    have hle : ∑ e ∈ s, 2 ^ e ≤ ∑ e ∈ Finset.range (m + 1), 2 ^ e :=
      Finset.sum_le_sum_of_subset hsub
    have hgeom : ∑ e ∈ Finset.range (m + 1), 2 ^ e + 1 = 2 ^ (m + 1) := by
      induction m with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
    omega
  have hbw : 5 ≤ bitWeight n := by
    rw [hs, bitWeight_sum_two_pow]
    exact hcard
  have hbw2 (a b : ℕ) : bitWeight (2 ^ a + 2 ^ b) ≤ 2 := by
    have h1 := bitWeight_add_le (2 ^ a) (2 ^ b)
    rw [bitWeight_two_pow, bitWeight_two_pow] at h1
    exact h1
  have hbw3 (a b c : ℕ) : bitWeight (2 ^ a + 2 ^ b + 2 ^ c) ≤ 3 := by
    have h1 := bitWeight_add_le (2 ^ a + 2 ^ b) (2 ^ c)
    have h2 := hbw2 a b
    rw [bitWeight_two_pow] at h1
    omega
  have hbw4 (a b c d : ℕ) : bitWeight (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) ≤ 4 := by
    have h1 := bitWeight_add_le (2 ^ a + 2 ^ b + 2 ^ c) (2 ^ d)
    have h2 := hbw3 a b c
    rw [bitWeight_two_pow] at h1
    omega
  have hpow : ¬ ∃ a b : ℕ, a ≤ b ∧ n = 2 ^ a + 2 ^ b := by
    rintro ⟨a, b, -, rfl⟩
    have := hbw2 a b
    omega
  have hform : ¬ twoComplexityAddTwoForm m n := by
    rintro (⟨a, b, -, -, -, rfl⟩ | ⟨a, b, c, -, -, -, -, -, rfl⟩ | ⟨a, -, -, rfl⟩ | ⟨-, rfl⟩)
    · have := hbw3 m a b; omega
    · have := hbw4 m a b c; omega
    · have := hbw4 m (m - 3) a (a - 1); omega
    · have := hbw4 m (m - 5) (m - 6) (m - 7); omega
  exact logb_two_add_two_le m n h2n hn hn1 hn2 hpow hform

private theorem canBuild_two_pow_mul {k x : ℕ} (hx : CanBuild 2 k x) (m : ℕ) :
    CanBuild 2 (m + k) (2 ^ m * x) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    simpa [pow_succ', mul_assoc, Nat.succ_add] using CanBuild.base.mul ih

private theorem canBuild_pow {c v : ℕ} (hv : CanBuild 2 c v) {r : ℕ} (hr : 1 ≤ r) :
    CanBuild 2 (c * r) (v ^ r) := by
  induction r, hr using Nat.le_induction with
  | base => simpa using hv
  | succ r _ ih =>
    simpa [Nat.mul_succ, pow_succ] using ih.mul hv

private theorem canBuild_six : CanBuild 2 3 6 := by
  simpa using (CanBuild.base (l := 2)).add ((CanBuild.base (l := 2)).add CanBuild.base)

private theorem canBuild_ten : CanBuild 2 4 10 := by
  simpa using (CanBuild.base.mul ((CanBuild.base (l := 2)).add CanBuild.base)).add CanBuild.base

private theorem complexityL_ge_of_five_bits (m v B : ℕ) (s₀ : Finset ℕ)
    (h2v : 2 ∣ v) (hv : v = ∑ e ∈ s₀, 2 ^ e) (hcard : 5 ≤ s₀.card) (hB : 2 ^ B < v) :
    m + B + 3 ≤ complexityL 2 (2 ^ m * v) := by
  let s := s₀.image (· + m)
  have hinj : Set.InjOn (· + m) (s₀ : Set ℕ) := fun x _ y _ h => by
    dsimp only at h
    omega
  have hcard' : 5 ≤ s.card := by
    rw [Finset.card_image_of_injOn hinj]
    exact hcard
  have hsum : 2 ^ m * v = ∑ e ∈ s, 2 ^ e := by
    rw [hv, Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by rw [pow_add, mul_comm]
  have h2n : 2 ∣ 2 ^ m * v := dvd_mul_of_dvd_right h2v _
  have hn1 : 1 ≤ 2 ^ m * v := by
    have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hp2 : 1 ≤ v := by have := Nat.one_le_two_pow (n := B); omega
    exact Nat.mul_le_mul hp1 hp2
  have hlow := logb_two_add_two_le_of_five_powers (2 ^ m * v) s h2n hn1 hsum hcard'
  have hlt : 2 ^ (m + B) < 2 ^ m * v := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hB (Nat.two_pow_pos m)
  have hlog : ((m + B : ℕ) : ℝ) < Real.logb 2 (2 ^ m * v : ℕ) := by
    calc
      ((m + B : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (m + B)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ < Real.logb 2 (2 ^ m * v : ℕ) :=
        Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast hlt)
  have hreal : ((m + B + 2 : ℕ) : ℝ) < (complexityL 2 (2 ^ m * v) : ℝ) := by
    push_cast at hlow hlog ⊢
    linarith
  have hnat : m + B + 2 < complexityL 2 (2 ^ m * v) := by exact_mod_cast hreal
  omega

/-- **The 2-complexity of $2^m \cdot 6^r$ for $1 \le r \le 7$.** Write $\|n\|_2$ for the
$2$-complexity of $n$. For all natural numbers $m$ and $r$ with $1 \le r \le 7$, one has
$\|2^m \cdot 6^r\|_2 = m + 3r$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 5 and Theorem 2. -/
public theorem complexityL_two_pow_mul_six_pow_eq (m r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 7) :
    complexityL 2 (2 ^ m * 6 ^ r) = m + 3 * r := by
  have hup : complexityL 2 (2 ^ m * 6 ^ r) ≤ m + 3 * r :=
    complexityL_min_le (canBuild_two_pow_mul (canBuild_pow canBuild_six hr1) m)
  interval_cases r
  · have heq : 2 ^ m * 6 ^ 1 = 2 ^ (m + 2) + 2 ^ (m + 1) := by
      simp only [pow_add, pow_one]; ring
    rw [heq]
    exact (complexityL_two_pow_and_add (m + 2) (m + 1) (by omega) (by omega)).2
  · have heq : 2 ^ m * 6 ^ 2 = 2 ^ (m + 5) + 2 ^ (m + 2) := by
      simp only [pow_add]; ring
    rw [heq]
    exact (complexityL_two_pow_and_add (m + 5) (m + 2) (by omega) (by omega)).2
  · have heq : 2 ^ m * 6 ^ 3 =
        2 ^ (m + 7) + 2 ^ (m + 6) + 2 ^ (m + 4) + 2 ^ (m + 3) := by
      simp only [pow_add]; ring
    have hform : twoComplexityAddTwoForm (m + 7) (2 ^ m * 6 ^ 3) :=
      Or.inr (Or.inl ⟨m + 6, m + 4, m + 3, by omega, by omega, by omega, by omega, by omega, heq⟩)
    exact complexityL_eq_add_two_of_form (m + 7) _ (by omega)
      (dvd_mul_of_dvd_right (by decide) _)
      (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos m))
      (by rw [show m + 7 + 1 = m + 8 by omega, pow_add]
          exact Nat.mul_le_mul_left _ (by decide))
      hform
  · have heq : 2 ^ m * 6 ^ 4 = 2 ^ (m + 10) + 2 ^ (m + 8) + 2 ^ (m + 4) := by
      simp only [pow_add]; ring
    have hform : twoComplexityAddTwoForm (m + 10) (2 ^ m * 6 ^ 4) :=
      Or.inl ⟨m + 8, m + 4, by omega, by omega, by omega, heq⟩
    exact complexityL_eq_add_two_of_form (m + 10) _ (by omega)
      (dvd_mul_of_dvd_right (by decide) _)
      (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos m))
      (by rw [show m + 10 + 1 = m + 11 by omega, pow_add]
          exact Nat.mul_le_mul_left _ (by decide))
      hform
  · have hlo := complexityL_ge_of_five_bits m (6 ^ 5) 12 {5, 6, 9, 10, 11, 12}
      (by decide) (by decide) (by decide) (by decide)
    omega
  · have hlo := complexityL_ge_of_five_bits m (6 ^ 6) 15 {6, 9, 10, 12, 13, 15}
      (by decide) (by decide) (by decide) (by decide)
    omega
  · have hlo := complexityL_ge_of_five_bits m (6 ^ 7) 18 {7, 8, 10, 14, 18}
      (by decide) (by decide) (by decide) (by decide)
    omega

/-- **Bounds for the 2-complexity of $2^m \cdot 6^r$ when $8 \le r \le 9$.** Write $\|n\|_2$ for
the $2$-complexity of $n$. For all natural numbers $m$ and $r$ with $8 \le r \le 9$, one has
$m + 3r - 1 \le \|2^m \cdot 6^r\|_2 \le m + 3r$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 5 and Theorem 2. -/
public theorem complexityL_two_pow_mul_six_pow_bounds
    (m r : ℕ) (hr1 : 8 ≤ r) (hr2 : r ≤ 9) :
    m + 3 * r - 1 ≤ complexityL 2 (2 ^ m * 6 ^ r) ∧
      complexityL 2 (2 ^ m * 6 ^ r) ≤ m + 3 * r := by
  refine ⟨?_, complexityL_min_le (canBuild_two_pow_mul (canBuild_pow canBuild_six (by omega)) m)⟩
  interval_cases r
  · have hlo := complexityL_ge_of_five_bits m (6 ^ 8) 20 {8, 13, 15, 16, 19, 20}
      (by decide) (by decide) (by decide) (by decide)
    omega
  · have hlo := complexityL_ge_of_five_bits m (6 ^ 9) 23 {9, 10, 14, 15, 16, 19, 20, 23}
      (by decide) (by decide) (by decide) (by decide)
    omega

/-- **The 2-complexity of $2^m \cdot 10^r$ for $1 \le r \le 4$.** Write $\|n\|_2$ for the
$2$-complexity of $n$. For all natural numbers $m$ and $r$ with $1 \le r \le 4$, one has
$\|2^m \cdot 10^r\|_2 = m + 4r$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 6 and Theorem 2. -/
public theorem complexityL_two_pow_mul_ten_pow_eq (m r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 4) :
    complexityL 2 (2 ^ m * 10 ^ r) = m + 4 * r := by
  have hup : complexityL 2 (2 ^ m * 10 ^ r) ≤ m + 4 * r :=
    complexityL_min_le (canBuild_two_pow_mul (canBuild_pow canBuild_ten hr1) m)
  interval_cases r
  · have heq : 2 ^ m * 10 ^ 1 = 2 ^ (m + 3) + 2 ^ (m + 1) := by
      simp only [pow_add, pow_one]; ring
    rw [heq]
    exact (complexityL_two_pow_and_add (m + 3) (m + 1) (by omega) (by omega)).2
  · have heq : 2 ^ m * 10 ^ 2 = 2 ^ (m + 6) + 2 ^ (m + 5) + 2 ^ (m + 2) := by
      simp only [pow_add]; ring
    have hform : twoComplexityAddTwoForm (m + 6) (2 ^ m * 10 ^ 2) :=
      Or.inl ⟨m + 5, m + 2, by omega, by omega, by omega, heq⟩
    exact complexityL_eq_add_two_of_form (m + 6) _ (by omega)
      (dvd_mul_of_dvd_right (by decide) _)
      (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos m))
      (by rw [show m + 6 + 1 = m + 7 by omega, pow_add]
          exact Nat.mul_le_mul_left _ (by decide))
      hform
  · have hlo := complexityL_ge_of_five_bits m (10 ^ 3) 9 {3, 5, 6, 7, 8, 9}
      (by decide) (by decide) (by decide) (by decide)
    omega
  · have hlo := complexityL_ge_of_five_bits m (10 ^ 4) 13 {4, 8, 9, 10, 13}
      (by decide) (by decide) (by decide) (by decide)
    omega

/-- **Bounds for the 2-complexity of $2^m \cdot 10^5$.** Write $\|n\|_2$ for the $2$-complexity
of $n$. For every natural number $m$, one has $m + 19 \le \|2^m \cdot 10^5\|_2 \le m + 20$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 6 and Theorem 2. -/
public theorem complexityL_two_pow_mul_ten_pow_five_bounds
    (m : ℕ) :
    m + 19 ≤ complexityL 2 (2 ^ m * 10 ^ 5) ∧
      complexityL 2 (2 ^ m * 10 ^ 5) ≤ m + 20 := by
  refine ⟨?_,
    complexityL_min_le (canBuild_two_pow_mul (canBuild_pow canBuild_ten (r := 5) (by decide)) m)⟩
  have hlo := complexityL_ge_of_five_bits m (10 ^ 5) 16 {5, 7, 9, 10, 15, 16}
    (by decide) (by decide) (by decide) (by decide)
  omega

end MathlibExt.NumberTheory.TwoComplexityWanted
