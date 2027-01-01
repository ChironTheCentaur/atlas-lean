/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Kronecker packing of integer vectors

A vector `v : ℕ → ℤ` of length `n` with entries in `[-2^(s-1), 2^(s-1))` is packed into the
natural number `∑ⱼ (vⱼ + 2^(s-1)) 2^(sj)`; its entries are read back with a shift and a `mod`.
Big natural numbers are GMP-accelerated in the kernel, so a dot product of a scalar row with
packed columns costs one big multiplication per column.
-/

@[expose] public section

open Finset

namespace SpherePackingDimensionFour.Capture.KPack

/-- The unsigned digit `j` of `M` in base `2^s`. -/
def digN (s j M : ℕ) : ℕ := M / 2 ^ (s * j) % 2 ^ s

/-- The signed digit `j` of `M` in base `2^s`, with offset `2^(s-1)`. -/
def digZ (s j M : ℕ) : ℤ := (digN s j M : ℤ) - 2 ^ (s - 1)

/-- The offset `∑ⱼ 2^(s-1) 2^(sj)`, `j < n` (by recursion, for the kernel). -/
def offs (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => offs s n + 2 ^ (s - 1) * 2 ^ (s * n)

lemma offs_eq (s n : ℕ) : offs s n = ∑ j ∈ range n, 2 ^ (s - 1) * 2 ^ (s * j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [offs, ih, sum_range_succ]

lemma sum_digits_lt (s n : ℕ) (e : ℕ → ℕ) (he : ∀ k < n, e k < 2 ^ s) :
    ∑ k ∈ range n, e k * 2 ^ (s * k) < 2 ^ (s * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ih fun k hk => he k (by omega)
    have h2 : e n ≤ 2 ^ s - 1 := by have := he n (by omega); omega
    have h3 : 2 ^ (s * (n + 1)) = 2 ^ s * 2 ^ (s * n) := by rw [← pow_add]; ring_nf
    have h4 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    calc ∑ k ∈ range n, e k * 2 ^ (s * k) + e n * 2 ^ (s * n)
        < 2 ^ (s * n) + (2 ^ s - 1) * 2 ^ (s * n) := by
          have := Nat.mul_le_mul_right (2 ^ (s * n)) h2; omega
      _ = 2 ^ (s * (n + 1)) := by
          rw [h3]
          generalize 2 ^ s = p at h4 ⊢
          obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring

lemma digN_sum (s n : ℕ) (e : ℕ → ℕ) (he : ∀ k < n, e k < 2 ^ s) (j : ℕ) (hj : j < n) :
    digN s j (∑ k ∈ range n, e k * 2 ^ (s * k)) = e j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ, digN]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have hsplit : e n * 2 ^ (s * n) = 2 ^ (s * j) * (2 ^ s * (e n * 2 ^ (s * (n - j - 1)))) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, mul_comm _ (e n), mul_assoc, ← pow_add]
        congr 2
        have : s * j + s + s * (n - j - 1) = s * n := by
          rw [← Nat.mul_succ, ← Nat.mul_add]; congr 1; omega
        omega
      rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
      exact ih (fun k hk => he k (by omega)) hj
    · have hlt := sum_digits_lt s j e (fun k hk => he k (by omega))
      rw [show ∑ k ∈ range j, e k * 2 ^ (s * k) + e j * 2 ^ (s * j) =
          2 ^ (s * j) * e j + ∑ k ∈ range j, e k * 2 ^ (s * k) by ring,
        Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, add_zero,
        Nat.mod_eq_of_lt (he j (by omega))]

lemma eq_sum_digN (s n M : ℕ) (hM : M < 2 ^ (s * n)) :
    M = ∑ k ∈ range n, digN s k M * 2 ^ (s * k) := by
  induction n generalizing M with
  | zero => simp at hM; simp [hM]
  | succ n ih =>
    have hM' : M / 2 ^ s < 2 ^ (s * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]; ring_nf at hM ⊢; exact hM
    rw [sum_range_succ']
    have := ih (M / 2 ^ s) hM'
    have hshift : ∀ k, digN s (k + 1) M = digN s k (M / 2 ^ s) := by
      intro k; simp only [digN, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring
    simp only [hshift]
    have h0 : digN s 0 M = M % 2 ^ s := by simp [digN]
    rw [h0]
    have e2 : ∑ k ∈ range n, digN s k (M / 2 ^ s) * 2 ^ (s * (k + 1)) =
        2 ^ s * ∑ k ∈ range n, digN s k (M / 2 ^ s) * 2 ^ (s * k) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [mul_add, mul_one, pow_add]; ring
    rw [e2, ← this, mul_zero, pow_zero, mul_one, add_comm]
    exact (Nat.mod_add_div M (2 ^ s)).symm

/-- The signed vector packed with offset: the entries `v k ∈ [-2^(s-1), 2^(s-1))` are recovered
by `digZ`. -/
lemma digZ_pack (s n : ℕ) (hs : 0 < s) (v : ℕ → ℤ)
    (hv : ∀ k < n, -2 ^ (s - 1) ≤ v k ∧ v k < 2 ^ (s - 1)) (j : ℕ) (hj : j < n)
    (M : ℕ) (hMv : (M : ℤ) = ∑ k ∈ range n, v k * 2 ^ (s * k) + (offs s n : ℤ)) :
    digZ s j M = v j := by
  have hs2 : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  let e : ℕ → ℕ := fun k => (v k + 2 ^ (s - 1)).toNat
  have he : ∀ k < n, (e k : ℤ) = v k + 2 ^ (s - 1) := fun k hk => by
    simp only [e]; rw [Int.toNat_of_nonneg (by linarith [(hv k hk).1])]
  have hM : M = ∑ k ∈ range n, e k * 2 ^ (s * k) := by
    have : (M : ℤ) = ((∑ k ∈ range n, e k * 2 ^ (s * k) : ℕ) : ℤ) := by
      rw [hMv, offs_eq, Nat.cast_sum, ← sum_add_distrib, Nat.cast_sum]
      refine sum_congr rfl fun k hk => ?_
      push_cast
      rw [he k (mem_range.1 hk)]; ring
    exact_mod_cast this
  have hb : ∀ k < n, e k < 2 ^ s := fun k hk => by
    have := he k hk; have := (hv k hk).2
    have : (e k : ℤ) < 2 ^ s := by rw [hs2]; linarith
    exact_mod_cast this
  rw [digZ, hM, digN_sum s n e hb j hj, he j hj]; ring

end SpherePackingDimensionFour.Capture.KPack
