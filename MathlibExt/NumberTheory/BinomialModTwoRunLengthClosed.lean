/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.NarayanaSequence
public import MathlibExt.NumberTheory.BinomialParitySum
public import MathlibExt.NumberTheory.BinomialParitySumFive
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PadovanSequence
public import MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence
public import MathlibExt.NumberTheory.BinomialModTwoRunLengthRunLengthTransformChooseAddSubSucc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Closed proofs for Rampersad–Wiebe binomial parity sums as run length transforms

Proves Theorems 2, 3, 7, 8, 9, 11, 12, 13, 14, 15, and 16 of Narad Rampersad and Max Wiebe,
*Sums of Products of Binomial Coefficients Mod 2 and 2-Regular Sequences*, INTEGERS 24 (2024),
Article A73.

For Theorems 2, 3, 7, 8, 9, 11–15, Euclidean base-2 Lucas reduction turns each sum into a finite
carry-state linear representation `(M₀, M₁)` on `ℤ × ℤ` carries, intertwined with the companion
linear representation of the target linear recurrence via a verified integer matrix `C`.
For Theorem 16, bit-subset popcount monotonicity forces `(2 ^ m - 1) * k = n` with `k ≤_bit n`,
which is shown to hold if and only if `m` divides every maximal run of `1`s in `n`.
-/

namespace MetaMathlibExt

@[expose] public section

namespace BinomialModTwoRunLengthClosed

open Matrix

/-! ### Part 1: Signed binomial coefficient and Euclidean base-2 Lucas theorem -/

private def chooseZ (x y : ℤ) : ℕ :=
  if 0 ≤ x ∧ 0 ≤ y then x.toNat.choose y.toNat else 0

private lemma nat_choose_two_mul_add_mod_two (x y r s : ℕ) (hr : r < 2) (hs : s < 2) :
    (2 * x + r).choose (2 * y + s) % 2 = (r.choose s * x.choose y) % 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 * x + r)
    (k := 2 * y + s)
  change (2 * x + r).choose (2 * y + s) % 2 = _ % 2 at h
  rw [h]
  have h1 : (2 * x + r) % 2 = r := by omega
  have h2 : (2 * y + s) % 2 = s := by omega
  have h3 : (2 * x + r) / 2 = x := by omega
  have h4 : (2 * y + s) / 2 = y := by omega
  rw [h1, h2, h3, h4]

private lemma chooseZ_two_mul_add_mod_two (x y a b : ℤ) :
    chooseZ (2 * x + a) (2 * y + b) % 2 =
      (if b.emod 2 ≤ a.emod 2 then 1 else 0) *
        chooseZ (x + a.ediv 2) (y + b.ediv 2) % 2 := by
  have ha : 2 * (a.ediv 2) + a.emod 2 = a := Int.mul_ediv_add_emod a 2
  have hb : 2 * (b.ediv 2) + b.emod 2 = b := Int.mul_ediv_add_emod b 2
  have ha0 : 0 ≤ a.emod 2 := Int.emod_nonneg a (by decide)
  have ha2 : a.emod 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have hb0 : 0 ≤ b.emod 2 := Int.emod_nonneg b (by decide)
  have hb2 : b.emod 2 < 2 := Int.emod_lt_of_pos b (by decide)
  have hx : 2 * x + a = 2 * (x + a.ediv 2) + a.emod 2 := by omega
  have hy : 2 * y + b = 2 * (y + b.ediv 2) + b.emod 2 := by omega
  rw [hx, hy]
  by_cases hnonneg : 0 ≤ x + a.ediv 2 ∧ 0 ≤ y + b.ediv 2
  · have hnonneg' : 0 ≤ 2 * (x + a.ediv 2) + a.emod 2 ∧ 0 ≤ 2 * (y + b.ediv 2) + b.emod 2 := by
      omega
    simp only [chooseZ, hnonneg, hnonneg', and_self, ↓reduceIte]
    have htx : (2 * (x + a.ediv 2) + a.emod 2).toNat =
        2 * (x + a.ediv 2).toNat + (a.emod 2).toNat := by omega
    have hty : (2 * (y + b.ediv 2) + b.emod 2).toNat =
        2 * (y + b.ediv 2).toNat + (b.emod 2).toNat := by omega
    rw [htx, hty, nat_choose_two_mul_add_mod_two _ _ _ _ (by omega) (by omega)]
    have hch : (a.emod 2).toNat.choose (b.emod 2).toNat =
        if b.emod 2 ≤ a.emod 2 then 1 else 0 := by
      have ha' : a.emod 2 = 0 ∨ a.emod 2 = 1 := by omega
      have hb' : b.emod 2 = 0 ∨ b.emod 2 = 1 := by omega
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> simp [ha', hb']
    rw [hch]
  · have hneg' : ¬ (0 ≤ 2 * (x + a.ediv 2) + a.emod 2 ∧ 0 ≤ 2 * (y + b.ediv 2) + b.emod 2) := by
      omega
    simp [chooseZ, hnonneg, hneg']

/-! ### Part 2: Parity-sum splitting under base-2 recursion -/

private def binSum (a1 a2 a3 a4 : ℤ) (c : ℤ × ℤ) (n : ℕ) : ℤ :=
  ((∑ k ∈ Finset.range (n + 1),
    (chooseZ (a1 * n + a2 * k + c.1) (a3 * n + a4 * k + c.2) * n.choose k) % 2 : ℕ) : ℤ)

private lemma binSum_zero (a1 a2 a3 a4 : ℤ) (c : ℤ × ℤ) :
    binSum a1 a2 a3 a4 c 0 = ((chooseZ c.1 c.2 % 2 : ℕ) : ℤ) := by
  simp [binSum]

private lemma sum_range_two_mul_succ (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), f k =
      (∑ j ∈ Finset.range (m + 1), f (2 * j)) + ∑ j ∈ Finset.range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs =>
      rw [Finset.sum_range_succ (fun j => f (2 * j)),
        Finset.sum_range_succ (fun j => f (2 * j + 1)),
        show 2 * (m + 1) = 2 * m + 2 by omega]
    omega

private lemma sum_range_two_mul_add_two (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 2), f k =
      (∑ j ∈ Finset.range (m + 1), f (2 * j)) + ∑ j ∈ Finset.range (m + 1), f (2 * j + 1) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
    sum_range_two_mul_succ]
  conv_rhs => rw [Finset.sum_range_succ (fun j => f (2 * j + 1))]
  omega

private lemma binSum_two_mul (a1 a2 a3 a4 : ℤ) (c : ℤ × ℤ) (m : ℕ) :
    binSum a1 a2 a3 a4 c (2 * m) =
      if c.2.emod 2 ≤ c.1.emod 2 then
        binSum a1 a2 a3 a4 (c.1.ediv 2, c.2.ediv 2) m
      else 0 := by
  unfold binSum
  rw [sum_range_two_mul_succ]
  have hodd :
      ∑ j ∈ Finset.range m,
          (chooseZ (a1 * ↑(2 * m) + a2 * ↑(2 * j + 1) + c.1)
            (a3 * ↑(2 * m) + a4 * ↑(2 * j + 1) + c.2) * (2 * m).choose (2 * j + 1)) % 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hch : (2 * m).choose (2 * j + 1) % 2 = 0 := by
      simpa using nat_choose_two_mul_add_mod_two m j 0 1 (by decide) (by decide)
    rw [Nat.mul_mod, hch, mul_zero, Nat.zero_mod]
  rw [hodd, add_zero]
  split_ifs with hle
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hch : (2 * m).choose (2 * j) % 2 = m.choose j % 2 := by
      simpa using nat_choose_two_mul_add_mod_two m j 0 0 (by decide) (by decide)
    have htop : a1 * ↑(2 * m) + a2 * ↑(2 * j) + c.1 = 2 * (a1 * m + a2 * j) + c.1 := by
      push_cast; ring
    have hbot : a3 * ↑(2 * m) + a4 * ↑(2 * j) + c.2 = 2 * (a3 * m + a4 * j) + c.2 := by
      push_cast; ring
    rw [Nat.mul_mod, hch, htop, hbot, chooseZ_two_mul_add_mod_two, ite_eq_left hle, one_mul,
      ← Nat.mul_mod]
  · suffices h0 :
        ∑ j ∈ Finset.range (m + 1),
          (chooseZ (a1 * ↑(2 * m) + a2 * ↑(2 * j) + c.1)
            (a3 * ↑(2 * m) + a4 * ↑(2 * j) + c.2) * (2 * m).choose (2 * j)) % 2 = 0 by
      exact_mod_cast h0
    refine Finset.sum_eq_zero fun j _ => ?_
    have htop : a1 * ↑(2 * m) + a2 * ↑(2 * j) + c.1 = 2 * (a1 * m + a2 * j) + c.1 := by
      push_cast; ring
    have hbot : a3 * ↑(2 * m) + a4 * ↑(2 * j) + c.2 = 2 * (a3 * m + a4 * j) + c.2 := by
      push_cast; ring
    rw [Nat.mul_mod, htop, hbot, chooseZ_two_mul_add_mod_two, ite_eq_right hle, zero_mul,
      Nat.zero_mod, zero_mul, Nat.zero_mod]

private lemma binSum_two_mul_add_one (a1 a2 a3 a4 : ℤ) (c : ℤ × ℤ) (m : ℕ) :
    binSum a1 a2 a3 a4 c (2 * m + 1) =
      (if (a3 + c.2).emod 2 ≤ (a1 + c.1).emod 2 then
          binSum a1 a2 a3 a4 ((a1 + c.1).ediv 2, (a3 + c.2).ediv 2) m
        else 0) +
      (if (a3 + a4 + c.2).emod 2 ≤ (a1 + a2 + c.1).emod 2 then
          binSum a1 a2 a3 a4 ((a1 + a2 + c.1).ediv 2, (a3 + a4 + c.2).ediv 2) m
        else 0) := by
  unfold binSum
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, sum_range_two_mul_add_two, Nat.cast_add]
  congr 1
  · split_ifs with hle
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hch : (2 * m + 1).choose (2 * j) % 2 = m.choose j % 2 := by
        simpa using nat_choose_two_mul_add_mod_two m j 1 0 (by decide) (by decide)
      have htop : a1 * ↑(2 * m + 1) + a2 * ↑(2 * j) + c.1 =
          2 * (a1 * m + a2 * j) + (a1 + c.1) := by push_cast; ring
      have hbot : a3 * ↑(2 * m + 1) + a4 * ↑(2 * j) + c.2 =
          2 * (a3 * m + a4 * j) + (a3 + c.2) := by push_cast; ring
      rw [Nat.mul_mod, hch, htop, hbot, chooseZ_two_mul_add_mod_two, ite_eq_left hle, one_mul,
        ← Nat.mul_mod]
    · suffices h0 :
          ∑ j ∈ Finset.range (m + 1),
            (chooseZ (a1 * ↑(2 * m + 1) + a2 * ↑(2 * j) + c.1)
              (a3 * ↑(2 * m + 1) + a4 * ↑(2 * j) + c.2) * (2 * m + 1).choose (2 * j)) % 2 = 0 by
        exact_mod_cast h0
      refine Finset.sum_eq_zero fun j _ => ?_
      have htop : a1 * ↑(2 * m + 1) + a2 * ↑(2 * j) + c.1 =
          2 * (a1 * m + a2 * j) + (a1 + c.1) := by push_cast; ring
      have hbot : a3 * ↑(2 * m + 1) + a4 * ↑(2 * j) + c.2 =
          2 * (a3 * m + a4 * j) + (a3 + c.2) := by push_cast; ring
      rw [Nat.mul_mod, htop, hbot, chooseZ_two_mul_add_mod_two, ite_eq_right hle, zero_mul,
        Nat.zero_mod, zero_mul, Nat.zero_mod]
  · split_ifs with hle
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hch : (2 * m + 1).choose (2 * j + 1) % 2 = m.choose j % 2 := by
        simpa using nat_choose_two_mul_add_mod_two m j 1 1 (by decide) (by decide)
      have htop : a1 * ↑(2 * m + 1) + a2 * ↑(2 * j + 1) + c.1 =
          2 * (a1 * m + a2 * j) + (a1 + a2 + c.1) := by push_cast; ring
      have hbot : a3 * ↑(2 * m + 1) + a4 * ↑(2 * j + 1) + c.2 =
          2 * (a3 * m + a4 * j) + (a3 + a4 + c.2) := by push_cast; ring
      rw [Nat.mul_mod, hch, htop, hbot, chooseZ_two_mul_add_mod_two, ite_eq_left hle, one_mul,
        ← Nat.mul_mod]
    · suffices h0 :
          ∑ j ∈ Finset.range (m + 1),
            (chooseZ (a1 * ↑(2 * m + 1) + a2 * ↑(2 * j + 1) + c.1)
              (a3 * ↑(2 * m + 1) + a4 * ↑(2 * j + 1) + c.2) *
                (2 * m + 1).choose (2 * j + 1)) % 2 = 0 by
        exact_mod_cast h0
      refine Finset.sum_eq_zero fun j _ => ?_
      have htop : a1 * ↑(2 * m + 1) + a2 * ↑(2 * j + 1) + c.1 =
          2 * (a1 * m + a2 * j) + (a1 + a2 + c.1) := by push_cast; ring
      have hbot : a3 * ↑(2 * m + 1) + a4 * ↑(2 * j + 1) + c.2 =
          2 * (a3 * m + a4 * j) + (a3 + a4 + c.2) := by push_cast; ring
      rw [Nat.mul_mod, htop, hbot, chooseZ_two_mul_add_mod_two, ite_eq_right hle, zero_mul,
        Nat.zero_mod, zero_mul, Nat.zero_mod]

/-! ### Part 3: Reversing bit-run lengths and LSB-first linear representation -/

private lemma bitRunLengths_append_ne_one (bs cs : List ℕ) (b : ℕ) (hb : b ≠ 1) (c : ℕ) :
    bitRunLengths (bs ++ b :: cs) c = bitRunLengths bs c ++ bitRunLengths cs 0 := by
  induction bs generalizing c with
  | nil =>
    by_cases hc : c = 0 <;> simp [bitRunLengths, hb, hc]
  | cons x xs ih =>
    by_cases hx : x = 1
    · simp [bitRunLengths, hx, ih]
    · by_cases hc : c = 0 <;> simp [bitRunLengths, hx, hc, ih]

private lemma bitRunLengths_all_one (bs : List ℕ) (h : ∀ b ∈ bs, b = 1) (c : ℕ) :
    bitRunLengths bs c = if c + bs.length = 0 then [] else [c + bs.length] := by
  induction bs generalizing c with
  | nil => simp [bitRunLengths]
  | cons x xs ih =>
    have hx : x = 1 := h x List.mem_cons_self
    have hxs : ∀ b ∈ xs, b = 1 := fun b hb => h b (List.mem_cons_of_mem x hb)
    simp only [bitRunLengths, hx, ↓reduceIte, ih hxs, List.length_cons]
    simp [show c + 1 + xs.length = c + (xs.length + 1) by omega]

private lemma bitRunLengths_reverse (bs : List ℕ) :
    bitRunLengths bs.reverse 0 = (bitRunLengths bs 0).reverse := by
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs with
  | ind n ih =>
    by_cases hall : ∀ b ∈ bs, b = 1
    · have hall' : ∀ b ∈ bs.reverse, b = 1 := fun b hb => hall b (List.mem_reverse.mp hb)
      rw [bitRunLengths_all_one bs.reverse hall' 0, bitRunLengths_all_one bs hall 0,
        List.length_reverse]
      by_cases h0 : bs = [] <;> simp [h0]
    · push Not at hall
      obtain ⟨b, hbmem, hbne⟩ := hall
      obtain ⟨p, s, rfl⟩ := List.append_of_mem hbmem
      rw [bitRunLengths_append_ne_one p s b hbne 0, List.reverse_append, List.reverse_cons,
        List.append_assoc, List.singleton_append,
        bitRunLengths_append_ne_one s.reverse p.reverse b hbne 0, List.reverse_append]
      have hs : s.length < n := by simp at hlen; omega
      have hp : p.length < n := by simp at hlen; omega
      rw [ih s.length hs s rfl, ih p.length hp p rfl]

private def R1Entry {r : ℕ} (d : Fin (r + 1) → ℤ) (i j : Fin (r + 1)) : ℤ :=
  if (i : ℕ) < r then (if (j : ℕ) = i + 1 then 1 else 0) else d (Fin.rev j)

private def R0Vec {r : ℕ} (w0 v : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ :=
  fun i => w0 i * v 0

private def R1Vec {r : ℕ} (d : Fin (r + 1) → ℤ) (v : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ :=
  fun i => ∑ j : Fin (r + 1), R1Entry d i j * v j

private def evalVec {r : ℕ} (d w0 : Fin (r + 1) → ℤ) : List ℕ → (Fin (r + 1) → ℤ)
  | [] => w0
  | b :: bs => if b = 0 then R0Vec w0 (evalVec d w0 bs) else R1Vec d (evalVec d w0 bs)

private lemma evalVec_digits_two_mul {r : ℕ} (d w0 : Fin (r + 1) → ℤ) (hw0 : w0 0 = 1) (m : ℕ) :
    evalVec d w0 (Nat.digits 2 (2 * m)) = R0Vec w0 (evalVec d w0 (Nat.digits 2 m)) := by
  by_cases hm : m = 0
  · subst hm
    funext i
    simp [evalVec, R0Vec, hw0]
  · have hd : Nat.digits 2 (2 * m) = 0 :: Nat.digits 2 m := by
      rw [Nat.digits_def' (by decide) (by omega)]
      simp [Nat.mul_mod_right, Nat.mul_div_right m (by decide : 0 < 2)]
    rw [hd]
    rfl

private lemma evalVec_digits_two_mul_add_one {r : ℕ} (d w0 : Fin (r + 1) → ℤ) (m : ℕ) :
    evalVec d w0 (Nat.digits 2 (2 * m + 1)) = R1Vec d (evalVec d w0 (Nat.digits 2 m)) := by
  have hd : Nat.digits 2 (2 * m + 1) = 1 :: Nat.digits 2 m := by
    rw [Nat.digits_def' (by decide) (by omega)]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]
  rw [hd]
  rfl

private lemma evalVec_eq_runLengthTransform {r : ℕ} (d : Fin (r + 1) → ℤ) (S : ℕ → ℤ)
    (hS0 : S 0 = 1)
    (hrec : ∀ m, r ≤ m → S (m + 1) = ∑ i : Fin (r + 1), d i * S (m - i)) (n : ℕ) :
    evalVec d (fun i => S i) (Nat.digits 2 n) 0 = runLengthTransform S n := by
  let w : Fin (r + 1) → ℤ := fun i => S i
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of (R1Entry d)
  let Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of fun i j => if j = 0 then w i else 0
  let γ (b : ℕ) := if b = 0 then Z else A
  have hpow (c : ℕ) : (A ^ c *ᵥ w) 0 = S c := by
    have h := linearRecurrence_eq_companion_pow r d S hS0 hrec c
    rw [single_one_dotProduct] at h
    exact h.symm
  have hreset (x : Fin (r + 1) → ℤ) : Z *ᵥ x = x 0 • w := by
    funext i
    simp [Z, mulVec_apply_eq_sum, mul_comm]
  have heval_mat (bs : List ℕ) : evalVec d w bs = (bs.map γ).prod *ᵥ w := by
    induction bs with
    | nil => simp [evalVec]
    | cons b bs ih =>
      simp only [evalVec, List.map_cons, List.prod_cons, ← mulVec_mulVec, ← ih]
      by_cases hb : b = 0
      · subst hb
        funext i
        simp [γ, hreset, R0Vec, mul_comm]
      · funext i
        simp [γ, hb, A, R1Vec, mulVec_apply_eq_sum]
  have heval_rlt (bs : List ℕ) (hbs : ∀ b ∈ bs, b < 2) (c : ℕ) :
      ((bitRunLengths bs c).map S).prod = ((bs.reverse.map γ).prod *ᵥ (A ^ c *ᵥ w)) 0 := by
    induction bs generalizing c with
    | nil =>
      by_cases hc : c = 0 <;> simp [bitRunLengths, hc, hpow, w, hS0]
    | cons b bs ih =>
      have htail (t : ℕ) (ht : t ∈ bs) := hbs t (List.mem_cons_of_mem b ht)
      have hb := hbs b List.mem_cons_self
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mulVec_mulVec]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · rw [show γ 0 = Z from rfl, hreset, hpow, mulVec_smul]
        have ih0 := ih htail 0
        simp only [pow_zero, one_mulVec] at ih0
        by_cases hc : c = 0 <;> simp [bitRunLengths, hc, hS0, ih0]
      · rw [show γ 1 = A from rfl]
        simpa only [bitRunLengths, ↓reduceIte, pow_succ', ← mulVec_mulVec] using ih htail (c + 1)
  have h1 := heval_rlt (Nat.digits 2 n).reverse
    (fun b hb => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hb)) 0
  simp only [List.reverse_reverse, pow_zero, one_mulVec] at h1
  rw [heval_mat, ← h1, bitRunLengths_reverse, List.map_reverse, List.prod_reverse]
  rfl

/-! ### Part 4: Finite carry-state intertwining certificate -/

private structure CarryCert (m r : ℕ) where
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  scale : ℤ
  d : Fin (r + 1) → ℤ
  w0 : Fin (r + 1) → ℤ
  states : Fin (m + 1) → ℤ × ℤ
  step0 : Fin (m + 1) → Option (Fin (m + 1))
  step10 : Fin (m + 1) → Option (Fin (m + 1))
  step11 : Fin (m + 1) → Option (Fin (m + 1))
  C : Fin (m + 1) → Fin (r + 1) → ℤ

private def optVal {m : ℕ} (f : Fin (m + 1) → ℤ) : Option (Fin (m + 1)) → ℤ
  | none => 0
  | some j => f j

private def stepCheck {m : ℕ} (states : Fin (m + 1) → ℤ × ℤ) (u v : ℤ) :
    Option (Fin (m + 1)) → Bool
  | none => !(decide (v.emod 2 ≤ u.emod 2))
  | some j => decide (v.emod 2 ≤ u.emod 2) && decide (states j = (u.ediv 2, v.ediv 2))

private lemma stepCheck_none {m : ℕ} {states : Fin (m + 1) → ℤ × ℤ} {u v : ℤ}
    (h : stepCheck states u v none = true) : ¬ (v.emod 2 ≤ u.emod 2) := by
  simpa [stepCheck] using h

private lemma stepCheck_some {m : ℕ} {states : Fin (m + 1) → ℤ × ℤ} {u v : ℤ} {j : Fin (m + 1)}
    (h : stepCheck states u v (some j) = true) :
    v.emod 2 ≤ u.emod 2 ∧ states j = (u.ediv 2, v.ediv 2) := by
  simpa [stepCheck] using h

private def CarryCert.Valid {m r : ℕ} (c : CarryCert m r) : Prop :=
  c.scale ≠ 0 ∧
  c.w0 0 = 1 ∧
  c.states 0 = (0, 0) ∧
  (∀ j : Fin (r + 1), c.C 0 j = if j = 0 then c.scale else 0) ∧
  (∀ i : Fin (m + 1), stepCheck c.states (c.states i).1 (c.states i).2 (c.step0 i) = true) ∧
  (∀ i : Fin (m + 1),
    stepCheck c.states (c.a1 + (c.states i).1) (c.a3 + (c.states i).2) (c.step10 i) = true) ∧
  (∀ i : Fin (m + 1),
    stepCheck c.states (c.a1 + c.a2 + (c.states i).1) (c.a3 + c.a4 + (c.states i).2)
      (c.step11 i) = true) ∧
  (∀ i : Fin (m + 1),
    (∑ k : Fin (r + 1), c.C i k * c.w0 k) =
      c.scale * ((chooseZ (c.states i).1 (c.states i).2 % 2 : ℕ) : ℤ)) ∧
  (∀ i : Fin (m + 1), ∀ j : Fin (r + 1),
    optVal (fun i' => c.C i' j) (c.step0 i) =
      if j = 0 then ∑ k : Fin (r + 1), c.C i k * c.w0 k else 0) ∧
  (∀ i : Fin (m + 1), ∀ j : Fin (r + 1),
    optVal (fun i' => c.C i' j) (c.step10 i) + optVal (fun i' => c.C i' j) (c.step11 i) =
      ∑ k : Fin (r + 1), c.C i k * R1Entry c.d k j)

private theorem carryCert_eq_runLengthTransform {m r : ℕ} (c : CarryCert m r) (hval : c.Valid)
    (S : ℕ → ℤ) (hS0 : S 0 = 1) (hSw : ∀ i : Fin (r + 1), S i = c.w0 i)
    (hrec : ∀ n, r ≤ n → S (n + 1) = ∑ i : Fin (r + 1), c.d i * S (n - i)) (n : ℕ) :
    binSum c.a1 c.a2 c.a3 c.a4 (0, 0) n = runLengthTransform S n := by
  obtain ⟨hscale, hw0, hst0, hrow0, hstep0, hstep10, hstep11, hbase, hM0, hM1⟩ := hval
  let u : ℕ → Fin (r + 1) → ℤ := fun k => evalVec c.d c.w0 (Nat.digits 2 k)
  let v : ℕ → Fin (m + 1) → ℤ := fun k i => binSum c.a1 c.a2 c.a3 c.a4 (c.states i) k
  have hintertwine : ∀ k : ℕ, ∀ i : Fin (m + 1),
      ∑ t : Fin (r + 1), c.C i t * u k t = c.scale * v k i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k'
      · intro i
        simpa only [u, v, evalVec, Nat.digits_zero, binSum_zero] using hbase i
      · have hpos : 0 < k' + 1 := Nat.succ_pos k'
        let q := (k' + 1) / 2
        have hq : q < k' + 1 := Nat.div_lt_self hpos (by decide)
        intro i
        rcases Nat.mod_two_eq_zero_or_one (k' + 1) with hmod | hmod
        · have hk : k' + 1 = 2 * q := by omega
          rw [hk]
          have hu : u (2 * q) = R0Vec c.w0 (u q) := evalVec_digits_two_mul c.d c.w0 hw0 q
          have hv : v (2 * q) i = optVal (v q) (c.step0 i) := by
            dsimp only [v]
            rw [binSum_two_mul]
            have hs := hstep0 i
            cases hopt : c.step0 i with
            | none =>
              rw [hopt] at hs
              simp [optVal, stepCheck_none hs]
            | some j =>
              rw [hopt] at hs
              have ⟨h1, h2⟩ := stepCheck_some hs
              simp [optVal, h1, h2]
          rw [hu, hv]
          have hstep :
              ∑ t : Fin (r + 1), c.C i t * R0Vec c.w0 (u q) t =
                ∑ j : Fin (r + 1), optVal (fun i' => c.C i' j) (c.step0 i) * u q j := by
            calc
              _ = (∑ t : Fin (r + 1), c.C i t * c.w0 t) * u q 0 := by
                simp only [R0Vec, Finset.sum_mul, mul_assoc]
              _ = ∑ j : Fin (r + 1),
                    (if j = 0 then ∑ t : Fin (r + 1), c.C i t * c.w0 t else 0) * u q j := by
                simp
              _ = _ := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hM0 i j]
          rw [hstep]
          cases c.step0 i with
          | none => simp [optVal]
          | some i' => simpa [optVal] using ih q hq i'
        · have hk : k' + 1 = 2 * q + 1 := by omega
          rw [hk]
          have hu : u (2 * q + 1) = R1Vec c.d (u q) := evalVec_digits_two_mul_add_one c.d c.w0 q
          have hv : v (2 * q + 1) i = optVal (v q) (c.step10 i) + optVal (v q) (c.step11 i) := by
            dsimp only [v]
            rw [binSum_two_mul_add_one]
            congr 1
            · have hs := hstep10 i
              cases hopt : c.step10 i with
              | none => rw [hopt] at hs; simp [optVal, stepCheck_none hs]
              | some j =>
                rw [hopt] at hs
                have ⟨h1, h2⟩ := stepCheck_some hs
                simp [optVal, h1, h2]
            · have hs := hstep11 i
              cases hopt : c.step11 i with
              | none => rw [hopt] at hs; simp [optVal, stepCheck_none hs]
              | some j =>
                rw [hopt] at hs
                have ⟨h1, h2⟩ := stepCheck_some hs
                simp [optVal, h1, h2]
          rw [hu, hv, mul_add]
          have hstep :
              ∑ t : Fin (r + 1), c.C i t * R1Vec c.d (u q) t =
                (∑ j : Fin (r + 1), optVal (fun i' => c.C i' j) (c.step10 i) * u q j) +
                (∑ j : Fin (r + 1), optVal (fun i' => c.C i' j) (c.step11 i) * u q j) := by
            calc
              _ = ∑ t : Fin (r + 1), ∑ j : Fin (r + 1), c.C i t * (R1Entry c.d t j * u q j) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                simp [R1Vec, Finset.mul_sum]
              _ = ∑ j : Fin (r + 1), (∑ t : Fin (r + 1), c.C i t * R1Entry c.d t j) * u q j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => by ring
              _ = ∑ j : Fin (r + 1),
                    (optVal (fun i' => c.C i' j) (c.step10 i) +
                      optVal (fun i' => c.C i' j) (c.step11 i)) * u q j := by
                refine Finset.sum_congr rfl fun j _ => by rw [hM1 i j]
              _ = _ := by
                simp only [add_mul, Finset.sum_add_distrib]
          rw [hstep]
          congr 1
          · cases c.step10 i with
            | none => simp [optVal]
            | some i' => simpa [optVal] using ih q hq i'
          · cases c.step11 i with
            | none => simp [optVal]
            | some i' => simpa [optVal] using ih q hq i'
  have h0 := hintertwine n 0
  have hlhs : ∑ t : Fin (r + 1), c.C 0 t * u n t = c.scale * u n 0 := by
    simp [hrow0]
  rw [hlhs] at h0
  have hv0 : v n 0 = u n 0 := mul_left_cancel₀ hscale h0.symm
  have hfun : c.w0 = fun i : Fin (r + 1) => S i := funext fun i => (hSw i).symm
  have hu0 : u n 0 = runLengthTransform S n := by
    dsimp only [u]
    rw [hfun]
    exact evalVec_eq_runLengthTransform c.d S hS0 hrec n
  simpa only [v, hst0] using hv0.trans hu0

/-! ### Part 5: Verified carry certificates for Theorems 2, 3, 7, 8, 9, 11–15 -/

private def certT2 : CarryCert 1 1 where
  a1 := 1
  a2 := -1
  a3 := 0
  a4 := 2
  scale := 1
  d := ![1, 1]
  w0 := ![1, 1]
  states :=
    ![(0, 0), (0, 1)]
  step0 :=
    ![some 0, none]
  step10 :=
    ![some 0, some 0]
  step11 :=
    ![some 1, none]
  C :=
    ![![1, 0], ![-1, 1]]

private def certT3 : CarryCert 1 1 where
  a1 := 0
  a2 := 3
  a3 := 0
  a4 := 1
  scale := 1
  d := ![1, 1]
  w0 := ![1, 2]
  states :=
    ![(0, 0), (1, 0)]
  step0 :=
    ![some 0, some 0]
  step10 :=
    ![some 0, some 0]
  step11 :=
    ![some 1, none]
  C :=
    ![![1, 0], ![-1, 1]]

private def certT7 : CarryCert 2 2 where
  a1 := 1
  a2 := -1
  a3 := 0
  a4 := 6
  scale := 1
  d := ![1, 0, 1]
  w0 := ![1, 1, 1]
  states :=
    ![(0, 0), (0, 3), (0, 1)]
  step0 :=
    ![some 0, none, none]
  step10 :=
    ![some 0, some 2, some 0]
  step11 :=
    ![some 1, none, none]
  C :=
    ![![1, 0, 0], ![-1, 1, 0], ![0, -1, 1]]

private def certT8 : CarryCert 2 2 where
  a1 := 1
  a2 := 3
  a3 := 0
  a4 := 6
  scale := 1
  d := ![1, 1, -1]
  w0 := ![1, 1, 2]
  states :=
    ![(0, 0), (2, 3), (1, 1)]
  step0 :=
    ![some 0, none, some 0]
  step10 :=
    ![some 0, some 2, none]
  step11 :=
    ![some 1, none, some 1]
  C :=
    ![![1, 0, 0], ![-1, 1, 0], ![0, -1, 1]]

private def certT9 : CarryCert 4 3 where
  a1 := 1
  a2 := 2
  a3 := 2
  a4 := -1
  scale := 5
  d := ![1, 1, 0, 0]
  w0 := ![1, 1, 2, 1]
  states :=
    ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)]
  step0 :=
    ![some 0, none, some 0, some 0, none]
  step10 :=
    ![some 1, some 1, some 3, none, some 3]
  step11 :=
    ![some 2, some 3, none, some 4, some 4]
  C :=
    ![![5, 0, 0, 0], ![0, 0, -1, 2], ![0, 5, 1, -2], ![0, 0, 3, -1], ![0, 0, -1, 2]]

private def certT11 : CarryCert 4 3 where
  a1 := 1
  a2 := 5
  a3 := 0
  a4 := 2
  scale := 1
  d := ![1, 1, -1, 1]
  w0 := ![1, 2, 2, 3]
  states :=
    ![(0, 0), (3, 1), (1, 0), (4, 1), (2, 0)]
  step0 :=
    ![some 0, some 2, some 0, none, some 2]
  step10 :=
    ![some 0, none, some 2, some 4, some 2]
  step11 :=
    ![some 1, some 3, some 1, none, some 3]
  C :=
    ![![1, 0, 0, 0], ![-1, 1, 0, 0], ![1, 0, 0, 0], ![0, -1, 1, 0], ![0, 0, -1, 1]]

private def certT12 : CarryCert 8 2 where
  a1 := -1
  a2 := 7
  a3 := 1
  a4 := 1
  scale := 1
  d := ![0, 1, 1]
  w0 := ![1, 1, 1]
  states :=
    ![(0, 0), (-1, 0), (3, 1), (2, 1), (1, 0), (1, 1), (4, 1), (0, 1), (-1, 1)]
  step0 :=
    ![some 0, some 1, some 4, none, some 0, some 0, none, none, some 1]
  step10 :=
    ![some 1, none, some 5, some 7, none, some 7, some 5, some 8, some 8]
  step11 :=
    ![some 2, some 3, some 6, none, some 2, some 2, none, none, some 3]
  C :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![1, 0, 0], ![1, 0, 0], ![-1, 0, 1],
      ![0, 0, 0], ![0, 0, 0]]

private def certT13 : CarryCert 13 2 where
  a1 := 1
  a2 := 7
  a3 := 3
  a4 := 1
  scale := 1
  d := ![0, 1, 1]
  w0 := ![1, 0, 1]
  states :=
    ![(0, 0), (0, 1), (4, 2), (0, 2), (2, 1), (2, 2), (6, 3), (4, 3), (1, 2), (1, 1), (5, 3),
      (3, 3), (2, 3), (1, 3)]
  step0 :=
    ![some 0, none, some 4, some 1, none, some 9, none, none, some 1, some 0, some 4, some 9,
      none, some 1]
  step10 :=
    ![some 1, some 3, some 5, some 3, some 8, some 8, some 11, some 12, none, some 8, some 11,
      some 12, some 13, some 13]
  step11 :=
    ![some 2, none, some 6, some 7, none, some 10, none, none, some 7, some 2, some 6, some 10,
      none, some 7]
  C :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![-1, 0, 1],
      ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]

private def certT14 : CarryCert 5 3 where
  a1 := 0
  a2 := 6
  a3 := 1
  a4 := 3
  scale := 1
  d := ![0, 2, 0, -1]
  w0 := ![1, 1, 1, 2]
  states :=
    ![(0, 0), (3, 2), (1, 1), (4, 3), (0, 1), (2, 2)]
  step0 :=
    ![some 0, some 2, some 0, none, none, some 2]
  step10 :=
    ![none, some 2, some 4, some 5, some 4, none]
  step11 :=
    ![some 1, some 3, some 1, none, none, some 3]
  C :=
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![-1, 0, 1, 0], ![0, 0, 0, 0],
      ![0, -1, 0, 1]]

private def certT15 : CarryCert 10 2 where
  a1 := -2
  a2 := 8
  a3 := 1
  a4 := 1
  scale := 1
  d := ![0, 0, 1]
  w0 := ![1, 1, 0]
  states :=
    ![(0, 0), (3, 1), (1, 0), (0, 1), (4, 1), (-1, 0), (-1, 1), (1, 1), (-2, 0), (2, 1),
      (-2, 1)]
  step0 :=
    ![some 0, some 2, some 0, none, none, some 5, some 5, some 0, some 5, none, none]
  step10 :=
    ![none, some 3, some 5, some 6, some 7, some 8, some 10, some 6, none, some 3, some 10]
  step11 :=
    ![some 1, some 4, some 1, none, none, some 9, some 9, some 1, some 9, none, none]
  C :=
    ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0],
      ![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]

private lemma certT2_valid : certT2.Valid := by unfold CarryCert.Valid; decide
private lemma certT3_valid : certT3.Valid := by unfold CarryCert.Valid; decide
private lemma certT7_valid : certT7.Valid := by unfold CarryCert.Valid; decide
private lemma certT8_valid : certT8.Valid := by unfold CarryCert.Valid; decide
private lemma certT9_valid : certT9.Valid := by unfold CarryCert.Valid; decide
private lemma certT11_valid : certT11.Valid := by unfold CarryCert.Valid; decide
private lemma certT12_valid : certT12.Valid := by unfold CarryCert.Valid; decide
private lemma certT13_valid : certT13.Valid := by unfold CarryCert.Valid; decide
private lemma certT14_valid : certT14.Valid := by unfold CarryCert.Valid; decide
private lemma certT15_valid : certT15.Valid := by unfold CarryCert.Valid; decide

private lemma chooseZ_nat_eq (a b : ℕ) : chooseZ (a : ℤ) (b : ℤ) = a.choose b := by
  simp [chooseZ]

private lemma chooseZ_sub_eq_of_le {a b c : ℕ} (h : b ≤ a) :
    chooseZ ((a : ℤ) - b) (c : ℤ) = (a - b).choose c := by
  have h0 : 0 ≤ (a : ℤ) - b := by omega
  have h1 : 0 ≤ (c : ℤ) := by omega
  simp only [chooseZ, h0, h1, and_self, ↓reduceIte, Int.toNat_natCast]
  congr 1
  omega

private lemma chooseZ_sub_eq_of_pos_bot {a b c : ℕ} (hc : 0 < c ∨ b ≤ a) :
    chooseZ ((a : ℤ) - b) (c : ℤ) = (a - b).choose c := by
  by_cases h : b ≤ a
  · exact chooseZ_sub_eq_of_le h
  · have hcpos : 0 < c := hc.resolve_right h
    have hneg : ¬ (0 ≤ (a : ℤ) - b ∧ 0 ≤ (c : ℤ)) := by omega
    rw [chooseZ, ite_eq_right hneg, Nat.sub_eq_zero_of_le (by omega),
      Nat.choose_eq_zero_of_lt hcpos]

/-! ### Part 6: Bit-arithmetic lemmas for Theorem 16 -/

private lemma choose_mod_two_eq_one_iff (n k : ℕ) :
    n.choose k % 2 = 1 ↔ ∀ i, k.testBit i → n.testBit i := by
  let bound := max n k
  have hn : n < 2 ^ bound := (le_max_left n k).trans_lt Nat.lt_two_pow_self
  have hk : k < 2 ^ bound := (le_max_right n k).trans_lt Nat.lt_two_pow_self
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have digit (i : ℕ) :
      (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) =
        if k.testBit i → n.testBit i then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with hn' | hn' <;>
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with hk' | hk' <;>
      simp [hn', hk']
  have lucas := Choose.choose_modEq_prod_range_choose_nat hn hk
  change n.choose k % 2 = _ % 2 at lucas
  rw [lucas]
  simp_rw [digit]
  constructor
  · intro h i hi
    by_cases hil : i < bound
    · by_contra hn'
      have hz : (∏ j ∈ Finset.range bound, if k.testBit j → n.testBit j then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hil) (ite_eq_right (fun h' => hn' (h' hi)))
      simp [hz] at h
    · have : k < 2 ^ i := hk.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hil))
      simp [Nat.testBit_lt_two_pow this] at hi
  · intro h
    rw [Finset.prod_eq_one fun i _ => ite_eq_left (h i)]
    decide

private def bpop (B n : ℕ) : ℕ :=
  ((Finset.range B).filter (fun i => n.testBit i)).card

private lemma bpop_eq_of_lt {B₁ B₂ n : ℕ} (h1 : n < 2 ^ B₁) (h2 : n < 2 ^ B₂) :
    bpop B₁ n = bpop B₂ n := by
  unfold bpop
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hi⟩
    refine ⟨?_, hi⟩
    by_contra hge
    have hlt : n < 2 ^ i := h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt] at hi
  · rintro ⟨_, hi⟩
    refine ⟨?_, hi⟩
    by_contra hge
    have hlt : n < 2 ^ i := h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt] at hi

private lemma bpop_succ (B n : ℕ) :
    bpop (B + 1) n = (if n % 2 = 1 then 1 else 0) + bpop B (n / 2) := by
  unfold bpop
  have hsplit : (Finset.range (B + 1)).filter (fun i => n.testBit i) =
      (if n.testBit 0 then {0} else ∅) ∪
        ((Finset.range B).filter (fun i => (n / 2).testBit i)).image (· + 1) := by
    ext i
    cases i with
    | zero =>
      split_ifs with h0 <;> simp [h0]
    | succ i =>
      have htb : n.testBit (i + 1) = (n / 2).testBit i := by
        rw [Nat.testBit_succ]
      split_ifs with h0 <;> simp [htb]
  have hdisj : Disjoint (if n.testBit 0 then ({0} : Finset ℕ) else ∅)
      (((Finset.range B).filter (fun i => (n / 2).testBit i)).image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx2
    rcases hx2 with ⟨_, _, rfl⟩
    split_ifs at hx1 <;> simp at hx1
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), Nat.testBit_zero]
  by_cases hm : n % 2 = 1 <;> simp [hm]

private lemma bpop_two_pow_mul (B m k : ℕ) :
    bpop (B + m) (2 ^ m * k) = bpop B k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, bpop_succ, show 2 ^ (m + 1) * k = 2 * (2 ^ m * k) by ring]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2), ih]

private lemma bpop_add_ge_of_bit_le (B : ℕ) :
    ∀ n k : ℕ, n < 2 ^ B → k < 2 ^ B → (∀ i, k.testBit i → n.testBit i) →
      bpop B k ≤ bpop (B + 1) (n + k) ∧ bpop B k + 1 ≤ bpop (B + 1) (n + k + 1) := by
  induction B with
  | zero =>
    intro n k hn hk _
    have hn0 : n = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hn0 hk0
    decide
  | succ B ih =>
    intro n k hn hk hbit
    have hdiv : ∀ i, (k / 2).testBit i → (n / 2).testBit i := by
      intro i hi
      rw [← Nat.testBit_succ] at hi ⊢
      exact hbit (i + 1) hi
    have hnd : n / 2 < 2 ^ B := by rw [pow_succ'] at hn; omega
    have hkd : k / 2 < 2 ^ B := by rw [pow_succ'] at hk; omega
    have ⟨ih0, ih1⟩ := ih (n / 2) (k / 2) hnd hkd hdiv
    have h0bit : k % 2 = 1 → n % 2 = 1 := by
      intro hk1
      have h := hbit 0 (by rw [Nat.testBit_zero]; simp [hk1])
      simpa [Nat.testBit_zero] using h
    rw [bpop_succ B k, bpop_succ (B + 1) (n + k), bpop_succ (B + 1) (n + k + 1)]
    rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;>
      rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
    · rw [show (n + k) % 2 = 0 by omega, show (n + k) / 2 = n / 2 + k / 2 by omega,
        show (n + k + 1) % 2 = 1 by omega, show (n + k + 1) / 2 = n / 2 + k / 2 by omega]
      simp [hk2]; omega
    · exact absurd (h0bit hk2) (by omega)
    · rw [show (n + k) % 2 = 1 by omega, show (n + k) / 2 = n / 2 + k / 2 by omega,
        show (n + k + 1) % 2 = 0 by omega, show (n + k + 1) / 2 = n / 2 + k / 2 + 1 by omega]
      simp [hk2]; omega
    · rw [show (n + k) % 2 = 0 by omega, show (n + k) / 2 = n / 2 + k / 2 + 1 by omega,
        show (n + k + 1) % 2 = 1 by omega, show (n + k + 1) / 2 = n / 2 + k / 2 + 1 by omega]
      simp [hk2]; omega

private lemma eq_of_bit_le_of_bpop_le {B a b : ℕ} (ha : a < 2 ^ B) (hb : b < 2 ^ B)
    (hbit : ∀ i, a.testBit i → b.testBit i) (hpop : bpop B b ≤ bpop B a) : a = b := by
  have hsub : (Finset.range B).filter (fun i => a.testBit i) ⊆
      (Finset.range B).filter (fun i => b.testBit i) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hbit i hi.2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hpop
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < B
  · have := Finset.ext_iff.mp heq i
    simp only [Finset.mem_filter, Finset.mem_range, hi, true_and] at this
    exact Bool.eq_iff_iff.mpr this
  · have ha' : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hb' : b < 2 ^ i := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow ha', Nat.testBit_lt_two_pow hb']

private lemma add_eq_two_pow_mul_of_choose_mod_two {m n k : ℕ}
    (h1 : n.choose k % 2 = 1) (h2 : (2 ^ m * k).choose (n + k) % 2 = 1) :
    n + k = 2 ^ m * k := by
  have hb1 := (choose_mod_two_eq_one_iff n k).mp h1
  have hb2 := (choose_mod_two_eq_one_iff (2 ^ m * k) (n + k)).mp h2
  let B := max n k + 1
  have hn : n < 2 ^ B := lt_of_le_of_lt (le_trans (le_max_left n k) (Nat.le_succ _))
    Nat.lt_two_pow_self
  have hk : k < 2 ^ B := lt_of_le_of_lt (le_trans (le_max_right n k) (Nat.le_succ _))
    Nat.lt_two_pow_self
  have hnk : n + k < 2 ^ (B + 1) := by rw [pow_succ']; omega
  have hnk' : n + k < 2 ^ (B + 1 + m) :=
    hnk.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hmk : 2 ^ m * k < 2 ^ (B + 1 + m) := by
    have hlt : 2 ^ m * k < 2 ^ m * 2 ^ B := Nat.mul_lt_mul_of_pos_left hk (by positivity)
    calc
      2 ^ m * k < 2 ^ m * 2 ^ B := hlt
      _ = 2 ^ (B + m) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (B + 1 + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpop_ge : bpop B k ≤ bpop (B + 1) (n + k) := (bpop_add_ge_of_bit_le B n k hn hk hb1).1
  have hpop_eq1 : bpop (B + 1 + m) (n + k) = bpop (B + 1) (n + k) :=
    bpop_eq_of_lt hnk' hnk
  have hpop_eq2 : bpop (B + 1 + m) (2 ^ m * k) = bpop B k := by
    rw [bpop_two_pow_mul (B + 1) m k]
    exact bpop_eq_of_lt (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hk
  exact eq_of_bit_le_of_bpop_le hnk' hmk hb2 (by omega)

private def trailingOnes (n : ℕ) : ℕ :=
  if h : n % 2 = 0 then 0 else 1 + trailingOnes (n / 2)
termination_by n
decreasing_by omega

private lemma trailingOnes_decomp (n : ℕ) :
    n = (2 ^ trailingOnes n - 1) + 2 ^ (trailingOnes n + 1) * (n / 2 ^ (trailingOnes n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold trailingOnes
    split_ifs with h0
    · simp only [pow_zero, Nat.sub_self, zero_add, pow_one]
      omega
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (n / 2) hlt
      set ℓ := trailingOnes (n / 2)
      have hpow : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
      have hpow1 : 2 ^ (1 + ℓ) = 2 * 2 ^ ℓ := by rw [add_comm, pow_succ']
      have hpow2 : 2 ^ (1 + ℓ + 1) = 2 * 2 ^ (ℓ + 1) := by
        rw [show 1 + ℓ + 1 = (ℓ + 1) + 1 by omega, pow_succ']
      have hdiv : n / 2 / 2 ^ (ℓ + 1) = n / 2 ^ (1 + ℓ + 1) := by
        rw [Nat.div_div_eq_div_mul, hpow2]
      rw [hdiv] at hrec
      have h2 : 2 * (n / 2) + 1 = n := by omega
      have hprod : 2 ^ (1 + ℓ + 1) * (n / 2 ^ (1 + ℓ + 1)) =
          2 * (2 ^ (ℓ + 1) * (n / 2 ^ (1 + ℓ + 1))) := by
        rw [hpow2, mul_assoc]
      rw [hpow1, hprod]
      omega

private lemma trailingOnes_pos {n : ℕ} (h : n % 2 = 1) : 1 ≤ trailingOnes n := by
  unfold trailingOnes
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]

private lemma binaryRunLengths_two_mul {q : ℕ} (hq : 0 < q) :
    binaryRunLengths (2 * q) = binaryRunLengths q := by
  unfold binaryRunLengths
  have hd : Nat.digits 2 (2 * q) = 0 :: Nat.digits 2 q := by
    rw [Nat.digits_def' (by decide) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_right q (by decide : 0 < 2)]
  rw [hd]
  rfl

private lemma bitRunLengths_digits_decomp (ℓ q : ℕ) (hℓ : 1 ≤ ℓ) (c : ℕ) :
    bitRunLengths (Nat.digits 2 ((2 ^ ℓ - 1) + 2 ^ (ℓ + 1) * q)) c =
      (c + ℓ) :: binaryRunLengths q := by
  induction ℓ generalizing c with
  | zero => omega
  | succ ℓ ih =>
    have hpow : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    have hval : (2 ^ (ℓ + 1) - 1) + 2 ^ (ℓ + 1 + 1) * q =
        2 * ((2 ^ ℓ - 1) + 2 ^ (ℓ + 1) * q) + 1 := by
      rw [pow_succ' 2 (ℓ + 1), pow_succ' 2 ℓ, mul_assoc]
      omega
    have hpos : 0 < (2 ^ (ℓ + 1) - 1) + 2 ^ (ℓ + 1 + 1) * q := by omega
    rw [Nat.digits_def' (by decide) hpos]
    have hmod : ((2 ^ (ℓ + 1) - 1) + 2 ^ (ℓ + 1 + 1) * q) % 2 = 1 := by omega
    have hdiv : ((2 ^ (ℓ + 1) - 1) + 2 ^ (ℓ + 1 + 1) * q) / 2 =
        (2 ^ ℓ - 1) + 2 ^ (ℓ + 1) * q := by omega
    rw [hmod, hdiv]
    simp only [bitRunLengths, ↓reduceIte]
    cases ℓ with
    | zero =>
      simp only [pow_zero, Nat.sub_self, zero_add, pow_one]
      by_cases hq : q = 0
      · subst hq
        simp [bitRunLengths, binaryRunLengths]
      · have hd : Nat.digits 2 (2 * q) = 0 :: Nat.digits 2 q := by
          rw [Nat.digits_def' (by decide) (by omega)]
          simp [Nat.mul_mod_right, Nat.mul_div_right q (by decide : 0 < 2)]
        rw [hd]
        simp [bitRunLengths, binaryRunLengths]
    | succ ℓ' =>
      rw [ih (by omega) (c + 1), show c + 1 + (ℓ' + 1) = c + (ℓ' + 1 + 1) by omega]

private lemma testBit_block_split {ℓ a b : ℕ} (ha : a < 2 ^ ℓ) (i : ℕ) :
    (a + 2 ^ ℓ * b).testBit i = if i < ℓ then a.testBit i else b.testBit (i - ℓ) := by
  have hor : a + 2 ^ ℓ * b = a ||| (b <<< ℓ) := by
    rw [Nat.shiftLeft_eq, mul_comm b (2 ^ ℓ), add_comm, Nat.two_pow_add_eq_or_of_lt ha, Nat.or_comm]
  rw [hor, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < ℓ
  · simp [hi, show ¬ ℓ ≤ i by omega]
  · have hge : ℓ ≤ i := by omega
    have ha' : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right (by decide) hge)
    simp [hi, hge, Nat.testBit_lt_two_pow ha']

private lemma dvd_sub_self_iff_of_le {m a : ℕ} (h : m ≤ a) : m ∣ a - m ↔ m ∣ a := by
  rw [Nat.dvd_sub_self_right]
  constructor
  · rintro (h1 | h2)
    · exact h1
    · rw [show a = m by omega]
  · exact Or.inl

private lemma exists_bit_le_mul_iff {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∃ k, (2 ^ m - 1) * k = n ∧ ∀ i, k.testBit i → n.testBit i) ↔
      ∀ ℓ ∈ binaryRunLengths n, m ∣ ℓ := by
  have hqpos : 0 < 2 ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [binaryRunLengths, Nat.digits_zero, bitRunLengths, ↓reduceIte, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, iff_true]
      exact ⟨0, by simp, by simp⟩
    · rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · set q := n / 2
        have hnq : n = 2 * q := by omega
        have hqpos' : 0 < q := by omega
        have hqlt : q < n := by omega
        rw [hnq, binaryRunLengths_two_mul hqpos']
        refine Iff.trans ?_ (ih q hqlt)
        constructor
        · rintro ⟨k, hmul, hbit⟩
          have hk0 : k.testBit 0 = false := by
            by_contra hk1
            have := hbit 0 (by simpa using hk1)
            simp [Nat.testBit_zero] at this
          have hk2 : k = 2 * (k / 2) := by
            simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hk0
            omega
          have hmul' : 2 * ((2 ^ m - 1) * (k / 2)) = 2 * q := by
            rw [← mul_assoc, mul_comm 2 (2 ^ m - 1), mul_assoc, ← hk2, hmul]
          refine ⟨k / 2, Nat.eq_of_mul_eq_mul_left (by decide) hmul', fun i hi => ?_⟩
          have := hbit (i + 1) (by rw [Nat.testBit_succ]; exact hi)
          rwa [Nat.testBit_succ, Nat.mul_div_right q (by decide : 0 < 2)] at this
        · rintro ⟨k', hmul, hbit⟩
          refine ⟨2 * k', ?_, fun i hi => ?_⟩
          · rw [← mul_assoc, mul_comm (2 ^ m - 1) 2, mul_assoc, hmul]
          · cases i with
            | zero => simp [Nat.testBit_zero] at hi
            | succ i =>
              rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)] at hi ⊢
              exact hbit i hi
      · set ℓ := trailingOnes n
        have hℓpos : 1 ≤ ℓ := trailingOnes_pos hmod
        set q := n / 2 ^ (ℓ + 1)
        have hdecomp : n = (2 ^ ℓ - 1) + 2 ^ (ℓ + 1) * q := trailingOnes_decomp n
        have hqlt : q < n := by
          have hpow : 2 ≤ 2 ^ (ℓ + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.div_lt_self (by omega) hpow
        have hruns : binaryRunLengths n = ℓ :: binaryRunLengths q := by
          change bitRunLengths (Nat.digits 2 n) 0 = ℓ :: binaryRunLengths q
          rw [hdecomp, bitRunLengths_digits_decomp ℓ q hℓpos 0, zero_add]
        rw [hruns, List.forall_mem_cons]
        have hih := ih q hqlt
        have h2ℓ : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
        have h2ℓlt : 2 ^ ℓ - 1 < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
        refine Iff.trans ?_ (and_congr_right fun _ => hih)
        constructor
        · rintro ⟨k, hmul, hbit⟩
          have hadd : n + k = 2 ^ m * k := by
            have hk1 : k ≤ 2 ^ m * k := Nat.le_mul_of_pos_left k (by positivity)
            rw [Nat.sub_mul, one_mul] at hmul
            omega
          set klo := k % 2 ^ (ℓ + 1)
          set khi := k / 2 ^ (ℓ + 1)
          have hkdecomp : k = klo + 2 ^ (ℓ + 1) * khi := by
            rw [add_comm]
            exact (Nat.div_add_mod k (2 ^ (ℓ + 1))).symm
          have hklo_lt' : klo < 2 ^ (ℓ + 1) := Nat.mod_lt k (by positivity)
          have hnℓ : n.testBit ℓ = false := by
            rw [hdecomp, testBit_block_split h2ℓlt]
            simp only [Nat.lt_succ_self, ↓reduceIte]
            exact Nat.testBit_lt_two_pow (by omega : 2 ^ ℓ - 1 < 2 ^ ℓ)
          have hkℓ : k.testBit ℓ = false := by
            by_contra h1
            have := hbit ℓ (by simpa using h1)
            rw [hnℓ] at this
            cases this
          have hklo_lt : klo < 2 ^ ℓ := by
            have htb : klo.testBit ℓ = false := by
              have := testBit_block_split (b := khi) hklo_lt' ℓ
              rw [← hkdecomp, hkℓ] at this
              simpa [Nat.lt_succ_self] using this.symm
            rw [Nat.testBit_eq_decide_div_mod_eq] at htb
            simp only [decide_eq_false_iff_not] at htb
            have hq2 : klo / 2 ^ ℓ < 2 := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
              exact hklo_lt'
            have hq0 : klo / 2 ^ ℓ = 0 := by
              cases h : klo / 2 ^ ℓ with
              | zero => rfl
              | succ d =>
                have hd : d = 0 := by rw [h] at hq2; omega
                subst hd
                simp [h] at htb
            exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hq0
          have hkodd : klo % 2 = 1 := by
            have h0 : (n + k) % 2 = (2 ^ m * k) % 2 := congrArg (· % 2) hadd
            have h2m : (2 ^ m * k) % 2 = 0 :=
              Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) k)
            have h2ℓk : (2 ^ (ℓ + 1) * khi) % 2 = 0 :=
              Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) khi)
            have hkmod : k % 2 = klo % 2 := by
              rw [hkdecomp, Nat.add_mod, h2ℓk, add_zero, Nat.mod_mod]
            rw [h2m, Nat.add_mod, hmod, hkmod] at h0
            omega
          have hadd_split : n + k = (2 ^ ℓ + (klo - 1)) + 2 ^ (ℓ + 1) * (q + khi) := by
            have hklo1 : 1 ≤ klo := Nat.pos_of_ne_zero fun h => by simp [h] at hkodd
            rw [hdecomp, hkdecomp, mul_add]
            zify [h2ℓ, hklo1]
            ring
          have hlo_bound : 2 ^ ℓ + (klo - 1) < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
          have hbit_eq (i : ℕ) (hi : i ≤ ℓ) :
              (2 ^ ℓ + (klo - 1)).testBit i =
                if i < m then false else klo.testBit (i - m) := by
            have h1 : (n + k).testBit i = (2 ^ ℓ + (klo - 1)).testBit i := by
              rw [hadd_split, testBit_block_split hlo_bound]
              simp [show i < ℓ + 1 by omega]
            have h2 : (2 ^ m * k).testBit i = if i < m then false else k.testBit (i - m) := by
              rw [mul_comm, Nat.testBit_mul_two_pow]
              by_cases him : i < m
              · simp [him, show ¬ m ≤ i by omega]
              · simp [him, show m ≤ i by omega]
            have h3 : (2 ^ m * k).testBit i =
                if i < m then false else klo.testBit (i - m) := by
              rw [h2]
              split_ifs with him
              · rfl
              · rw [hkdecomp, testBit_block_split hklo_lt']
                simp [show i - m < ℓ + 1 by omega]
            rw [← h1, hadd, h3]
          have hlo_bits (i : ℕ) (hi : i < ℓ) : klo.testBit i = decide (m ∣ i) := by
            induction i using Nat.strong_induction_on with
            | ind i ihi =>
              rcases i with _ | i'
              · simp [Nat.testBit_zero, hkodd]
              · have hsub1 : (klo - 1).testBit (i' + 1) = klo.testBit (i' + 1) := by
                  have hkl1 : klo - 1 = 2 * (klo / 2) := by omega
                  rw [Nat.testBit_succ, Nat.testBit_succ, hkl1, Nat.mul_div_right _ (by decide)]
                have h2ℓbit : (2 ^ ℓ + (klo - 1)).testBit (i' + 1) =
                    (klo - 1).testBit (i' + 1) := by
                  have h := testBit_block_split (a := klo - 1) (b := 1) (by omega : klo - 1 < 2 ^ ℓ)
                    (i' + 1)
                  rw [mul_one, add_comm] at h
                  simpa [hi] using h
                have hbe := hbit_eq (i' + 1) (by omega)
                rw [h2ℓbit, hsub1] at hbe
                rw [hbe]
                split_ifs with him
                · symm
                  simp only [decide_eq_false_iff_not]
                  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i') him
                · rw [ihi (i' + 1 - m) (by omega) (by omega)]
                  congr 1
                  exact propext (dvd_sub_self_iff_of_le (by omega : m ≤ i' + 1))
          have htop_bit : (2 ^ ℓ + (klo - 1)).testBit ℓ = true := by
            have h := testBit_block_split (a := klo - 1) (b := 1) (by omega : klo - 1 < 2 ^ ℓ) ℓ
            rw [mul_one, add_comm] at h
            simp [h]
          have hbeℓ := hbit_eq ℓ le_rfl
          rw [htop_bit] at hbeℓ
          have hml : m ≤ ℓ := by
            by_contra hlt
            simp [show ℓ < m by omega] at hbeℓ
          have hdvd_sub : m ∣ ℓ - m := by
            rw [ite_eq_right (by omega : ¬ ℓ < m), hlo_bits (ℓ - m) (by omega)] at hbeℓ
            exact of_decide_eq_true hbeℓ.symm
          have hmdvd : m ∣ ℓ := (dvd_sub_self_iff_of_le hml).mp hdvd_sub
          refine ⟨hmdvd, ?_⟩
          have hdiv2 : 2 ^ m - 1 ∣ 2 ^ ℓ - 1 := by
            rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one]
            simp [Nat.mod_eq_zero_of_dvd hmdvd]
          obtain ⟨klo', hklo'⟩ := hdiv2
          have hklo'_lt : klo' < 2 ^ ℓ := by
            have hle : klo' ≤ (2 ^ m - 1) * klo' := Nat.le_mul_of_pos_left klo' hqpos
            omega
          have hklo'_add : (2 ^ ℓ - 1) + klo' = 2 ^ m * klo' := by
            have h1 : klo' ≤ 2 ^ m * klo' := Nat.le_mul_of_pos_left klo' (by positivity)
            rw [Nat.sub_mul, one_mul] at hklo'
            omega
          have hklo'_odd : klo' % 2 = 1 := by
            have h0 : ((2 ^ ℓ - 1) + klo') % 2 = (2 ^ m * klo') % 2 := congrArg (· % 2) hklo'_add
            have h2m : (2 ^ m * klo') % 2 = 0 :=
              Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) klo')
            have h2ℓm : (2 ^ ℓ - 1) % 2 = 1 := by
              obtain ⟨t, ht⟩ := dvd_pow_self 2 (by omega : ℓ ≠ 0)
              omega
            rw [h2m, Nat.add_mod, h2ℓm] at h0
            omega
          have hklo'_bits (i : ℕ) (hi : i < ℓ) : klo'.testBit i = decide (m ∣ i) := by
            induction i using Nat.strong_induction_on with
            | ind i ihi =>
              rcases i with _ | i'
              · simp [Nat.testBit_zero, hklo'_odd]
              · have hsub1 : (klo' - 1).testBit (i' + 1) = klo'.testBit (i' + 1) := by
                  have hkl1 : klo' - 1 = 2 * (klo' / 2) := by omega
                  rw [Nat.testBit_succ, Nat.testBit_succ, hkl1, Nat.mul_div_right _ (by decide)]
                have hadd_eq : 2 ^ ℓ + (klo' - 1) = 2 ^ m * klo' := by
                  have hklo'1 : 1 ≤ klo' := Nat.pos_of_ne_zero fun h => by simp [h] at hklo'_odd
                  rw [← hklo'_add]
                  zify [h2ℓ, hklo'1]
                  ring
                have h2ℓbit : (2 ^ ℓ + (klo' - 1)).testBit (i' + 1) =
                    (klo' - 1).testBit (i' + 1) := by
                  have h := testBit_block_split (a := klo' - 1) (b := 1)
                    (by omega : klo' - 1 < 2 ^ ℓ) (i' + 1)
                  rw [mul_one, add_comm] at h
                  simpa [hi] using h
                have hshift : (2 ^ m * klo').testBit (i' + 1) =
                    if i' + 1 < m then false else klo'.testBit (i' + 1 - m) := by
                  rw [mul_comm, Nat.testBit_mul_two_pow]
                  by_cases him : i' + 1 < m
                  · simp [him, show ¬ m ≤ i' + 1 by omega]
                  · simp [him, show m ≤ i' + 1 by omega]
                rw [← hsub1, ← h2ℓbit, hadd_eq, hshift]
                split_ifs with him
                · symm
                  simp only [decide_eq_false_iff_not]
                  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i') him
                · rw [ihi (i' + 1 - m) (by omega) (by omega)]
                  congr 1
                  exact propext (dvd_sub_self_iff_of_le (by omega : m ≤ i' + 1))
          have hklo_eq : klo = klo' := by
            apply Nat.eq_of_testBit_eq
            intro i
            by_cases hi : i < ℓ
            · rw [hlo_bits i hi, hklo'_bits i hi]
            · rw [Nat.testBit_lt_two_pow
                  (hklo_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
                Nat.testBit_lt_two_pow
                  (hklo'_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
          have hmul_hi : (2 ^ m - 1) * khi = q := by
            rw [hkdecomp, hklo_eq, hdecomp, mul_add, ← hklo', ← mul_assoc,
              mul_comm (2 ^ m - 1) (2 ^ (ℓ + 1)), mul_assoc] at hmul
            have hcancel : 2 ^ (ℓ + 1) * ((2 ^ m - 1) * khi) = 2 ^ (ℓ + 1) * q := by omega
            exact Nat.eq_of_mul_eq_mul_left (by positivity) hcancel
          refine ⟨khi, hmul_hi, fun i hi => ?_⟩
          have h1 : k.testBit (i + (ℓ + 1)) = true := by
            rw [hkdecomp, testBit_block_split hklo_lt']
            simp [show ¬ i + (ℓ + 1) < ℓ + 1 by omega, hi]
          have h2 := hbit (i + (ℓ + 1)) h1
          rw [hdecomp, testBit_block_split h2ℓlt] at h2
          simpa [show ¬ i + (ℓ + 1) < ℓ + 1 by omega] using h2
        · rintro ⟨hmdvd, ⟨khi, hmul_hi, hbit_hi⟩⟩
          have hdiv2 : 2 ^ m - 1 ∣ 2 ^ ℓ - 1 := by
            rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one]
            simp [Nat.mod_eq_zero_of_dvd hmdvd]
          obtain ⟨klo, hklo⟩ := hdiv2
          have hklo_lt : klo < 2 ^ ℓ := by
            have hle : klo ≤ (2 ^ m - 1) * klo := Nat.le_mul_of_pos_left klo hqpos
            omega
          have hklo_lt' : klo < 2 ^ (ℓ + 1) :=
            hklo_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
          refine ⟨klo + 2 ^ (ℓ + 1) * khi, ?_, ?_⟩
          · rw [hdecomp, mul_add, ← hklo, ← mul_assoc, mul_comm (2 ^ m - 1) (2 ^ (ℓ + 1)),
              mul_assoc, hmul_hi]
          · intro i hi
            rw [testBit_block_split hklo_lt'] at hi
            rw [hdecomp, testBit_block_split h2ℓlt]
            split_ifs at hi ⊢ with hlt
            · have hiℓ : i < ℓ := by
                by_contra hge
                have hlt' : klo < 2 ^ i :=
                  hklo_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
                simp [Nat.testBit_lt_two_pow hlt'] at hi
              rw [Nat.testBit_two_pow_sub_one]
              exact decide_eq_true hiℓ
            · exact hbit_hi (i - (ℓ + 1)) hi

end BinomialModTwoRunLengthClosed

open BinomialModTwoRunLengthClosed

/-- **Rampersad–Wiebe Theorem 2.** Let $(F_j)_{j \ge 0}$ be the Fibonacci numbers, $F_0 = 0$,
$F_1 = 1$, and let $T$ be the run length transform of $S(i) = F_{i+1}$, i.e. of
$1, 1, 2, 3, 5, 8, \dots$. Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{n - k}{2k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 2. -/
public theorem runLengthTransform_choose_sub_two_mul_fib (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n - k).choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (Nat.fib (i + 1) : ℤ)) n := by
  rw [← carryCert_eq_runLengthTransform certT2 certT2_valid (fun i => (Nat.fib (i + 1) : ℤ))
    rfl (fun i => by fin_cases i <;> rfl) (fun m hm => by
      simp only [certT2, Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_zero, one_mul]
      have h1 : m - 1 + 1 = m := by omega
      rw [h1, show m + 1 + 1 = m + 2 by omega, Nat.fib_add_two]
      push_cast; ring) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have h1 : certT2.a1 * ↑n + certT2.a2 * ↑k + (0 : ℤ) = (n : ℤ) - k := by simp [certT2]; ring
  have h2 : certT2.a3 * ↑n + certT2.a4 * ↑k + (0 : ℤ) = ((2 * k : ℕ) : ℤ) := by
    simp [certT2]
  rw [h1, h2, chooseZ_sub_eq_of_le hkn]

/-- **Rampersad–Wiebe Theorem 3.** Let $(F_j)_{j \ge 0}$ be the Fibonacci numbers, $F_0 = 0$,
$F_1 = 1$, and let $T$ be the run length transform of $S(i) = F_{i+2}$, i.e. of
$1, 2, 3, 5, 8, \dots$. Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{3k}{k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 3. -/
public theorem runLengthTransform_choose_three_mul_fib (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((3 * k).choose k * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (Nat.fib (i + 2) : ℤ)) n := by
  rw [← carryCert_eq_runLengthTransform certT3 certT3_valid (fun i => (Nat.fib (i + 2) : ℤ))
    rfl (fun i => by fin_cases i <;> rfl) (fun m hm => by
      simp only [certT3, Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_zero, one_mul]
      have h1 : m - 1 + 2 = m + 1 := by omega
      rw [h1, show m + 1 + 2 = (m + 1) + 2 by omega, Nat.fib_add_two]
      push_cast; ring) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : certT3.a1 * ↑n + certT3.a2 * ↑k + (0 : ℤ) = ((3 * k : ℕ) : ℤ) := by
    simp [certT3]
  have h2 : certT3.a3 * ↑n + certT3.a4 * ↑k + (0 : ℤ) = (k : ℤ) := by
    simp [certT3]
  rw [h1, h2, chooseZ_nat_eq]

/-- **Rampersad–Wiebe Theorem 7.** Let $(N_j)_{j \ge 0}$ be Narayana's cows sequence, $N_0 = 0$,
$N_1 = N_2 = 1$ and $N_j = N_{j-1} + N_{j-3}$ for $j \ge 3$, and let $T$ be the run length
transform of $S(i) = N_{i+1}$, i.e. of $1, 1, 1, 2, 3, 4, 6, 9, \dots$. Then for every natural
number $n$, $\sum_{k=0}^{n} \left(\binom{n - k}{6k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 7. -/
public theorem runLengthTransform_choose_sub_six_mul_narayanaCows (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n - k).choose (6 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (narayanaCowsSequence (i + 1) : ℤ)) n := by
  rw [← carryCert_eq_runLengthTransform certT7 certT7_valid
    (fun i => (narayanaCowsSequence (i + 1) : ℤ)) rfl (fun i => by fin_cases i <;> rfl)
    (fun m hm => by
      simp only [certT7, Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
        Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, one_mul, zero_mul, add_zero]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h1 : j + 2 - 2 + 1 = j + 1 := by omega
      have h2 : j + 2 + 1 + 1 = (j + 1) + 3 := by omega
      have h3 : j + 2 + 1 = (j + 1) + 2 := by omega
      rw [h1, h2, h3, narayanaCowsSequence]
      simp only [Nat.succ_eq_add_one, show j + 1 + 1 + 1 = j + 1 + 2 by omega]
      push_cast; ring) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have h1 : certT7.a1 * ↑n + certT7.a2 * ↑k + (0 : ℤ) = (n : ℤ) - k := by simp [certT7]; ring
  have h2 : certT7.a3 * ↑n + certT7.a4 * ↑k + (0 : ℤ) = ((6 * k : ℕ) : ℤ) := by
    simp [certT7]
  rw [h1, h2, chooseZ_sub_eq_of_le hkn]

/-- **Sum of $\binom{n+3k}{6k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+3k}{6k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the sequence
$S(i) = \lfloor i / 2 \rfloor + 1$ of doubled positive integers $1, 1, 2, 2, 3, 3, \dots$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 8. -/
public theorem runLengthTransform_choose_add_three_mul_six_mul_doubled (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 3 * k).choose (6 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (i / 2 + 1 : ℤ)) n := by
  rw [← carryCert_eq_runLengthTransform certT8 certT8_valid
    (fun i => (i / 2 + 1 : ℤ)) rfl (fun i => by fin_cases i <;> rfl)
    (fun m hm => by
      simp only [certT8, Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
        Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, one_mul, neg_mul]
      omega) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : certT8.a1 * ↑n + certT8.a2 * ↑k + (0 : ℤ) = ((n + 3 * k : ℕ) : ℤ) := by
    simp [certT8]
  have h2 : certT8.a3 * ↑n + certT8.a4 * ↑k + (0 : ℤ) = ((6 * k : ℕ) : ℤ) := by
    simp [certT8]
  rw [h1, h2, chooseZ_nat_eq]

/-- **Sum of $\binom{n+2k}{2n-k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+2k}{2n-k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the sequence $S$ with $S(0) = S(1) = 1$
and $S(i) = L_{i-2}$ for $i \ge 2$, where $L_0 = 2, L_1 = 1, L_2 = 3, \dots$ are the Lucas
numbers; that is, $S$ is $1, 1, 2, 1, 3, 4, 7, 11, \dots$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 9. -/
public theorem runLengthTransform_choose_add_two_mul_two_mul_sub_lucas (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 2 * k).choose (2 * n - k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if i < 2 then 1 else (lucasNumber (i - 2) : ℤ)) n := by
  rw [← carryCert_eq_runLengthTransform certT9 certT9_valid
    (fun i => if i < 2 then 1 else (lucasNumber (i - 2) : ℤ)) rfl
    (fun i => by fin_cases i <;> rfl)
    (fun m hm => by
      simp only [certT9, Nat.reduceAdd, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
        Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Nat.sub_zero, one_mul, zero_mul, add_zero]
      have h1 : ¬ m + 1 < 2 := by omega
      have h2 : ¬ m < 2 := by omega
      have h3 : ¬ m - 1 < 2 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have e1 : j + 3 + 1 - 2 = j + 2 := by omega
      have e2 : j + 3 - 2 = j + 1 := by omega
      have e3 : j + 3 - 1 - 2 = j := by omega
      rw [e1, e2, e3, lucasNumber]
      push_cast; ring) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have h1 : certT9.a1 * ↑n + certT9.a2 * ↑k + (0 : ℤ) = ((n + 2 * k : ℕ) : ℤ) := by
    simp [certT9]
  have h2 : certT9.a3 * ↑n + certT9.a4 * ↑k + (0 : ℤ) = ((2 * n - k : ℕ) : ℤ) := by
    simp only [certT9, add_zero, neg_mul, one_mul]
    omega
  rw [h1, h2, chooseZ_nat_eq]

/-- **Rampersad–Wiebe Theorem 12.** Let $(p_j)_{j \ge 0}$ be the shifted Padovan sequence,
$p_0 = 1$, $p_1 = 0$, $p_2 = 1$ and $p_{j+3} = p_{j+1} + p_j$, and let $T$ be the run length
transform of $S(i) = p_{i+2}$, i.e. of $1, 1, 1, 2, 2, 3, 4, 5, \dots$ (the Padovan numbers,
OEIS A000931, from offset $5$). Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{7k - n}{n + k} \binom{n}{k} \bmod 2\right) = T(n)$, where a binomial
coefficient $\binom{a}{b}$ with $a < 0$ is $0$.

Equivalently, a negative top entry $7k - n$ may be replaced by $0$, since the bottom entry $n + k$
is then positive.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 12. -/
public theorem runLengthTransform_choose_seven_mul_sub_padovan_five (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((7 * k - n).choose (n + k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (shiftedPadovanSequence (i + 2) : ℤ)) n := by
  rw [← carryCert_eq_runLengthTransform certT12 certT12_valid
    (fun i => (shiftedPadovanSequence (i + 2) : ℤ)) rfl (fun i => by fin_cases i <;> rfl)
    (fun m hm => by
      simp only [certT12, Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
        Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, zero_mul, one_mul, zero_add]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have e1 : j + 2 + 1 + 2 = (j + 2) + 3 := by omega
      have e2 : j + 2 - 1 + 2 = (j + 2) + 1 := by omega
      have e3 : j + 2 - 2 + 2 = j + 2 := by omega
      rw [e1, e2, e3, shiftedPadovanSequence_add_three]
      push_cast; ring) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : certT12.a1 * ↑n + certT12.a2 * ↑k + (0 : ℤ) = ((7 * k : ℕ) : ℤ) - n := by
    simp [certT12]; ring
  have h2 : certT12.a3 * ↑n + certT12.a4 * ↑k + (0 : ℤ) = ((n + k : ℕ) : ℤ) := by
    simp [certT12]
  rw [h1, h2, chooseZ_sub_eq_of_pos_bot (by omega)]

/-- **Sum of $\binom{n+7k}{3n+k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+7k}{3n+k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the shifted Padovan sequence $P$, given by
$P(0) = 1$, $P(1) = 0$, $P(2) = 1$ and $P(i + 3) = P(i + 1) + P(i)$, that is,
$1, 0, 1, 1, 1, 2, 2, 3, \dots$ (the Padovan numbers, OEIS A000931, from offset $3$).

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 13. -/
public theorem runLengthTransform_choose_add_seven_mul_padovan_three (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 7 * k).choose (3 * n + k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (shiftedPadovanSequence i : ℤ)) n := by
  rw [← carryCert_eq_runLengthTransform certT13 certT13_valid
    (fun i => (shiftedPadovanSequence i : ℤ)) rfl (fun i => by fin_cases i <;> rfl)
    (fun m hm => by
      simp only [certT13, Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
        Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, zero_mul, one_mul, zero_add]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have e1 : j + 2 + 1 = j + 3 := by omega
      have e2 : j + 2 - 1 = j + 1 := by omega
      have e3 : j + 2 - 2 = j := by omega
      rw [e1, e2, e3, shiftedPadovanSequence_add_three]
      push_cast; ring) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : certT13.a1 * ↑n + certT13.a2 * ↑k + (0 : ℤ) = ((n + 7 * k : ℕ) : ℤ) := by
    simp [certT13]
  have h2 : certT13.a3 * ↑n + certT13.a4 * ↑k + (0 : ℤ) = ((3 * n + k : ℕ) : ℤ) := by
    simp [certT13]
  rw [h1, h2, chooseZ_nat_eq]

/-- **Rampersad–Wiebe Theorem 14.** Let $T$ be the run length transform of the sequence $S$ with
$S(i) = 1$ for even $i$ and $S(i) = (i + 1)/2$ for odd $i$, i.e. of $1, 1, 1, 2, 1, 3, 1, 4, \dots$.
Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{6k}{n + 3k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 14. -/
public theorem runLengthTransform_choose_six_mul_alternating (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((6 * k).choose (n + 3 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if Even i then 1 else (i / 2 + 1 : ℤ)) n := by
  rw [← carryCert_eq_runLengthTransform certT14 certT14_valid
    (fun i => if Even i then 1 else (i / 2 + 1 : ℤ)) (by decide)
    (fun i => by fin_cases i <;> decide)
    (fun m hm => by
      simp only [certT14, Nat.reduceAdd, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
        Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Nat.sub_zero, zero_mul, zero_add, add_zero, neg_mul, one_mul]
      have hpar1 : Even (m - 1) ↔ Even (m + 1) := by
        simp only [Nat.even_iff]; omega
      have hpar3 : Even (m - 3) ↔ Even (m + 1) := by
        simp only [Nat.even_iff]; omega
      by_cases he : Even (m + 1)
      · simp [he, hpar1.mpr he, hpar3.mpr he]
      · simp only [he, hpar1.not.mpr he, hpar3.not.mpr he, ↓reduceIte]
        omega) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : certT14.a1 * ↑n + certT14.a2 * ↑k + (0 : ℤ) = ((6 * k : ℕ) : ℤ) := by
    simp [certT14]
  have h2 : certT14.a3 * ↑n + certT14.a4 * ↑k + (0 : ℤ) = ((n + 3 * k : ℕ) : ℤ) := by
    simp [certT14]
  rw [h1, h2, chooseZ_nat_eq]

/-- **Rampersad–Wiebe Theorem 15.** Let $T$ be the run length transform of the periodic sequence
$S$ with $S(i) = 0$ if $i \equiv 2 \pmod 3$ and $S(i) = 1$ otherwise, i.e. of
$1, 1, 0, 1, 1, 0, \dots$. Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{8k - 2n}{n + k} \binom{n}{k} \bmod 2\right) = T(n)$, where a binomial
coefficient $\binom{a}{b}$ with $a < 0$ is $0$.

Equivalently, a negative top entry $8k - 2n$ may be replaced by $0$, since the bottom entry $n + k$
is then positive.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 15. -/
public theorem runLengthTransform_choose_eight_mul_sub_period_three (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((8 * k - 2 * n).choose (n + k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if i % 3 = 2 then 0 else 1) n := by
  rw [← carryCert_eq_runLengthTransform certT15 certT15_valid
    (fun i => if i % 3 = 2 then 0 else 1) rfl (fun i => by fin_cases i <;> rfl)
    (fun m hm => by
      simp only [certT15, Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
        Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, zero_mul, one_mul, zero_add]
      have hmod : (m + 1) % 3 = (m - 2) % 3 := by omega
      rw [hmod]) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : certT15.a1 * ↑n + certT15.a2 * ↑k + (0 : ℤ) =
      ((8 * k : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ) := by
    simp [certT15]; ring
  have h2 : certT15.a3 * ↑n + certT15.a4 * ↑k + (0 : ℤ) = ((n + k : ℕ) : ℤ) := by
    simp [certT15]
  rw [h1, h2, chooseZ_sub_eq_of_pos_bot (by omega)]

/-- **Sum of $\binom{n+5k}{2k}\binom{n}{k} \bmod 2$ as a run length transform.** Let
$S : \mathbb{N} \to \mathbb{Z}$ satisfy $S(0) = 1$, $S(1) = S(2) = 2$, $S(3) = 3$ and
$S(m) = S(m - 1) + S(m - 2) - S(m - 3) + S(m - 4)$ for every $m \ge 4$. Then for every natural
number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+5k}{2k}\binom{n}{k} \bmod 2\bigr)$ equals the
value at $n$ of the run length transform of $S$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 11. -/
public theorem runLengthTransform_choose_add_five_mul_two_mul (S : ℕ → ℤ) (h0 : S 0 = 1)
    (h1 : S 1 = 2) (h2 : S 2 = 2)
    (h3 : S 3 = 3) (hrec : ∀ m, 4 ≤ m → S m = S (m - 1) + S (m - 2) - S (m - 3) + S (m - 4))
    (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 5 * k).choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform S n := by
  rw [← carryCert_eq_runLengthTransform certT11 certT11_valid S h0
    (fun i => by fin_cases i <;> simp [certT11, h0, h1, h2, h3])
    (fun m hm => by
      simp only [certT11, Nat.reduceAdd, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
        Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Nat.sub_zero, one_mul, neg_mul]
      have hr := hrec (m + 1) (by omega)
      have e1 : m + 1 - 1 = m := by omega
      have e2 : m + 1 - 2 = m - 1 := by omega
      have e3 : m + 1 - 3 = m - 2 := by omega
      have e4 : m + 1 - 4 = m - 3 := by omega
      rw [e1, e2, e3, e4] at hr
      linarith) n]
  unfold binSum
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1' : certT11.a1 * ↑n + certT11.a2 * ↑k + (0 : ℤ) = ((n + 5 * k : ℕ) : ℤ) := by
    simp [certT11]
  have h2' : certT11.a3 * ↑n + certT11.a4 * ↑k + (0 : ℤ) = ((2 * k : ℕ) : ℤ) := by
    simp [certT11]
  rw [h1', h2', chooseZ_nat_eq]

/-- **Binomial parity sums detect run length divisibility.** For all natural numbers $m$ and $n$,
the sum
$$\sum_{k=0}^{n} \left( \binom{2^m k}{n + k} \binom{n}{k} \bmod 2 \right)$$
equals $1$ if every maximal run of $1$s in the binary expansion of $n$ has length divisible by
$m$, and $0$ otherwise.

The paper takes $m \ge 2$; the statement holds for every $m$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Theorem 16. -/
public theorem sum_choose_two_pow_mul_mod_two_eq (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((2 ^ m * k).choose (n + k) * n.choose k) % 2 =
      if ∀ ℓ ∈ binaryRunLengths n, m ∣ ℓ then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [binaryRunLengths, bitRunLengths]
  by_cases hm0 : m = 0
  · subst hm0
    have hne : ∃ ℓ ∈ binaryRunLengths n, ¬ (0 ∣ ℓ) := by
      have hne_nil : binaryRunLengths n ≠ [] := by
        have hpos : ∀ x > 0, binaryRunLengths x ≠ [] := by
          intro x hx
          induction x using Nat.strong_induction_on with
          | ind x ih =>
            rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod
            · rw [show x = 2 * (x / 2) by omega, binaryRunLengths_two_mul (by omega)]
              exact ih (x / 2) (by omega) (by omega)
            · have hd := trailingOnes_decomp x
              have hℓ := trailingOnes_pos hmod
              unfold binaryRunLengths
              rw [hd, bitRunLengths_digits_decomp (trailingOnes x) _ hℓ 0]
              simp
        exact hpos n (Nat.pos_of_ne_zero hn0)
      have hpos_len : ∀ bs c, (∀ ℓ ∈ bitRunLengths bs c, 0 < ℓ) := by
        intro bs
        induction bs with
        | nil =>
          intro c ℓ hℓ
          by_cases hc : c = 0 <;> simp [bitRunLengths, hc] at hℓ
          omega
        | cons b bs ih =>
          intro c ℓ hℓ
          by_cases hb : b = 1
          · simp only [bitRunLengths, hb, ↓reduceIte] at hℓ
            exact ih (c + 1) ℓ hℓ
          · by_cases hc : c = 0
            · simp only [bitRunLengths, hb, hc, ↓reduceIte] at hℓ
              exact ih 0 ℓ hℓ
            · simp only [bitRunLengths, hb, hc, ↓reduceIte, List.mem_cons] at hℓ
              rcases hℓ with rfl | hℓ
              · omega
              · exact ih 0 ℓ hℓ
      obtain ⟨ℓ, ls, hls⟩ := List.exists_cons_of_ne_nil hne_nil
      refine ⟨ℓ, by simp [hls], ?_⟩
      have hℓpos : 0 < ℓ := hpos_len (Nat.digits 2 n) 0 ℓ (by
        change ℓ ∈ binaryRunLengths n
        rw [hls]
        exact List.mem_cons_self)
      simp [Nat.ne_of_gt hℓpos]
    have hnot : ¬ ∀ ℓ ∈ binaryRunLengths n, 0 ∣ ℓ := by
      push Not; exact hne
    rw [ite_eq_right hnot]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pow_zero, one_mul, Nat.choose_eq_zero_of_lt (by omega : k < n + k), zero_mul, Nat.zero_mod]
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hq : 0 < 2 ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm0 (by decide))
  have hterm (k : ℕ) :
      ((2 ^ m * k).choose (n + k) * n.choose k) % 2 = 1 ↔
        (2 ^ m - 1) * k = n ∧ ∀ i, k.testBit i → n.testBit i := by
    constructor
    · intro h
      have h1 : (2 ^ m * k).choose (n + k) % 2 = 1 := by
        rw [Nat.mul_mod] at h
        rcases Nat.mod_two_eq_zero_or_one ((2 ^ m * k).choose (n + k)) with ha | ha <;>
          simp [ha] at h ⊢
      have h2 : n.choose k % 2 = 1 := by
        rw [Nat.mul_mod] at h
        rcases Nat.mod_two_eq_zero_or_one (n.choose k) with hb | hb <;>
          simp [hb] at h ⊢
      have hadd := add_eq_two_pow_mul_of_choose_mod_two h2 h1
      have hk1 : k ≤ 2 ^ m * k := Nat.le_mul_of_pos_left k (by positivity)
      refine ⟨?_, (choose_mod_two_eq_one_iff n k).mp h2⟩
      rw [Nat.sub_mul, one_mul]
      omega
    · rintro ⟨hmul, hbit⟩
      have h2 : n.choose k % 2 = 1 := (choose_mod_two_eq_one_iff n k).mpr hbit
      have hk1 : k ≤ 2 ^ m * k := Nat.le_mul_of_pos_left k (by positivity)
      have hadd : n + k = 2 ^ m * k := by
        rw [Nat.sub_mul, one_mul] at hmul
        omega
      rw [hadd, Nat.choose_self, one_mul, h2]
  by_cases hall : ∀ ℓ ∈ binaryRunLengths n, m ∣ ℓ
  · obtain ⟨a, ha_mul, ha_bit⟩ := (exists_bit_le_mul_iff hm n).mpr hall
    have ha_mem : a ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      have : a ≤ (2 ^ m - 1) * a := Nat.le_mul_of_pos_left a hq
      omega
    rw [ite_eq_left hall, Finset.sum_eq_single_of_mem a ha_mem]
    · exact (hterm a).mpr ⟨ha_mul, ha_bit⟩
    · intro k _ hne
      exact (Nat.mod_two_eq_zero_or_one _).resolve_right fun h1 =>
        hne (Nat.eq_of_mul_eq_mul_left hq (((hterm k).mp h1).1.trans ha_mul.symm))
  · rw [ite_eq_right hall]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (Nat.mod_two_eq_zero_or_one _).resolve_right fun h1 =>
      hall ((exists_bit_le_mul_iff hm n).mp ⟨k, (hterm k).mp h1⟩)

end

end MetaMathlibExt
