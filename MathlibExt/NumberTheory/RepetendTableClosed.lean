/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import MathlibExt.NumberTheory.RepetendTable.PrimePowerValuation
public import MathlibExt.NumberTheory.RepetendTable.TwoRowColumns
public import MathlibExt.NumberTheory.RepetendTable.LastDigit
public import MathlibExt.NumberTheory.RepetendTable.OrderCount
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Repetend tables: closed statements

Proofs of the statements from R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend
Tables*, INTEGERS 25 (2025), Article A26, that were left open in
`WantedExt.NumberTheory.RepetendTableWanted`.

The `j`-th base-`B` digit of `m/n` is `m * B ^ (j + 1) / n % B`. Most proofs go through the
repetend digit formula `c ^ (k + 1) / n % c = c * (c ^ k % n) / n`
(`RepetendTableClosed.digit_eq`), which turns digit identities into identities between residues
`c ^ k % n`; these are then settled in `ZMod n`.
-/

namespace MetaMathlibExt

@[expose] public section

namespace RepetendTableClosed

/-- The `k`-th base-`c` digit of `1/n` is the long-division digit `⌊c (c^k mod n)/n⌋`. -/
theorem digit_eq (c k n : ℕ) (hn : 0 < n) :
    c ^ (k + 1) / n % c = c * (c ^ k % n) / n := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have h : c ^ (k + 1) = c * (c ^ k % n) + n * (c * (c ^ k / n)) := by
    conv_lhs => rw [pow_succ', ← Nat.mod_add_div (c ^ k) n]
    ring
  rw [h, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  refine Nat.div_lt_of_lt_mul ?_
  rw [Nat.mul_comm n c]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hn) hc

/-- Powers of `b` modulo `n` only depend on the exponent modulo the order of `b`. -/
theorem pow_mod_eq_pow_mod_of_modEq {n b L e e' : ℕ} (hL : 0 < L)
    (hb : orderOf (b : ZMod n) = L) (he : e ≡ e' [MOD L]) : b ^ e % n = b ^ e' % n := by
  have hfin : IsOfFinOrder (b : ZMod n) := orderOf_pos_iff.mp (hb ▸ hL)
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_pow,
    hfin.pow_eq_pow_iff_modEq, hb]
  exact he

end RepetendTableClosed

open RepetendTableClosed

set_option linter.unusedVariables false in
/-- **Repetend digits are symmetric under inverse indices.** Let $n, b, x, j, j'$ be natural
numbers and $L \ge 1$, and suppose $b$ has multiplicative order $L$ modulo $n$. For $y, c \ge 0$
put $b_y = b^y \bmod n$ and $r_{y,c} = \lfloor b_y^{c+1}/n \rfloor \bmod b_y$, the $c$-th digit
of $1/n$ in base $b_y$. If $\gcd(j, L) = 1$ and $j j' \equiv 1 \pmod L$, then
$r_{xj, j'} = r_{x, j}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 6 (`integers-2025-A26-lem-6`). -/
theorem repetend_digit_pow_mul_eq_of_mul_modEq_one (n b L x j j' : ℕ) (hL : 0 < L)
    (hb : orderOf (b : ZMod n) = L) (hj : Nat.Coprime j L) (hjj : j * j' ≡ 1 [MOD L]) :
    (b ^ (x * j) % n) ^ (j' + 1) / n % (b ^ (x * j) % n) =
      (b ^ x % n) ^ (j + 1) / n % (b ^ x % n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [digit_eq _ _ _ hn, digit_eq _ _ _ hn, ← Nat.pow_mod, ← Nat.pow_mod, ← pow_mul, ← pow_mul,
    pow_mod_eq_pow_mod_of_modEq hL hb (show x * j * j' ≡ x [MOD L] by
      simpa [Nat.mul_assoc] using hjj.mul_left x), Nat.mul_comm]

/-- **The last column pairs a base with its inverse.** Let $n$ and $L \ge 1$ be natural numbers
and let $b < n$ have multiplicative order $L$ modulo $n$. Put $b' = b^{L-1} \bmod n$, the inverse
of $b$ modulo $n$. Then $b$ and $b'$ have the same digit in column $L - 1$:
$\lfloor b'^{L}/n \rfloor \bmod b' = \lfloor b^{L}/n \rfloor \bmod b$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 2 (`integers-2025-A26-thm-2`). -/
theorem repetend_last_column_inv_eq (n L b : ℕ) (hL : 0 < L) (hbn : b < n)
    (hb : orderOf (b : ZMod n) = L) :
    (b ^ (L - 1) % n) ^ (L - 1 + 1) / n % (b ^ (L - 1) % n) = b ^ (L - 1 + 1) / n % b := by
  have hn : 0 < n := by omega
  have hsq : (L - 1) * (L - 1) ≡ 1 [MOD L] := by
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← ZMod.natCast_eq_natCast_iff]
    have : ((m : ℕ) : ZMod (m + 1)) = -1 := by
      rw [eq_neg_iff_add_eq_zero]; exact_mod_cast ZMod.natCast_self (m + 1)
    push_cast [this]; ring
  rw [digit_eq _ _ _ hn, digit_eq _ _ _ hn, ← Nat.pow_mod, ← pow_mul,
    pow_mod_eq_pow_mod_of_modEq hL hb (show (L - 1) * (L - 1) ≡ 1 [MOD L] from hsq), pow_one,
    Nat.mod_eq_of_lt hbn, Nat.mul_comm]

/-- **Elements of order two modulo $n$.** For every $n \ge 1$, the number of elements of
multiplicative order $2$ in $(\mathbb{Z}/n\mathbb{Z})^\times$ is $2^k - 1$ for some natural
number $k$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Corollary 6 (`integers-2025-A26-cor-6`). -/
theorem card_orderOf_eq_two_eq_two_pow_sub_one (n : ℕ) [NeZero n] :
    ∃ k : ℕ, (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = 2).card = 2 ^ k - 1 := by
  classical
  let H : Subgroup (ZMod n)ˣ := (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).ker
  have hmem (u : (ZMod n)ˣ) : u ∈ H ↔ u ^ 2 = 1 := by simp [H]
  have h2 : IsPGroup 2 H := fun g => ⟨1, Subtype.ext (by simpa using (hmem g).mp g.2)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h2
  refine ⟨k, ?_⟩
  have hset : (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = 2) =
      (Finset.univ.filter fun u : (ZMod n)ˣ => u ∈ H).erase 1 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hmem]
    constructor
    · intro h
      refine ⟨fun h1 => by simp [h1] at h, h ▸ pow_orderOf_eq_one u⟩
    · rintro ⟨h1, h2⟩
      exact orderOf_eq_prime h2 h1
  rw [hset, Finset.card_erase_of_mem (by simp [hmem]), ← hk, Nat.card_eq_fintype_card,
    ← Fintype.card_subtype]

namespace RepetendTableClosed

/-- The `k`-th base-`c` digit of `m/n` is the long-division digit `⌊c (m c^k mod n)/n⌋`. -/
theorem digit_eq' (m c k n : ℕ) (hn : 0 < n) :
    m * c ^ (k + 1) / n % c = c * (m * c ^ k % n) / n := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have h : m * c ^ (k + 1) = c * (m * c ^ k % n) + n * (c * (m * c ^ k / n)) := by
    conv_lhs => rw [pow_succ', Nat.mul_left_comm, ← Nat.mod_add_div (m * c ^ k) n]
    ring
  rw [h, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  refine Nat.div_lt_of_lt_mul ?_
  rw [Nat.mul_comm n c]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hn) hc

/-- `k` steps of long division: `B^k c_m = N (a_m … a_{m+k-1})_B + c_{m+k}`. -/
theorem block_step (B N x : ℕ) (hN : 0 < N) (m k : ℕ) :
    B ^ k * (x * B ^ m % N) =
      N * ∑ i ∈ Finset.range k, x * B ^ (m + i + 1) / N % B * B ^ (k - 1 - i) +
        x * B ^ (m + k) % N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : B * (x * B ^ (m + k) % N) =
        N * (x * B ^ (m + k + 1) / N % B) + x * B ^ (m + k + 1) % N := by
      rw [digit_eq' _ _ _ _ hN]
      have h1 : x * B ^ (m + k + 1) % N = B * (x * B ^ (m + k) % N) % N := by
        conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        congr 1; ring
      rw [h1]; exact (Nat.div_add_mod _ _).symm
    rw [Finset.sum_range_succ, Nat.mul_add, ← Nat.add_assoc (m) k 1]
    have hsum : ∑ i ∈ Finset.range k, x * B ^ (m + i + 1) / N % B * B ^ (k + 1 - 1 - i) =
        B * ∑ i ∈ Finset.range k, x * B ^ (m + i + 1) / N % B * B ^ (k - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, pow_succ]; ring
    rw [hsum, show k + 1 - 1 - k = 0 by omega, pow_zero, Nat.mul_one, pow_succ, Nat.mul_comm _ B,
      Nat.mul_assoc, ih]
    rw [Nat.mul_add, hstep]; ring

end RepetendTableClosed

open RepetendTableClosed

set_option linter.unusedVariables false in
/-- **Block sums of a repetend.** Let $B \ge 2$, $N$, $x < N$, $d \ge 1$ and $k \ge 1$ be natural
numbers, and let $a_i = \lfloor xB^{i+1}/N \rfloor \bmod B$ be the $i$-th base-$B$ digit of $x/N$.
Suppose $a_{i+dk} = a_i$ for every natural number $i$. Let
$S = \sum_{j<d} \sum_{i<k} a_{jk+i} B^{k-1-i}$ be the sum of the first $d$ blocks of $k$ digits,
each read as a base-$B$ number, and let $R = \sum_{j<d} (xB^{jk} \bmod N)$. Then
$SN = R(B^k - 1)$, and if $B^k - 1$ is coprime to $N$, then $B^k - 1$ divides $S$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 9 (`integers-2025-A26-thm-9`). -/
theorem repetend_block_sum_eq (B N x d k : ℕ) (hB : 2 ≤ B) (hx : x < N) (hd : 0 < d)
    (hk : 0 < k)
    (hper : ∀ i, x * B ^ (i + d * k + 1) / N % B = x * B ^ (i + 1) / N % B) :
    let a : ℕ → ℕ := fun i => x * B ^ (i + 1) / N % B
    let S := ∑ j ∈ Finset.range d, ∑ i ∈ Finset.range k, a (j * k + i) * B ^ (k - 1 - i)
    let R := ∑ j ∈ Finset.range d, x * B ^ (j * k) % N
    S * N = R * (B ^ k - 1) ∧ (Nat.Coprime (B ^ k - 1) N → B ^ k - 1 ∣ S) := by
  intro a S R
  have hN : 0 < N := by omega
  set c : ℕ → ℕ := fun m => x * B ^ m % N with hc
  have hc0 : c 0 = x := by simp [hc, Nat.mod_eq_of_lt hx]
  -- The remainder after one full period is the starting remainder.
  have hcP : c (d * k) = c 0 := by
    have e1 := block_step B N x hN 0 N
    have e2 := block_step B N x hN (d * k) N
    have hD : ∑ i ∈ Finset.range N, x * B ^ (0 + i + 1) / N % B * B ^ (N - 1 - i) =
        ∑ i ∈ Finset.range N, x * B ^ (d * k + i + 1) / N % B * B ^ (N - 1 - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show d * k + i + 1 = i + d * k + 1 by ring, hper, Nat.zero_add]
    rw [hD] at e1
    have hlt1 : x * B ^ (0 + N) % N < N := Nat.mod_lt _ hN
    have hlt2 : x * B ^ (d * k + N) % N < N := Nat.mod_lt _ hN
    have hBN : N < B ^ N := Nat.lt_pow_self (by omega)
    simp only [hc]
    rw [pow_zero, Nat.mul_one] at e1
    rw [pow_zero, Nat.mul_one]
    set P := B ^ N
    set D := ∑ i ∈ Finset.range N, x * B ^ (d * k + i + 1) / N % B * B ^ (N - 1 - i)
    set u := x % N
    set v := x * B ^ (d * k) % N
    rcases lt_trichotomy u v with h | h | h
    · exfalso
      have : P * u + P ≤ P * v := by nlinarith
      omega
    · exact h.symm
    · exfalso
      have : P * v + P ≤ P * u := by nlinarith
      omega
  -- Sum the one-block identities.
  have hblock (j : ℕ) : B ^ k * c (j * k) =
      N * ∑ i ∈ Finset.range k, a (j * k + i) * B ^ (k - 1 - i) + c ((j + 1) * k) := by
    have := block_step B N x hN (j * k) k
    simpa [a, hc, Nat.add_mul, Nat.add_assoc] using this
  have hsum : B ^ k * R = N * S + ∑ j ∈ Finset.range d, c ((j + 1) * k) := by
    change B ^ k * ∑ j ∈ Finset.range d, c (j * k) =
      N * ∑ j ∈ Finset.range d, ∑ i ∈ Finset.range k, a (j * k + i) * B ^ (k - 1 - i) + _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hblock j
  have hshift : ∑ j ∈ Finset.range d, c ((j + 1) * k) = R := by
    have h1 := Finset.sum_range_succ' (fun j => c (j * k)) d
    have h2 := Finset.sum_range_succ (fun j => c (j * k)) d
    simp only [Nat.zero_mul] at h1
    change ∑ j ∈ Finset.range d, c ((j + 1) * k) = ∑ j ∈ Finset.range d, c (j * k)
    rw [hcP] at h2
    omega
  rw [hshift] at hsum
  have hSN : S * N = R * (B ^ k - 1) := by
    rw [Nat.mul_sub_one, Nat.mul_comm R, Nat.mul_comm S N]; omega
  refine ⟨hSN, fun hcop => ?_⟩
  exact hcop.dvd_of_dvd_mul_right ⟨R, by rw [hSN, Nat.mul_comm]⟩

namespace RepetendTableClosed

/-- If `a` is not a multiple of `n` then `⌊a/n⌋ + ⌊(bn - a)/n⌋ = b - 1`. -/
theorem div_add_div_compl (a b n : ℕ) (hn : 0 < n) (ha : a ≤ b * n) (hnd : a % n ≠ 0) :
    a / n + (b * n - a) / n = b - 1 := by
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.div_add_mod (b * n - a) n
  have h3 := Nat.mod_lt a hn
  have h4 := Nat.mod_lt (b * n - a) hn
  have hsum : (b * n - a) % n + a % n = n := by
    have h0 : ((b * n - a) % n + a % n) % n = 0 := by
      rw [← Nat.add_mod, Nat.sub_add_cancel ha]; simp
    rcases Nat.lt_or_ge ((b * n - a) % n + a % n) n with h | h
    · rw [Nat.mod_eq_of_lt h] at h0; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at h0; omega
  have key : n * (a / n + (b * n - a) / n + 1) = n * b := by
    have hm := Nat.sub_add_cancel ha
    generalize b * n - a = m at h2 h4 hsum hm ⊢
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm n b]
    omega
  exact Nat.eq_sub_of_add_eq (Nat.eq_of_mul_eq_mul_left hn key)

end RepetendTableClosed

open RepetendTableClosed

/-- **Half-period symmetry of the repetend of $1/n$.** Let $n$ be a natural number whose unit
group $(\mathbb{Z}/n\mathbb{Z})^\times$ is cyclic, let $L > 0$ be even, and let $b < n$ be a
natural number whose multiplicative order modulo $n$ is $L$. For natural numbers $m$ write
$b_m = b^m \bmod n$ and $r_m = \lfloor b^{m+1}/n \rfloor \bmod b$, the $m$-th base-$b$ digit of
$1/n$. Then for every natural number $j$ we have $b_{j+L/2} = n - b_j$ and
$r_j + r_{j+L/2} = r_{L/2}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 29 (`integers-2025-A26-lem-29`). -/
theorem pow_add_half_mod_eq_and_digit_add (n L b j : ℕ) [IsCyclic (ZMod n)ˣ]
    (hL : Even L) (hL0 : 0 < L) (hbn : b < n) (hb : orderOf (b : ZMod n) = L) :
    b ^ (j + L / 2) % n = n - b ^ j % n ∧
      b ^ (j + 1) / n % b + b ^ (j + L / 2 + 1) / n % b = b ^ (L / 2 + 1) / n % b := by
  classical
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have hfin : IsOfFinOrder (b : ZMod n) := orderOf_pos_iff.mp (hb ▸ hL0)
  obtain ⟨u, hu⟩ := hfin.isUnit
  have hu_ord : orderOf u = L := by rw [← orderOf_units, hu, hb]
  -- `n ≥ 3`, since `L ≥ 2`.
  have hL2 : 2 ≤ L := by obtain ⟨m, hm⟩ := hL; omega
  have hn3 : 2 < n := by
    by_contra h
    have hle := orderOf_le_card_univ (x := u)
    rw [ZMod.card_units_eq_totient, hu_ord] at hle
    interval_cases n <;> simp at hle <;> omega
  have : Fact (1 < n) := ⟨by omega⟩
  have : Fact (2 < n) := ⟨hn3⟩
  -- The element `u ^ (L / 2)` has order two, so it is `-1`.
  have hhalf : u ^ (L / 2) = -1 := by
    have hh2 : (u ^ (L / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hL), ← hu_ord, pow_orderOf_eq_one]
    have hh1 : u ^ (L / 2) ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hu_ord] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    have hm1 : (-1 : (ZMod n)ˣ) ≠ 1 := by
      intro h
      have := congrArg Units.val h
      simp only [Units.val_neg, Units.val_one] at this
      exact ZMod.neg_one_ne_one this
    by_contra hne
    have hle := IsCyclic.card_pow_eq_one_le (α := (ZMod n)ˣ) (by norm_num : 0 < 2)
    have hsub : ({1, -1, u ^ (L / 2)} : Finset (ZMod n)ˣ) ⊆
        Finset.univ.filter fun a : (ZMod n)ˣ => a ^ 2 = 1 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [hh2]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hm1.symm, Ne.symm hh1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hne]), Finset.card_singleton] at this
    omega
  have hcast (k : ℕ) : ((b ^ (k + L / 2) : ℕ) : ZMod n) = -((b ^ k : ℕ) : ZMod n) := by
    push_cast
    rw [← hu, pow_add, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hhalf]
    simp
  have hne0 (k : ℕ) : b ^ k % n ≠ 0 := by
    intro h
    have : ((b ^ k : ℕ) : ZMod n) = 0 := by rw [← ZMod.natCast_mod, h, Nat.cast_zero]
    push_cast at this
    rw [← hu, ← Units.val_pow_eq_pow_val] at this
    exact (Units.ne_zero _) this
  have hmod (k : ℕ) : b ^ (k + L / 2) % n = n - b ^ k % n := by
    have hlt := Nat.mod_lt (b ^ k) hn
    have hpos := Nat.pos_of_ne_zero (hne0 k)
    rw [← Nat.mod_eq_of_lt (show n - b ^ k % n < n by omega)]
    rw [← ZMod.natCast_eq_natCast_iff', hcast, Nat.cast_sub hlt.le, ZMod.natCast_self,
      ZMod.natCast_mod, zero_sub]
  have hb1 : 1 ≤ b := by
    have := hne0 1
    rw [pow_one] at this
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp at this
    · exact h
  refine ⟨hmod j, ?_⟩
  have h0 := hmod 0
  rw [Nat.zero_add, pow_zero, Nat.mod_eq_of_lt (show 1 < n by omega)] at h0
  rw [digit_eq _ _ _ hn, digit_eq _ _ _ hn, digit_eq _ _ _ hn, hmod j, h0]
  have hlt := Nat.mod_lt (b ^ j) hn
  rw [Nat.mul_sub, div_add_div_compl _ _ _ hn (Nat.mul_le_mul_left _ hlt.le)]
  · rw [Nat.mul_sub_one]
    symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_one_mul]; omega
    · rw [Nat.sub_add_cancel hb1]
      have : b * n - b < b * n := by have := Nat.mul_le_mul_left b (show 1 ≤ n by omega); omega
      omega
  · intro h
    apply hne0 (j + 1)
    rw [pow_succ, Nat.mul_comm, ← Nat.mul_mod_mod]
    exact h

namespace RepetendTableClosed

theorem pow_eq_one_iff_dvd_sub' {B n k : ℕ} (hk : 1 ≤ B ^ k) :
    (B : ZMod n) ^ k = 1 ↔ n ∣ B ^ k - 1 := by
  rw [← sub_eq_zero, ← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_sub hk,
    ZMod.natCast_eq_zero_iff]

/-- A base of order `6 p^j` modulo `p^i` with `i ≥ 2j` satisfies `p^j ∣ B^6 - 1`. -/
theorem pow_dvd_pow_six_sub_one (p i j B : ℕ) (hp : p.Prime) (hj : 0 < j) (hij : 2 * j ≤ i)
    (hB : orderOf (B : ZMod (p ^ i)) = 6 * p ^ j) : p ^ j ∣ B ^ 6 - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hi : 0 < i := by omega
  have : Fact (1 < p ^ i) := ⟨Nat.one_lt_pow hi.ne' hp.one_lt⟩
  have hbase : 1 < B := by
    by_contra! h
    have horder : 1 < 6 * p ^ j := by have := pow_pos hp.pos j; omega
    obtain rfl | rfl : B = 0 ∨ B = 1 := by omega
    all_goals
      have := hp.pos
      simp at hB
      omega
  have hpos (k : ℕ) : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
  have hbig : (B : ZMod (p ^ i)) ^ (6 * p ^ j) = 1 := hB ▸ pow_orderOf_eq_one _
  -- `p` is odd: modulo `2^i` no unit has order divisible by `3`.
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hcop : Nat.Coprime B (2 ^ i) := by
      have hfin : IsOfFinOrder (B : ZMod (2 ^ i)) :=
        orderOf_pos_iff.mp (by rw [hB]; positivity)
      exact (ZMod.isUnit_iff_coprime B (2 ^ i)).mp hfin.isUnit
    have h1 := Nat.ModEq.pow_totient hcop
    have h2 : (B : ZMod (2 ^ i)) ^ Nat.totient (2 ^ i) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
      simpa using this
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [hB, Nat.totient_prime_pow Nat.prime_two hi] at h3
    have h4 : 3 ∣ 2 ^ (i - 1) * (2 - 1) := dvd_trans ⟨2 * 2 ^ j, by ring⟩ h3
    rw [Nat.mul_one] at h4
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h4)
    omega
  have hsmall : (B : ZMod p) ^ 6 = 1 := by
    have h := congrArg (ZMod.castHom (dvd_pow_self p hi.ne') (ZMod p)) hbig
    simpa only [map_pow, map_natCast, map_one, pow_mul, ZMod.pow_card_pow] using h
  have hlt6 : 1 < B ^ 6 := Nat.one_lt_pow (by decide) hbase
  have hdiv6 := (pow_eq_one_iff_dvd_sub' (hpos 6)).mp hsmall
  have hndiv6 : ¬ p ∣ B ^ 6 := fun hdvd => one_ne_zero <|
    by simpa only [Nat.cast_pow, hsmall] using (ZMod.natCast_eq_zero_iff (B ^ 6) p).mpr hdvd
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hne : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hlt : 1 < (B ^ 6) ^ (p ^ j) := Nat.one_lt_pow hne hlt6
  have hdvd : p ^ i ∣ (B ^ 6) ^ p ^ j - 1 := by
    rw [← pow_mul]
    exact (pow_eq_one_iff_dvd_sub' (hpos _)).mp hbig
  rw [multiplicity_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)] at hdvd
  have hlte := Nat.multiplicity_pow_sub_pow hpodd hlt6 hdiv6 hndiv6 hne
  simp only [one_pow, Nat.multiplicity_prime_pow] at hlte
  rw [hlte] at hdvd
  exact pow_dvd_of_le_multiplicity (by omega)

end RepetendTableClosed

open RepetendTableClosed

/-- **Powers of a base of order $6p^j$ modulo $p^j$ depend only on the exponent modulo $6$.** Let
$p$ be a prime, let $i$ and $j$ be natural numbers with $j \ge 1$ and $i \ge 2j$, and let $b$ be a
natural number whose multiplicative order modulo $p^i$ is $6p^j$. If $y$ and $s$ are natural
numbers with $y \equiv s \pmod 6$, then $b^y \equiv b^s \pmod{p^j}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 10 (`integers-2025-A26-lem-10`). -/
theorem pow_modEq_pow_of_modEq_six (p i j b y s : ℕ) (hp : p.Prime) (hj : 0 < j)
    (hij : 2 * j ≤ i) (hb : orderOf (b : ZMod (p ^ i)) = 6 * p ^ j) (hys : y ≡ s [MOD 6]) :
    b ^ y ≡ b ^ s [MOD p ^ j] := by
  have h6 := pow_dvd_pow_six_sub_one p i j b hp hj hij hb
  have hb6 : b ^ 6 ≡ 1 [MOD p ^ j] := by
    have h1 : 1 ≤ b ^ 6 := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · exfalso
        have hi : 0 < i := by omega
        have : Fact (1 < p ^ i) := ⟨Nat.one_lt_pow hi.ne' hp.one_lt⟩
        have := hp.pos
        simp at hb
        omega
      · exact Nat.one_le_pow _ _ h
    exact (Nat.modEq_iff_dvd' h1).mpr h6 |>.symm
  have key (y : ℕ) : b ^ y ≡ b ^ (y % 6) [MOD p ^ j] := by
    conv_lhs => rw [← Nat.mod_add_div y 6, pow_add, pow_mul]
    simpa using (Nat.ModEq.mul_left (b ^ (y % 6)) (hb6.pow (y / 6)))
  exact (key y).trans (hys ▸ (key s).symm)

namespace RepetendTableClosed

/-- Reading off a residue from a congruence. -/
theorem mod_eq_of_cast_eq {a m n : ℕ} (h : (a : ZMod n) = (m : ZMod n)) (hm : m < n) :
    a % n = m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hm] at h

/-- An element of `ZMod (p^k)` whose image in `ZMod p` is nonzero is a unit. -/
theorem isUnit_of_castHom_ne_zero {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ZMod (p ^ k))
    (hx : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ≠ 0) : IsUnit x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk,
    Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd

theorem eq_zero_of_mul_eq_zero_left' {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {a b : ZMod (p ^ k)}
    (hab : a * b = 0) (ha : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) a ≠ 0) : b = 0 := by
  obtain ⟨u, rfl⟩ := isUnit_of_castHom_ne_zero hp hk a ha
  simpa using congrArg (fun x => (↑u⁻¹ : ZMod (p ^ k)) * x) hab

theorem natCast_ne_zero_of_lt {p m : ℕ} (hm0 : 0 < m) (hmp : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hm0 h) (by omega)

/-- An element of order `6` modulo a power of a prime `p ≡ 1 (mod 6)` is a root of the sixth
cyclotomic polynomial, and its cube is `-1`. -/
theorem orderOf_eq_six_rel {p k : ℕ} (hp : p.Prime) (hp6 : p % 6 = 1) (hk : 0 < k)
    (c : ZMod (p ^ k)) (hc : orderOf c = 6) : c ^ 2 = c - 1 ∧ c ^ 3 = -1 := by
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  set φ := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  obtain ⟨h6, hmin⟩ := (orderOf_eq_iff (by decide : 0 < 6)).mp hc
  have h3 : c ^ 3 ≠ 1 := hmin 3 (by decide) (by decide)
  have h2 : c ^ 2 ≠ 1 := hmin 2 (by decide) (by decide)
  have two : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_lt (p := p) (m := 2) (by decide) (by omega)
  have three : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_lt (p := p) (m := 3) (by decide) (by omega)
  have hc3 : c ^ 3 = -1 := by
    have hprod : (c ^ 3 - 1) * (c ^ 3 + 1) = 0 := by
      have : (c ^ 3 - 1) * (c ^ 3 + 1) = c ^ 6 - 1 := by ring
      rw [this, h6, sub_self]
    by_cases hφ : φ (c ^ 3 - 1) = 0
    · exfalso
      have hφ1 : φ (c ^ 3) = 1 := by rw [map_sub, map_one, sub_eq_zero] at hφ; exact hφ
      have : φ (c ^ 3 + 1) ≠ 0 := by
        rw [map_add, hφ1, map_one]; norm_num; exact two
      have := eq_zero_of_mul_eq_zero_left' hp hk (by rw [mul_comm]; exact hprod) this
      exact h3 (sub_eq_zero.mp this)
    · exact eq_neg_of_add_eq_zero_left (eq_zero_of_mul_eq_zero_left' hp hk hprod hφ)
  refine ⟨?_, hc3⟩
  have hprod : (c + 1) * (c ^ 2 - c + 1) = 0 := by
    have : (c + 1) * (c ^ 2 - c + 1) = c ^ 3 + 1 := by ring
    rw [this, hc3, neg_add_cancel]
  by_cases hφ : φ (c + 1) = 0
  · exfalso
    have hφ1 : φ c = -1 := by rw [map_add, map_one] at hφ; exact eq_neg_of_add_eq_zero_left hφ
    have : φ (c ^ 2 - c + 1) ≠ 0 := by
      simp only [map_add, map_sub, map_pow, map_one, hφ1]; norm_num; exact three
    have := eq_zero_of_mul_eq_zero_left' hp hk (by rw [mul_comm]; exact hprod) this
    exact h2 (by rw [eq_neg_of_add_eq_zero_left this]; ring)
  · have := eq_zero_of_mul_eq_zero_left' hp hk hprod hφ
    linear_combination this

end RepetendTableClosed

open RepetendTableClosed

/-- **Relations among the powers $B^{zp^j} \bmod p^i$ for a base of order $6p^j$.** Let $p$ be a
prime with $p \equiv 1 \pmod 6$, let $i$ and $j$ be natural numbers, put $n = p^i$ and $Q = p^j$,
and let $B$ be a natural number whose multiplicative order modulo $n$ is $6Q$. Write
$B_z = B^z \bmod n$. Then $B_{2Q} = B_Q - 1$, $B_{4Q} = B_{5Q} - 1$, $B_Q + B_{5Q} = n + 1$ and
$B_{3Q} = n - 1$; moreover $Q^2 \equiv Q \pmod{6Q}$.

Since $B^{6Q} \equiv 1 \pmod n$, the residues $B_{5Q}$ and $B_{4Q}$ are those of $B^{-Q}$ and
$B^{-2Q}$. The paper assumes $j \ge 1$ and $i \ge 2j$; these are not needed here.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 13 (`integers-2025-A26-lem-13`). -/
theorem pow_mod_relations_of_orderOf_eq_six_mul (p i j B : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1)
    (hB : orderOf (B : ZMod (p ^ i)) = 6 * p ^ j) :
    let n := p ^ i
    let Q := p ^ j
    B ^ (2 * Q) % n = B ^ Q % n - 1 ∧ B ^ (4 * Q) % n = B ^ (5 * Q) % n - 1 ∧
      B ^ Q % n + B ^ (5 * Q) % n = n + 1 ∧ B ^ (3 * Q) % n = n - 1 ∧ Q ^ 2 ≡ Q [MOD 6 * Q] := by
  intro n Q
  have hQ : 0 < Q := pow_pos hp.pos j
  have hQ6 : Q % 6 = 1 := by simp only [Q, Nat.pow_mod, hp6, one_pow, Nat.one_mod]
  -- The last relation is pure arithmetic.
  have hlast : Q ^ 2 ≡ Q [MOD 6 * Q] := by
    have hle : Q ≤ Q ^ 2 := by nlinarith
    refine ((Nat.modEq_iff_dvd' hle).mpr ?_).symm
    have : Q ^ 2 - Q = Q * (Q - 1) := by rw [Nat.mul_sub_one, sq]
    rw [this, Nat.mul_comm 6 Q]
    exact Nat.mul_dvd_mul_left Q (by omega)
  have hi : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exfalso
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      have : orderOf (B : ZMod (p ^ 0)) = 1 := by
        rw [orderOf_eq_one_iff]; exact Subsingleton.elim _ _
      omega
    · exact h
  have hn1 : 1 < n := Nat.one_lt_pow hi.ne' hp.one_lt
  have : Fact (1 < n) := ⟨hn1⟩
  have hn7 : 7 ≤ n := by
    have := hp.two_le
    have : p ≤ n := Nat.le_self_pow hi.ne' p
    omega
  set C : ZMod n := (B : ZMod n) ^ Q with hCdef
  have hCord : orderOf C = 6 := by
    rw [hCdef, orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (by rw [hB]; exact dvd_mul_left _ _),
      hB, Nat.mul_div_cancel _ hQ]
  obtain ⟨hC2, hC3⟩ := orderOf_eq_six_rel hp hp6 hi C hCord
  have hCunit : IsUnit C := (orderOf_pos_iff.mp (by rw [hCord]; norm_num)).isUnit
  have hcast (m : ℕ) : ((B ^ (m * Q) : ℕ) : ZMod n) = C ^ m := by
    rw [Nat.cast_pow, hCdef, ← pow_mul, Nat.mul_comm]
  have hne (m : ℕ) : B ^ (m * Q) % n ≠ 0 := by
    intro h
    have : ((B ^ (m * Q) : ℕ) : ZMod n) = 0 := by rw [← ZMod.natCast_mod, h, Nat.cast_zero]
    rw [hcast] at this
    exact (hCunit.pow m).ne_zero this
  have hlt (m : ℕ) : B ^ (m * Q) % n < n := Nat.mod_lt _ (by omega)
  have hval (m : ℕ) : ((B ^ (m * Q) % n : ℕ) : ZMod n) = C ^ m := by
    rw [ZMod.natCast_mod, hcast]
  have hC4 : C ^ 4 = -C := by linear_combination C * hC3
  have hC5 : C ^ 5 = 1 - C := by linear_combination C ^ 2 * hC3 - hC2
  have h1 := hne 1; have h2 := hne 2; have h3 := hne 3; have h4 := hne 4; have h5 := hne 5
  have l1 := hlt 1; have l5 := hlt 5
  simp only [one_mul] at h1 l1 ⊢
  refine ⟨?_, ?_, ?_, ?_, hlast⟩
  · apply mod_eq_of_cast_eq _ (by omega)
    have v1 := hval 1
    rw [one_mul] at v1
    rw [hcast 2, Nat.cast_sub (by omega), v1, pow_one, Nat.cast_one, hC2]
  · apply mod_eq_of_cast_eq _ (by omega)
    rw [hcast 4, Nat.cast_sub (by omega), hval 5, Nat.cast_one, hC4, hC5]; ring
  · have hsum : (((B ^ Q % n + B ^ (5 * Q) % n) : ℕ) : ZMod n) = ((n + 1 : ℕ) : ZMod n) := by
      push_cast
      have v1 := hval 1
      rw [one_mul] at v1
      rw [v1, hval 5, ZMod.natCast_self, hC5]; ring
    rw [ZMod.natCast_eq_natCast_iff'] at hsum
    have hm : (n + 1) % n = 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hn1]
    rw [hm] at hsum
    rcases Nat.lt_or_ge (B ^ Q % n + B ^ (5 * Q) % n) n with h | h
    · rw [Nat.mod_eq_of_lt h] at hsum; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hsum; omega
  · apply mod_eq_of_cast_eq _ (by omega)
    rw [hcast 3, Nat.cast_sub (by omega), ZMod.natCast_self, hC3, Nat.cast_one, zero_sub]

namespace RepetendTableClosed

/-- The repetend digit formula, multiplied out: `n r_s = c (c^s mod n) - (c^(s+1) mod n)`. -/
theorem n_mul_digit (c s n : ℕ) (hn : 0 < n) :
    (n : ℤ) * ((c ^ (s + 1) / n % c : ℕ) : ℤ) =
      (c : ℤ) * ((c ^ s % n : ℕ) : ℤ) - ((c ^ (s + 1) % n : ℕ) : ℤ) := by
  rw [digit_eq _ _ _ hn]
  have h1 := Nat.div_add_mod (c * (c ^ s % n)) n
  have h2 : c * (c ^ s % n) % n = c ^ (s + 1) % n := by
    rw [Nat.mul_mod_mod, pow_succ, Nat.mul_comm]
  rw [h2] at h1
  have h3 : ((n * (c * (c ^ s % n) / n) + c ^ (s + 1) % n : ℕ) : ℤ) =
      ((c * (c ^ s % n) : ℕ) : ℤ) := by
    rw [h1]
  simp only [Nat.cast_add, Nat.cast_mul] at h3
  linarith

end RepetendTableClosed

open RepetendTableClosed

/-- **Digit differences for a base of order $6p^j$ modulo $p^i$.** Let $p$ be a prime with
$p \equiv 1 \pmod 6$, let $i$ and $j$ be natural numbers, and put $n = p^i$ and $Q = p^j$. Let
$B < n$ be a natural number whose multiplicative order modulo $n$ is $6Q$, let $f \in \{1, -1\}$,
and let $d$ and $e$ be natural numbers with $d \equiv 2fQ \pmod{6Q}$ and $e \equiv fQ \pmod{6Q}$.
For natural $s$ write $r_s = \lfloor B^{s+1}/n \rfloor \bmod B$ for the $s$-th base-$B$ digit of
$1/n$, and put $D = n(r_e - r_d)$. Then $D = B + (B^{d+1} \bmod n) - (B^{e+1} \bmod n)$, and
$D = 0$ or $D = n$.

The statement is made for all natural numbers $i$ and $j$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 14 (`integers-2025-A26-lem-14`). -/
theorem repetend_digit_sub_mem_zero_n (p i j B d e : ℕ) (f : ℤ) (hp : p.Prime)
    (hp6 : p % 6 = 1)
    (hBn : B < p ^ i) (hB : orderOf (B : ZMod (p ^ i)) = 6 * p ^ j) (hf : f = 1 ∨ f = -1)
    (hd : (d : ℤ) ≡ 2 * f * p ^ j [ZMOD 6 * p ^ j]) (he : (e : ℤ) ≡ f * p ^ j [ZMOD 6 * p ^ j]) :
    let n := p ^ i
    let D : ℤ := (n : ℤ) * (((B ^ (e + 1) / n % B : ℕ) : ℤ) - (B ^ (d + 1) / n % B : ℕ))
    D = B + (B ^ (d + 1) % n : ℕ) - (B ^ (e + 1) % n : ℕ) ∧ (D = 0 ∨ D = n) := by
  intro n D
  obtain ⟨r2, r4, r15, -, -⟩ := pow_mod_relations_of_orderOf_eq_six_mul p i j B hp hp6 hB
  have hn_def : n = p ^ i := rfl
  rw [← hn_def] at r2 r4 r15 hBn
  set Q := p ^ j with hQdef
  have hQ : 0 < Q := pow_pos hp.pos j
  have hn : 0 < n := by omega
  have hL : 0 < 6 * Q := by omega
  have l1 := Nat.mod_lt (B ^ Q) hn
  have l5 := Nat.mod_lt (B ^ (5 * Q)) hn
  -- The two residues `B^e mod n` and `B^d mod n` differ by one.
  have hed : ((B ^ e % n : ℕ) : ℤ) = ((B ^ d % n : ℕ) : ℤ) + 1 := by
    rcases hf with rfl | rfl
    · have he' : e ≡ Q [MOD 6 * Q] :=
        Int.natCast_modEq_iff.mp (by rw [hQdef]; push_cast; simpa using he)
      have hd' : d ≡ 2 * Q [MOD 6 * Q] :=
        Int.natCast_modEq_iff.mp (by rw [hQdef]; push_cast; simpa using hd)
      rw [pow_mod_eq_pow_mod_of_modEq hL hB he', pow_mod_eq_pow_mod_of_modEq hL hB hd', r2]
      simp only [← hn_def] at *
      omega
    · have he' : e ≡ 5 * Q [MOD 6 * Q] := by
        apply Int.natCast_modEq_iff.mp
        refine he.trans ?_
        rw [Int.modEq_iff_dvd]; exact ⟨1, by rw [hQdef]; push_cast; ring⟩
      have hd' : d ≡ 4 * Q [MOD 6 * Q] := by
        apply Int.natCast_modEq_iff.mp
        refine hd.trans ?_
        rw [Int.modEq_iff_dvd]; exact ⟨1, by rw [hQdef]; push_cast; ring⟩
      rw [pow_mod_eq_pow_mod_of_modEq hL hB he', pow_mod_eq_pow_mod_of_modEq hL hB hd', r4]
      simp only [← hn_def] at *
      omega
  have hD : D = B + (B ^ (d + 1) % n : ℕ) - (B ^ (e + 1) % n : ℕ) := by
    simp only [D, mul_sub, n_mul_digit _ _ _ hn, hed]
    ring
  refine ⟨hD, ?_⟩
  have a1 := Nat.mod_lt (B ^ (d + 1)) hn
  have a2 := Nat.mod_lt (B ^ (e + 1)) hn
  set k : ℤ := ((B ^ (e + 1) / n % B : ℕ) : ℤ) - (B ^ (d + 1) / n % B : ℕ)
  have hlo : -(n : ℤ) < n * k := by
    change -(n : ℤ) < D; rw [hD]; omega
  have hhi : (n : ℤ) * k < 2 * n := by
    change D < 2 * (n : ℤ); rw [hD]; omega
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have k0 : 0 ≤ k := by
    by_contra h; push Not at h
    have : (n : ℤ) * k ≤ -n := by nlinarith
    omega
  have k1 : k ≤ 1 := by
    by_contra h; push Not at h
    have : 2 * (n : ℤ) ≤ n * k := by nlinarith
    omega
  change (n : ℤ) * k = 0 ∨ (n : ℤ) * k = n
  rcases (show k = 0 ∨ k = 1 by omega) with h | h <;> simp [h]

namespace RepetendTableClosed

/-- Powers `β ^ (6 x + r)` when `T = β^2 - β + 1` squares to zero (Table 11 of the source). -/
theorem pow_six_mul_add_of_sq_eq_zero {R : Type*} [CommRing R] (β : R)
    (hT : (β ^ 2 - β + 1) ^ 2 = 0) (x : ℕ) :
    β ^ (6 * x) = 1 - 2 * x * (β + 1) * (β ^ 2 - β + 1) ∧
    β ^ (6 * x + 1) = β - 2 * x * (2 * β - 1) * (β ^ 2 - β + 1) ∧
    β ^ (6 * x + 2) = β - 1 + (1 - 2 * x * (β - 2)) * (β ^ 2 - β + 1) ∧
    β ^ (6 * x + 3) = -1 + (β + 1) * (2 * x + 1) * (β ^ 2 - β + 1) ∧
    β ^ (6 * x + 4) = -β + (2 * β - 1) * (2 * x + 1) * (β ^ 2 - β + 1) ∧
    β ^ (6 * x + 5) = -β + 1 + (β - 3 + 2 * x * (β - 2)) * (β ^ 2 - β + 1) := by
  have h0 : β ^ (6 * x) = 1 - 2 * x * (β + 1) * (β ^ 2 - β + 1) := by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Nat.mul_succ, pow_add, ih]
      push_cast
      linear_combination (-(β + 1) ^ 2 * (2 * β ^ 3 * x - 2 * x - 1)) * hT
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [pow_add, h0]
  · linear_combination (-2 * (x : R)) * hT
  · linear_combination (-2 * (x : R) * (β + 2)) * hT
  · linear_combination (-2 * (x : R) * (β + 1) ^ 2) * hT
  · linear_combination (-2 * β ^ 3 * x - 4 * β ^ 2 * x - 2 * β * x + 2 * x + 1) * hT
  · linear_combination (-2 * β ^ 4 * x - 4 * β ^ 3 * x - 2 * β ^ 2 * x + 2 * β * x + β + 4 * x + 2)
      * hT

/-- The structure behind Table 11: for a base `b` of order `6 p^j` modulo `p^i` (`i ≥ 2j`),
`T = b^2 - b + 1` squares to zero modulo `p^i`, is killed by everything divisible by `p^j`, and
vanishes modulo `p^j`. -/
theorem six_mul_setup (p i j b : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1) (hj : 0 < j)
    (hij : 2 * j ≤ i) (hb : orderOf (b : ZMod (p ^ i)) = 6 * p ^ j) :
    let β : ZMod (p ^ i) := b
    let ψ := ZMod.castHom (pow_dvd_pow p (by omega : j ≤ i)) (ZMod (p ^ j))
    (β ^ 2 - β + 1) ^ 2 = 0 ∧ (∀ y, ψ y = 0 → (β ^ 2 - β + 1) * y = 0) ∧
      ψ (β ^ 2 - β + 1) = 0 ∧ IsUnit (6 : ZMod (p ^ j)) ∧ 1 ≤ b := by
  intro β ψ
  have hval := padicValNat_sq_sub_add_one_of_orderOf_eq p i j b hp hp6 hj hij hb
  have : Fact p.Prime := ⟨hp⟩
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · exfalso
      have hi : 0 < i := by omega
      have : Fact (1 < p ^ i) := ⟨Nat.one_lt_pow hi.ne' hp.one_lt⟩
      have := hp.pos
      simp at hb
      omega
    · exact h
  have hsq : b ≤ b ^ 2 := by nlinarith
  have hdvd : p ^ (i - j) ∣ b ^ 2 - b + 1 := by
    rw [← hval, Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
  obtain ⟨w, hw⟩ := hdvd
  have hT : β ^ 2 - β + 1 = ((p ^ (i - j) * w : ℕ) : ZMod (p ^ i)) := by
    rw [← hw, Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
  have hzero (m : ℕ) (hm : i ≤ m) : ((p ^ m : ℕ) : ZMod (p ^ i)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hm
  refine ⟨?_, ?_, ?_, ?_, hb1⟩
  · rw [hT, ← Nat.cast_pow, show (p ^ (i - j) * w) ^ 2 = p ^ (2 * (i - j)) * w ^ 2 by ring,
      Nat.cast_mul, hzero _ (by omega), zero_mul]
  · intro y hy
    have hy' : ((y.val : ℕ) : ZMod (p ^ j)) = 0 := by
      have : ψ y = ((y.val : ℕ) : ZMod (p ^ j)) := by
        rw [← map_natCast ψ, ZMod.natCast_zmod_val]
      rwa [← this]
    rw [ZMod.natCast_eq_zero_iff] at hy'
    obtain ⟨v, hv⟩ := hy'
    have hp0 : NeZero (p ^ i) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [hT, ← ZMod.natCast_zmod_val y, hv, ← Nat.cast_mul,
      show p ^ (i - j) * w * (p ^ j * v) = p ^ (i - j + j) * (w * v) by ring, Nat.cast_mul,
      hzero _ (by omega), zero_mul]
  · rw [hT, map_natCast, ZMod.natCast_eq_zero_iff]
    exact Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) _
  · rw [show (6 : ZMod (p ^ j)) = ((6 : ℕ) : ZMod (p ^ j)) by norm_num, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := hp.two_le
    interval_cases p <;> simp_all

end RepetendTableClosed

open RepetendTableClosed

set_option linter.unusedVariables false in
/-- **A power of $B$ equal to $B - 1$ modulo $p^i$.** Let $p$ be a prime with $p \equiv 1 \pmod 6$,
let $i$ and $j$ be natural numbers with $j \ge 1$ and $i \ge 2j$, put $n = p^i$ and $Q = p^j$, and
let $B < n$ be a natural number whose multiplicative order modulo $n$ is $6Q$. Let $z < 6Q$ be a
natural number with $z \equiv 2 \pmod 6$ such that $zB \equiv 1 \pmod Q$ or
$z \equiv 1 - B \pmod Q$. Then $B^z \bmod n = B - 1$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 9 (`integers-2025-A26-lem-9`). -/
theorem pow_mod_eq_sub_one_of_orderOf_eq (p i j B z : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hj : 0 < j)
    (hij : 2 * j ≤ i) (hBn : B < p ^ i) (hB : orderOf (B : ZMod (p ^ i)) = 6 * p ^ j)
    (hzL : z < 6 * p ^ j) (hz6 : z ≡ 2 [MOD 6])
    (hzQ : z * B ≡ 1 [MOD p ^ j] ∨ (z : ℤ) ≡ 1 - B [ZMOD p ^ j]) :
    B ^ z % p ^ i = B - 1 := by
  obtain ⟨hT2, hann, hψT, h6, hB1⟩ := six_mul_setup p i j B hp hp6 hj hij hB
  set β : ZMod (p ^ i) := (B : ZMod (p ^ i))
  set ψ := ZMod.castHom (pow_dvd_pow p (by omega : j ≤ i)) (ZMod (p ^ j))
  have hψβ : ψ β = (B : ZMod (p ^ j)) := map_natCast ψ B
  rw [map_add, map_sub, map_pow, hψβ, map_one] at hψT
  have hz : z = 6 * (z / 6) + 2 := by
    have := Nat.mod_add_div z 6
    unfold Nat.ModEq at hz6
    omega
  set x := z / 6
  -- The congruence on `z` modulo `Q`, in the form `z = 1 - B`.
  have hzQ' : (z : ZMod (p ^ j)) = 1 - B := by
    rcases hzQ with h | h
    · have h' : (z : ZMod (p ^ j)) * B = 1 := by
        have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
        push_cast at this; exact this
      linear_combination (1 - (B : ZMod (p ^ j))) * h' + (z : ZMod (p ^ j)) * hψT
    · have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
      push_cast at this
      exact this
  have hrow := (pow_six_mul_add_of_sq_eq_zero β hT2 x).2.2.1
  have hkill : (β ^ 2 - β + 1) * (1 - 2 * x * (β - 2)) = 0 := by
    apply hann
    apply h6.mul_left_cancel
    simp only [mul_zero, map_sub, map_one, map_mul, map_natCast, hψβ, map_ofNat]
    have hz' : (z : ZMod (p ^ j)) = 6 * x + 2 := by
      conv_lhs => rw [hz]
      push_cast; ring
    linear_combination (2 * ((B : ZMod (p ^ j)) - 2)) * hz' +
      (-2 * ((B : ZMod (p ^ j)) - 2)) * hzQ' + 2 * hψT
  have hfinal : ((B ^ z : ℕ) : ZMod (p ^ i)) = ((B - 1 : ℕ) : ZMod (p ^ i)) := by
    rw [Nat.cast_pow, Nat.cast_sub hB1, hz, hrow]
    push_cast
    linear_combination hkill
  exact mod_eq_of_cast_eq hfinal (by omega)

namespace RepetendTableClosed

/-- Lemma 11 of the source, case `sf = 1`. -/
theorem pow_eq_pow_add_one_shapeA {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (β : R)
    (hT2 : (β ^ 2 - β + 1) ^ 2 = 0) (hann : ∀ y, ψ y = 0 → (β ^ 2 - β + 1) * y = 0)
    (hψT : ψ β ^ 2 - ψ β + 1 = 0) (h6 : IsUnit (6 : S)) (y k d : ℕ)
    (hk : y * k % 6 = 1) (hd : y * d % 6 = 2) (hkQ : (k : S) = ψ β * d) :
    β ^ (y * k) = β ^ (y * d) + 1 := by
  have ek : y * k = 6 * (y * k / 6) + 1 := by have := Nat.mod_add_div (y * k) 6; omega
  have ed : y * d = 6 * (y * d / 6) + 2 := by have := Nat.mod_add_div (y * d) 6; omega
  set X := y * k / 6
  set X' := y * d / 6
  have hkill : (β ^ 2 - β + 1) * (-2 * X * (2 * β - 1) - 1 + 2 * X' * (β - 2)) = 0 := by
    apply hann
    apply h6.mul_left_cancel
    have h1 : (6 * X : S) = y * k - 1 := by
      have := congrArg (fun m : ℕ => (m : S)) ek; push_cast at this; linear_combination -this
    have h2 : (6 * X' : S) = y * d - 2 := by
      have := congrArg (fun m : ℕ => (m : S)) ed; push_cast at this; linear_combination -this
    simp only [mul_zero, map_sub, map_add, map_one, map_mul, map_natCast, map_neg, map_ofNat]
    linear_combination (-2 * (2 * ψ β - 1)) * h1 + (2 * (ψ β - 2)) * h2 +
      (-2 * (y : S) * (2 * ψ β - 1)) * hkQ + (-4 * (d : S) * y) * hψT
  rw [ek, ed, (pow_six_mul_add_of_sq_eq_zero β hT2 X).2.1,
    (pow_six_mul_add_of_sq_eq_zero β hT2 X').2.2.1]
  linear_combination hkill

/-- Lemma 11 of the source, case `sf = -1`. -/
theorem pow_eq_pow_add_one_shapeB {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (β : R)
    (hT2 : (β ^ 2 - β + 1) ^ 2 = 0) (hann : ∀ y, ψ y = 0 → (β ^ 2 - β + 1) * y = 0)
    (hψT : ψ β ^ 2 - ψ β + 1 = 0) (h6 : IsUnit (6 : S)) (y k d : ℕ)
    (hk : y * k % 6 = 5) (hd : y * d % 6 = 4) (hkQ : (k : S) = ψ β ^ 5 * d) :
    β ^ (y * k) = β ^ (y * d) + 1 := by
  have ek : y * k = 6 * (y * k / 6) + 5 := by have := Nat.mod_add_div (y * k) 6; omega
  have ed : y * d = 6 * (y * d / 6) + 4 := by have := Nat.mod_add_div (y * d) 6; omega
  set X := y * k / 6
  set X' := y * d / 6
  have hkill : (β ^ 2 - β + 1) * (β - 3 + 2 * X * (β - 2) - (2 * β - 1) * (2 * X' + 1)) = 0 := by
    apply hann
    apply h6.mul_left_cancel
    have h1 : (6 * X : S) = y * k - 5 := by
      have := congrArg (fun m : ℕ => (m : S)) ek; push_cast at this; linear_combination -this
    have h2 : (6 * X' : S) = y * d - 4 := by
      have := congrArg (fun m : ℕ => (m : S)) ed; push_cast at this; linear_combination -this
    simp only [mul_zero, map_sub, map_add, map_one, map_mul, map_natCast, map_ofNat]
    linear_combination (2 * (ψ β - 2)) * h1 + (-2 * (2 * ψ β - 1)) * h2 +
      (2 * (y : S) * (ψ β - 2)) * hkQ +
      (2 * (d : S) * y * (ψ β ^ 4 - ψ β ^ 3 - 2 * ψ β ^ 2 - ψ β + 1)) * hψT
  rw [ek, ed, (pow_six_mul_add_of_sq_eq_zero β hT2 X).2.2.2.2.2,
    (pow_six_mul_add_of_sq_eq_zero β hT2 X').2.2.2.2.1]
  linear_combination hkill

end RepetendTableClosed

open RepetendTableClosed

set_option linter.unusedVariables false in
/-- **Powers of $b^y \bmod p^i$ that differ by one.** Let $p$ be a prime with $p \equiv 1 \pmod 6$,
let $i$ and $j$ be natural numbers with $j \ge 1$ and $i \ge 2j$, put $n = p^i$ and $Q = p^j$, and
let $b$ be a natural number whose multiplicative order modulo $n$ is $6Q$. Let $f \in \{1, -1\}$,
let $y$ be a natural number with $y \equiv s \pmod 6$ for some $s \in \{1, -1\}$, and put $e = 1$
if $sf = 1$ and $e = 5$ if $sf = -1$. Let $d$ be a natural number with $d \equiv 2f \pmod 6$, and
let $k < 6Q$ be a natural number with $k \equiv f \pmod 6$ and $k \equiv b^e d \pmod Q$. Then, with
$B = b^y \bmod n$, we have $B^k \bmod n = (B^d \bmod n) + 1$.

Here $b^5$ stands for $b^{-1}$ modulo $Q$, as $b^6 \equiv 1 \pmod Q$, so $b^e$ is $b^{sf}$ modulo
$Q$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 11 (`integers-2025-A26-lem-11`). -/
theorem pow_mod_eq_pow_mod_add_one_of_crt (p i j b y d k : ℕ) (f : ℤ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hj : 0 < j) (hij : 2 * j ≤ i) (hb : orderOf (b : ZMod (p ^ i)) = 6 * p ^ j)
    (hf : f = 1 ∨ f = -1) (hy : y % 6 = 1 ∨ y % 6 = 5) (hd : (d : ℤ) ≡ 2 * f [ZMOD 6])
    (hk : k < 6 * p ^ j) (hk6 : (k : ℤ) ≡ f [ZMOD 6])
    (hkQ : k ≡ b ^ (if (y % 6 = 1 ↔ f = 1) then 1 else 5) * d [MOD p ^ j]) :
    (b ^ y % p ^ i) ^ k % p ^ i = (b ^ y % p ^ i) ^ d % p ^ i + 1 := by
  obtain ⟨hT2, hann, hψT, h6, hb1⟩ := six_mul_setup p i j b hp hp6 hj hij hb
  set β : ZMod (p ^ i) := (b : ZMod (p ^ i))
  set ψ := ZMod.castHom (pow_dvd_pow p (by omega : j ≤ i)) (ZMod (p ^ j))
  have hψβ : ψ β = (b : ZMod (p ^ j)) := map_natCast ψ b
  rw [map_add, map_sub, map_pow, map_one] at hψT
  have hi : 0 < i := by omega
  have hn1 : 1 < p ^ i := Nat.one_lt_pow hi.ne' hp.one_lt
  have : Fact (1 < p ^ i) := ⟨hn1⟩
  have hβu : IsUnit β :=
    (orderOf_pos_iff.mp (by rw [hb]; exact Nat.mul_pos (by norm_num) (pow_pos hp.pos _))).isUnit
  have hcast (m : ℕ) : (((b ^ y % p ^ i) ^ m : ℕ) : ZMod (p ^ i)) = β ^ (y * m) := by
    rw [Nat.cast_pow, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul]
  have hkQ' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hkQ
  push_cast at hkQ'
  rw [← hψβ] at hkQ'
  unfold Int.ModEq at hd hk6
  -- The key identity `β ^ (y k) = β ^ (y d) + 1` in `ZMod (p ^ i)`.
  have key : β ^ (y * k) = β ^ (y * d) + 1 := by
    rcases hf with rfl | rfl <;> rcases hy with hy | hy
    · have hk' : k % 6 = 1 := by omega
      have hd' : d % 6 = 2 := by omega
      rw [show (if (y % 6 = 1 ↔ (1 : ℤ) = 1) then 1 else 5) = 1 by simp [hy]] at hkQ'
      refine pow_eq_pow_add_one_shapeA ψ β hT2 hann hψT h6 y k d ?_ ?_ (by rw [hkQ', pow_one])
      · rw [Nat.mul_mod, hy, hk']
      · rw [Nat.mul_mod, hy, hd']
    · have hk' : k % 6 = 1 := by omega
      have hd' : d % 6 = 2 := by omega
      rw [show (if (y % 6 = 1 ↔ (1 : ℤ) = 1) then 1 else 5) = 5 by simp [hy]] at hkQ'
      refine pow_eq_pow_add_one_shapeB ψ β hT2 hann hψT h6 y k d ?_ ?_ hkQ'
      · rw [Nat.mul_mod, hy, hk']
      · rw [Nat.mul_mod, hy, hd']
    · have hk' : k % 6 = 5 := by omega
      have hd' : d % 6 = 4 := by omega
      rw [show (if (y % 6 = 1 ↔ (-1 : ℤ) = 1) then 1 else 5) = 5 by simp [hy]] at hkQ'
      refine pow_eq_pow_add_one_shapeB ψ β hT2 hann hψT h6 y k d ?_ ?_ (by simpa using hkQ')
      · rw [Nat.mul_mod, hy, hk']
      · rw [Nat.mul_mod, hy, hd']
    · have hk' : k % 6 = 5 := by omega
      have hd' : d % 6 = 4 := by omega
      rw [show (if (y % 6 = 1 ↔ (-1 : ℤ) = 1) then 1 else 5) = 1 by simp [hy]] at hkQ'
      refine pow_eq_pow_add_one_shapeA ψ β hT2 hann hψT h6 y k d ?_ ?_ (by simpa using hkQ')
      · rw [Nat.mul_mod, hy, hk']
      · rw [Nat.mul_mod, hy, hd']
  -- Size: the right-hand side cannot wrap around.
  set u := (b ^ y % p ^ i) ^ d % p ^ i
  have hu : u < p ^ i := Nat.mod_lt _ (by omega)
  have hcu : ((u : ℕ) : ZMod (p ^ i)) = β ^ (y * d) := by rw [ZMod.natCast_mod, hcast]
  have hne : u + 1 ≠ p ^ i := by
    intro h
    have : β ^ (y * k) = 0 := by
      rw [key, ← hcu, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]
    exact (hβu.pow _).ne_zero this
  apply mod_eq_of_cast_eq _ (by omega)
  rw [hcast, key, Nat.cast_add, hcu, Nat.cast_one]

namespace RepetendTableClosed

/-- If `c^6 = 1` then `c^k = c^(k % 6)`. -/
theorem pow_eq_pow_mod_six {M : Type*} [Monoid M] (c : M) (h6 : c ^ 6 = 1) (k : ℕ) :
    c ^ k = c ^ (k % 6) := by
  conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul, h6, one_pow, one_mul]

/-- Modulo `p^j` with `p ≡ 1 (mod 6)`, the polynomial `x^2 - x + 1` has only the roots `b` and
`1 - b`. -/
theorem eq_or_eq_one_sub_of_sq_sub_add_one {p j : ℕ} (hp : p.Prime) (hp6 : p % 6 = 1)
    (hj : 0 < j) {b c : ZMod (p ^ j)} (hb : b ^ 2 - b + 1 = 0) (hc : c ^ 2 - c + 1 = 0) :
    c = b ∨ c = 1 - b := by
  set φ := ZMod.castHom (dvd_pow_self p hj.ne') (ZMod p)
  have hprod : (c - b) * (c - (1 - b)) = 0 := by linear_combination hc - hb
  by_cases hφ : φ (c - b) = 0
  · by_cases h2 : φ (c - (1 - b)) = 0
    · exfalso
      have e : (3 : ZMod (p ^ j)) = 4 * (b ^ 2 - b + 1) - ((c - (1 - b)) - (c - b)) ^ 2 := by
        ring
      have h3 : φ 3 = 0 := by
        rw [e, hb, map_sub, map_mul, map_pow, map_sub, h2, hφ]
        simp
      simp only [map_ofNat] at h3
      exact natCast_ne_zero_of_lt (p := p) (m := 3) (by decide)
        (by have := hp.two_le; omega) (by exact_mod_cast h3)
    · left
      exact sub_eq_zero.mp
        (eq_zero_of_mul_eq_zero_left' hp hj (by rw [mul_comm]; exact hprod) h2)
  · right
    exact sub_eq_zero.mp (eq_zero_of_mul_eq_zero_left' hp hj hprod hφ)

/-- A power of a unit residue is a nonzero residue. -/
theorem pow_mod_pos_of_orderOf {N c : ℕ} [Fact (1 < N)] (hc : orderOf (c : ZMod N) ≠ 0)
    (m : ℕ) : 0 < c ^ m % N := by
  have hu : IsUnit ((c : ZMod N) ^ m) :=
    (IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp hc)).pow m
  rw [Nat.pos_iff_ne_zero]
  intro h
  apply hu.ne_zero
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_zero]

/-- A natural number congruent to `1` modulo `N`, lying in `[2, 2N)`, is `N + 1`. -/
theorem eq_add_one_of_mod_eq_one {S N : ℕ} (hS : S % N = 1) (h2 : 2 ≤ S) (hlt : S < 2 * N) :
    S = N + 1 := by
  have h1 : N ≤ S := by
    by_contra h
    push Not at h
    rw [Nat.mod_eq_of_lt h] at hS
    omega
  have hsub : S - N < N := by omega
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt hsub] at hS
  omega

end RepetendTableClosed

open RepetendTableClosed

set_option linter.unusedVariables false in
/-- **Class C matched columns of repetend tables.** Let $p$ be a prime with $p \equiv 1 \pmod 6$,
let $j \ge 1$ and $i \ge 2j$, and put $n = p^i$, $Q = p^j$ and $L = 6Q$. Let $b$ be a natural
number of multiplicative order $L$ modulo $n$, and let $d, e < L$ be natural numbers with
$d \equiv b^2 \pmod Q$, $e \equiv b^4 \pmod Q$ and $d \equiv e \equiv 4 \pmod 6$. Let the rows be
the integers $c$ with $1 \le c < n$, $\gcd(c, n) = 1$ and multiplicative order $L$ modulo $n$, and
let column $s$ be the multiset of the digits $\lfloor c^{s+1}/n \rfloor \bmod c$ over these rows.
Then columns $d$ and $e$ are equal.

Theorem 6 of the source also says when the digit difference between these columns is $0$; that
clause is not stated here.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 6 (`integers-2025-A26-thm-6`). -/
theorem repetend_columns_eq_of_crt_sq (p i j b d e : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hj : 0 < j)
    (hij : 2 * j ≤ i) (hb : orderOf (b : ZMod (p ^ i)) = 6 * p ^ j) (hdL : d < 6 * p ^ j)
    (heL : e < 6 * p ^ j) (hdQ : d ≡ b ^ 2 [MOD p ^ j]) (heQ : e ≡ b ^ 4 [MOD p ^ j])
    (hd6 : d ≡ 4 [MOD 6]) (he6 : e ≡ 4 [MOD 6]) :
    let n := p ^ i
    let B := (Finset.Ico 1 n).filter fun c => Nat.Coprime c n ∧ orderOf (c : ZMod n) = 6 * p ^ j
    (B.val.map fun c => c ^ (d + 1) / n % c) = B.val.map fun c => c ^ (e + 1) / n % c := by
  intro n B
  have hn_def : n = p ^ i := rfl
  have memB : ∀ c, c ∈ B ↔ (1 ≤ c ∧ c < p ^ i) ∧ Nat.Coprime c (p ^ i) ∧
      orderOf (c : ZMod (p ^ i)) = 6 * p ^ j := fun c => by
    simp only [B, n, Finset.mem_filter, Finset.mem_Ico]
  set Q := p ^ j with hQ
  set N := p ^ i with hN
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  have hQpos : 0 < Q := pow_pos hp.pos _
  have hQ1 : 1 < Q := Nat.one_lt_pow hj.ne' (by omega)
  have hNpos : 0 < N := pow_pos hp.pos _
  have hQN : Q ∣ N := pow_dvd_pow p (by omega)
  have hN1 : 1 < N := Nat.one_lt_pow (by omega) (by omega)
  have : Fact (1 < N) := ⟨hN1⟩
  have hd6' : d % 6 = 4 := hd6
  have he6' : e % 6 = 4 := he6
  have hco : Nat.Coprime 6 Q := by
    refine Nat.Coprime.pow_right _ ?_
    refine (hp.coprime_iff_not_dvd.mpr fun h => ?_).symm
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have castQ : ∀ x : ℕ, ((x % N : ℕ) : ZMod Q) = (x : ZMod Q) := fun x =>
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd hQN (Nat.mod_modEq x N))
  -- every base of order `6Q` is a root of `x^2 - x + 1` modulo `Q`
  have rel : ∀ c : ℕ, orderOf (c : ZMod N) = 6 * Q →
      (c : ZMod Q) ^ 2 - (c : ZMod Q) + 1 = 0 := by
    intro c hc
    obtain ⟨-, -, hψ, -, -⟩ := six_mul_setup p i j c hp hp6 hj hij hc
    simp only [map_add, map_sub, map_pow, map_natCast, map_one] at hψ
    exact hψ
  have six : ∀ c : ℕ, orderOf (c : ZMod N) = 6 * Q → (c : ZMod Q) ^ 6 = 1 := by
    intro c hc
    linear_combination ((c : ZMod Q) ^ 4 + (c : ZMod Q) ^ 3 - (c : ZMod Q) - 1) * rel c hc
  have hbQ := rel b hb
  have hb6 := six b hb
  have hdb : (d : ZMod Q) = (b : ZMod Q) ^ 2 := by
    rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hdQ
  have heb : (e : ZMod Q) = (b : ZMod Q) ^ 4 := by
    rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr heQ
  -- Lemma 11 with `k = d + 1`: the case `d ≡ c^2 (mod Q)`
  have rowA : ∀ a : ℕ, a < N → orderOf (a : ZMod N) = 6 * Q →
      (d : ZMod Q) = (a : ZMod Q) ^ 2 → a ^ (d + 1) % N = a ^ d % N + 1 := by
    intro a ha hao hda
    have h := pow_mod_eq_pow_mod_add_one_of_crt p i j a 1 d (d + 1) (-1) hp hp6 hj hij hao
      (Or.inr rfl) (Or.inl rfl) (by unfold Int.ModEq; omega) (by omega)
      (by unfold Int.ModEq; push_cast; omega) ?_
    · have ha' : a % p ^ i = a := Nat.mod_eq_of_lt ha
      rw [hN]
      simpa [ha'] using h
    · have hif : (if (1 % 6 = 1 ↔ (-1 : ℤ) = 1) then 1 else 5) = 5 := by decide
      rw [hif, ← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [hda]
      linear_combination (-((a : ZMod Q) ^ 5 + (a : ZMod Q) ^ 4 - (a : ZMod Q) ^ 2 -
        (a : ZMod Q) - 1)) * rel a hao
  -- the case `d ≡ c^4 (mod Q)`, through the inverse `c^(6Q-1)`
  have rowB : ∀ c : ℕ, 1 ≤ c → c < N → orderOf (c : ZMod N) = 6 * Q →
      (d : ZMod Q) = (c : ZMod Q) ^ 4 → c ^ (d + 1) % N + c = N + 1 := by
    intro c hc1 hcN hco6 hdc
    set a := c ^ (6 * Q - 1) % N with ha_def
    have haN : a < N := Nat.mod_lt _ hNpos
    have hacast : (a : ZMod N) = (c : ZMod N) ^ (6 * Q - 1) := by
      rw [ha_def, ZMod.natCast_mod, Nat.cast_pow]
    have hao : orderOf (a : ZMod N) = 6 * Q := by
      rw [hacast, Nat.Coprime.orderOf_pow, hco6]
      rw [hco6]
      exact (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right _)
    have haQ : (a : ZMod Q) = (c : ZMod Q) ^ 5 := by
      rw [ha_def, castQ, Nat.cast_pow, pow_eq_pow_mod_six _ (six c hco6)]
      congr 1
      omega
    have hA := rowA a haN hao (by
      rw [haQ, hdc]
      linear_combination (-(c : ZMod Q) ^ 4) * six c hco6)
    have hAc : (a : ZMod N) ^ (d + 1) = (a : ZMod N) ^ d + 1 := by
      have := congrArg (fun x : ℕ => (x : ZMod N)) hA
      simpa [Nat.cast_pow, Nat.cast_add, ZMod.natCast_mod] using this
    have hinv : (a : ZMod N) * (c : ZMod N) = 1 := by
      rw [hacast, ← pow_succ, Nat.sub_add_cancel (by omega), ← hco6, pow_orderOf_eq_one]
    have hsum : (c : ZMod N) ^ (d + 1) + (c : ZMod N) = 1 := by
      have e1 : ((a : ZMod N) * (c : ZMod N)) ^ (d + 1) = 1 := by rw [hinv, one_pow]
      have e2 : ((a : ZMod N) * (c : ZMod N)) ^ d = 1 := by rw [hinv, one_pow]
      rw [mul_pow, hAc] at e1
      rw [mul_pow] at e2
      linear_combination e1 - (c : ZMod N) * e2
    have hpos := pow_mod_pos_of_orderOf (N := N) (c := c) (by rw [hco6]; positivity) (d + 1)
    have hmod : (c ^ (d + 1) % N + c) % N = 1 := by
      have : ((c ^ (d + 1) % N + c : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
        push_cast [ZMod.natCast_mod]
        exact hsum
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hN1] at this
      exact this
    exact eq_add_one_of_mod_eq_one hmod (by omega)
      (by have := Nat.mod_lt (c ^ (d + 1)) hNpos; omega)
  -- the row permutation
  let kf : ℕ → ℕ := fun c => (Nat.chineseRemainder hco 5 (c ^ 5 * d) : ℕ)
  have kf6 : ∀ c, kf c % 6 = 5 := fun c => (Nat.chineseRemainder hco 5 (c ^ 5 * d)).2.1
  have kfQ : ∀ c, kf c ≡ c ^ 5 * d [MOD Q] := fun c =>
    (Nat.chineseRemainder hco 5 (c ^ 5 * d)).2.2
  have kfL : ∀ c, kf c < 6 * Q := fun c =>
    Nat.chineseRemainder_lt_mul hco _ _ (by norm_num) hQpos.ne'
  have kfQ' : ∀ c, (kf c : ZMod Q) = (c : ZMod Q) ^ 5 * (b : ZMod Q) ^ 2 := by
    intro c
    rw [← hdb, ← Nat.cast_pow, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (kfQ c)
  have kfcop : ∀ c : ℕ, orderOf (c : ZMod N) = 6 * Q → Nat.Coprime (6 * Q) (kf c) := by
    intro c hc
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · change Nat.gcd 6 (kf c) = 1
      rw [Nat.gcd_rec, kf6]
      norm_num
    · have hu : IsUnit ((kf c : ℕ) : ZMod Q) := by
        rw [kfQ']
        exact ((IsUnit.of_pow_eq_one (six c hc) (by norm_num)).pow 5).mul
          ((IsUnit.of_pow_eq_one hb6 (by norm_num)).pow 2)
      exact ((ZMod.isUnit_iff_coprime _ _).mp hu).symm
  let σ : ℕ → ℕ := fun c => c ^ kf c % N
  have σcast : ∀ c, ((σ c : ℕ) : ZMod N) = (c : ZMod N) ^ kf c := fun c => by
    simp only [σ, ZMod.natCast_mod, Nat.cast_pow]
  have σQ : ∀ c : ℕ, orderOf (c : ZMod N) = 6 * Q → ((σ c : ℕ) : ZMod Q) = (c : ZMod Q) ^ 5 := by
    intro c hc
    simp only [σ]
    rw [castQ, Nat.cast_pow, pow_eq_pow_mod_six _ (six c hc), kf6]
  have hmaps : ∀ c ∈ B, σ c ∈ B := by
    intro c hc
    obtain ⟨-, -, hco6⟩ := (memB c).mp hc
    rw [memB]
    refine ⟨⟨?_, Nat.mod_lt _ hNpos⟩, ?_, ?_⟩
    · exact pow_mod_pos_of_orderOf (by rw [hco6]; positivity) _
    · refine (ZMod.isUnit_iff_coprime _ _).mp ?_
      rw [σcast]
      exact (IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp (by rw [hco6]; positivity))).pow _
    · rw [σcast, Nat.Coprime.orderOf_pow, hco6]
      rw [hco6]
      exact kfcop c hco6
  have hinj : Set.InjOn σ B := by
    intro c1 hc1 c2 hc2 h12
    obtain ⟨⟨-, hc1N⟩, -, ho1⟩ := (memB c1).mp hc1
    obtain ⟨⟨-, hc2N⟩, -, ho2⟩ := (memB c2).mp hc2
    have hQeq : (c1 : ZMod Q) = (c2 : ZMod Q) := by
      have h5 : (c1 : ZMod Q) ^ 5 = (c2 : ZMod Q) ^ 5 := by
        rw [← σQ c1 ho1, ← σQ c2 ho2]
        exact congrArg _ h12
      have e1 : (c1 : ZMod Q) = ((c1 : ZMod Q) ^ 5) ^ 5 := by
        rw [← pow_mul, pow_eq_pow_mod_six _ (six c1 ho1)]; simp
      have e2 : (c2 : ZMod Q) = ((c2 : ZMod Q) ^ 5) ^ 5 := by
        rw [← pow_mul, pow_eq_pow_mod_six _ (six c2 ho2)]; simp
      rw [e1, e2, h5]
    have hk : kf c1 = kf c2 := by
      have hmod : kf c2 ≡ c1 ^ 5 * d [MOD Q] := by
        refine (kfQ c2).trans ?_
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [hQeq]
      have := Nat.chineseRemainder_modEq_unique hco (z := kf c2)
        (show kf c2 ≡ 5 [MOD 6] from kf6 c2) hmod
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt (kfL c2), Nat.mod_eq_of_lt (kfL c1)] at this
      exact this.symm
    have hpow : (c1 : ZMod N) ^ kf c1 = (c2 : ZMod N) ^ kf c1 := by
      rw [← σcast, hk, ← σcast, h12]
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((kfcop c1 ho1).symm)
      (by omega : 1 < 6 * Q)
    have inv : ∀ x : ZMod N, orderOf x = 6 * Q → x = (x ^ kf c1) ^ m := by
      intro x hx
      rw [← pow_mul, ← pow_mod_orderOf, hx, hm, pow_one]
    have hZ : (c1 : ZMod N) = (c2 : ZMod N) := by
      rw [inv _ ho1, inv _ ho2, hpow]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc1N, Nat.mod_eq_of_lt hc2N] at hZ
    exact hZ
  have himg : B.image σ = B := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact hmaps c hc
    · rw [Finset.card_image_of_injOn hinj]
  -- the digit identity on each row
  have key : ∀ c ∈ B, (σ c) ^ (e + 1) / n % (σ c) = c ^ (d + 1) / n % c := by
    intro c hc
    obtain ⟨⟨hc1, hcN⟩, -, hco6⟩ := (memB c).mp hc
    set k := kf c with hk_def
    -- Lemma 11: `σ c = c^d mod N + 1`
    have h11 : σ c = c ^ d % N + 1 := by
      have h := pow_mod_eq_pow_mod_add_one_of_crt p i j c 1 d k (-1) hp hp6 hj hij hco6
        (Or.inr rfl) (Or.inl rfl) (by unfold Int.ModEq; omega) (kfL c)
        (by have := kf6 c; unfold Int.ModEq; omega) ?_
      · have hc' : c % p ^ i = c := Nat.mod_eq_of_lt hcN
        rw [hN]
        simpa [hc'] using h
      · have hif : (if (1 % 6 = 1 ↔ (-1 : ℤ) = 1) then 1 else 5) = 5 := by decide
        rw [hif]
        exact kfQ c
    -- Lemma 9: `(σ c)^e mod N = c - 1`
    have h9 : (σ c) ^ e % N = c - 1 := by
      simp only [σ]
      rw [← Nat.pow_mod, ← pow_mul,
        pow_mod_eq_pow_mod_of_modEq (by omega) hco6 (Nat.mod_modEq (k * e) (6 * Q)).symm]
      refine pow_mod_eq_sub_one_of_orderOf_eq p i j c (k * e % (6 * Q)) hp hp6 hj hij hcN hco6
        (Nat.mod_lt _ (by omega)) ?_ (Or.inl ?_)
      · unfold Nat.ModEq
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 6 Q), Nat.mul_mod, kf6, he6']
      · refine ((Nat.ModEq.of_dvd (dvd_mul_left Q 6) (Nat.mod_modEq (k * e) (6 * Q))).mul_right
          c).trans ?_
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [hk_def, kfQ', heb]
        linear_combination ((b : ZMod Q) ^ 6) * six c hco6 + hb6
    have hY := pow_mod_pos_of_orderOf (N := N) (c := c) (by rw [hco6]; positivity) d
    have hYl := Nat.mod_lt (c ^ d) hNpos
    have hX := Nat.mod_lt ((σ c) ^ (e + 1)) hNpos
    have hW := Nat.mod_lt (c ^ (d + 1)) hNpos
    have dE := n_mul_digit (σ c) e N hNpos
    have dD := n_mul_digit c d N hNpos
    rw [h9, h11] at dE
    rw [h11]
    rw [h11] at hX
    have hcast : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by push_cast [Nat.cast_sub hc1]; ring
    rw [hcast] at dE
    -- the two cases `c ≡ b` and `c ≡ 1 - b (mod Q)`
    have hR : ∃ R : ℤ, -(N : ℤ) < R ∧ R < N ∧
        (N : ℤ) * (((c ^ d % N + 1) ^ (e + 1) / N % (c ^ d % N + 1) : ℕ) : ℤ) -
          (N : ℤ) * ((c ^ (d + 1) / N % c : ℕ) : ℤ) = R := by
      rcases eq_or_eq_one_sub_of_sq_sub_add_one hp hp6 hj hbQ (rel c hco6) with hcb | hcb
      · have hA := rowA c hcN hco6 (by rw [hdb, hcb])
        refine ⟨(c : ℤ) - (((c ^ d % N + 1) ^ (e + 1) % N : ℕ) : ℤ), by omega, by omega, ?_⟩
        rw [dE, dD, hA]
        push_cast
        ring
      · have hBc := rowB c hc1 hcN hco6 (by
          have hb' : (b : ZMod Q) = 1 - (c : ZMod Q) := by rw [hcb]; ring
          rw [hdb, hb']
          linear_combination (-(c : ZMod Q) ^ 2 - (c : ZMod Q) + 1) * rel c hco6)
        refine ⟨(N : ℤ) - ((c ^ d % N : ℕ) : ℤ) - (((c ^ d % N + 1) ^ (e + 1) % N : ℕ) : ℤ),
          by omega, by omega, ?_⟩
        rw [dE, dD]
        have : ((c ^ (d + 1) % N : ℕ) : ℤ) = (N : ℤ) + 1 - c := by
          have := congrArg (Nat.cast : ℕ → ℤ) hBc
          simp only [Nat.cast_add, Nat.cast_one] at this
          linarith
        rw [this]
        push_cast
        ring
    obtain ⟨R, hR1, hR2, hR3⟩ := hR
    have hnN : n = N := rfl
    rw [hnN]
    generalize ((c ^ d % N + 1) ^ (e + 1) / N % (c ^ d % N + 1)) = A at hR3 ⊢
    generalize (c ^ (d + 1) / N % c) = D at hR3 ⊢
    have hNz : (0 : ℤ) < N := by exact_mod_cast hNpos
    have h1 : (N : ℤ) * ((A : ℤ) - D) = R := by rw [mul_sub]; exact hR3
    have h0 : (A : ℤ) - D = 0 := by
      rcases lt_trichotomy ((A : ℤ) - D) 0 with h | h | h
      · have h' : (A : ℤ) - D ≤ -1 := by omega
        have := mul_le_mul_of_nonneg_left h' hNz.le
        linarith
      · exact h
      · have h' : (1 : ℤ) ≤ A - D := by omega
        have := mul_le_mul_of_nonneg_left h' hNz.le
        linarith
    omega
  calc (B.val.map fun c => c ^ (d + 1) / n % c)
      = B.val.map (fun c => (σ c) ^ (e + 1) / n % (σ c)) :=
        Multiset.map_congr rfl (fun c hc => (key c hc).symm)
    _ = (B.val.map σ).map (fun c => c ^ (e + 1) / n % c) := by
        rw [Multiset.map_map]; rfl
    _ = (B.image σ).val.map (fun c => c ^ (e + 1) / n % c) := by
        rw [Finset.image_val_of_injOn hinj]
    _ = B.val.map fun c => c ^ (e + 1) / n % c := by rw [himg]

namespace RepetendTableClosed

/-- Reading off a power residue from a congruence. -/
theorem pow_mod_eq_of_cast {c k m n : ℕ} (h : (c : ZMod n) ^ k = (m : ZMod n)) (hm : m < n) :
    c ^ k % n = m :=
  mod_eq_of_cast_eq (by rw [Nat.cast_pow]; exact h) hm

/-- The small bases of order `L` modulo `n > 1` are in bijection with the units of order `L`. -/
theorem card_small_bases_eq_card_units (n L : ℕ) [NeZero n] (hn : 1 < n) :
    ((Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L).card =
      (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = L).card := by
  have : Fact (1 < n) := ⟨hn⟩
  refine Finset.card_bij (fun b hb => ZMod.unitOfCoprime b (Finset.mem_filter.mp hb).2.1)
    ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    exact (Finset.mem_filter.mp hb).2.2
  · intro a ha b hb hab
    have h := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) hab
    simp only [ZMod.coe_unitOfCoprime] at h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_Ico.mp
      (Finset.mem_filter.mp ha).1).2, Nat.mod_eq_of_lt (Finset.mem_Ico.mp
      (Finset.mem_filter.mp hb).1).2] at h
    exact h
  · intro u hu
    have hL := (Finset.mem_filter.mp hu).2
    refine ⟨(u : ZMod n).val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u,
        by rw [ZMod.natCast_zmod_val, orderOf_units]; exact hL⟩
      rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]
      exact u.ne_zero
    · ext
      simp [ZMod.coe_unitOfCoprime]

/-- Column `0` of a repetend table is all zeros, while its last column has no zero. -/
theorem col_zero_ne_col_last (n L : ℕ) (hL : 2 ≤ L)
    (hB : ((Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L).Nonempty) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    (B.val.map fun b => b ^ (0 + 1) / n % b) ≠ B.val.map fun b => b ^ (L - 1 + 1) / n % b := by
  intro B h
  obtain ⟨b, hb⟩ := hB
  obtain ⟨hbI, hcop, hord⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb1, hbn⟩ := Finset.mem_Ico.mp hbI
  have hb2 : 2 ≤ b := by
    by_contra h2
    have : b = 1 := by omega
    subst this
    rw [Nat.cast_one, orderOf_one] at hord
    omega
  have hmem : b ^ (L - 1 + 1) / n % b ∈ B.val.map fun b => b ^ (0 + 1) / n % b := by
    rw [h]; exact Multiset.mem_map_of_mem _ hb
  obtain ⟨c, hc, hcd⟩ := Multiset.mem_map.mp hmem
  have hc' : c ∈ B := hc
  have hcn := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc').1).2
  rw [zero_add, pow_one, Nat.div_eq_of_lt hcn, Nat.zero_mod] at hcd
  have := repetend_last_digit_ne_zero n b (by omega) hb2 hcop
  rw [hord] at this
  exact this hcd.symm

end RepetendTableClosed

open RepetendTableClosed

/-- **Repetend tables of length at most $2$ have no matched columns.** Let $n$ and $L \le 2$ be
natural numbers, let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and
multiplicative order $L$ modulo $n$, and let column $j$ be the multiset of the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. If there is at least one row, then for all
distinct $i, j < L$ columns $i$ and $j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 26 (`integers-2025-A26-lem-26`). -/
theorem repetend_columns_ne_of_le_two (n L : ℕ) (hL : L ≤ 2) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    B.Nonempty → ∀ i < L, ∀ j < L, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hB i hi j hj hij
  have hL2 : L = 2 := by omega
  subst hL2
  have h := col_zero_ne_col_last n 2 le_rfl hB
  rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact Ne.symm h

/-- **Repetend tables with one or three rows have no matched columns.** For natural numbers $n$
and $L$, let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative
order $L$ modulo $n$, and let column $j$ be the multiset of the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. If there are exactly one or exactly three
rows, then for all distinct $i, j < L$ columns $i$ and $j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 27 (`integers-2025-A26-lem-27`). -/
theorem repetend_columns_ne_of_card_eq_one_or_three (n L : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    (B.card = 1 ∨ B.card = 3) → ∀ i < L, ∀ j < L, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hcard i hi j hj hij
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hn : 1 < n := by
    obtain ⟨b, hb⟩ := hne
    by_contra h
    have := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    omega
  have : NeZero n := ⟨by omega⟩
  have hdvd := totient_dvd_card_orderOf_eq L n
  rw [← card_small_bases_eq_card_units n L hn] at hdvd
  have hodd : Odd B.card := by rcases hcard with h | h <;> rw [h] <;> decide
  have hL : L ≤ 2 := by
    by_contra h
    have hev := Nat.totient_even (by omega : 2 < L)
    have := Odd.of_dvd_nat hodd hdvd
    exact (Nat.not_even_iff_odd.mpr this) hev
  exact repetend_columns_ne_of_le_two n L hL hne i hi j hj hij

namespace RepetendTableClosed

/-- The repetend digit formula with the two residues named. -/
theorem n_mul_digit_of {c s n a a' : ℕ} (hn : 0 < n) (ha : c ^ s % n = a)
    (ha' : c ^ (s + 1) % n = a') :
    (n : ℤ) * ((c ^ (s + 1) / n % c : ℕ) : ℤ) = (c : ℤ) * a - a' := by
  rw [n_mul_digit c s n hn, ha, ha']

theorem two_mul_mul_ne_two (a m : ℤ) (ha : 2 ≤ a) (hm : 1 ≤ m) (h : 2 * (a * m) = 2) : False := by
  nlinarith

end RepetendTableClosed

open RepetendTableClosed

/-- **Two-row repetend tables of length $3$ have no matched columns.** For a natural number $n$,
let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $3$
modulo $n$, and let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$
over these rows. If there are exactly two rows, then for all distinct $i, j < 3$ columns $i$ and
$j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 30 (`integers-2025-A26-lem-30`). -/
theorem repetend_columns_ne_of_card_two_of_three (n : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 3
    B.card = 2 → ∀ i < 3, ∀ j < 3, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hcard i hi j hj hij
  obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨hbI, hcop1, hord1⟩ := Finset.mem_filter.mp hb1
  obtain ⟨h1b1, hb1n⟩ := Finset.mem_Ico.mp hbI
  have hn : 1 < n := by omega
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  set x : ZMod n := (b1 : ZMod n) with hx
  have hx3 : x ^ 3 = 1 := by rw [← hord1]; exact pow_orderOf_eq_one x
  have hxu : IsUnit x := IsUnit.of_pow_eq_one hx3 (by norm_num)
  set b2 := b1 ^ 2 % n with hb2
  have hb2c : (b2 : ZMod n) = x ^ 2 := by rw [hb2, ZMod.natCast_mod, Nat.cast_pow]
  have hb2n : b2 < n := Nat.mod_lt _ hn0
  have hord2 : orderOf (b2 : ZMod n) = 3 := by
    rw [hb2c, Nat.Coprime.orderOf_pow, hord1]
    rw [hord1]
    decide
  have hb2B : b2 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨pow_mod_pos_of_orderOf (by rw [hord1]; norm_num) 2, hb2n⟩,
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [hb2c]; exact hxu.pow 2), hord2⟩
  have hne12 : b1 ≠ b2 := by
    intro h
    have h' : x * 1 = x * x := by rw [mul_one, ← sq, ← hb2c, ← h]
    have hx1 : x = 1 := (hxu.mul_left_cancel h').symm
    rw [hx1, orderOf_one] at hord1
    omega
  -- residues of the powers
  have p0 : ∀ c : ℕ, c ^ 0 % n = 1 := fun c => by rw [pow_zero, Nat.mod_eq_of_lt hn]
  have p11 : b1 ^ 1 % n = b1 := by rw [pow_one, Nat.mod_eq_of_lt hb1n]
  have p13 : b1 ^ 3 % n = 1 := pow_mod_eq_of_cast (by rw [hx3, Nat.cast_one]) hn
  have p21 : b2 ^ 1 % n = b2 := by rw [pow_one, Nat.mod_eq_of_lt hb2n]
  have p22 : b2 ^ 2 % n = b1 := pow_mod_eq_of_cast (by
    rw [hb2c, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hx3, one_mul]) hb1n
  have p23 : b2 ^ 3 % n = 1 := pow_mod_eq_of_cast (by
    rw [hb2c, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hx3, one_pow, Nat.cast_one]) hn
  -- digits
  have r10 := n_mul_digit_of (c := b1) (s := 0) hn0 (p0 b1) p11
  have r20 := n_mul_digit_of (c := b2) (s := 0) hn0 (p0 b2) p21
  have r11 := n_mul_digit_of (c := b1) (s := 1) hn0 p11 hb2.symm
  have r21 := n_mul_digit_of (c := b2) (s := 1) hn0 p21 p22
  have r12 := n_mul_digit_of (c := b1) (s := 2) hn0 hb2.symm p13
  have r22 := n_mul_digit_of (c := b2) (s := 2) hn0 p22 p23
  let D : ℕ → ℤ := fun k => ((b2 ^ (k + 1) / n % b2 : ℕ) : ℤ) - (b1 ^ (k + 1) / n % b1 : ℕ)
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hD0 : D 0 = 0 := by
    apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, r10, r20, mul_zero]
    ring
  have hD2 : D 2 = 0 := by
    apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, r12, r22, mul_zero]
    ring
  have hD1 : D 1 ≠ 0 := by
    intro h
    have h' : (n : ℤ) * D 1 = 0 := by rw [h, mul_zero]
    simp only [D, mul_sub, r11, r21] at h'
    have hprod : ((b2 : ℤ) - b1) * (b2 + b1 + 1) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp hprod with h1 | h1
    · exact hne12 (by omega)
    · omega
  have hDne : ∀ i j, (B.val.map fun b => b ^ (i + 1) / n % b) =
      (B.val.map fun b => b ^ (j + 1) / n % b) → D i = D j ∨ D i = -D j := fun i j h =>
    (repetend_digit_diff_of_columns_eq n 3 b1 b2 i j hcard hb1 hb2B hne12 h).1
  have c02 := col_zero_ne_col_last n 3 (by norm_num) ⟨b1, hb1⟩
  interval_cases i <;> interval_cases j
  all_goals first
    | exact absurd rfl hij
    | exact c02
    | exact c02.symm
    | (intro h; rcases hDne _ _ h with e | e <;> simp only [hD0, hD2, neg_zero] at e <;>
        first | exact hD1 e | exact hD1 e.symm | exact hD1 (neg_eq_zero.mp e.symm))

/-- **Two-row repetend tables of length $4$ have no matched columns.** For a natural number $n$,
let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $4$
modulo $n$, and let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$
over these rows. If there are exactly two rows, then for all distinct $i, j < 4$ columns $i$ and
$j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 32 (`integers-2025-A26-lem-32`). -/
theorem repetend_columns_ne_of_card_two_of_four (n : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 4
    B.card = 2 → ∀ i < 4, ∀ j < 4, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hcard i hi j hj hij
  obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨hbI, hcop1, hord1⟩ := Finset.mem_filter.mp hb1
  obtain ⟨h1b1, hb1n⟩ := Finset.mem_Ico.mp hbI
  have hn : 1 < n := by omega
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  set x : ZMod n := (b1 : ZMod n) with hx
  have hx4 : x ^ 4 = 1 := by rw [← hord1]; exact pow_orderOf_eq_one x
  have hx2 : x ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hord1] at this
    norm_num at this
  have hxu : IsUnit x := IsUnit.of_pow_eq_one hx4 (by norm_num)
  have hb12 : 2 ≤ b1 := by
    by_contra h
    have h1 : x = 1 := by rw [hx, show b1 = 1 by omega, Nat.cast_one]
    exact hx2 (by rw [h1, one_pow])
  have h2ne : (2 : ZMod n) ≠ 0 := by
    have := natCast_ne_zero_of_lt (p := n) (m := 2) (by norm_num) (by omega)
    exact_mod_cast this
  -- the second row `n - b1`
  set c' := n - b1 with hc'
  have hc'c : (c' : ZMod n) = -x := by
    rw [hc', Nat.cast_sub hb1n.le, ZMod.natCast_self, zero_sub]
  have hordc : orderOf (c' : ZMod n) = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [hc'c, show (4 : ℕ) = 2 ^ (1 + 1) by norm_num]
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [pow_one, neg_sq]; exact hx2
    · rw [show 2 ^ (1 + 1) = 4 by norm_num, Even.neg_pow (by decide), hx4]
  have hc'B : c' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [hc'c]; exact hxu.neg), hordc⟩
  have hne : b1 ≠ c' := by
    intro h
    have h' : x * 2 = x * 0 := by
      have : x = -x := by rw [← hc'c, ← h]
      linear_combination this
    exact h2ne (hxu.mul_left_cancel h')
  -- `x^2 = -1`: otherwise `b1`, `b1^3` and `n - b1` are three rows
  have hsq : x ^ 2 = -1 := by
    by_contra hsq
    set b3 := b1 ^ 3 % n with hb3
    have hb3c : (b3 : ZMod n) = x ^ 3 := by rw [hb3, ZMod.natCast_mod, Nat.cast_pow]
    have hord3 : orderOf (b3 : ZMod n) = 4 := by
      rw [hb3c, Nat.Coprime.orderOf_pow, hord1]
      rw [hord1]
      decide
    have hb3B : b3 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨pow_mod_pos_of_orderOf (by rw [hord1]; norm_num) 3, Nat.mod_lt _ hn0⟩,
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [hb3c]; exact hxu.pow 3), hord3⟩
    have h13 : b1 ≠ b3 := by
      intro h
      have h' : x * 1 = x * x ^ 2 := by
        have : x = x ^ 3 := by rw [← hb3c, ← h]
        linear_combination this
      exact hx2 (hxu.mul_left_cancel h').symm
    have h3c : b3 ≠ c' := by
      intro h
      have h' : x * x ^ 2 = x * (-1) := by
        have : x ^ 3 = -x := by rw [← hb3c, ← hc'c, h]
        linear_combination this
      exact hsq (hxu.mul_left_cancel h')
    have hsub : ({b1, b3, c'} : Finset ℕ) ⊆ B := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hb1
      · exact hb3B
      · exact hc'B
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_eq_three.mpr ⟨b1, b3, c', h13, hne, h3c, rfl⟩] at h3
    omega
  -- residues of the powers
  have hcast1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub hn.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have p0 : ∀ c : ℕ, c ^ 0 % n = 1 := fun c => by rw [pow_zero, Nat.mod_eq_of_lt hn]
  have p11 : b1 ^ 1 % n = b1 := by rw [pow_one, Nat.mod_eq_of_lt hb1n]
  have p12 : b1 ^ 2 % n = n - 1 := pow_mod_eq_of_cast (by rw [hsq, hcast1]) (by omega)
  have p13 : b1 ^ 3 % n = c' := pow_mod_eq_of_cast (by
    rw [hc'c, pow_succ, hsq]; ring) (by omega)
  have p14 : b1 ^ 4 % n = 1 := pow_mod_eq_of_cast (by rw [hx4, Nat.cast_one]) hn
  have q1 : c' ^ 1 % n = c' := by rw [pow_one, Nat.mod_eq_of_lt (by omega)]
  have q2 : c' ^ 2 % n = n - 1 := pow_mod_eq_of_cast (by rw [hc'c, neg_sq, hsq, hcast1])
    (by omega)
  have q3 : c' ^ 3 % n = b1 := pow_mod_eq_of_cast (by
    rw [hc'c, pow_succ, neg_sq, hsq]; ring) hb1n
  have q4 : c' ^ 4 % n = 1 := pow_mod_eq_of_cast (by
    rw [hc'c, Even.neg_pow (by decide), hx4, Nat.cast_one]) hn
  have r10 := n_mul_digit_of (c := b1) (s := 0) hn0 (p0 b1) p11
  have r20 := n_mul_digit_of (c := c') (s := 0) hn0 (p0 c') q1
  have r11 := n_mul_digit_of (c := b1) (s := 1) hn0 p11 p12
  have r21 := n_mul_digit_of (c := c') (s := 1) hn0 q1 q2
  have r12 := n_mul_digit_of (c := b1) (s := 2) hn0 p12 p13
  have r22 := n_mul_digit_of (c := c') (s := 2) hn0 q2 q3
  have r13 := n_mul_digit_of (c := b1) (s := 3) hn0 p13 p14
  have r23 := n_mul_digit_of (c := c') (s := 3) hn0 q3 q4
  have hc'z : (c' : ℤ) = n - b1 := by rw [hc']; push_cast [hb1n.le]; ring
  have hn1z : ((n - 1 : ℕ) : ℤ) = n - 1 := by push_cast [hn.le]; ring
  rw [hn1z] at r11 r21 r12 r22
  let D : ℕ → ℤ := fun k => ((c' ^ (k + 1) / n % c' : ℕ) : ℤ) - (b1 ^ (k + 1) / n % b1 : ℕ)
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hD0 : D 0 = 0 := by
    apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, r10, r20, mul_zero]
    ring
  have hD3 : D 3 = 0 := by
    apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, r13, r23, mul_zero]
    ring
  have hD1 : D 1 = n - 2 * b1 := by
    apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, r11, r21]
    rw [hc'z]
    ring
  have hD2 : D 2 = n - 2 * b1 := by
    apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, r12, r22]
    rw [hc'z]
    ring
  have hD12 : (n : ℤ) - 2 * b1 ≠ 0 := by
    intro h
    have hn2 : n = 2 * b1 := by omega
    rw [hn2] at hcop1
    have := Nat.Coprime.eq_one_of_dvd hcop1 (dvd_mul_left b1 2)
    omega
  have h28 := fun i j (h : (B.val.map fun b => b ^ (i + 1) / n % b) =
      (B.val.map fun b => b ^ (j + 1) / n % b)) =>
    repetend_digit_diff_of_columns_eq n 4 b1 c' i j hcard hb1 hc'B hne h
  have hDne : ∀ i j, (B.val.map fun b => b ^ (i + 1) / n % b) =
      (B.val.map fun b => b ^ (j + 1) / n % b) → D i = D j ∨ D i = -D j := fun i j h =>
    (h28 i j h).1
  -- columns 1 and 2 have different sums
  have hBeq : B = {b1, c'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hb1
      · exact hc'B
    · rw [hcard, Finset.card_pair hne]
  have c12 : (B.val.map fun b => b ^ (1 + 1) / n % b) ≠
      B.val.map fun b => b ^ (2 + 1) / n % b := by
    intro h
    have hS := congrArg Multiset.sum h
    rw [hBeq, Finset.insert_val_of_notMem (by simpa using hne), Multiset.map_cons,
      Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons] at hS
    simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.sum_singleton] at hS
    have hSz := congrArg (fun m : ℕ => (n : ℤ) * (m : ℤ)) hS
    simp only [Nat.cast_add, mul_add] at hSz
    rw [r11, r21, r12, r22, hc'z] at hSz
    have key : 2 * ((b1 : ℤ) * ((n : ℤ) - b1)) = 2 := by linear_combination (-1 : ℤ) * hSz
    exact two_mul_mul_ne_two b1 ((n : ℤ) - b1) (by exact_mod_cast hb12) (by omega) key
  have c03 := col_zero_ne_col_last n 4 (by norm_num) ⟨b1, hb1⟩
  interval_cases i <;> interval_cases j
  all_goals first
    | exact absurd rfl hij
    | exact c03
    | exact c03.symm
    | exact c12
    | exact c12.symm
    | (intro h; rcases hDne _ _ h with e | e <;> simp only [hD0, hD1, hD2, hD3] at e <;> omega)

namespace RepetendTableClosed

theorem emod_eq_of_eq_add_mul {a r n q : ℤ} (h : a = r + n * q) (h0 : 0 ≤ r) (hr : r < n) :
    a % n = r := by
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 hr]

/-- If `n = t p^k` (`t ∈ {1, 2}`, `p ≡ 1 (mod 6)`) and `b` has order `6` modulo `n`, then `n`
divides `b^3 + 1` and `b^2 - (b - 1 + H)`, where `H ∈ {0, ±p^k}` is the shift of Lemma 35. -/
theorem order_six_core (p k t b₁ : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1) (hk : 0 < k)
    (ht : t = 1 ∨ t = 2) (hb₁ : b₁ < t * p ^ k) (hb : orderOf (b₁ : ZMod (t * p ^ k)) = 6)
    (H : ℤ)
    (hH : H = if t = 1 then (0 : ℤ) else
      if b₁ < p ^ k then ((p ^ k : ℕ) : ℤ) else -((p ^ k : ℕ) : ℤ)) :
    ((t * p ^ k : ℕ) : ℤ) ∣ (b₁ : ℤ) ^ 3 + 1 ∧
      ((t * p ^ k : ℕ) : ℤ) ∣ (b₁ : ℤ) ^ 2 - (b₁ - 1 + H) ∧
      0 ≤ (b₁ : ℤ) - 1 + H ∧ (b₁ : ℤ) - 1 + H < ((t * p ^ k : ℕ) : ℤ) ∧ 2 ≤ b₁ := by
  set P := p ^ k with hP
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  have hP7 : 7 ≤ P := le_trans hp7 (Nat.le_self_pow hk.ne' p)
  have hPodd : Odd P := (hp.eq_two_or_odd'.resolve_left (by omega)).pow
  have hn0 : 0 < t * P := by rcases ht with rfl | rfl <;> omega
  have : NeZero (t * P) := ⟨hn0.ne'⟩
  have hn1 : 1 < t * P := by rcases ht with rfl | rfl <;> omega
  have : Fact (1 < t * P) := ⟨hn1⟩
  set x : ZMod (t * P) := (b₁ : ZMod (t * P)) with hx
  obtain ⟨hx6, hmin⟩ := (orderOf_eq_iff (by decide : 0 < 6)).mp hb
  have hx3 : x ^ 3 ≠ 1 := hmin 3 (by decide) (by decide)
  have hx2 : x ^ 2 ≠ 1 := hmin 2 (by decide) (by decide)
  have hcop : Nat.Coprime b₁ (t * P) :=
    (ZMod.isUnit_iff_coprime _ _).mp (IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp
      (by rw [hb]; norm_num)))
  have hcopP : Nat.Coprime b₁ P := Nat.Coprime.coprime_dvd_right (dvd_mul_left P t) hcop
  have hb2 : 2 ≤ b₁ := by
    by_contra h
    rcases (by omega : b₁ = 0 ∨ b₁ = 1) with h0 | h1
    · rw [h0, Nat.coprime_zero_left] at hcop; omega
    · exact hx2 (by rw [hx, h1, Nat.cast_one, one_pow])
  -- `t` divides `b^d - 1` for every `d`
  have htd : ∀ d : ℕ, (t : ℤ) ∣ (b₁ : ℤ) ^ d - 1 := by
    intro d
    rcases ht with rfl | rfl
    · simp
    · have hodd : Odd b₁ :=
        Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 P) hcop)
      obtain ⟨m, hm⟩ := hodd.pow (n := d)
      refine ⟨m, ?_⟩
      push_cast
      rw [← Nat.cast_pow, hm]
      push_cast
      ring
  have hcoP : IsCoprime (t : ℤ) (P : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    rcases ht with rfl | rfl
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.mpr hPodd
  have lift : ∀ d : ℕ, (P : ℤ) ∣ (b₁ : ℤ) ^ d - 1 → x ^ d = 1 := by
    intro d hd
    have h := hcoP.mul_dvd (htd d) hd
    rw [← sub_eq_zero, hx]
    have : ((((b₁ : ℤ) ^ d - 1 : ℤ)) : ZMod (t * P)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h
    push_cast at this
    exact this
  -- the image modulo `P` has order `6`
  set y : ZMod P := (b₁ : ZMod P) with hy
  have hdown : ∀ d : ℕ, y ^ d = 1 → (P : ℤ) ∣ (b₁ : ℤ) ^ d - 1 := by
    intro d h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hy, h, sub_self]
  have hy6 : y ^ 6 = 1 := by
    have h : ((t * P : ℕ) : ℤ) ∣ (b₁ : ℤ) ^ 6 - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← hx, hx6, sub_self]
    have h' : (P : ℤ) ∣ (b₁ : ℤ) ^ 6 - 1 := dvd_trans ⟨t, by push_cast; ring⟩ h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h'
    push_cast at this
    exact sub_eq_zero.mp this
  have hyo : orderOf y = 6 := by
    have hd := orderOf_dvd_of_pow_eq_one hy6
    have hmem : orderOf y ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
    have : Nat.divisors 6 = {1, 2, 3, 6} := by decide
    rw [this] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact absurd (lift 3 (hdown 3 (by rw [orderOf_eq_one_iff.mp h, one_pow]))) hx3
    · exact absurd (lift 2 (hdown 2 (by rw [← h]; exact pow_orderOf_eq_one y))) hx2
    · exact absurd (lift 3 (hdown 3 (by rw [← h]; exact pow_orderOf_eq_one y))) hx3
    · exact h
  obtain ⟨hy2, hy3⟩ := orderOf_eq_six_rel hp hp6 hk y hyo
  have hPA : (P : ℤ) ∣ (b₁ : ℤ) ^ 2 - b₁ + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hy, hy2]; ring
  have hPB : (P : ℤ) ∣ (b₁ : ℤ) ^ 3 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hy, hy3]; ring
  have hcast : ((t * P : ℕ) : ℤ) = (t : ℤ) * P := by push_cast; ring
  rw [hcast]
  rcases ht with rfl | rfl
  · simp only [ite_true] at hH
    subst hH
    refine ⟨by rw [Nat.cast_one, one_mul]; exact hPB,
      by rw [Nat.cast_one, one_mul]; convert hPA using 1; ring, by omega, ?_, hb2⟩
    push_cast; omega
  · have hodd : Odd b₁ :=
      Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 P) hcop)
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨q, hq⟩ := hPodd
    have h2B : (2 : ℤ) ∣ (b₁ : ℤ) ^ 3 + 1 := ⟨4 * m ^ 3 + 6 * m ^ 2 + 3 * m + 1, by
      rw [hm]; push_cast; ring⟩
    have hco2 : IsCoprime (2 : ℤ) (P : ℤ) := by
      have := hcoP; simpa using this
    simp only [show ((2 : ℕ) : ℤ) = 2 by norm_num, show (2 : ℕ) = 1 ↔ False by decide,
      ↓reduceIte] at hH ⊢
    by_cases hlt : b₁ < P
    · simp only [hlt, ↓reduceIte] at hH
      subst hH
      refine ⟨hco2.mul_dvd h2B hPB, hco2.mul_dvd ⟨2 * m ^ 2 + m - q, ?_⟩ ?_, by omega, by omega,
        hb2⟩
      · rw [hm, hq]; push_cast; ring
      · have := hPA.sub (dvd_refl (P : ℤ)); convert this using 1; ring
    · simp only [hlt, ↓reduceIte] at hH
      subst hH
      have hne : b₁ ≠ P := by
        intro h; rw [h] at hcopP; exact absurd ((Nat.coprime_self _).mp hcopP) (by omega)
      refine ⟨hco2.mul_dvd h2B hPB, hco2.mul_dvd ⟨2 * m ^ 2 + m + q + 1, ?_⟩ ?_, by omega,
        by omega, hb2⟩
      · rw [hm, hq]; push_cast; ring
      · have := hPA.add (dvd_refl (P : ℤ)); convert this using 1; ring

end RepetendTableClosed

open RepetendTableClosed

/-- **Powers of a base of order $6$ modulo $tp^k$.** Let $p$ be a prime with $p \equiv 1 \pmod 6$,
let $k \ge 1$ and $t \in \{1, 2\}$ be natural numbers, and put $n = tp^k$. Let $b_1 < n$ be a
natural number whose multiplicative order modulo $n$ is $6$, write $b_m = b_1^m \bmod n$, and put
$H = 0$ if $t = 1$, $H = p^k$ if $t = 2$ and $b_1 < p^k$, and $H = -p^k$ if $t = 2$ and
$b_1 \ge p^k$. Then $b_2 = b_1 - 1 + H$, $b_3 = n - 1$, $b_4 = n - b_1$ and
$b_5 = n - b_1 + 1 - H$, and there is an integer $u$ with $b_1^2 = un + b_1 - 1 + H$,
$b_2^2 = un - b_1 + (H + 2b_1 - 1)H$ and $b_1 b_2 = un - 1 + (b_1 + 1)H$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 35 (`integers-2025-A26-lem-35`). -/
theorem pow_mod_eqs_of_orderOf_eq_six (p k t b₁ : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hk : 0 < k) (ht : t = 1 ∨ t = 2) (hb₁ : b₁ < t * p ^ k)
    (hb : orderOf (b₁ : ZMod (t * p ^ k)) = 6) :
    let n := t * p ^ k
    let H : ℤ := if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ)
    let c : ℕ → ℤ := fun j => ((b₁ ^ j % n : ℕ) : ℤ)
    ∃ u : ℤ, c 2 = b₁ - 1 + H ∧ c 3 = n - 1 ∧ c 4 = n - b₁ ∧ c 5 = n - b₁ + 1 - H ∧
      (b₁ : ℤ) ^ 2 = u * n + b₁ - 1 + H ∧ c 2 ^ 2 = u * n - b₁ + (H + 2 * b₁ - 1) * H ∧
      b₁ * c 2 = u * n - 1 + (b₁ + 1) * H := by
  intro n H c
  obtain ⟨hB, hA, h0, hlt, hb2⟩ := order_six_core p k t b₁ hp hp6 hk ht hb₁ hb H rfl
  have hc : ∀ j, c j = (b₁ : ℤ) ^ j % (n : ℤ) := fun j => by simp only [c]; push_cast; rfl
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hB
  have hnpos : (0 : ℤ) < n := by omega
  have hb1n : (b₁ : ℤ) < n := by exact_mod_cast hb₁
  have c2 : c 2 = b₁ - 1 + H := by
    rw [hc]; exact emod_eq_of_eq_add_mul (q := u) (by linear_combination hu) h0 hlt
  have c3 : c 3 = n - 1 := by
    rw [hc]; exact emod_eq_of_eq_add_mul (q := v - 1) (by linear_combination hv) (by omega)
      (by omega)
  have c4 : c 4 = n - b₁ := by
    rw [hc]; exact emod_eq_of_eq_add_mul (q := b₁ * v - 1) (by linear_combination (b₁ : ℤ) * hv)
      (by omega) (by omega)
  have : Fact (1 < n) := ⟨by omega⟩
  have c2pos : 0 < c 2 := by
    have : 0 < b₁ ^ 2 % n := pow_mod_pos_of_orderOf (N := n) (c := b₁)
      (by change orderOf (b₁ : ZMod (t * p ^ k)) ≠ 0; rw [hb]; norm_num) 2
    simp only [c]; exact_mod_cast this
  have c5 : c 5 = n - b₁ + 1 - H := by
    rw [hc]
    refine emod_eq_of_eq_add_mul (q := (n * u + (b₁ - 1 + H)) * v - u - 1) ?_ (by omega)
      (by omega)
    linear_combination ((b₁ : ℤ) ^ 2) * hv + ((n : ℤ) * v - 1) * hu
  refine ⟨u, c2, c3, c4, c5, by linear_combination hu, ?_, ?_⟩
  · rw [c2]; linear_combination hu
  · rw [c2]; linear_combination hu

namespace RepetendTableClosed

/-- Powers of `b^5 mod n` for a base `b` of order `6`. -/
theorem pow_five_pow_mod {n b : ℕ} (hb : orderOf (b : ZMod n) = 6) (j : ℕ) :
    (b ^ 5 % n) ^ j % n = b ^ (5 * j % 6) % n := by
  rw [← Nat.pow_mod, ← pow_mul]
  exact pow_mod_eq_pow_mod_of_modEq (by norm_num) hb (Nat.mod_modEq _ _).symm

end RepetendTableClosed

open RepetendTableClosed

/-- **Digit differences between the rows $b_1$ and $b_1^5$ of the order-$6$ table.** Let
$p \equiv 1 \pmod 6$ be prime, $k \ge 1$, $t \in \{1, 2\}$ and $n = t p^k$, and let $b_1 < n$
have multiplicative order $6$ modulo $n$. Put $H = 0$ if $t = 1$, $H = p^k$ if $t = 2$ and
$b_1 < p^k$, and $H = -p^k$ if $t = 2$ and $b_1 \ge p^k$. Let $b_5 = b_1^5 \bmod n$ and, for
$i \ge 0$, $D_i = r_i(b_5) - r_i(b_1)$, where $r_i(c) = \lfloor c^{i+1}/n \rfloor \bmod c$. Then
$D_0 = D_5 = 0$, $D_2 = n - b_1 - (b_1^2 \bmod n) = 1 - 2 b_1 + n - H$,
$n D_1 = (n - H) D_2$, $D_3 = D_2$ and $n D_4 = H D_2$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 36 (`integers-2025-A26-lem-36`). -/
theorem repetend_digit_diffs_of_orderOf_eq_six (p k t b₁ : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) (hb₁ : b₁ < t * p ^ k)
    (hb : orderOf (b₁ : ZMod (t * p ^ k)) = 6) :
    let n := t * p ^ k
    let H : ℤ := if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ)
    let b₅ := b₁ ^ 5 % n
    let D : ℕ → ℤ := fun i => ((b₅ ^ (i + 1) / n % b₅ : ℕ) : ℤ) - (b₁ ^ (i + 1) / n % b₁ : ℕ)
    D 0 = 0 ∧ D 5 = 0 ∧ D 2 = n - b₁ - (b₁ ^ 2 % n : ℕ) ∧ D 2 = 1 - 2 * b₁ + n - H ∧
      n * D 1 = (n - H) * D 2 ∧ D 3 = D 2 ∧ n * D 4 = H * D 2 := by
  intro n H b₅ D
  obtain ⟨u, c2, c3, c4, c5, -, -, -⟩ :=
    pow_mod_eqs_of_orderOf_eq_six p k t b₁ hp hp6 hk ht hb₁ hb
  obtain ⟨-, -, -, -, hb2⟩ := order_six_core p k t b₁ hp hp6 hk ht hb₁ hb H rfl
  have c2' : ((b₁ ^ 2 % n : ℕ) : ℤ) = b₁ - 1 + H := c2
  have c3' : ((b₁ ^ 3 % n : ℕ) : ℤ) = n - 1 := c3
  have c4' : ((b₁ ^ 4 % n : ℕ) : ℤ) = n - b₁ := c4
  have c5' : ((b₁ ^ 5 % n : ℕ) : ℤ) = n - b₁ + 1 - H := c5
  clear c2 c3 c4 c5
  have hn1 : 1 < n := by omega
  have hn0 : 0 < n := by omega
  have hbn : orderOf (b₁ : ZMod n) = 6 := hb
  have q : ∀ j, b₅ ^ j % n = b₁ ^ (5 * j % 6) % n := pow_five_pow_mod hbn
  have p0 : ∀ c : ℕ, c ^ 0 % n = 1 := fun c => by rw [pow_zero, Nat.mod_eq_of_lt hn1]
  have p1 : b₁ ^ 1 % n = b₁ := by rw [pow_one, Nat.mod_eq_of_lt hb₁]
  have p6 : b₁ ^ 6 % n = 1 := by
    rw [pow_mod_eq_pow_mod_of_modEq (by norm_num) hbn (show 6 ≡ 0 [MOD 6] by rfl), p0]
  have q1 : b₅ ^ 1 % n = b₁ ^ 5 % n := by rw [q]
  have q2 : b₅ ^ 2 % n = b₁ ^ 4 % n := by rw [q]
  have q3 : b₅ ^ 3 % n = b₁ ^ 3 % n := by rw [q]
  have q4 : b₅ ^ 4 % n = b₁ ^ 2 % n := by rw [q]
  have q5 : b₅ ^ 5 % n = b₁ := by rw [q]; exact p1
  have q6 : b₅ ^ 6 % n = 1 := by rw [q]; exact p0 b₁
  have hb5 : b₅ = b₁ ^ 5 % n := rfl
  have r10 := n_mul_digit_of (c := b₁) (s := 0) hn0 (p0 b₁) p1
  have r11 := n_mul_digit_of (c := b₁) (s := 1) hn0 p1 rfl
  have r12 := n_mul_digit_of (c := b₁) (s := 2) hn0 rfl rfl
  have r13 := n_mul_digit_of (c := b₁) (s := 3) hn0 rfl rfl
  have r14 := n_mul_digit_of (c := b₁) (s := 4) hn0 rfl rfl
  have r15 := n_mul_digit_of (c := b₁) (s := 5) hn0 rfl p6
  have s0 := n_mul_digit_of (c := b₅) (s := 0) hn0 (p0 b₅) q1
  have s1 := n_mul_digit_of (c := b₅) (s := 1) hn0 q1 q2
  have s2 := n_mul_digit_of (c := b₅) (s := 2) hn0 q2 q3
  have s3 := n_mul_digit_of (c := b₅) (s := 3) hn0 q3 q4
  have s4 := n_mul_digit_of (c := b₅) (s := 4) hn0 q4 q5
  have s5 := n_mul_digit_of (c := b₅) (s := 5) hn0 q5 q6
  simp only [c2', c3', c4', c5'] at r10 r11 r12 r13 r14 r15 s0 s1 s2 s3 s4 s5
  have hb5z : (b₅ : ℤ) = n - b₁ + 1 - H := by rw [hb5]; exact c5'
  simp only [hb5z] at s0 s1 s2 s3 s4 s5
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hD2 : D 2 = 1 - 2 * b₁ + n - H := by
    apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, s2, r12]
    ring
  refine ⟨?_, ?_, ?_, hD2, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, s0, r10, mul_zero]
    ring
  · apply mul_left_cancel₀ hnz
    simp only [D, mul_sub, s5, r15, mul_zero]
    ring
  · rw [hD2]
    rw [c2']
    ring
  · rw [hD2]
    simp only [D, mul_sub, s1, r11]
    ring
  · apply mul_left_cancel₀ hnz
    rw [hD2]
    simp only [D, mul_sub, s3, r13]
    ring
  · rw [hD2]
    simp only [D, mul_sub, s4, r14]
    ring

namespace RepetendTableClosed

/-- For `n = t p^k` with `p ≡ 1 (mod 6)` and `t ∈ {1, 2}`, the order-`6` table has exactly the two
rows `b₁` and `b₁^5 mod n`. -/
theorem order_six_rows (p k t : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1) (hk : 0 < k)
    (ht : t = 1 ∨ t = 2) :
    ∃ b₁, b₁ ∈ (Finset.Ico 1 (t * p ^ k)).filter
        (fun b => Nat.Coprime b (t * p ^ k) ∧ orderOf (b : ZMod (t * p ^ k)) = 6) ∧
      b₁ ^ 5 % (t * p ^ k) ∈ (Finset.Ico 1 (t * p ^ k)).filter
        (fun b => Nat.Coprime b (t * p ^ k) ∧ orderOf (b : ZMod (t * p ^ k)) = 6) ∧
      b₁ ≠ b₁ ^ 5 % (t * p ^ k) ∧
      ((Finset.Ico 1 (t * p ^ k)).filter
        (fun b => Nat.Coprime b (t * p ^ k) ∧ orderOf (b : ZMod (t * p ^ k)) = 6)).card = 2 := by
  set P := p ^ k with hP
  set n := t * P with hn
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  have hP7 : 7 ≤ P := le_trans hp7 (Nat.le_self_pow hk.ne' p)
  have hPodd : Odd P := (hp.eq_two_or_odd'.resolve_left (by omega)).pow
  have hn1 : 1 < n := by rcases ht with rfl | rfl <;> omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn1⟩
  have hcyc : IsCyclic (ZMod n)ˣ := by
    have h1 : IsCyclic (ZMod P)ˣ := ZMod.isCyclic_units_of_prime_pow p hp (by omega) k
    rcases ht with rfl | rfl
    · rw [hn, one_mul]; exact h1
    · exact (ZMod.isCyclic_units_two_mul_iff_of_odd P hPodd).mpr h1
  have hdvd : 6 ∣ Fintype.card (ZMod n)ˣ := by
    rw [ZMod.card_units_eq_totient]
    have hφ : Nat.totient n = Nat.totient P := by
      rcases ht with rfl | rfl
      · rw [hn, one_mul]
      · rw [hn, Nat.totient_mul (Nat.coprime_two_left.mpr hPodd)]
        simp
    rw [hφ, hP, Nat.totient_prime_pow hp hk]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (by omega)) _
  have hcount := IsCyclic.card_orderOf_eq_totient hdvd
  have h62 : Nat.totient 6 = 2 := by decide
  rw [h62] at hcount
  have hcard := card_small_bases_eq_card_units n 6 hn1
  rw [hcount] at hcard
  obtain ⟨b₁, hb1⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.Ico 1 n).filter
    (fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6)).card)
  obtain ⟨-, -, hord⟩ := Finset.mem_filter.mp hb1
  set x : ZMod n := (b₁ : ZMod n) with hx
  have hxu : IsUnit x := IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp (by rw [hord]; norm_num))
  have hb5c : ((b₁ ^ 5 % n : ℕ) : ZMod n) = x ^ 5 := by rw [ZMod.natCast_mod, Nat.cast_pow]
  have hord5 : orderOf ((b₁ ^ 5 % n : ℕ) : ZMod n) = 6 := by
    rw [hb5c, Nat.Coprime.orderOf_pow, hord]
    rw [hord]
    decide
  refine ⟨b₁, hb1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨pow_mod_pos_of_orderOf (by rw [hord]; norm_num) 5, Nat.mod_lt _ (by omega)⟩,
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [hb5c]; exact hxu.pow 5), hord5⟩, ?_, hcard⟩
  intro h
  have h' : x * 1 = x * x ^ 4 := by
    have : x = x ^ 5 := by rw [← hb5c, ← h]
    linear_combination this
  have h4 := orderOf_dvd_of_pow_eq_one (hxu.mul_left_cancel h').symm
  rw [hord] at h4
  norm_num at h4

theorem two_mul_lt_of_le_two_mul {a m : ℤ} (h : (a - 1) * (m - a) = 1) (ha : 2 ≤ a)
    (hm : 7 ≤ m) (ham : a < m) : False := by
  have h1 : 1 ≤ a - 1 := by omega
  have h2 : 1 ≤ m - a := by omega
  have : (a - 1) * (m - a) ≥ 1 * (m - a) := by
    exact mul_le_mul_of_nonneg_right h1 (by omega)
  have : (a - 1) * (m - a) ≥ (a - 1) * 1 := mul_le_mul_of_nonneg_left h2 (by omega)
  nlinarith

theorem two_sq_ne {b n : ℤ} (h : 2 * b ^ 2 = b * n + 2 * b - 2) (hb : 2 ≤ b) (hbn : 2 * b < n) :
    False := by
  nlinarith

/-- All fifteen pairs of columns of the order-`6` repetend table of `t p^k` differ
(Lemmas 37 to 40 of the source). -/
theorem order_six_cols_ne (p k t : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1) (hk : 0 < k)
    (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ i < 6, ∀ j < 6, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro n B
  obtain ⟨b₁, hb1, hb5, hne, hcard⟩ := order_six_rows p k t hp hp6 hk ht
  change b₁ ∈ B at hb1
  change b₁ ^ 5 % n ∈ B at hb5
  change B.card = 2 at hcard
  obtain ⟨hbI, -, hord⟩ := Finset.mem_filter.mp hb1
  obtain ⟨-, hb1n⟩ := Finset.mem_Ico.mp hbI
  set b₅ := b₁ ^ 5 % n with hb5def
  set P := p ^ k with hP
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  have hP7 : 7 ≤ P := le_trans hp7 (Nat.le_self_pow hk.ne' p)
  have hn7 : 7 ≤ n := by change 7 ≤ t * P; rcases ht with rfl | rfl <;> omega
  have hn0 : 0 < n := by omega
  have : Fact (1 < n) := ⟨by omega⟩
  let H : ℤ := if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ)
  let D : ℕ → ℤ := fun i => ((b₅ ^ (i + 1) / n % b₅ : ℕ) : ℤ) - (b₁ ^ (i + 1) / n % b₁ : ℕ)
  let R : ℕ → ℤ := fun i => ((b₁ ^ (i + 1) / n % b₁ : ℕ) : ℤ)
  have L36 : D 0 = 0 ∧ D 5 = 0 ∧ D 2 = n - b₁ - (b₁ ^ 2 % n : ℕ) ∧ D 2 = 1 - 2 * b₁ + n - H ∧
      n * D 1 = (n - H) * D 2 ∧ D 3 = D 2 ∧ n * D 4 = H * D 2 :=
    repetend_digit_diffs_of_orderOf_eq_six p k t b₁ hp hp6 hk ht hb1n hord
  obtain ⟨hD0, hD5, hD2a, -, nD1, hD3, nD4⟩ := L36
  obtain ⟨u, c2, c3, c4, c5, hsq, -, -⟩ := pow_mod_eqs_of_orderOf_eq_six p k t b₁ hp hp6 hk ht
    hb1n hord
  have c2' : ((b₁ ^ 2 % n : ℕ) : ℤ) = b₁ - 1 + H := c2
  have c3' : ((b₁ ^ 3 % n : ℕ) : ℤ) = n - 1 := c3
  have c4' : ((b₁ ^ 4 % n : ℕ) : ℤ) = n - b₁ := c4
  have c5' : ((b₁ ^ 5 % n : ℕ) : ℤ) = n - b₁ + 1 - H := c5
  have hsq' : (b₁ : ℤ) ^ 2 = u * n + b₁ - 1 + H := hsq
  clear c2 c3 c4 c5 hsq
  obtain ⟨-, -, -, -, hb2⟩ := order_six_core p k t b₁ hp hp6 hk ht hb1n hord H rfl
  -- facts about `H`
  have hHdef : H = if t = 1 then 0 else
      if b₁ < p ^ k then ((p ^ k : ℕ) : ℤ) else -((p ^ k : ℕ) : ℤ) := rfl
  clear_value H
  have hncast : (n : ℤ) = t * P := Nat.cast_mul t P
  have hHval : H = 0 ∨ (2 * (b₁ : ℤ) < n ∧ (n : ℤ) = 2 * H) ∨ (n : ℤ) = -2 * H := by
    rcases ht with rfl | rfl
    · left; simpa using hHdef
    · right
      by_cases hlt : b₁ < p ^ k
      · left
        simp only [hlt, ↓reduceIte, show (2 : ℕ) = 1 ↔ False by decide] at hHdef
        rw [← hP] at hlt hHdef
        push_cast at hncast
        constructor <;> omega
      · right
        simp only [hlt, ↓reduceIte, show (2 : ℕ) = 1 ↔ False by decide] at hHdef
        rw [← hP] at hHdef
        push_cast at hncast
        omega
  have hHle : 2 * H ≤ n ∧ -(n : ℤ) ≤ 2 * H := by
    rcases hHval with h | ⟨-, h⟩ | h <;> omega
  have hHpos : 0 < H → 2 * (b₁ : ℤ) < n := by
    intro hpos
    rcases hHval with h | ⟨h, -⟩ | h
    · omega
    · exact h
    · omega
  -- digits of the row `b₁`
  have p0 : b₁ ^ 0 % n = 1 := by rw [pow_zero, Nat.mod_eq_of_lt (by omega)]
  have p1 : b₁ ^ 1 % n = b₁ := by rw [pow_one, Nat.mod_eq_of_lt hb1n]
  have p6 : b₁ ^ 6 % n = 1 := by
    rw [pow_mod_eq_pow_mod_of_modEq (by norm_num) hord (show 6 ≡ 0 [MOD 6] by rfl), p0]
  have nR0 := n_mul_digit_of (c := b₁) (s := 0) hn0 p0 p1
  have nR1 := n_mul_digit_of (c := b₁) (s := 1) hn0 p1 rfl
  have nR2 := n_mul_digit_of (c := b₁) (s := 2) hn0 rfl rfl
  have nR3 := n_mul_digit_of (c := b₁) (s := 3) hn0 rfl rfl
  have nR4 := n_mul_digit_of (c := b₁) (s := 4) hn0 rfl rfl
  have nR5 := n_mul_digit_of (c := b₁) (s := 5) hn0 rfl p6
  simp only [c2', c3', c4', c5'] at nR1 nR2 nR3 nR4 nR5
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hD2ne : D 2 ≠ 0 := by
    intro h
    rw [hD2a] at h
    have h' : (b₁ ^ 2 % n : ℕ) + b₁ = n := by omega
    have hz := congrArg (fun m : ℕ => (m : ZMod n)) h'
    simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_self] at hz
    have hxu : IsUnit (b₁ : ZMod n) :=
      IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp (by rw [hord]; norm_num))
    have h1 : (b₁ : ZMod n) * ((b₁ : ZMod n) + 1) = (b₁ : ZMod n) * 0 := by
      linear_combination hz
    have h2 : (b₁ : ZMod n) ^ 2 = 1 := by
      have := hxu.mul_left_cancel h1
      have hm : (b₁ : ZMod n) = -1 := by linear_combination this
      rw [hm]; ring
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at this
    norm_num at this
  have hD1ne : D 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at nD1
    rcases mul_eq_zero.mp nD1.symm with h' | h'
    · omega
    · exact hD2ne h'
  have hD3ne : D 3 ≠ 0 := by rw [hD3]; exact hD2ne
  have hD4H : D 4 = 0 → H = 0 := by
    intro h
    rw [h, mul_zero] at nD4
    rcases mul_eq_zero.mp nD4.symm with h' | h'
    · exact h'
    · exact absurd h' hD2ne
  -- the two rows and Lemma 28
  have hB : B = {b₁, b₅} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hb1
      · exact hb5
    · rw [hcard, Finset.card_pair hne]
  have hsum : ∀ k, (((B.val.map fun b => b ^ (k + 1) / n % b).sum : ℕ) : ℤ) =
      R k + (R k + D k) := by
    intro k
    rw [hB, Finset.insert_val_of_notMem (by simpa using hne), Multiset.map_cons,
      Multiset.sum_cons]
    simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.sum_singleton, R, D]
    push_cast
    ring
  have h28 : ∀ i j, (B.val.map fun b => b ^ (i + 1) / n % b) =
      (B.val.map fun b => b ^ (j + 1) / n % b) →
      (D i = D j ∨ D i = -D j) ∧ R i + (R i + D i) = R j + (R j + D j) := by
    intro i j h
    obtain ⟨hD, hS⟩ := repetend_digit_diff_of_columns_eq n 6 b₁ b₅ i j hcard hb1 hb5 hne h
    refine ⟨hD, ?_⟩
    rw [← hsum, ← hsum]
    exact_mod_cast hS
  have c05 := col_zero_ne_col_last n 6 (by norm_num) ⟨b₁, hb1⟩
  have hR5 : 0 < (n : ℤ) * R 5 := by
    have h5 := pow_mod_pos_of_orderOf (N := n) (c := b₁) (by rw [hord]; norm_num) 5
    have h5' : (1 : ℤ) ≤ n - b₁ + 1 - H := by rw [← c5']; exact_mod_cast h5
    have hmul : (2 : ℤ) * 1 ≤ b₁ * (n - b₁ + 1 - H) :=
      mul_le_mul (by exact_mod_cast hb2) h5' (by norm_num) (by positivity)
    simp only [R]; rw [nR5, Nat.cast_one]; linarith
  have hR0 : R 0 = 0 := by
    apply mul_left_cancel₀ hnz; simp only [R]; rw [nR0]; push_cast; ring
  have eR1 : (n : ℤ) * R 1 = u * n := by
    simp only [R]; rw [nR1]; linear_combination hsq'
  have eR2 : (n : ℤ) * R 2 = u * n - n + (b₁ + 1) * H := by
    simp only [R]; rw [nR2]; linear_combination hsq'
  have eR3 : (n : ℤ) * R 3 = (b₁ - 1) * n := by
    simp only [R]; rw [nR3]; ring
  have eR4 : (n : ℤ) * R 4 = (b₁ - u - 1) * n := by
    simp only [R]; rw [nR4]; linear_combination (-1 : ℤ) * hsq'
  have eR5 : (n : ℤ) * R 5 = b₁ * n - u * n - (b₁ + 1) * H := by
    simp only [R]; rw [nR5]; push_cast; linear_combination (-1 : ℤ) * hsq'
  have hu31 : H = 0 → u ≠ b₁ - 1 := by
    intro hH hu
    exact two_mul_lt_of_le_two_mul (a := b₁) (m := n)
      (by linear_combination (-1 : ℤ) * hsq' - (n : ℤ) * hu - hH)
      (by exact_mod_cast hb2) (by exact_mod_cast hn7) (by exact_mod_cast hb1n)
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hn0
  clear_value D R
  -- the fifteen pairs
  have key : ∀ i j, i < j → j < 6 →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
    intro i j hij hj
    have hi : i < 6 := by omega
    interval_cases i <;> interval_cases j
    -- (0,1) (0,2) (0,3)
    · intro h; rcases (h28 0 1 h).1 with e | e <;> rw [hD0] at e
      · exact hD1ne e.symm
      · exact hD1ne (by linarith only [e])
    · intro h; rcases (h28 0 2 h).1 with e | e <;> rw [hD0] at e
      · exact hD2ne e.symm
      · exact hD2ne (by linarith only [e])
    · intro h; rcases (h28 0 3 h).1 with e | e <;> rw [hD0] at e
      · exact hD3ne e.symm
      · exact hD3ne (by linarith only [e])
    -- (0,4)
    · intro h
      obtain ⟨e, hS⟩ := h28 0 4 h
      have hD4 : D 4 = 0 := by rcases e with e | e <;> rw [hD0] at e <;> linarith only [e]
      have hH := hD4H hD4
      rw [hD0, hD4, hR0] at hS
      have h4 : (n : ℤ) * R 4 = 0 := by rw [show R 4 = 0 by linarith only [hS], mul_zero]
      rw [eR4] at h4
      rcases mul_eq_zero.mp h4 with h' | h'
      · exact hu31 hH (by linarith only [h'])
      · exact hnz h'
    -- (0,5)
    · exact c05
    -- (1,2)
    · intro h
      obtain ⟨e, hS⟩ := h28 1 2 h
      rcases e with e | e
      · have hH : H * D 2 = 0 := by linear_combination nD1 - (n : ℤ) * e
        rcases mul_eq_zero.mp hH with hH | hH
        · rw [e] at hS
          have : (n : ℤ) * R 1 = n * R 2 := by rw [show R 1 = R 2 by linarith only [hS]]
          rw [eR1, eR2, hH] at this
          exact hnz (by linear_combination this)
        · exact hD2ne hH
      · have : (2 * n - H) * D 2 = 0 := by linear_combination -nD1 + (n : ℤ) * e
        rcases mul_eq_zero.mp this with h' | h'
        · linarith only [h', hHle.1, hnpos]
        · exact hD2ne h'
    -- (1,3)
    · intro h
      obtain ⟨e, hS⟩ := h28 1 3 h
      rw [hD3] at e hS
      rcases e with e | e
      · have hH : H * D 2 = 0 := by linear_combination nD1 - (n : ℤ) * e
        rcases mul_eq_zero.mp hH with hH | hH
        · rw [e] at hS
          have : (n : ℤ) * R 1 = n * R 3 := by rw [show R 1 = R 3 by linarith only [hS]]
          rw [eR1, eR3] at this
          exact hu31 hH (mul_right_cancel₀ hnz this)
        · exact hD2ne hH
      · have : (2 * n - H) * D 2 = 0 := by linear_combination -nD1 + (n : ℤ) * e
        rcases mul_eq_zero.mp this with h' | h'
        · linarith only [h', hHle.1, hnpos]
        · exact hD2ne h'
    -- (1,4)
    · intro h
      obtain ⟨e, hS⟩ := h28 1 4 h
      rcases e with e | e
      · have h2 : (n - 2 * H) * D 2 = 0 := by linear_combination -nD1 + nD4 + (n : ℤ) * e
        rcases mul_eq_zero.mp h2 with h2 | h2
        · have hb : 2 * (b₁ : ℤ) < n := hHpos (by linarith only [h2, hnpos])
          rw [e] at hS
          have : (n : ℤ) * R 1 = n * R 4 := by rw [show R 1 = R 4 by linarith only [hS]]
          rw [eR1, eR4] at this
          have hu : 2 * u = b₁ - 1 := mul_right_cancel₀ hnz (by linear_combination this)
          exact two_sq_ne (b := b₁) (n := n)
            (by linear_combination 2 * hsq' + (n : ℤ) * hu - h2)
            (by exact_mod_cast hb2) hb
        · exact hD2ne h2
      · have h2 : (n : ℤ) * D 2 = 0 := by linear_combination -nD1 - nD4 + (n : ℤ) * e
        rcases mul_eq_zero.mp h2 with h2 | h2
        · exact hnz h2
        · exact hD2ne h2
    -- (1,5)
    · intro h; rcases (h28 1 5 h).1 with e | e <;> rw [hD5] at e
      · exact hD1ne e
      · exact hD1ne (by linarith only [e])
    -- (2,3)
    · intro h
      obtain ⟨-, hS⟩ := h28 2 3 h
      rw [hD3] at hS
      have : (n : ℤ) * R 2 = n * R 3 := by rw [show R 2 = R 3 by linarith only [hS]]
      rw [eR2, eR3] at this
      have h5 : (n : ℤ) * R 5 = 0 := by linear_combination eR5 - this
      linarith only [h5, hR5]
    -- (2,4)
    · intro h
      rcases (h28 2 4 h).1 with e | e
      · have h2 : (n - H) * D 2 = 0 := by linear_combination (n : ℤ) * e + nD4
        rcases mul_eq_zero.mp h2 with h2 | h2
        · linarith only [h2, hHle.1, hnpos]
        · exact hD2ne h2
      · have h2 : (n + H) * D 2 = 0 := by linear_combination (n : ℤ) * e - nD4
        rcases mul_eq_zero.mp h2 with h2 | h2
        · linarith only [h2, hHle.2, hnpos]
        · exact hD2ne h2
    -- (2,5)
    · intro h; rcases (h28 2 5 h).1 with e | e <;> rw [hD5] at e
      · exact hD2ne e
      · exact hD2ne (by linarith only [e])
    -- (3,4)
    · intro h
      rcases (h28 3 4 h).1 with e | e <;> rw [hD3] at e
      · have h2 : (n - H) * D 2 = 0 := by linear_combination (n : ℤ) * e + nD4
        rcases mul_eq_zero.mp h2 with h2 | h2
        · linarith only [h2, hHle.1, hnpos]
        · exact hD2ne h2
      · have h2 : (n + H) * D 2 = 0 := by linear_combination (n : ℤ) * e - nD4
        rcases mul_eq_zero.mp h2 with h2 | h2
        · linarith only [h2, hHle.2, hnpos]
        · exact hD2ne h2
    -- (3,5)
    · intro h; rcases (h28 3 5 h).1 with e | e <;> rw [hD5] at e
      · exact hD3ne e
      · exact hD3ne (by linarith only [e])
    -- (4,5)
    · intro h
      obtain ⟨e, hS⟩ := h28 4 5 h
      have hD4 : D 4 = 0 := by rcases e with e | e <;> rw [hD5] at e <;> linarith only [e]
      have hH := hD4H hD4
      rw [hD4, hD5] at hS
      have : (n : ℤ) * R 4 = n * R 5 := by rw [show R 4 = R 5 by linarith only [hS]]
      rw [eR4, eR5, hH] at this
      exact hnz (by linear_combination -this)
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h hj
  · exact (key j i h hi).symm

end RepetendTableClosed

open RepetendTableClosed

/-- **Columns $0$ and $5$ of the order-$6$ repetend table of $t p^k$ differ.** Let $p$ be a prime
with $p \equiv 1 \pmod 6$, let $k \ge 1$ and $t \in \{1, 2\}$, and put $n = t p^k$. Let the rows be
the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $6$ modulo $n$, and
let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows.
Then columns $0$ and $5$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 37 (`integers-2025-A26-lem-37`). -/
theorem repetend_column_zero_ne_five (p k t : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    (B.val.map fun b => b ^ (0 + 1) / n % b) ≠ B.val.map fun b => b ^ (5 + 1) / n % b := by
  exact order_six_cols_ne p k t hp hp6 hk ht 0 (by norm_num) 5 (by norm_num) (by norm_num)

/-- **Columns $1$, $2$, $3$ of the order-$6$ repetend table differ from columns $0$ and $5$.** Let
$p \equiv 1 \pmod 6$ be prime, $k \ge 1$, $t \in \{1, 2\}$ and $n = t p^k$, and let $B$ be the set
of integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $6$ modulo $n$. For
$c \ge 0$ let column $c$ be the multiset of the digits $\lfloor b^{c+1}/n \rfloor \bmod b$ over
$b \in B$. Then for every $i \in \{1, 2, 3\}$ and $j \in \{0, 5\}$, columns $i$ and $j$ are
different multisets.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 38 (`integers-2025-A26-lem-38`). -/
theorem repetend_columns_one_to_three_ne_zero_five (p k t : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ i ∈ ({1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 5} : Finset ℕ),
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro n B i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  exact order_six_cols_ne p k t hp hp6 hk ht i (by omega) j (by omega) (by omega)

/-- **Column $4$ of the order-$6$ repetend table of $t p^k$ differs from columns $0$ and $5$.**
Let $p$ be a prime with $p \equiv 1 \pmod 6$, let $k \ge 1$ and $t \in \{1, 2\}$, and put
$n = t p^k$. Let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and
multiplicative order $6$ modulo $n$, and let column $j$ be the multiset of the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. Then column $4$ is different from column $0$
and from column $5$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 39 (`integers-2025-A26-lem-39`). -/
theorem repetend_column_four_ne_zero_five (p k t : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ j ∈ ({0, 5} : Finset ℕ),
      (B.val.map fun b => b ^ (4 + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro n B j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  exact order_six_cols_ne p k t hp hp6 hk ht 4 (by omega) j (by omega) (by omega)

/-- **Columns $1$ to $4$ of the order-$6$ repetend table of $t p^k$ are pairwise different.** Let
$p$ be a prime with $p \equiv 1 \pmod 6$, let $k \ge 1$ and $t \in \{1, 2\}$, and put $n = t p^k$.
Let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $6$
modulo $n$, and let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$
over these rows. Then for all distinct $i, j \in \{1, 2, 3, 4\}$ columns $i$ and $j$ are
different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 40 (`integers-2025-A26-lem-40`). -/
theorem repetend_columns_one_to_four_pairwise_ne (p k t : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ i ∈ Finset.Icc 1 4, ∀ j ∈ Finset.Icc 1 4, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro n B i hi j hj hij
  simp only [Finset.mem_Icc] at hi hj
  exact order_six_cols_ne p k t hp hp6 hk ht i (by omega) j (by omega) hij

namespace RepetendTableClosed

/-- One step of the residue sequence `c ^ s % n`. -/
theorem pow_succ_mod_of {c s n a a' : ℕ} (q : ℤ) (ha : c ^ s % n = a)
    (h : (c : ℤ) * a = a' + n * q) (ha' : a' < n) : c ^ (s + 1) % n = a' := by
  rw [pow_succ, ← Nat.mod_mul_mod, ha]
  have hz : ((a * c % n : ℕ) : ℤ) = a' := by
    push_cast
    exact emod_eq_of_eq_add_mul (q := q) (by linear_combination h) (by positivity)
      (by exact_mod_cast ha')
  exact_mod_cast hz

/-- A digit read off one step of the residue sequence. -/
theorem digit_eq_of_step {c s n a a' : ℕ} (q : ℤ) (hn : 0 < n) (ha : c ^ s % n = a)
    (ha' : c ^ (s + 1) % n = a') (h : (c : ℤ) * a = a' + n * q) :
    ((c ^ (s + 1) / n % c : ℕ) : ℤ) = q := by
  have e := n_mul_digit_of hn ha ha'
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  apply mul_left_cancel₀ hnz
  rw [e]
  linear_combination h

theorem multiset_pair_eq {a b c d : ℕ} (h : ({a, b} : Multiset ℕ) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Multiset ℕ) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    simp only [Multiset.insert_eq_cons] at h
    exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h)
  · right
    refine ⟨rfl, ?_⟩
    rw [Multiset.pair_comm c a] at h
    simp only [Multiset.insert_eq_cons] at h
    exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h)

/-- The order-`6` table of `9 M` (`M ≥ 1`) has the rows `3M - 1` and `6M - 1`, whose digits are
`0, M - 1, M - 1, 3M - 2, 2M - 1, 2M - 1` and `0, 4M - 2, 4M - 1, 6M - 2, 2M, 2M - 1`; when the
table has exactly two rows all its columns differ. -/
theorem nine_mul_order_six_cols_ne (M : ℕ) (hM : 1 ≤ M)
    (hcard : ((Finset.Ico 1 (9 * M)).filter
      fun b => Nat.Coprime b (9 * M) ∧ orderOf (b : ZMod (9 * M)) = 6).card = 2) :
    let n := 9 * M
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ i < 6, ∀ j < 6, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro n B
  change B.card = 2 at hcard
  have hn : 0 < n := by simp only [n]; omega
  have hn1 : 1 < n := by simp only [n]; omega
  have hnz : (n : ℤ) = 9 * M := by simp only [n]; push_cast; ring
  obtain ⟨b, hb⟩ : ∃ b, b + 1 = 3 * M := ⟨3 * M - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, d + 1 = 6 * M := ⟨6 * M - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, e + 1 = 9 * M := ⟨9 * M - 1, by omega⟩
  have hbz : (b : ℤ) = 3 * M - 1 := by omega
  have hdz : (d : ℤ) = 6 * M - 1 := by omega
  have hez : (e : ℤ) = 9 * M - 1 := by omega
  have p0 : ∀ c : ℕ, c ^ 0 % n = 1 := fun c => by rw [pow_zero, Nat.mod_eq_of_lt hn1]
  -- residues of the row `b = 3M - 1`
  have b1 : b ^ (0 + 1) % n = b := pow_succ_mod_of 0 (p0 b) (by push_cast; ring)
    (by simp only [n]; omega)
  have b2 : b ^ (1 + 1) % n = 3 * M + 1 := pow_succ_mod_of (M - 1) b1
    (by rw [hnz]; push_cast; rw [hbz]; ring) (by simp only [n]; omega)
  have b3 : b ^ (2 + 1) % n = e := pow_succ_mod_of (M - 1) b2
    (by rw [hnz]; push_cast; rw [hbz, hez]; ring) (by simp only [n]; omega)
  have b4 : b ^ (3 + 1) % n = 6 * M + 1 := pow_succ_mod_of (3 * M - 2) b3
    (by rw [hnz]; push_cast; rw [hbz, hez]; ring) (by simp only [n]; omega)
  have b5 : b ^ (4 + 1) % n = d := pow_succ_mod_of (2 * M - 1) b4
    (by rw [hnz]; push_cast; rw [hbz, hdz]; ring) (by simp only [n]; omega)
  have b6 : b ^ (5 + 1) % n = 1 := pow_succ_mod_of (2 * M - 1) b5
    (by rw [hnz]; push_cast; rw [hbz, hdz]; ring) (by simp only [n]; omega)
  -- residues of the row `d = 6M - 1`
  have d1 : d ^ (0 + 1) % n = d := pow_succ_mod_of 0 (p0 d) (by push_cast; ring)
    (by simp only [n]; omega)
  have d2 : d ^ (1 + 1) % n = 6 * M + 1 := pow_succ_mod_of (4 * M - 2) d1
    (by rw [hnz]; push_cast; rw [hdz]; ring) (by simp only [n]; omega)
  have d3 : d ^ (2 + 1) % n = e := pow_succ_mod_of (4 * M - 1) d2
    (by rw [hnz]; push_cast; rw [hdz, hez]; ring) (by simp only [n]; omega)
  have d4 : d ^ (3 + 1) % n = 3 * M + 1 := pow_succ_mod_of (6 * M - 2) d3
    (by rw [hnz]; push_cast; rw [hdz, hez]; ring) (by simp only [n]; omega)
  have d5 : d ^ (4 + 1) % n = b := pow_succ_mod_of (2 * M) d4
    (by rw [hnz]; push_cast; rw [hbz, hdz]; ring) (by simp only [n]; omega)
  have d6 : d ^ (5 + 1) % n = 1 := pow_succ_mod_of (2 * M - 1) d5
    (by rw [hnz]; push_cast; rw [hbz, hdz]; ring) (by simp only [n]; omega)
  -- both rows have order `6`
  have hord : ∀ c : ℕ, 1 ≤ c → c < n → c ^ (5 + 1) % n = 1 → c ^ (0 + 1) % n ≠ 1 →
      c ^ (1 + 1) % n ≠ 1 →
      c ^ (2 + 1) % n ≠ 1 → c ^ (3 + 1) % n ≠ 1 → c ^ (4 + 1) % n ≠ 1 →
      c ∈ B := by
    intro c hc1 hcn h6 h1 h2 h3 h4 h5
    have hpow : ∀ m, (c : ZMod n) ^ m = 1 ↔ c ^ m % n = 1 := by
      intro m
      rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn1]
    have ho : orderOf (c : ZMod n) = 6 := by
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨(hpow 6).mpr h6, fun m hm hm0 => ?_⟩
      rw [Ne, hpow]
      interval_cases m
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    have hu : IsUnit (c : ZMod n) :=
      IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp (by rw [ho]; norm_num))
    have hcop : Nat.Coprime c n := (ZMod.isUnit_iff_coprime c n).mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc1, hcn⟩, hcop, ho⟩
  have hbB : b ∈ B := hord b (by omega) (by simp only [n]; omega) b6 (by rw [b1]; omega)
    (by rw [b2]; omega) (by rw [b3]; omega) (by rw [b4]; omega) (by rw [b5]; omega)
  have hdB : d ∈ B := hord d (by omega) (by simp only [n]; omega) d6 (by rw [d1]; omega)
    (by rw [d2]; omega) (by rw [d3]; omega) (by rw [d4]; omega) (by rw [d5]; omega)
  have hbd : b ≠ d := by omega
  have hB : B = {b, d} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hbB
      · exact hdB
    · rw [hcard, Finset.card_pair hbd]
  have hcol : ∀ i, (B.val.map fun x => x ^ (i + 1) / n % x) =
      {b ^ (i + 1) / n % b, d ^ (i + 1) / n % d} := by
    intro i
    rw [hB, Finset.insert_val_of_notMem (by simpa using hbd), Multiset.map_cons,
      Finset.singleton_val, Multiset.map_singleton]
    rfl
  -- digits
  have rb0 : ((b ^ 1 / n % b : ℕ) : ℤ) = _ := digit_eq_of_step 0 hn (p0 b) b1 (by push_cast; ring)
  have rb1 : ((b ^ 2 / n % b : ℕ) : ℤ) = _ :=
    digit_eq_of_step (M - 1) hn b1 b2
      (by rw [hnz]; push_cast; rw [hbz]; ring)
  have rb2 : ((b ^ 3 / n % b : ℕ) : ℤ) = _ :=
    digit_eq_of_step (M - 1) hn b2 b3
      (by rw [hnz]; push_cast; rw [hbz, hez]; ring)
  have rb3 : ((b ^ 4 / n % b : ℕ) : ℤ) = _ := digit_eq_of_step (3 * M - 2) hn b3 b4
    (by rw [hnz]; push_cast; rw [hbz, hez]; ring)
  have rb4 : ((b ^ 5 / n % b : ℕ) : ℤ) = _ := digit_eq_of_step (2 * M - 1) hn b4 b5
    (by rw [hnz]; push_cast; rw [hbz, hdz]; ring)
  have rb5 : ((b ^ 6 / n % b : ℕ) : ℤ) = _ := digit_eq_of_step (2 * M - 1) hn b5 b6
    (by rw [hnz]; push_cast; rw [hbz, hdz]; ring)
  have rd0 : ((d ^ 1 / n % d : ℕ) : ℤ) = _ := digit_eq_of_step 0 hn (p0 d) d1 (by push_cast; ring)
  have rd1 : ((d ^ 2 / n % d : ℕ) : ℤ) = _ :=
    digit_eq_of_step (4 * M - 2) hn d1 d2
      (by rw [hnz]; push_cast; rw [hdz]; ring)
  have rd2 : ((d ^ 3 / n % d : ℕ) : ℤ) = _ := digit_eq_of_step (4 * M - 1) hn d2 d3
    (by rw [hnz]; push_cast; rw [hdz, hez]; ring)
  have rd3 : ((d ^ 4 / n % d : ℕ) : ℤ) = _ := digit_eq_of_step (6 * M - 2) hn d3 d4
    (by rw [hnz]; push_cast; rw [hdz, hez]; ring)
  have rd4 : ((d ^ 5 / n % d : ℕ) : ℤ) = _ :=
    digit_eq_of_step (2 * M) hn d4 d5
      (by rw [hnz]; push_cast; rw [hbz, hdz]; ring)
  have rd5 : ((d ^ 6 / n % d : ℕ) : ℤ) = _ := digit_eq_of_step (2 * M - 1) hn d5 d6
    (by rw [hnz]; push_cast; rw [hbz, hdz]; ring)
  clear_value n B
  intro i hi j hj hij h
  rw [hcol, hcol] at h
  have hp := multiset_pair_eq h
  clear h hcol hB hord
  interval_cases i <;> interval_cases j <;> simp only [Nat.reduceAdd] at hp <;> omega

/-- The order-`6` table of `3^k t` (`k ≥ 2`, `t ∈ {1, 2}`) has exactly two rows. -/
theorem three_pow_card_order_six (k t : ℕ) (hk : 2 ≤ k) (ht : t = 1 ∨ t = 2) :
    ((Finset.Ico 1 (3 ^ k * t)).filter
      fun b => Nat.Coprime b (3 ^ k * t) ∧ orderOf (b : ZMod (3 ^ k * t)) = 6).card = 2 := by
  set P := 3 ^ k with hP
  have hP9 : 9 ≤ P := by
    rw [hP]; calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hPodd : Odd P := Odd.pow (by decide)
  have hn1 : 1 < P * t := by rcases ht with rfl | rfl <;> omega
  have : NeZero (P * t) := ⟨by omega⟩
  have hcyc : IsCyclic (ZMod (P * t))ˣ := by
    have h1 : IsCyclic (ZMod P)ˣ := ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three
      (by norm_num) k
    rcases ht with rfl | rfl
    · rw [mul_one]; exact h1
    · rw [mul_comm]; exact (ZMod.isCyclic_units_two_mul_iff_of_odd P hPodd).mpr h1
  have hdvd : 6 ∣ Fintype.card (ZMod (P * t))ˣ := by
    rw [ZMod.card_units_eq_totient]
    have hφ : Nat.totient (P * t) = Nat.totient P := by
      rcases ht with rfl | rfl
      · rw [mul_one]
      · rw [Nat.totient_mul (Nat.coprime_two_right.mpr hPodd)]
        simp
    rw [hφ, hP, Nat.totient_prime_pow Nat.prime_three (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    exact ⟨3 ^ j, by rw [show j + 2 - 1 = j + 1 by omega, pow_succ]; ring⟩
  have hcount := IsCyclic.card_orderOf_eq_totient hdvd
  rw [show Nat.totient 6 = 2 by decide] at hcount
  rw [card_small_bases_eq_card_units (P * t) 6 hn1, hcount]

end RepetendTableClosed

open RepetendTableClosed

/-- **Order-$6$ repetend tables of $3^k t$ have no matched columns.** Let $k \ge 2$ and
$t \in \{1, 2\}$, and put $n = 3^k t$. Let the rows be the integers $b$ with $1 \le b < n$,
$\gcd(b, n) = 1$ and multiplicative order $6$ modulo $n$, and let column $j$ be the multiset of
the digits $\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. Then for all distinct $i, j < 6$
columns $i$ and $j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 34 (`integers-2025-A26-lem-34`). -/
theorem repetend_columns_ne_of_three_pow_of_six (k t : ℕ) (hk : 2 ≤ k)
    (ht : t = 1 ∨ t = 2) :
    let n := 3 ^ k * t
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ i < 6, ∀ j < 6, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  have hcard := three_pow_card_order_six k t hk ht
  have hn : 3 ^ k * t = 9 * (3 ^ (k - 2) * t) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show j + 2 - 2 = j by omega, pow_add]; ring
  have hM : 1 ≤ 3 ^ (k - 2) * t := by
    have := Nat.one_le_pow (k - 2) 3 (by norm_num)
    rcases ht with rfl | rfl <;> omega
  rw [hn] at hcard ⊢
  exact nine_mul_order_six_cols_ne _ hM hcard

namespace RepetendTableClosed

theorem eq_of_mul_eq_of_two_three {G : Type*} [CommGroup G] {a a' b b' : G} (ha : a ^ 2 = 1)
    (ha' : a' ^ 2 = 1) (hb : b ^ 3 = 1) (hb' : b' ^ 3 = 1) (h : a * b = a' * b') :
    a = a' ∧ b = b' := by
  set z := a * a'⁻¹ with hz
  have hz' : z = b' * b⁻¹ := by
    rw [hz, mul_inv_eq_iff_eq_mul, eq_comm]
    calc b' * b⁻¹ * a' = a' * b' * b⁻¹ := by
          rw [mul_comm b' b⁻¹, mul_assoc, mul_comm, mul_comm b' a']
      _ = a * b * b⁻¹ := by rw [h]
      _ = a := by group
  have z2 : z ^ 2 = 1 := by rw [hz, mul_pow, inv_pow, ha, ha', inv_one, one_mul]
  have z3 : z ^ 3 = 1 := by rw [hz', mul_pow, inv_pow, hb, hb', inv_one, one_mul]
  have z1 : z = 1 := by
    have : z = z ^ 3 * (z ^ 2)⁻¹ := by group
    rw [this, z2, z3, inv_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hz, mul_inv_eq_one] at z1; exact z1
  · rw [z1, eq_comm, mul_inv_eq_one] at hz'; exact hz'.symm

/-- Two distinct non-trivial involutions and an element of order `6` give at least four elements
of order `6`. -/
theorem four_le_card_orderOf_six {G : Type*} [CommGroup G] [Fintype G]
    (x f₁ f₂ : G) (hx : orderOf x = 6) (h1 : f₁ ≠ 1) (h2 : f₂ ≠ 1) (h12 : f₁ ≠ f₂)
    (s1 : f₁ ^ 2 = 1) (s2 : f₂ ^ 2 = 1) :
    4 ≤ (Finset.univ.filter fun u : G => orderOf u = 6).card := by
  classical
  obtain ⟨f, hf1, hf2, hfx⟩ : ∃ f : G, f ≠ 1 ∧ f ^ 2 = 1 ∧ f ≠ x ^ 3 := by
    by_cases h : f₁ = x ^ 3
    · exact ⟨f₂, h2, s2, by rw [← h]; exact h12.symm⟩
    · exact ⟨f₁, h1, s1, h⟩
  have hx6 : x ^ 6 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hpow : ∀ m, 0 < m → m < 6 → x ^ m ≠ 1 := fun m hm hm6 h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [hx] at this
    exact absurd (Nat.le_of_dvd hm this) (by omega)
  set g := f * x ^ 3 with hg
  have g2 : g ^ 2 = 1 := by
    rw [hg, mul_pow, hf2, one_mul, ← pow_mul]; exact hx6
  have g1 : g ≠ 1 := by
    intro h
    apply hfx
    have : f = (x ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [this, inv_eq_iff_mul_eq_one, ← pow_add]; exact hx6
  have x32 : (x ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact hx6
  have x31 : x ^ 3 ≠ 1 := hpow 3 (by norm_num) (by norm_num)
  have o2 : ∀ a : G, a ^ 2 = 1 → a ≠ 1 → orderOf a = 2 := fun a h h' => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime h h'
  have x43 : (x ^ 4) ^ 3 = 1 := by
    rw [← pow_mul, show 4 * 3 = 6 * 2 by norm_num, pow_mul, hx6, one_pow]
  have x23 : (x ^ 2) ^ 3 = 1 := by rw [← pow_mul]; exact hx6
  have o3 : ∀ b : G, b ^ 3 = 1 → b ≠ 1 → orderOf b = 3 := fun b h h' => by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime h h'
  have x41 : x ^ 4 ≠ 1 := hpow 4 (by norm_num) (by norm_num)
  have x21 : x ^ 2 ≠ 1 := hpow 2 (by norm_num) (by norm_num)
  set A : Finset G := {x ^ 3, g}
  set Bs : Finset G := {x ^ 4, x ^ 2}
  have hA : ∀ a ∈ A, a ^ 2 = 1 ∧ a ≠ 1 := by
    intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨x32, x31⟩
    · exact ⟨g2, g1⟩
  have hB : ∀ b ∈ Bs, b ^ 3 = 1 ∧ b ≠ 1 := by
    intro b hb
    simp only [Bs, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ⟨x43, x41⟩
    · exact ⟨x23, x21⟩
  have hgx : x ^ 3 ≠ g := by
    intro h
    apply hf1
    have : f * x ^ 3 = 1 * x ^ 3 := by rw [one_mul, ← hg, h]
    exact mul_right_cancel this
  have h42 : x ^ 4 ≠ x ^ 2 := by
    intro h
    apply x21
    have : x ^ 2 * x ^ 2 = 1 * x ^ 2 := by rw [← pow_add, one_mul]; exact h
    exact mul_right_cancel this
  have hcardA : A.card = 2 := Finset.card_pair hgx
  have hcardB : Bs.card = 2 := Finset.card_pair h42
  have hsub : (A ×ˢ Bs).image (fun q => q.1 * q.2) ⊆
      Finset.univ.filter fun u : G => orderOf u = 6 := by
    intro y hy
    obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
    obtain ⟨ha2, ha1⟩ := hA a ha
    obtain ⟨hb3, hb1⟩ := hB b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime, o2 a ha2 ha1, o3 b hb3 hb1]
    rw [o2 a ha2 ha1, o3 b hb3 hb1]; norm_num
  have hinj : Set.InjOn (fun q : G × G => q.1 * q.2) ↑(A ×ˢ Bs) := by
    rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hq'
    obtain ⟨e1, e2⟩ := eq_of_mul_eq_of_two_three (hA a ha).1 (hA a' ha').1 (hB b hb).1
      (hB b' hb').1 h
    rw [e1, e2]
  calc 4 = ((A ×ˢ Bs).image (fun q => q.1 * q.2)).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcardA, hcardB]
    _ ≤ _ := Finset.card_le_card hsub

/-- If `4 ∣ n` and `n ≠ 4`, then `n / 2 + 1` is a square root of `1` other than `± 1`. -/
theorem exists_sqrt_one_of_four_dvd (n : ℕ) (h4 : 4 ∣ n) (hn : n ≠ 4) (hn0 : n ≠ 0) :
    ∃ e : ZMod n, e ^ 2 = 1 ∧ e ≠ 1 ∧ e ≠ -1 := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 2 ≤ m := by omega
  refine ⟨((2 * m + 1 : ℕ) : ZMod (4 * m)), ?_, ?_, ?_⟩
  · have h0 : ((4 * m : ℕ) : ZMod (4 * m)) = 0 := ZMod.natCast_self _
    have : ((2 * m + 1 : ℕ) : ZMod (4 * m)) ^ 2 =
        1 + ((4 * m : ℕ) : ZMod (4 * m)) * (m + 1) := by
      push_cast; ring
    rw [this, h0, zero_mul, add_zero]
  · intro h
    have h' : ((2 * m : ℕ) : ZMod (4 * m)) = 0 := by
      have : ((2 * m + 1 : ℕ) : ZMod (4 * m)) = ((2 * m : ℕ) : ZMod (4 * m)) + 1 := by
        push_cast; ring
      rw [this] at h
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  · intro h
    have h' : ((2 * m + 2 : ℕ) : ZMod (4 * m)) = 0 := by
      have : ((2 * m + 2 : ℕ) : ZMod (4 * m)) = ((2 * m + 1 : ℕ) : ZMod (4 * m)) + 1 := by
        push_cast; ring
      rw [this, h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega

/-- If `n = m m'` with coprime `m, m' ≥ 3`, then `ZMod n` has a square root of `1` other than
`± 1`. -/
theorem exists_sqrt_one_of_coprime (m m' : ℕ) (hc : Nat.Coprime m m') (hm : 3 ≤ m)
    (hm' : 3 ≤ m') : ∃ e : ZMod (m * m'), e ^ 2 = 1 ∧ e ≠ 1 ∧ e ≠ -1 := by
  have : Fact (2 < m) := ⟨by omega⟩
  have : Fact (2 < m') := ⟨by omega⟩
  set φ := ZMod.chineseRemainder hc
  refine ⟨φ.symm (-1, 1), ?_, ?_, ?_⟩
  · rw [← map_pow, Prod.pow_mk, neg_one_sq, one_pow, ← Prod.one_eq_mk, map_one]
  · intro h
    have := congrArg φ h
    rw [RingEquiv.apply_symm_apply, map_one, Prod.one_eq_mk, Prod.mk.injEq] at this
    exact ZMod.neg_one_ne_one this.1
  · intro h
    have := congrArg φ h
    rw [RingEquiv.apply_symm_apply, map_neg, map_one, Prod.neg_mk, Prod.one_eq_mk,
      Prod.mk.injEq] at this
    exact ZMod.neg_one_ne_one this.2.symm

/-- Either `ZMod n` has a square root of `1` other than `± 1`, or `n = 4`, or `n = p^k t` with `p`
an odd prime, `k ≥ 1` and `t ∈ {1, 2}`. -/
theorem exists_sqrt_one_or_eq (n : ℕ) (h2 : 2 < n) :
    (∃ e : ZMod n, e ^ 2 = 1 ∧ e ≠ 1 ∧ e ≠ -1) ∨ n = 4 ∨
      ∃ p k t : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ (t = 1 ∨ t = 2) ∧ n = p ^ k * t := by
  have hn0 : n ≠ 0 := by omega
  by_cases h4 : 4 ∣ n
  · by_cases hn4 : n = 4
    · exact Or.inr (Or.inl hn4)
    · exact Or.inl (exists_sqrt_one_of_four_dvd n h4 hn4 hn0)
  obtain ⟨p, hp, hp2, hpn⟩ : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
    by_contra hno
    push Not at hno
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hn0
      (fun {d} hd hdn => by_contra fun h => hno d hd h hdn)
    set v := n.primeFactorsList.length
    have hv : v ≤ 1 := by
      by_contra hv
      apply h4
      rw [hpow]
      exact ⟨2 ^ (v - 2), by rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩
    have : 2 ^ v ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hv
    omega
  have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd hn0 hpn
  have hnPr := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop := Nat.coprime_ordCompl hp hn0
  have hr0 := Nat.ordCompl_pos p hn0
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hP3 : 3 ≤ p ^ n.factorization p :=
    le_trans hp3 (Nat.le_self_pow (by omega) p)
  by_cases hr : 3 ≤ n / p ^ n.factorization p
  · left
    have := exists_sqrt_one_of_coprime _ _ (Nat.Coprime.pow_left _ hcop) hP3 hr
    rw [hnPr] at this
    exact this
  · right; right
    exact ⟨p, n.factorization p, n / p ^ n.factorization p, hp, hp2, hk, by omega, hnPr.symm⟩

end RepetendTableClosed

open RepetendTableClosed

/-- **Moduli with exactly two small bases of order six.** Let $n$ be a natural number. If exactly
two integers $b$ with $1 \le b < n$ and $\gcd(b, n) = 1$ have multiplicative order $6$ modulo $n$,
then either $n = 3^k t \ge 9$ for some natural number $k$ and some $t \in \{1, 2\}$, or
$n = p^k t$ for some prime $p \equiv 1 \pmod 6$, some $k \ge 1$ and some $t \in \{1, 2\}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 33 (`integers-2025-A26-lem-33`). -/
theorem eq_of_card_small_bases_orderOf_six_eq_two (n : ℕ)
    (h : ((Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6).card = 2) :
    (∃ k t : ℕ, (t = 1 ∨ t = 2) ∧ n = 3 ^ k * t ∧ 9 ≤ n) ∨
      ∃ p k t : ℕ, p.Prime ∧ p % 6 = 1 ∧ 0 < k ∧ (t = 1 ∨ t = 2) ∧ n = p ^ k * t := by
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.Ico 1 n).filter
    fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6).card)
  have hn1 : 1 < n := by
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1); omega
  have : NeZero n := ⟨by omega⟩
  rw [card_small_bases_eq_card_units n 6 hn1] at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
    fun u : (ZMod n)ˣ => orderOf u = 6).card)
  have hx6 : orderOf x = 6 := (Finset.mem_filter.mp hx).2
  have h6 : 6 ∣ n.totient := by
    rw [← ZMod.card_units_eq_totient, ← hx6]; exact orderOf_dvd_card
  have hlt := Nat.totient_lt n hn1
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h6
  have hn7 : 7 ≤ n := by omega
  rcases exists_sqrt_one_or_eq n (by omega) with ⟨e, he2, he1, hem⟩ | h4 |
      ⟨p, k, t, hp, hp2, hk, ht, rfl⟩
  · exfalso
    have : Fact (2 < n) := ⟨by omega⟩
    have hu : IsUnit e := IsUnit.of_pow_eq_one he2 (by norm_num)
    have h4 := four_le_card_orderOf_six x (-1) hu.unit hx6
      (fun h' => ZMod.neg_one_ne_one (by simpa using congrArg Units.val h'))
      (fun h' => he1 (by simpa using congrArg Units.val h'))
      (fun h' => hem (by simpa using (congrArg Units.val h').symm))
      (by rw [neg_one_sq])
      (Units.ext (by simpa using he2))
    omega
  · omega
  · have hφ : (p ^ k * t).totient = p ^ (k - 1) * (p - 1) := by
      rw [← Nat.totient_prime_pow hp hk]
      have hpodd : Odd (p ^ k) := (hp.eq_two_or_odd'.resolve_left hp2).pow
      rcases ht with rfl | rfl
      · rw [mul_one]
      · rw [Nat.totient_mul (Nat.coprime_two_right.mpr hpodd)]
        simp
    have h3 : 3 ∣ p ^ (k - 1) * (p - 1) := by
      rw [← hφ]; exact dvd_trans (by norm_num) h6
    by_cases hp3 : p = 3
    · subst hp3
      left
      refine ⟨k, t, ht, rfl, ?_⟩
      have hk2 : 2 ≤ k := by
        by_contra hk2
        have : k = 1 := by omega
        subst this
        norm_num at h3
      have : 9 ≤ 3 ^ k := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      rcases ht with rfl | rfl <;> omega
    · right
      have hc : Nat.Coprime 3 (p ^ (k - 1)) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3))
      have h3' : 3 ∣ p - 1 := hc.dvd_of_dvd_mul_left h3
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
      have := hp.two_le
      exact ⟨p, k, t, hp, by omega, hk, ht, rfl⟩

namespace RepetendTableClosed

/-- `φ(L) ∣ 2` forces `L ∈ {1, 2, 3, 4, 6}` for `L ≠ 0`. -/
theorem eq_of_totient_dvd_two {L : ℕ} (hL : L ≠ 0) (h : L.totient ∣ 2) :
    L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 6 := by
  have hle : ∀ d, d ∣ L → d.totient ≤ 2 := fun d hd =>
    Nat.le_of_dvd (by norm_num) (dvd_trans (Nat.totient_dvd_of_dvd hd) h)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hL
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hm3 : ∀ {d : ℕ}, d.Prime → d ∣ m → d = 3 := by
    intro d hd hdm
    have h1 := hle d (dvd_mul_of_dvd_right hdm _)
    rw [Nat.totient_prime hd] at h1
    have h2 : d ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hdm)
    have := hd.two_le
    omega
  have hm' := Nat.eq_prime_pow_of_unique_prime_dvd hm0 hm3
  set b := m.primeFactorsList.length
  have ha : a ≤ 2 := by
    by_contra ha
    have := hle (2 ^ 3) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _)
    rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)] at this
    norm_num at this
  have hb : b ≤ 1 := by
    by_contra hb
    have := hle (3 ^ 2) (dvd_mul_of_dvd_right (by rw [hm']; exact Nat.pow_dvd_pow 3 (by omega)) _)
    rw [Nat.totient_prime_pow Nat.prime_three (by norm_num)] at this
    norm_num at this
  rw [hm']
  rw [hm'] at h
  clear hle hm3 hm hL hm0 hm'
  revert h
  interval_cases a <;> interval_cases b <;> decide

end RepetendTableClosed

open RepetendTableClosed

/-- **Repetend tables with at most three rows have no matched columns.** For natural numbers $n$
and $L$, let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative
order $L$ modulo $n$, and let column $j$ be the multiset of the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. If there are at least one and at most three
rows, then for all distinct $i, j < L$ columns $i$ and $j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 12 (`integers-2025-A26-thm-12`). -/
theorem repetend_columns_ne_of_card_le_three (n L : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    1 ≤ B.card → B.card ≤ 3 → ∀ i < L, ∀ j < L, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B h1 h3 i hi j hj hij
  rcases (by omega : B.card = 1 ∨ B.card = 3 ∨ B.card = 2) with hc | hc | hc
  · exact repetend_columns_ne_of_card_eq_one_or_three n L (Or.inl hc) i hi j hj hij
  · exact repetend_columns_ne_of_card_eq_one_or_three n L (Or.inr hc) i hi j hj hij
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hn1 : 1 < n := by
    obtain ⟨b, hb⟩ := hne
    have := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    omega
  have : NeZero n := ⟨by omega⟩
  have hE : (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = L).card = 2 := by
    rw [← card_small_bases_eq_card_units n L hn1]; exact hc
  have hφ : L.totient ∣ 2 := hE ▸ totient_dvd_card_orderOf_eq L n
  rcases eq_of_totient_dvd_two (by omega) hφ with hL | hL | hL | hL | hL
  · exact repetend_columns_ne_of_le_two n L (by omega) hne i hi j hj hij
  · exact repetend_columns_ne_of_le_two n L (by omega) hne i hi j hj hij
  · subst hL; exact repetend_columns_ne_of_card_two_of_three n hc i hi j hj hij
  · subst hL; exact repetend_columns_ne_of_card_two_of_four n hc i hi j hj hij
  · subst hL
    rcases eq_of_card_small_bases_orderOf_six_eq_two n hc with ⟨k, t, ht, rfl, h9⟩ |
        ⟨p, k, t, hp, hp6, hk, ht, rfl⟩
    · have hk : 2 ≤ k := by
        by_contra hk
        have : 3 ^ k ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rcases ht with rfl | rfl <;> omega
      exact repetend_columns_ne_of_three_pow_of_six k t hk ht i hi j hj hij
    · have := order_six_cols_ne p k t hp hp6 hk ht i hi j hj hij
      rwa [mul_comm t (p ^ k)] at this

/-- **Long-division remainders and small bases of prime order.** Let $n$ and $L$ be primes and
let $b$ be a natural number of multiplicative order $L$ modulo $n$. Suppose $m = 1$, or
$2 \le m \le n - 1$ and $m$ has multiplicative order $L$ modulo $n$. Then removing $1$ from the
set of remainders $\{m b^j \bmod n : 0 \le j < L\}$ leaves exactly the set of integers $a$ with
$2 \le a \le n - 1$ whose multiplicative order modulo $n$ is $L$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Corollary 2 (`integers-2025-A26-cor-2`). -/
theorem long_division_remainders_erase_one_eq_small_bases (n L b m : ℕ)
    (hn : n.Prime) (hL : L.Prime) (hb : orderOf (b : ZMod n) = L)
    (hm : m = 1 ∨ (m ∈ Finset.Icc 2 (n - 1) ∧ orderOf (m : ZMod n) = L)) :
    ((Finset.range L).image fun j => m * b ^ j % n).erase 1 =
      (Finset.Icc 2 (n - 1)).filter fun a : ℕ => orderOf (a : ZMod n) = L := by
  have : Fact n.Prime := ⟨hn⟩
  have hn2 := hn.two_le
  have hL0 : 0 < L := hL.pos
  have hbL : (b : ZMod n) ^ L = 1 := by rw [← hb]; exact pow_orderOf_eq_one _
  have hmL : (m : ZMod n) ^ L = 1 := by
    rcases hm with rfl | ⟨-, hmo⟩
    · simp
    · rw [← hmo]; exact pow_orderOf_eq_one _
  have hm0 : (m : ZMod n) ≠ 0 := by
    intro h
    rw [h, zero_pow hL0.ne'] at hmL
    exact zero_ne_one hmL
  have hcast : ∀ a : ℕ, a < n → ((a : ZMod n) = 1 ↔ a = 1) := by
    intro a ha
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (by omega)]
  ext a
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨ha1, j, hj, rfl⟩
    have hz : ((m * b ^ j % n : ℕ) : ZMod n) = (m : ZMod n) * (b : ZMod n) ^ j := by
      rw [ZMod.natCast_mod]; push_cast; ring
    have hlt : m * b ^ j % n < n := Nat.mod_lt _ (by omega)
    have hpow : ((m * b ^ j % n : ℕ) : ZMod n) ^ L = 1 := by
      rw [hz, mul_pow, ← pow_mul, mul_comm j L, pow_mul, hbL, one_pow, hmL, one_mul]
    have hne0 : m * b ^ j % n ≠ 0 := by
      intro h0
      have : ((m * b ^ j % n : ℕ) : ZMod n) = 0 := by rw [h0, Nat.cast_zero]
      rw [this, zero_pow hL0.ne'] at hpow
      exact zero_ne_one hpow
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rcases (Nat.dvd_prime hL).mp hd with h1 | h1
    · exact absurd ((hcast _ hlt).mp (orderOf_eq_one_iff.mp h1)) ha1
    · exact h1
  · rintro ⟨⟨ha2, han⟩, hao⟩
    have halt : a < n := by omega
    refine ⟨by omega, ?_⟩
    have hprim : IsPrimitiveRoot (b : ZMod n) L := hb ▸ IsPrimitiveRoot.orderOf _
    have haL : (a : ZMod n) ^ L = 1 := by rw [← hao]; exact pow_orderOf_eq_one _
    have hξ : ((a : ZMod n) / m) ^ L = 1 := by rw [div_pow, haL, hmL, div_one]
    have : NeZero L := ⟨hL0.ne'⟩
    obtain ⟨j, hj, hbj⟩ := hprim.eq_pow_of_pow_eq_one hξ
    refine ⟨j, hj, ?_⟩
    have hz : ((m * b ^ j % n : ℕ) : ZMod n) = (a : ZMod n) := by
      rw [ZMod.natCast_mod]; push_cast
      rw [hbj, mul_div_cancel₀ _ hm0]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt halt] at hz
    exact hz

namespace RepetendTableClosed

/-- A power of an element of even order `L` that is a non-trivial involution is `x ^ (L / 2)`. -/
theorem pow_eq_half_of_sq_eq_one {G : Type*} [Group G] {x : G} {L a : ℕ} (hL : 0 < L)
    (hx : orderOf x = L) (h2 : (x ^ a) ^ 2 = 1) (h1 : x ^ a ≠ 1) : 2 * (a % L) = L := by
  have hxa : x ^ a = x ^ (a % L) := by
    rw [← hx, pow_mod_orderOf]
  rw [hxa, ← pow_mul] at h2
  rw [hxa] at h1
  have hd := orderOf_dvd_of_pow_eq_one h2
  rw [hx] at hd
  have hlt : a % L < L := Nat.mod_lt _ hL
  have h0 : a % L ≠ 0 := by intro h; rw [h, pow_zero] at h1; exact h1 rfl
  obtain ⟨c, hc⟩ := hd
  have : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  subst this; omega

/-- Of two distinct non-trivial involutions, one is not a power of `x`. -/
theorem exists_involution_not_pow {G : Type*} [Group G] (x f₁ f₂ : G) {L : ℕ} (hL : 0 < L)
    (hx : orderOf x = L) (h1 : f₁ ≠ 1) (h2 : f₂ ≠ 1) (h12 : f₁ ≠ f₂) (s1 : f₁ ^ 2 = 1)
    (s2 : f₂ ^ 2 = 1) : ∃ f : G, f ^ 2 = 1 ∧ ∀ k : ℕ, f ≠ x ^ k := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha⟩ := hno f₁ s1
  obtain ⟨b, hb⟩ := hno f₂ s2
  have ea := pow_eq_half_of_sq_eq_one hL hx (ha ▸ s1) (ha ▸ h1)
  have eb := pow_eq_half_of_sq_eq_one hL hx (hb ▸ s2) (hb ▸ h2)
  apply h12
  rw [ha, hb, ← pow_mod_orderOf, ← pow_mod_orderOf x b, hx]
  congr 1; omega

/-- An involution `f` that is not a power of an element `x` of even order `L` doubles the number
of elements of order `L`: both `x ^ i` and `f x ^ i` (`i` prime to `L`) have order `L`. -/
theorem two_mul_totient_le_card_orderOf {G : Type*} [CommGroup G] [Fintype G] (x f : G) {L : ℕ}
    (hL : 0 < L) (hL2 : 2 ∣ L) (hx : orderOf x = L) (hf : f ^ 2 = 1)
    (hfx : ∀ k : ℕ, f ≠ x ^ k) :
    2 * L.totient ≤ (Finset.univ.filter fun u : G => orderOf u = L).card := by
  classical
  set A := ((Finset.range L).filter L.Coprime).image fun i => x ^ i with hA
  have hinj : Set.InjOn (fun i => x ^ i) ↑((Finset.range L).filter L.Coprime) := by
    intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    have := pow_injOn_Iio_orderOf (x := x) (by rw [hx]; exact hi.1) (by rw [hx]; exact hj.1) h
    exact this
  have hcardA : A.card = L.totient := by
    rw [hA, Finset.card_image_of_injOn hinj, Nat.totient]
  have hfL : f ^ L = 1 := by
    obtain ⟨c, hc⟩ := hL2
    rw [hc, pow_mul, hf, one_pow]
  have hxL : x ^ L = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hordA : ∀ i, L.Coprime i → orderOf (x ^ i) = L := by
    intro i hi
    rw [Nat.Coprime.orderOf_pow (by rw [hx]; exact hi), hx]
  have hordfA : ∀ i, L.Coprime i → orderOf (f * x ^ i) = L := by
    intro i hi
    set y := x ^ i
    have hy := hordA i hi
    rw [orderOf_eq_iff hL]
    refine ⟨by rw [mul_pow, hfL, one_mul, ← hy]; exact pow_orderOf_eq_one y, ?_⟩
    intro k hk hk0 hfk
    rw [mul_pow] at hfk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, pow_mul, hf, one_pow, one_mul] at hfk
      have := orderOf_dvd_of_pow_eq_one hfk
      rw [hy] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    · rw [pow_succ, pow_mul, hf, one_pow, one_mul] at hfk
      apply hfx (i * ((L - 1) * (2 * m + 1)))
      have : f = (y ^ (2 * m + 1))⁻¹ := eq_inv_of_mul_eq_one_left hfk
      rw [this, inv_eq_iff_mul_eq_one]
      simp only [y, ← pow_mul, ← pow_add]
      obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [show i * (2 * m + 1) + i * ((L - 1) * (2 * m + 1)) = L * (i * (2 * m + 1)) by
        rw [hL', Nat.add_sub_cancel]; ring]
      rw [pow_mul, hxL, one_pow]
  have hsub : A ∪ A.image (f * ·) ⊆ Finset.univ.filter fun u : G => orderOf u = L := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hordA i (Finset.mem_filter.mp hi).2⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hordfA i (Finset.mem_filter.mp hi).2⟩
  have hdisj : Disjoint A (A.image (f * ·)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    apply hfx (i + (L - 1) * j)
    have : f = x ^ i * (x ^ j)⁻¹ := eq_mul_inv_of_mul_eq hveq
    rw [this, pow_add]
    congr 1
    rw [inv_eq_iff_mul_eq_one, ← pow_add]
    obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [show j + (L - 1) * j = L * j by rw [hL', Nat.add_sub_cancel]; ring]
    rw [pow_mul, hxL, one_pow]
  have hcardfA : (A.image (f * ·)).card = A.card :=
    Finset.card_image_of_injective _ (mul_right_injective f)
  calc 2 * L.totient = (A ∪ A.image (f * ·)).card := by
        rw [Finset.card_union_of_disjoint hdisj, hcardfA, hcardA]; ring
    _ ≤ _ := Finset.card_le_card hsub

end RepetendTableClosed

open RepetendTableClosed

/-- **Moduli with exactly $\varphi(L)$ units of even order $L$.** Let $n \ge 1$ and let $L \ge 2$
be even. If the number of elements of multiplicative order $L$ in
$(\mathbb{Z}/n\mathbb{Z})^\times$ equals $\varphi(L)$, then either $n = 4$ and $L = 2$, or $n = tq$
for some $t \in \{1, 2\}$ and some odd prime power $q$ with $L \mid \varphi(q)$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Corollary 5 (`integers-2025-A26-cor-5`). -/
theorem card_orderOf_eq_totient_classification (L n : ℕ) [NeZero n] (hL0 : 0 < L)
    (hE : (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = L).card = L.totient) (hL : 2 ∣ L) :
    (n = 4 ∧ L = 2) ∨
      ∃ t q : ℕ, (t = 1 ∨ t = 2) ∧ n = t * q ∧ Odd q ∧ IsPrimePow q ∧ L ∣ q.totient := by
  have hφL : 0 < L.totient := Nat.totient_pos.mpr hL0
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
    fun u : (ZMod n)ˣ => orderOf u = L).card)
  have hxL : orderOf x = L := (Finset.mem_filter.mp hx).2
  have hdvd : L ∣ n.totient := by
    rw [← ZMod.card_units_eq_totient, ← hxL]; exact orderOf_dvd_card
  have hn0 : n ≠ 0 := NeZero.ne n
  have hL2 : 2 ≤ L := Nat.le_of_dvd hL0 hL
  have hn2 : 2 < n := by
    by_contra hn
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;>
    · simp at hdvd; omega
  rcases exists_sqrt_one_or_eq n hn2 with ⟨e, he2, he1, hem⟩ | h4 |
      ⟨p, k, t, hp, hp2, hk, ht, hnpk⟩
  · exfalso
    have : Fact (2 < n) := ⟨hn2⟩
    have hu : IsUnit e := IsUnit.of_pow_eq_one he2 (by norm_num)
    obtain ⟨f, hf, hfx⟩ := exists_involution_not_pow x (-1) hu.unit hL0 hxL
      (fun h' => ZMod.neg_one_ne_one (by simpa using congrArg Units.val h'))
      (fun h' => he1 (by simpa using congrArg Units.val h'))
      (fun h' => hem (by simpa using (congrArg Units.val h').symm))
      (by rw [neg_one_sq])
      (Units.ext (by simpa using he2))
    have := two_mul_totient_le_card_orderOf x f hL0 hL hxL hf hfx
    omega
  · subst h4
    left
    refine ⟨rfl, ?_⟩
    have : Nat.totient 4 = 2 := by decide
    rw [this] at hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  · right
    have hpodd : Odd (p ^ k) := (hp.eq_two_or_odd'.resolve_left hp2).pow
    refine ⟨t, p ^ k, ht, by rw [hnpk, mul_comm], hpodd, ⟨p, k, hp.prime, hk, rfl⟩, ?_⟩
    have hφ : n.totient = (p ^ k).totient := by
      rw [hnpk]
      rcases ht with rfl | rfl
      · rw [mul_one]
      · rw [Nat.totient_mul (Nat.coprime_two_right.mpr hpodd)]
        simp
    rw [← hφ]; exact hdvd

namespace RepetendTableClosed

/-- An affine map `z ↦ (g z + f) % Q` with `g` prime to `Q` permutes `range Q`. -/
theorem image_affine_mod_eq_range (Q g f : ℕ) (hQ : 0 < Q) (hg : Nat.Coprime g Q) :
    Set.InjOn (fun z => (g * z + f) % Q) ↑(Finset.range Q) ∧
      (Finset.range Q).image (fun z => (g * z + f) % Q) = Finset.range Q := by
  have hinj : Set.InjOn (fun z => (g * z + f) % Q) ↑(Finset.range Q) := by
    intro z hz z' hz' h
    simp only [Finset.coe_range, Set.mem_Iio] at hz hz'
    have h1 : g * z + f ≡ g * z' + f [MOD Q] := h
    have h2 : g * z ≡ g * z' [MOD Q] := Nat.ModEq.add_right_cancel' f h1
    have h3 : z ≡ z' [MOD Q] := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_comm.mp hg) h2
    exact Nat.ModEq.eq_of_lt_of_lt h3 hz hz'
  refine ⟨hinj, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.mod_lt _ hQ)
  · rw [Finset.card_image_of_injOn hinj]

theorem sum_affine_mod (Q g f : ℕ) (hQ : 0 < Q) (hg : Nat.Coprime g Q) :
    ∑ z ∈ Finset.range Q, (((g * z + f) % Q : ℕ) : ℤ) = ∑ y ∈ Finset.range Q, (y : ℤ) := by
  obtain ⟨hinj, him⟩ := image_affine_mod_eq_range Q g f hQ hg
  rw [← Finset.sum_image (f := fun y : ℕ => (y : ℤ)) hinj, him]

theorem eq_of_dvd_sub_of_bounds {a b Q : ℤ} (h : Q ∣ b - a) (ha : -Q < a) (ha' : a < Q)
    (hb : 0 ≤ b) (hb' : b < Q) : (0 ≤ a → a = b) ∧ (a < 0 → a = b - Q) := by
  obtain ⟨c, hc⟩ := h
  have hQ : 0 < Q := by omega
  have hc0 : 0 ≤ c := by
    by_contra hc0
    have : Q * c ≤ Q * (-1) := mul_le_mul_of_nonneg_left (by omega) hQ.le
    omega
  have hc1 : c ≤ 1 := by
    by_contra hc1
    have : Q * 2 ≤ Q * c := mul_le_mul_of_nonneg_left (by omega) hQ.le
    omega
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · constructor <;> intro <;> omega
  · constructor <;> intro <;> omega

/-- The integer core of Theorem 7 (a): for coprime affine residues `C₁, C₂` modulo `Q` with
`f₁ ≤ f₂ < Q`, as many `1 ≤ z ≤ Q - 1` have `C₁ z ≤ C₂ z` as have `C₂ z < C₁ z`. -/
theorem card_affine_le_eq_card_lt (Q g₁ g₂ f₁ f₂ : ℕ) (hQ : 0 < Q) (hg₁ : Nat.Coprime g₁ Q)
    (hg₂ : Nat.Coprime g₂ Q) (hg : Nat.Coprime (g₂ + (Q - 1) * g₁) Q) (hf : f₁ ≤ f₂)
    (hf₂ : f₂ < Q) :
    ((Finset.Icc 1 (Q - 1)).filter fun z => (g₁ * z + f₁) % Q ≤ (g₂ * z + f₂) % Q).card =
      ((Finset.Icc 1 (Q - 1)).filter fun z => (g₂ * z + f₂) % Q < (g₁ * z + f₁) % Q).card := by
  set C₁ : ℕ → ℕ := fun z => (g₁ * z + f₁) % Q with hC₁
  set C₂ : ℕ → ℕ := fun z => (g₂ * z + f₂) % Q with hC₂
  set E : ℕ → ℕ := fun z => ((g₂ + (Q - 1) * g₁) * z + (f₂ + (Q - 1) * f₁)) % Q with hE
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have key : ∀ z, (0 ≤ (C₂ z : ℤ) - C₁ z → (C₂ z : ℤ) - C₁ z = E z) ∧
      ((C₂ z : ℤ) - C₁ z < 0 → (C₂ z : ℤ) - C₁ z = E z - Q) := by
    intro z
    have l1 : C₁ z < Q := Nat.mod_lt _ hQ
    have l2 : C₂ z < Q := Nat.mod_lt _ hQ
    have l3 : E z < Q := Nat.mod_lt _ hQ
    refine eq_of_dvd_sub_of_bounds ?_ (by omega) (by omega) (by omega) (by omega)
    have m1 : ((C₁ z : ℕ) : ℤ) ≡ (g₁ * z + f₁ : ℤ) [ZMOD Q] := by
      simp only [hC₁]; push_cast; exact Int.mod_modEq _ _
    have m2 : ((C₂ z : ℕ) : ℤ) ≡ (g₂ * z + f₂ : ℤ) [ZMOD Q] := by
      simp only [hC₂]; push_cast; exact Int.mod_modEq _ _
    have m3 : ((E z : ℕ) : ℤ) ≡ ((g₂ + (Q - 1) * g₁) * z + (f₂ + (Q - 1) * f₁) : ℕ) [ZMOD Q] := by
      simp only [hE]; rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    have m4 : (((g₂ + (Q - 1) * g₁) * z + (f₂ + (Q - 1) * f₁) : ℕ) : ℤ) ≡
        (g₂ * z + f₂ : ℤ) - (g₁ * z + f₁) [ZMOD Q] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(g₁ * z + f₁ : ℤ), ?_⟩
      push_cast [Nat.cast_sub (show 1 ≤ Q from hQ)]
      ring
    have := (m3.trans m4).trans (m2.sub m1).symm
    exact (Int.modEq_iff_dvd.mp this.symm)
  -- sums over `range Q`
  have hsum1 := sum_affine_mod Q g₁ f₁ hQ hg₁
  have hsum2 := sum_affine_mod Q g₂ f₂ hQ hg₂
  have hsumE := sum_affine_mod Q _ (f₂ + (Q - 1) * f₁) hQ hg
  set N := ((Finset.range Q).filter fun z => C₂ z < C₁ z).card with hN
  have hD : ∑ z ∈ Finset.range Q, ((C₂ z : ℤ) - C₁ z) =
      ∑ z ∈ Finset.range Q, (E z : ℤ) - Q * N := by
    rw [hN, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : C₂ z < C₁ z
    · rw [(key z).2 (by omega)]; simp [h]
    · rw [(key z).1 (by omega)]; simp [h]
  rw [Finset.sum_sub_distrib] at hD
  have hgauss := Finset.sum_range_id_mul_two Q
  have h2N : 2 * N = Q - 1 := by
    have hz : (∑ z ∈ Finset.range Q, (C₂ z : ℤ)) = ∑ y ∈ Finset.range Q, (y : ℤ) := hsum2
    have hz1 : (∑ z ∈ Finset.range Q, (C₁ z : ℤ)) = ∑ y ∈ Finset.range Q, (y : ℤ) := hsum1
    have hzE : (∑ z ∈ Finset.range Q, (E z : ℤ)) = ∑ y ∈ Finset.range Q, (y : ℤ) := hsumE
    rw [hz, hz1, hzE, sub_self] at hD
    have hg' : (∑ y ∈ Finset.range Q, (y : ℤ)) * 2 = Q * (Q - 1) := by
      have := congrArg (fun m : ℕ => (m : ℤ)) hgauss
      push_cast [Nat.cast_sub (show 1 ≤ Q from hQ)] at this
      exact this
    have : (Q : ℤ) * (2 * N) = Q * (Q - 1) := by linear_combination 2 * hD + hg'
    have := mul_left_cancel₀ hQz.ne' this
    omega
  -- split `range Q` into `0` and `Icc 1 (Q - 1)`
  have hsplit : Finset.range Q = insert 0 (Finset.Icc 1 (Q - 1)) := by
    ext z; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : ¬ C₂ 0 < C₁ 0 := by
    simp only [hC₁, hC₂, mul_zero, zero_add, Nat.mod_eq_of_lt hf₂,
      Nat.mod_eq_of_lt (lt_of_le_of_lt hf hf₂)]
    omega
  have h0' : (0 : ℕ) ∉ Finset.Icc 1 (Q - 1) := by simp
  have hNI : ((Finset.Icc 1 (Q - 1)).filter fun z => C₂ z < C₁ z).card = N := by
    rw [hN, hsplit, Finset.filter_insert]; simp only [h0, ↓reduceIte]
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (Q - 1))
    (fun z => C₁ z ≤ C₂ z)
  have hneg : ((Finset.Icc 1 (Q - 1)).filter fun z => ¬ C₁ z ≤ C₂ z) =
      (Finset.Icc 1 (Q - 1)).filter fun z => C₂ z < C₁ z := by
    ext z; simp only [Finset.mem_filter, not_le]
  rw [hneg, hNI, Nat.card_Icc] at htot
  change ((Finset.Icc 1 (Q - 1)).filter fun z => C₁ z ≤ C₂ z).card =
    ((Finset.Icc 1 (Q - 1)).filter fun z => C₂ z < C₁ z).card
  rw [hNI]
  omega

theorem coprime_affine_diff (p m g₁ g₂ : ℕ) (hp : p.Prime) (hcop : ¬ (p : ℤ) ∣ (g₂ : ℤ) - g₁) :
    Nat.Coprime (g₂ + (p ^ m - 1) * g₁) (p ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  apply Nat.Coprime.pow_right
  apply Nat.coprime_comm.mp
  rw [hp.coprime_iff_not_dvd]
  intro h
  apply hcop
  have h1 : (p : ℤ) ∣ ((g₂ + (p ^ m - 1) * g₁ : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
  have h2 : (p : ℤ) ∣ (p : ℤ) ^ m * g₁ := Dvd.dvd.mul_right (dvd_pow_self _ hm.ne') _
  have h3 := h1.sub h2
  push_cast [Nat.cast_sub (Nat.one_le_pow m p hp.pos)] at h3
  convert h3 using 1; ring

theorem coprime_pow_of_not_dvd (p m g : ℕ) (hp : p.Prime) (hg : ¬ p ∣ g) :
    Nat.Coprime g (p ^ m) :=
  Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hg))

/-- Residues at multiples of `p`: `(g (p z) + f) % (p Q') = p ((g z + f / p) % Q') + f % p`. -/
theorem affine_mod_mul (p Q' g f z : ℕ) (hp : 0 < p) (hQ' : 0 < Q') :
    (g * (p * z) + f) % (p * Q') = p * ((g * z + f / p) % Q') + f % p := by
  set X := g * z + f / p
  have hX : g * (p * z) + f = p * Q' * (X / Q') + (p * (X % Q') + f % p) := by
    have h1 := Nat.div_add_mod X Q'
    have h2 := Nat.div_add_mod f p
    calc g * (p * z) + f = p * (g * z + f / p) + f % p := by
          nth_rewrite 1 [← h2]; ring
      _ = p * (Q' * (X / Q') + X % Q') + f % p := by rw [h1]
      _ = _ := by ring
  rw [hX, Nat.mul_add_mod]
  have h3 : X % Q' < Q' := Nat.mod_lt _ hQ'
  have h4 : f % p < p := Nat.mod_lt _ hp
  have : p * (X % Q') + p ≤ p * Q' := by
    calc p * (X % Q') + p = p * (X % Q' + 1) := by ring
      _ ≤ p * Q' := Nat.mul_le_mul_left _ h3
  exact Nat.mod_eq_of_lt (by omega)

theorem mul_add_le_iff {p a b s t : ℕ} (hs : s ≤ t) (ht : t < p) :
    p * a + s ≤ p * b + t ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hab
    have : p * (b + 1) ≤ p * a := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at this
    omega
  · intro h
    have := Nat.mul_le_mul_left p h
    omega

theorem card_filter_split (q : ℕ) (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (I.filter fun z => ¬ q ∣ z ∧ P z).card + (I.filter fun z => q ∣ z ∧ P z).card =
      (I.filter P).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := I.filter P) (fun z => q ∣ z),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 2 <;> ext z <;> simp only [Finset.mem_filter] <;> tauto

end RepetendTableClosed

open RepetendTableClosed

set_option linter.unusedVariables false in
/-- **Sign balance for differences of shifted linear residues.** Let $p$ be prime, $j \ge 1$ and
$Q = p^j$. Let $g_1, g_2, f_1, f_2$ be natural numbers with $g_1, g_2 < Q$ and $f_1 \le f_2 < Q$
such that $p$ divides none of $g_1$, $g_2$, $g_2 - g_1$, and let $e_1, e_2$ be reals with
$0 < e_1 < e_2 < 1$. For natural $z$ put $c_i(z) = ((g_i z + f_i) \bmod Q) + e_i$ and
$d(z) = c_2(z) - c_1(z)$. Then (a) among $1 \le z \le Q - 1$, the number of $z$ with $d(z) > 0$
equals the number with $d(z) < 0$; and (b) if $f_1 \equiv 0 \pmod p$ or
$f_1 \equiv f_2 \pmod p$, the same holds among the $z$ with $1 \le z \le Q - 1$ and $p \nmid z$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 7 (`integers-2025-A26-thm-7`). -/
theorem sign_balance_shifted_linear_residues (p j : ℕ) (hp : p.Prime) (hj : 0 < j)
    (g₁ g₂ f₁ f₂ : ℕ) (hg₁ : g₁ < p ^ j)
    (hg₂ : g₂ < p ^ j) (hf : f₁ ≤ f₂) (hf₂ : f₂ < p ^ j) (hcop₁ : ¬ p ∣ g₁)
    (hcop₂ : ¬ p ∣ g₂) (hcop : ¬ (p : ℤ) ∣ (g₂ : ℤ) - g₁) (e₁ e₂ : ℝ) (he₁ : 0 < e₁)
    (he : e₁ < e₂) (he₂ : e₂ < 1) :
    let d : ℕ → ℝ := fun z =>
      ((((g₂ * z + f₂) % p ^ j : ℕ) : ℝ) + e₂) - ((((g₁ * z + f₁) % p ^ j : ℕ) : ℝ) + e₁)
    ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => 0 < d z)).card =
        ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => d z < 0)).card ∧
      (f₁ % p = 0 ∨ f₁ % p = f₂ % p →
        ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => ¬ p ∣ z ∧ 0 < d z)).card =
          ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => ¬ p ∣ z ∧ d z < 0)).card) := by
  intro d
  have hp0 := hp.pos
  have hQ : 0 < p ^ j := pow_pos hp0 j
  have hpos : ∀ z, 0 < d z ↔ (g₁ * z + f₁) % p ^ j ≤ (g₂ * z + f₂) % p ^ j := by
    intro z
    simp only [d]
    constructor
    · intro h
      by_contra h'
      have : (((g₂ * z + f₂) % p ^ j : ℕ) : ℝ) + 1 ≤ ((g₁ * z + f₁) % p ^ j : ℕ) := by
        exact_mod_cast (by omega : (g₂ * z + f₂) % p ^ j + 1 ≤ (g₁ * z + f₁) % p ^ j)
      linarith
    · intro h
      have : (((g₁ * z + f₁) % p ^ j : ℕ) : ℝ) ≤ ((g₂ * z + f₂) % p ^ j : ℕ) := by
        exact_mod_cast h
      linarith
  have hneg : ∀ z, d z < 0 ↔ (g₂ * z + f₂) % p ^ j < (g₁ * z + f₁) % p ^ j := by
    intro z
    simp only [d]
    constructor
    · intro h
      by_contra h'
      have : (((g₁ * z + f₁) % p ^ j : ℕ) : ℝ) ≤ ((g₂ * z + f₂) % p ^ j : ℕ) := by
        exact_mod_cast (by omega : (g₁ * z + f₁) % p ^ j ≤ (g₂ * z + f₂) % p ^ j)
      linarith
    · intro h
      have : (((g₂ * z + f₂) % p ^ j : ℕ) : ℝ) + 1 ≤ ((g₁ * z + f₁) % p ^ j : ℕ) := by
        exact_mod_cast (by omega : (g₂ * z + f₂) % p ^ j + 1 ≤ (g₁ * z + f₁) % p ^ j)
      linarith
  have core := card_affine_le_eq_card_lt (p ^ j) g₁ g₂ f₁ f₂ hQ
    (coprime_pow_of_not_dvd p j g₁ hp hcop₁) (coprime_pow_of_not_dvd p j g₂ hp hcop₂)
    (coprime_affine_diff p j g₁ g₂ hp hcop) hf hf₂
  have ha : ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => 0 < d z)).card =
      ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => d z < 0)).card := by
    rw [Finset.filter_congr (fun z _ => hpos z), Finset.filter_congr (fun z _ => hneg z)]
    exact core
  refine ⟨ha, fun hcond => ?_⟩
  -- multiples of `p`
  set Q' := p ^ (j - 1) with hQ'
  have hQQ : p ^ j = p * Q' := by
    rw [hQ', ← pow_succ']; congr 1; omega
  have hQ'0 : 0 < Q' := pow_pos hp0 _
  have hs : f₁ % p ≤ f₂ % p := by rcases hcond with h | h <;> omega
  have hs2 : f₂ % p < p := Nat.mod_lt _ hp0
  have core' := card_affine_le_eq_card_lt Q' g₁ g₂ (f₁ / p) (f₂ / p) hQ'0
    (coprime_pow_of_not_dvd p _ g₁ hp hcop₁) (coprime_pow_of_not_dvd p _ g₂ hp hcop₂)
    (coprime_affine_diff p _ g₁ g₂ hp hcop) (Nat.div_le_div_right hf)
    ((Nat.div_lt_iff_lt_mul hp0).mpr (by rw [mul_comm, ← hQQ]; exact hf₂))
  have hbij : ∀ (R : ℕ → ℕ → Prop) [∀ a b, Decidable (R a b)],
      (∀ a b, R (p * a + f₁ % p) (p * b + f₂ % p) ↔ R a b) →
      ((Finset.Icc 1 (p ^ j - 1)).filter fun z =>
          p ∣ z ∧ R ((g₁ * z + f₁) % p ^ j) ((g₂ * z + f₂) % p ^ j)).card =
        ((Finset.Icc 1 (Q' - 1)).filter fun z =>
          R ((g₁ * z + f₁ / p) % Q') ((g₂ * z + f₂ / p) % Q')).card := by
    intro R _ hR
    symm
    refine Finset.card_bij (fun z _ => p * z) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzI, hzR⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hzI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p z, ?_⟩
      · have := Nat.mul_le_mul_left p (show 1 ≤ z by omega)
        omega
      · have : p * z + p ≤ p * Q' := by
          calc p * z + p = p * (z + 1) := by ring
            _ ≤ p * Q' := Nat.mul_le_mul_left _ (by omega)
        rw [hQQ]; omega
      · rw [hQQ, affine_mod_mul p Q' g₁ f₁ z hp0 hQ'0, affine_mod_mul p Q' g₂ f₂ z hp0 hQ'0, hR]
        exact hzR
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp0 h
    · intro z hz
      obtain ⟨hzI, ⟨z', rfl⟩, hzR⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hzI
      refine ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos z' with rfl | h
        · simp at h1
        · exact h
      · by_contra hz'
        have : p * Q' ≤ p * z' := Nat.mul_le_mul_left _ (by omega)
        rw [hQQ] at h2; omega
      · rw [hQQ, affine_mod_mul p Q' g₁ f₁ z' hp0 hQ'0, affine_mod_mul p Q' g₂ f₂ z' hp0 hQ'0,
          hR] at hzR
        exact hzR
  have hle := hbij (fun a b => a ≤ b) (fun a b => mul_add_le_iff hs hs2)
  have hlt := hbij (fun a b => b < a)
    (fun a b => by rw [← not_le, ← not_le, mul_add_le_iff hs hs2])
  have sp1 := card_filter_split p (Finset.Icc 1 (p ^ j - 1))
    (fun z => (g₁ * z + f₁) % p ^ j ≤ (g₂ * z + f₂) % p ^ j)
  have sp2 := card_filter_split p (Finset.Icc 1 (p ^ j - 1))
    (fun z => (g₂ * z + f₂) % p ^ j < (g₁ * z + f₁) % p ^ j)
  rw [Finset.filter_congr (fun z _ => and_congr_right' (hpos z)),
    Finset.filter_congr (fun z _ => and_congr_right' (hneg z))]
  omega

namespace RepetendTableClosed

/-- Number of square roots of `1` in `ZMod n`. -/
noncomputable def sqrtOneCount (n : ℕ) : ℕ := Nat.card {x : ZMod n // x ^ 2 = 1}

theorem sqrtOneCount_mul {a b : ℕ} (h : Nat.Coprime a b) :
    sqrtOneCount (a * b) = sqrtOneCount a * sqrtOneCount b := by
  unfold sqrtOneCount
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine ((ZMod.chineseRemainder h).toEquiv.subtypeEquiv (p := fun x => x ^ 2 = 1)
    (q := fun y : ZMod a × ZMod b => y.1 ^ 2 = 1 ∧ y.2 ^ 2 = 1) ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun x : ZMod a => x ^ 2 = 1)
      (q := fun x : ZMod b => x ^ 2 = 1))
  intro x
  rw [← Prod.mk.injEq, ← Prod.pow_mk]
  simp only [Prod.mk.eta, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← Prod.one_eq_mk]
  rw [← map_pow, ← map_one (ZMod.chineseRemainder h)]
  exact (ZMod.chineseRemainder h).injective.eq_iff.symm

/-- Number of `0 ≤ v < n` with `v ^ 2 ≡ 1 (mod n)`. -/
def sqrtOneNat (n : ℕ) : ℕ := ((Finset.range n).filter fun v => v ^ 2 ≡ 1 [MOD n]).card

theorem sqrtOneNat_eq (n : ℕ) (hn : 0 < n) : sqrtOneNat n = sqrtOneCount n := by
  have : NeZero n := ⟨hn.ne'⟩
  classical
  unfold sqrtOneNat sqrtOneCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun v _ => (v : ZMod n)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨-, hv⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv
    push_cast at this
    exact this
  · intro v hv w hw h
    have hv' := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have hw' := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt hw'] at h
    exact h
  · intro x hx
    have hx2 := (Finset.mem_filter.mp hx).2
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩,
      ZMod.natCast_zmod_val x⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx2

theorem sqrtOneNat_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    sqrtOneNat (a * b) = sqrtOneNat a * sqrtOneNat b := by
  rw [sqrtOneNat_eq _ (Nat.mul_pos ha hb), sqrtOneNat_eq _ ha, sqrtOneNat_eq _ hb,
    sqrtOneCount_mul h]

theorem modEq_one_iff_dvd (n v : ℕ) : v ^ 2 ≡ 1 [MOD n] ↔ (n : ℤ) ∣ ((v : ℤ) - 1) * (v + 1) := by
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd]
  push_cast
  constructor <;> intro h <;> convert h using 1 <;> ring

theorem sqrtOneNat_odd_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    sqrtOneNat (p ^ k) = 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hP : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow hk.ne' p)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hset : ((Finset.range (p ^ k)).filter fun v => v ^ 2 ≡ 1 [MOD p ^ k]) =
      {1, p ^ k - 1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      modEq_one_iff_dvd]
    constructor
    · rintro ⟨hv, hd⟩
      push_cast at hd
      by_cases h1 : (p : ℤ) ∣ (v : ℤ) - 1
      · have h2 : ¬ (p : ℤ) ∣ (v : ℤ) + 1 := by
          intro h2
          have h3 : (p : ℤ) ∣ 2 := by
            have := h2.sub h1; convert this using 1; ring
          have := Int.le_of_dvd (by norm_num) h3
          omega
        have := hpz.pow_dvd_of_dvd_mul_right k h2 hd
        left
        obtain ⟨c, hc⟩ := this
        have hc0 : c = 0 := by
          by_contra hc0
          rcases lt_or_gt_of_ne hc0 with hc0 | hc0
          · have : (p : ℤ) ^ k * c ≤ (p : ℤ) ^ k * (-1) :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            have : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
            omega
          · have : (p : ℤ) ^ k * 1 ≤ (p : ℤ) ^ k * c :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            have : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
            omega
        subst hc0
        omega
      · have := hpz.pow_dvd_of_dvd_mul_left k h1 hd
        right
        obtain ⟨c, hc⟩ := this
        have hpk : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
        have hc1 : c = 1 := by
          rcases lt_trichotomy c 1 with hc1 | hc1 | hc1
          · have : c ≤ 0 := by omega
            have : (p : ℤ) ^ k * c ≤ (p : ℤ) ^ k * 0 :=
              mul_le_mul_of_nonneg_left this (by positivity)
            omega
          · exact hc1
          · have : (p : ℤ) ^ k * 2 ≤ (p : ℤ) ^ k * c :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            omega
        subst hc1
        omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · refine ⟨by omega, ?_⟩
        push_cast [Nat.cast_sub (by omega : 1 ≤ p ^ k)]
        exact ⟨(p : ℤ) ^ k - 2, by ring⟩
  unfold sqrtOneNat
  rw [hset, Finset.card_pair (by omega)]

theorem eq_of_dvd_le_two_mul {T b : ℤ} (hT : 0 < T) (h : T ∣ b) (h0 : 0 ≤ b) (h2 : b ≤ 2 * T) :
    b = 0 ∨ b = T ∨ b = 2 * T := by
  obtain ⟨c, rfl⟩ := h
  have hc0 : 0 ≤ c := by
    by_contra hc
    have : T * c ≤ T * (-1) := mul_le_mul_of_nonneg_left (by omega) hT.le
    omega
  have hc2 : c ≤ 2 := by
    by_contra hc
    have : T * 3 ≤ T * c := mul_le_mul_of_nonneg_left (by omega) hT.le
    omega
  interval_cases c
  · left; ring
  · right; left; ring
  · right; right; ring

theorem sqrtOneNat_two_pow (m : ℕ) : sqrtOneNat (2 ^ (m + 3)) = 4 := by
  set T := 2 ^ (m + 1) with hT
  have hT2 : 2 ≤ T := by
    rw [hT]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (m + 3) = 4 * T := by rw [hT]; ring
  have hTz : (T : ℤ) = 2 ^ (m + 1) := by rw [hT]; push_cast; ring
  have hset : ((Finset.range (2 ^ (m + 3))).filter fun v => v ^ 2 ≡ 1 [MOD 2 ^ (m + 3)]) =
      {1, 2 * T - 1, 2 * T + 1, 4 * T - 1} := by
    rw [h4]
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      modEq_one_iff_dvd]
    constructor
    · rintro ⟨hv, hd⟩
      obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' v <;> subst ha
      · exfalso
        have he : (((2 * a : ℕ) : ℤ) - 1) * (((2 * a : ℕ) : ℤ) + 1) = 4 * (a : ℤ) ^ 2 - 1 := by
          push_cast; ring
        rw [he] at hd
        have : (2 : ℤ) ∣ 4 * (a : ℤ) ^ 2 - 1 := dvd_trans ⟨2 * T, by push_cast; ring⟩ hd
        omega
      · have he : (((2 * a + 1 : ℕ) : ℤ) - 1) * (((2 * a + 1 : ℕ) : ℤ) + 1) =
            4 * ((a : ℤ) * (a + 1)) := by push_cast; ring
        rw [he, Nat.cast_mul] at hd
        have hd' : (T : ℤ) ∣ (a : ℤ) * (a + 1) :=
          (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp (by simpa using hd)
        rw [hTz] at hd'
        have hTpos : (0 : ℤ) < 2 ^ (m + 1) := by positivity
        have hv' : (a : ℤ) < 2 * 2 ^ (m + 1) := by rw [← hTz]; omega
        by_cases h2 : (2 : ℤ) ∣ (a : ℤ)
        · have h2' : ¬ (2 : ℤ) ∣ (a : ℤ) + 1 := by omega
          have := Int.prime_two.pow_dvd_of_dvd_mul_right (m + 1) h2' hd'
          rcases eq_of_dvd_le_two_mul hTpos this (by positivity) (by omega) with h | h | h
          · left; omega
          · right; right; left; rw [← hTz] at h; omega
          · omega
        · have := Int.prime_two.pow_dvd_of_dvd_mul_left (m + 1) h2 hd'
          rcases eq_of_dvd_le_two_mul hTpos this (by positivity) (by omega) with h | h | h
          · omega
          · right; left; rw [← hTz] at h; omega
          · right; right; right; rw [← hTz] at h; omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · refine ⟨by omega, ?_⟩
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * T)]
        exact ⟨(T : ℤ) - 1, by ring⟩
      · refine ⟨by omega, ?_⟩
        push_cast
        exact ⟨(T : ℤ) + 1, by ring⟩
      · refine ⟨by omega, ?_⟩
        push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * T)]
        exact ⟨4 * (T : ℤ) - 2, by ring⟩
  unfold sqrtOneNat
  rw [hset, Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]

/-- `2 ^ (f + min 2 (e - 1))`, with `e = v₂(L)` and `f` the number of odd prime factors of `L`. -/
def sqrtOneFormula (L : ℕ) : ℕ :=
  2 ^ ((L.primeFactors.filter Odd).card + min 2 (L.factorization 2 - 1))

theorem sqrtOneFormula_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    sqrtOneFormula (a * b) = sqrtOneFormula a * sqrtOneFormula b := by
  unfold sqrtOneFormula
  rw [← pow_add, h.primeFactors_mul, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h.disjoint_primeFactors),
    Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
  have h2 : a.factorization 2 = 0 ∨ b.factorization 2 = 0 := by
    by_contra hc
    push Not at hc
    have h2a := Nat.dvd_of_factorization_pos hc.1
    have h2b := Nat.dvd_of_factorization_pos hc.2
    have := Nat.le_of_dvd one_pos ((Nat.Coprime.gcd_eq_one h) ▸ Nat.dvd_gcd h2a h2b)
    omega
  congr 1
  omega

theorem sqrtOneFormula_odd_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    sqrtOneFormula (p ^ k) = 2 := by
  unfold sqrtOneFormula
  rw [Nat.primeFactors_prime_pow hk.ne' hp, hp.factorization_pow, Finsupp.single_apply]
  have : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  rw [Finset.filter_singleton]
  simp only [this, ↓reduceIte, Finset.card_singleton, hp2]
  norm_num

theorem sqrtOneFormula_two_pow (k : ℕ) (hk : 0 < k) :
    sqrtOneFormula (2 ^ k) = 2 ^ min 2 (k - 1) := by
  unfold sqrtOneFormula
  rw [Nat.primeFactors_prime_pow hk.ne' Nat.prime_two, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same]
  simp

theorem sqrtOneNat_eq_formula (L : ℕ) (hL : 0 < L) : sqrtOneNat L = sqrtOneFormula L := by
  induction L using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    by_cases hp2 : p = 2
    · subst hp2
      rw [sqrtOneFormula_two_pow k hk]
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · unfold sqrtOneNat; decide
      · unfold sqrtOneNat; decide
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        rw [sqrtOneNat_two_pow]
        rw [show min 2 (m + 3 - 1) = 2 by omega]
        norm_num
    · rw [sqrtOneNat_odd_prime_pow p k hp hp2 hk, sqrtOneFormula_odd_prime_pow p k hp hp2 hk]
  | zero => omega
  | one =>
    unfold sqrtOneNat sqrtOneFormula
    simp only [Nat.primeFactors_one, Finset.filter_empty, Finset.card_empty,
      Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    decide
  | coprime a b ha hb hab iha ihb =>
    rw [sqrtOneNat_mul (by omega) (by omega) hab, sqrtOneFormula_mul (by omega) (by omega) hab,
      iha (by omega), ihb (by omega)]

end RepetendTableClosed

open RepetendTableClosed

/-- **Units modulo $L$ whose square is not $1$.** Let $L \ge 1$, let $e$ be the exponent of $2$
in $L$ and let $f$ be the number of distinct odd prime factors of $L$. Then the number of
integers $0 \le j < L$ with $\gcd(j, L) = 1$ and $j^2 \not\equiv 1 \pmod{L}$ is
$\varphi(L) - 2^{f + g(e)}$, where $g(e) = \max(0, \min(2, e - 1))$.

In the paper these $j$ index the Class A columns of a repetend table.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 2 (`integers-2025-A26-thm-2`). -/
theorem card_coprime_not_sq_modEq_one (L : ℕ) (hL : 0 < L) :
    ((Finset.range L).filter fun j => Nat.Coprime j L ∧ ¬ j ^ 2 ≡ 1 [MOD L]).card =
      L.totient - 2 ^ ((L.primeFactors.filter Odd).card + min 2 (L.factorization 2 - 1)) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range L).filter fun j => Nat.Coprime j L) (fun j => j ^ 2 ≡ 1 [MOD L])
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have htot : ((Finset.range L).filter fun j => Nat.Coprime j L).card = L.totient := by
    rw [Nat.totient]
    congr 1
    ext j
    simp only [Finset.mem_filter, Nat.coprime_comm]
  have hsq : ((Finset.range L).filter fun j => Nat.Coprime j L ∧ j ^ 2 ≡ 1 [MOD L]) =
      (Finset.range L).filter fun j => j ^ 2 ≡ 1 [MOD L] := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, h2⟩
      have := Nat.ModEq.gcd_eq h2
      rw [Nat.gcd_one_left] at this
      exact (Nat.coprime_pow_left_iff (by norm_num) j L).mp this
  have hcnt := sqrtOneNat_eq_formula L hL
  unfold sqrtOneNat sqrtOneFormula at hcnt
  rw [hsq, htot, hcnt] at hsplit
  omega

namespace RepetendTableClosed

/-- In a finite cyclic group every element of order `L` is a power `b ^ i` of a fixed element `b`
of order `L`, with `i < L` prime to `L`. -/
theorem exists_pow_eq_of_orderOf_eq {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {b c : G} {L : ℕ} (hL : 0 < L) (hb : orderOf b = L) (hc : orderOf c = L) :
    ∃ i < L, Nat.Coprime i L ∧ b ^ i = c := by
  classical
  have := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) hL
  set S := (Finset.range L).image fun i => b ^ i
  have hinj : Set.InjOn (fun i => b ^ i) ↑(Finset.range L) := by
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact pow_injOn_Iio_orderOf (x := b) (by rw [hb]; exact hi) (by rw [hb]; exact hj) h
  have hS : S.card = L := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : S ⊆ Finset.univ.filter fun a : G => a ^ L = 1 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, ← hb, pow_orderOf_eq_one, one_pow]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hS]; exact hle)
  have hcm : c ∈ Finset.univ.filter fun a : G => a ^ L = 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hc]; exact pow_orderOf_eq_one c⟩
  rw [← heq] at hcm
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hcm
  refine ⟨i, Finset.mem_range.mp hi, ?_, rfl⟩
  by_cases hi0 : i = 0
  · subst hi0
    simp only [pow_zero, orderOf_one] at hc
    subst hc
    exact Nat.coprime_zero_left 1 |>.mpr rfl
  rw [orderOf_pow' b hi0, hb] at hc
  have hg : Nat.gcd L i = 1 := by
    have hpos : 0 < Nat.gcd L i := Nat.gcd_pos_of_pos_left _ hL
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left L i)
    rw [hc] at this
    exact Nat.eq_of_mul_eq_mul_left hL (this.trans (mul_one L).symm)
  exact Nat.coprime_comm.mp hg

theorem int_eq_zero_of_zmod {n : ℕ} {t : ℤ} (h : ((t : ℤ) : ZMod n) = 0) (h1 : -(n : ℤ) < t)
    (h2 : t < n) : t = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd t n).mp h) (abs_lt.mpr ⟨h1, h2⟩)

/-- The per-row identities behind Theorem 4: for `c` of order `6 d` modulo `n = p^k`
(`p ≡ 1 (mod 6)`), with `K = c + (c^(2d+1) mod n) + (c^(4d+1) mod n)`, `K ∈ {n, 2n}` and both
digit differences `r_d - r_{2d}` and `r_{5d} - r_{4d}` equal `K / n - 1`. -/
theorem class_b_row (p k d c : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1) (hk : 0 < k) (hd : 0 < d)
    (hc : orderOf (c : ZMod (p ^ k)) = 6 * d) (hcn : c < p ^ k) :
    let n := p ^ k
    let K : ℤ := (c : ℤ) + ((c ^ (2 * d + 1) % n : ℕ) : ℤ) + ((c ^ (4 * d + 1) % n : ℕ) : ℤ)
    (K = n ∨ K = 2 * n) ∧
      (n : ℤ) * (((c ^ (d + 1) / n % c : ℕ) : ℤ) - ((c ^ (2 * d + 1) / n % c : ℕ) : ℤ)) =
        K - n ∧
      (n : ℤ) * (((c ^ (5 * d + 1) / n % c : ℕ) : ℤ) - ((c ^ (4 * d + 1) / n % c : ℕ) : ℤ)) =
        K - n := by
  intro n K
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  have hn7 : 7 ≤ n := le_trans hp7 (Nat.le_self_pow hk.ne' p)
  have hn0 : 0 < n := by omega
  have : Fact (1 < n) := ⟨by omega⟩
  set x : ZMod n := (c : ZMod n) with hx
  set y := x ^ d with hy
  have hyo : orderOf y = 6 := by
    rw [hy, orderOf_pow' x hd.ne', hc, Nat.gcd_mul_left_left]
    exact Nat.mul_div_cancel _ hd
  obtain ⟨hy2, hy3⟩ := orderOf_eq_six_rel hp hp6 hk y hyo
  have hcast : ∀ s, (((c ^ s % n : ℕ) : ℤ) : ZMod n) = x ^ s := by
    intro s; rw [Int.cast_natCast, ZMod.natCast_mod, Nat.cast_pow]
  have hcastc : (((c : ℕ) : ℤ) : ZMod n) = x := by rw [Int.cast_natCast]
  have pos : ∀ s, 0 < c ^ s % n := fun s =>
    pow_mod_pos_of_orderOf (N := n) (c := c) (by rw [hc]; omega) s
  have lt : ∀ s, c ^ s % n < n := fun s => Nat.mod_lt _ hn0
  have e2d : x ^ (2 * d) = y ^ 2 := by rw [hy, ← pow_mul, mul_comm]
  have e4d : x ^ (4 * d) = y ^ 4 := by rw [hy, ← pow_mul, mul_comm]
  have e5d : x ^ (5 * d) = y ^ 5 := by rw [hy, ← pow_mul, mul_comm]
  have ed1 : x ^ (d + 1) = y * x := by rw [hy, pow_succ]
  have e2d1 : x ^ (2 * d + 1) = y ^ 2 * x := by rw [pow_succ, e2d]
  have e4d1 : x ^ (4 * d + 1) = y ^ 4 * x := by rw [pow_succ, e4d]
  have e5d1 : x ^ (5 * d + 1) = y ^ 5 * x := by rw [pow_succ, e5d]
  -- the residue relations
  have R1 : ((c ^ (2 * d) % n : ℕ) : ℤ) = ((c ^ d % n : ℕ) : ℤ) - 1 := by
    have := int_eq_zero_of_zmod (n := n)
      (t := ((c ^ (2 * d) % n : ℕ) : ℤ) - ((c ^ d % n : ℕ) : ℤ) + 1)
      (by push_cast only [Int.cast_sub, Int.cast_add, Int.cast_one]
          rw [hcast, hcast, e2d]; linear_combination hy2)
      (by have := lt d; have := pos (2 * d); omega) (by have := lt (2 * d); have := pos d; omega)
    linarith
  have R2 : ((c ^ (d + 1) % n : ℕ) : ℤ) + ((c ^ (4 * d + 1) % n : ℕ) : ℤ) = n := by
    have := int_eq_zero_of_zmod (n := n)
      (t := ((c ^ (d + 1) % n : ℕ) : ℤ) + ((c ^ (4 * d + 1) % n : ℕ) : ℤ) - n)
      (by push_cast only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
          rw [← Int.cast_natCast (R := ZMod n),
            ← Int.cast_natCast (R := ZMod n) (c ^ (4 * d + 1) % n), hcast, hcast,
            ZMod.natCast_self, ed1, e4d1]
          linear_combination x * y * hy3)
      (by have := pos (d + 1); have := pos (4 * d + 1); omega)
      (by have := lt (d + 1); have := lt (4 * d + 1); omega)
    linarith
  have R3 : ((c ^ (4 * d) % n : ℕ) : ℤ) = ((c ^ (5 * d) % n : ℕ) : ℤ) - 1 := by
    have := int_eq_zero_of_zmod (n := n)
      (t := ((c ^ (4 * d) % n : ℕ) : ℤ) - ((c ^ (5 * d) % n : ℕ) : ℤ) + 1)
      (by push_cast only [Int.cast_sub, Int.cast_add, Int.cast_one]
          rw [hcast, hcast, e4d, e5d]; linear_combination (y - y ^ 2) * hy3 + hy2)
      (by have := lt (5 * d); have := pos (4 * d); omega)
      (by have := lt (4 * d); have := pos (5 * d); omega)
    linarith
  have R4 : ((c ^ (5 * d + 1) % n : ℕ) : ℤ) + ((c ^ (2 * d + 1) % n : ℕ) : ℤ) = n := by
    have := int_eq_zero_of_zmod (n := n)
      (t := ((c ^ (5 * d + 1) % n : ℕ) : ℤ) + ((c ^ (2 * d + 1) % n : ℕ) : ℤ) - n)
      (by push_cast only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
          rw [← Int.cast_natCast (R := ZMod n),
            ← Int.cast_natCast (R := ZMod n) (c ^ (2 * d + 1) % n), hcast, hcast,
            ZMod.natCast_self, e5d1, e2d1]
          linear_combination x * y ^ 2 * hy3)
      (by have := pos (5 * d + 1); have := pos (2 * d + 1); omega)
      (by have := lt (5 * d + 1); have := lt (2 * d + 1); omega)
    linarith
  have hKdvd : (n : ℤ) ∣ K := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [K]
    push_cast only [Int.cast_add]
    rw [hcastc, hcast, hcast, e2d1, e4d1]
    linear_combination x * y * hy3 + x * hy2
  have hK : K = n ∨ K = 2 * n := by
    obtain ⟨m, hm⟩ := hKdvd
    have h1 : 0 < K := by simp only [K]; have := pos (2 * d + 1); omega
    have h2 : K < 3 * n := by
      simp only [K]; have := lt (2 * d + 1); have := lt (4 * d + 1); omega
    have hm1 : 0 < m := by
      by_contra hm1
      have : (n : ℤ) * m ≤ n * 0 := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    have hm3 : m < 3 := by
      by_contra hm3
      have : (n : ℤ) * 3 ≤ n * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    interval_cases m
    · left; rw [hm, mul_one]
    · right; rw [hm, mul_comm]
  have p1 : c ^ 1 % n = c := by rw [pow_one, Nat.mod_eq_of_lt hcn]
  have nd := n_mul_digit c d n hn0
  have n2d := n_mul_digit c (2 * d) n hn0
  have n4d := n_mul_digit c (4 * d) n hn0
  have n5d := n_mul_digit c (5 * d) n hn0
  refine ⟨hK, ?_, ?_⟩
  · rw [mul_sub, nd, n2d, R1]
    simp only [K]
    linear_combination -R2
  · rw [mul_sub, n5d, n4d, R3]
    simp only [K]
    linear_combination -R4

theorem exists_pow_mod_eq_of_orderOf (p k L b c : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hL : 0 < L)
    (hb : orderOf (b : ZMod (p ^ k)) = L) (hc : orderOf (c : ZMod (p ^ k)) = L)
    (hcn : c < p ^ k) : ∃ i < L, Nat.Coprime i L ∧ b ^ i % p ^ k = c := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have : IsCyclic (ZMod (p ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  have hbu : IsUnit (b : ZMod (p ^ k)) :=
    IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp (by rw [hb]; omega))
  have hcu : IsUnit (c : ZMod (p ^ k)) :=
    IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp (by rw [hc]; omega))
  obtain ⟨i, hi, hcop, he⟩ := exists_pow_eq_of_orderOf_eq hL
    (b := hbu.unit) (c := hcu.unit) (by rw [← orderOf_units]; simpa using hb)
    (by rw [← orderOf_units]; simpa using hc)
  refine ⟨i, hi, hcop, ?_⟩
  have h := congrArg Units.val he
  simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h
  have h' : ((b ^ i % p ^ k : ℕ) : ZMod (p ^ k)) = (c : ZMod (p ^ k)) := by
    rw [ZMod.natCast_mod, Nat.cast_pow, h]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt hcn] at h'
  exact h'

/-- The triple sum of Theorem 4 for the row `c = b^i mod n`. -/
theorem triple_sum_eq (n d b i : ℕ) (hd : 0 < d) (hb : orderOf (b : ZMod n) = 6 * d)
    (hi : Nat.Coprime i (6 * d)) :
    b ^ i % n + b ^ (i + 2 * d) % n + b ^ (i + 4 * d) % n =
      b ^ i % n + (b ^ i % n) ^ (2 * d + 1) % n + (b ^ i % n) ^ (4 * d + 1) % n := by
  have hL : 0 < 6 * d := by omega
  have h3 : ¬ 3 ∣ i := by
    intro h
    have := Nat.Coprime.coprime_dvd_right (show 3 ∣ 6 * d from ⟨2 * d, by ring⟩) hi
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three] at this
    exact this h
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← pow_mul, ← pow_mul]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, (r = 1 ∨ r = 2) ∧ i = 3 * q + r :=
    ⟨i / 3, i % 3, by omega, by omega⟩
  have md : ∀ x m : ℕ, x + 6 * d * m ≡ x [MOD 6 * d] := fun x m => by
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  rcases hr with rfl | rfl
  · have m1 : (3 * q + 1) * (2 * d + 1) ≡ 3 * q + 1 + 2 * d [MOD 6 * d] := by
      rw [show (3 * q + 1) * (2 * d + 1) = 3 * q + 1 + 2 * d + 6 * d * q by ring]
      exact md _ _
    have m2 : (3 * q + 1) * (4 * d + 1) ≡ 3 * q + 1 + 4 * d [MOD 6 * d] := by
      rw [show (3 * q + 1) * (4 * d + 1) = 3 * q + 1 + 4 * d + 6 * d * (2 * q) by ring]
      exact md _ _
    rw [pow_mod_eq_pow_mod_of_modEq hL hb m1, pow_mod_eq_pow_mod_of_modEq hL hb m2]
  · have m1 : (3 * q + 2) * (2 * d + 1) ≡ 3 * q + 2 + 4 * d [MOD 6 * d] := by
      rw [show (3 * q + 2) * (2 * d + 1) = 3 * q + 2 + 4 * d + 6 * d * q by ring]
      exact md _ _
    have m2 : (3 * q + 2) * (4 * d + 1) ≡ 3 * q + 2 + 2 * d [MOD 6 * d] := by
      rw [show (3 * q + 2) * (4 * d + 1) = 3 * q + 2 + 2 * d + 6 * d * (2 * q + 1) by ring]
      exact md _ _
    rw [pow_mod_eq_pow_mod_of_modEq hL hb m1, pow_mod_eq_pow_mod_of_modEq hL hb m2]
    ring

theorem class_b_aux (p k d b : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1) (hk : 0 < k) (hd : 0 < d)
    (hb : orderOf (b : ZMod (p ^ k)) = 6 * d) :
    let n := p ^ k
    let B := (Finset.Ico 1 n).filter fun c => Nat.Coprime c n ∧ orderOf (c : ZMod n) = 6 * d
    (∀ i < 6 * d, Nat.Coprime i (6 * d) →
        (b ^ i % n + b ^ (i + 2 * d) % n + b ^ (i + 4 * d) % n) / n = 1) ↔
      ((B.val.map fun c => c ^ (d + 1) / n % c) = B.val.map fun c => c ^ (2 * d + 1) / n % c) ∧
        ((B.val.map fun c => c ^ (4 * d + 1) / n % c) =
          B.val.map fun c => c ^ (5 * d + 1) / n % c) := by
  intro n B
  have hL : 0 < 6 * d := by omega
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  have hn7 : 7 ≤ n := le_trans hp7 (Nat.le_self_pow hk.ne' p)
  have hn0 : 0 < n := by omega
  have : Fact (1 < n) := ⟨by omega⟩
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
  -- the rows
  have row : ∀ c ∈ B, _ := fun c hc =>
    class_b_row p k d c hp hp6 hk hd (Finset.mem_filter.mp hc).2.2
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).2
  have hmem : ∀ i, Nat.Coprime i (6 * d) → b ^ i % n ∈ B := by
    intro i hi
    have ho : orderOf ((b ^ i % n : ℕ) : ZMod n) = 6 * d := by
      rw [ZMod.natCast_mod, Nat.cast_pow, Nat.Coprime.orderOf_pow (by rw [hb]; exact hi.symm), hb]
    have hu : IsUnit ((b ^ i % n : ℕ) : ZMod n) :=
      IsOfFinOrder.isUnit (orderOf_ne_zero_iff.mp (by rw [ho]; omega))
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ hn0⟩,
      (ZMod.isUnit_iff_coprime _ _).mp hu, ho⟩
    have := pow_mod_pos_of_orderOf (N := n) (c := b) (by rw [hb]; omega) i
    omega
  constructor
  · intro hall
    have hK : ∀ c ∈ B, (c : ℤ) + ((c ^ (2 * d + 1) % n : ℕ) : ℤ) + ((c ^ (4 * d + 1) % n : ℕ) : ℤ)
        = n := by
      intro c hc
      obtain ⟨hcI, -, hco⟩ := Finset.mem_filter.mp hc
      obtain ⟨i, hi, hcop, rfl⟩ := exists_pow_mod_eq_of_orderOf p k (6 * d) b c hp (by omega) hL
        hb hco (Finset.mem_Ico.mp hcI).2
      have h1 := hall i hi hcop
      rw [triple_sum_eq n d b i hd hb hcop] at h1
      obtain ⟨hKv, -, -⟩ := row _ hc
      rcases hKv with h | h
      · exact h
      · exfalso
        have h' : b ^ i % n + (b ^ i % n) ^ (2 * d + 1) % n + (b ^ i % n) ^ (4 * d + 1) % n =
            2 * n := by exact_mod_cast h
        rw [h', Nat.mul_div_cancel _ hn0] at h1
        omega
    constructor
    · refine Multiset.map_congr rfl fun c hc => ?_
      obtain ⟨-, h2, -⟩ := row c hc
      rw [hK c hc, sub_self] at h2
      have := (mul_eq_zero.mp h2).resolve_left hnz
      exact_mod_cast sub_eq_zero.mp this
    · refine Multiset.map_congr rfl fun c hc => ?_
      obtain ⟨-, -, h3⟩ := row c hc
      rw [hK c hc, sub_self] at h3
      have := (mul_eq_zero.mp h3).resolve_left hnz
      exact_mod_cast (sub_eq_zero.mp this).symm
  · rintro ⟨h1, -⟩ i hi hcop
    have hle : ∀ c ∈ B, c ^ (2 * d + 1) / n % c ≤ c ^ (d + 1) / n % c := by
      intro c hc
      obtain ⟨hKv, h2, -⟩ := row c hc
      have : (0 : ℤ) ≤ (n : ℤ) * (((c ^ (d + 1) / n % c : ℕ) : ℤ) -
          ((c ^ (2 * d + 1) / n % c : ℕ) : ℤ)) := by
        rw [h2]; rcases hKv with h | h <;> omega
      have := nonneg_of_mul_nonneg_right this (by exact_mod_cast hn0)
      omega
    have hsum := congrArg Multiset.sum h1
    rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at hsum
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
    set c := b ^ i % n with hc
    have hcB := hmem i hcop
    obtain ⟨hKv, h2, -⟩ := row c hcB
    rw [hall c hcB, sub_self, mul_zero] at h2
    have hKn : (c : ℤ) + ((c ^ (2 * d + 1) % n : ℕ) : ℤ) + ((c ^ (4 * d + 1) % n : ℕ) : ℤ) = n := by
      linarith
    have hKn' : c + c ^ (2 * d + 1) % n + c ^ (4 * d + 1) % n = n := by exact_mod_cast hKn
    rw [triple_sum_eq n d b i hd hb hcop, ← hc, hKn', Nat.div_self hn0]

end RepetendTableClosed

open RepetendTableClosed

/-- **Class B matched columns of repetend tables.** Let $a \ge 1$ and $L = 12a + 6$, let $p$ be a
prime with $p \equiv 1 \pmod L$, let $k \ge 1$ and $n = p^k$, and let $b$ be a natural number of
multiplicative order $L$ modulo $n$; write $b_i = b^i \bmod n$. Let the rows be the integers $c$
with $1 \le c < n$, $\gcd(c, n) = 1$ and multiplicative order $L$ modulo $n$, and let column $j$
be the multiset of the digits $\lfloor c^{j+1}/n \rfloor \bmod c$ over these rows. Then
$\lfloor (b_i + b_{i + L/3} + b_{i + 2L/3})/n \rfloor = 1$ for every $0 \le i < L$ coprime to $L$
if and only if columns $2a + 1$ and $4a + 2$ are equal and columns $8a + 4$ and $10a + 5$ are
equal.

The proportion conjectured in the source is not stated here.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 4 (`integers-2025-A26-thm-4`). -/
theorem repetend_columns_match_iff_triple_sum_eq (p k a b : ℕ) (hp : p.Prime)
    (hk : 0 < k) (ha : 0 < a) (hpL : p % (12 * a + 6) = 1)
    (hb : orderOf (b : ZMod (p ^ k)) = 12 * a + 6) :
    let n := p ^ k
    let L := 12 * a + 6
    let B := (Finset.Ico 1 n).filter fun c => Nat.Coprime c n ∧ orderOf (c : ZMod n) = L
    let C : ℕ → Multiset ℕ := fun j => B.val.map fun c => c ^ (j + 1) / n % c
    (∀ i < L, Nat.Coprime i L →
        (b ^ i % n + b ^ (i + L / 3) % n + b ^ (i + 2 * L / 3) % n) / n = 1) ↔
      (C (2 * a + 1) = C (4 * a + 2) ∧ C (8 * a + 4) = C (10 * a + 5)) := by
  intro n L B C
  have hp6 : p % 6 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (show 6 ∣ 12 * a + 6 from ⟨2 * a + 1, by ring⟩), hpL]
  have hL : L = 6 * (2 * a + 1) := by simp only [L]; ring
  have hL3 : L / 3 = 2 * (2 * a + 1) := by rw [hL]; omega
  have h2L3 : 2 * L / 3 = 4 * (2 * a + 1) := by rw [hL]; omega
  have key := class_b_aux p k (2 * a + 1) b hp hp6 hk (by omega) (by rw [hb]; ring)
  simp only [C, B, hL3, h2L3]
  rw [hL]
  rw [show 4 * a + 2 = 2 * (2 * a + 1) by ring, show 8 * a + 4 = 4 * (2 * a + 1) by ring,
    show 10 * a + 5 = 5 * (2 * a + 1) by ring]
  exact key

end

end MetaMathlibExt
