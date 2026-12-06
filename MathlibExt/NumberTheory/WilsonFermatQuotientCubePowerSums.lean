/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.WilsonFermatQuotientCubeDigits

/-!
# Wilson's theorem modulo the cube of an odd prime via power sums

For an odd prime $p$, writing $S_1 = \sum_{i=1}^{p-1} i^{p-1}$ and
$S_2 = \sum_{i=1}^{p-1} (i^{p-1})^2$, establishes Levaillant's power-sum congruence modulo $p^3$:
$$
(p - 1)! \equiv -1 - \frac{S_1^2 + S_2}{2} + (2p + 1) S_1 - (p - 1)\left(\frac{3p}{2} + 1\right)
\pmod{p^3}.
$$

Expanding $i^{p-1} \equiv 1 + p \delta_0(i) + p^2 \delta_1(i) \pmod{p^3}$ reduces the right-hand
side modulo $p^3$ directly to the Fermat-quotient digit congruence of
`wilson_mod_prime_cube_digits`.

## References

* Claire Levaillant, *Wilson's Theorem Modulo $p^2$ Derived from Faulhaber Polynomials*,
  INTEGERS **24** (2024), Article A87, Lemma 3.
-/

set_option autoImplicit false

open Finset

namespace MathlibExt.NumberTheory.WilsonFaulhaberWanted

private def pDigit0 (p i : ℕ) : ℕ := (i ^ (p - 1) - 1) / p % p

private def pDigit1 (p i : ℕ) : ℕ := (i ^ (p - 1) - 1) / p ^ 2 % p

private theorem pow_eq_pDigits {p i : ℕ} (hp : p.Prime) (hi : i ∈ Icc 1 (p - 1)) :
    (i : ZMod (p ^ 3)) ^ (p - 1) =
      1 + (p : ZMod (p ^ 3)) * (pDigit0 p i : ZMod (p ^ 3)) +
        (p : ZMod (p ^ 3)) ^ 2 * (pDigit1 p i : ZMod (p ^ 3)) := by
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  have hi_lt := hi₂.trans_lt (Nat.sub_lt hp.pos Nat.one_pos)
  have hcop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi₁ hi_lt)).symm
  let n := i ^ (p - 1) - 1
  let q := n / p
  have hrem : n % p = 0 := Nat.pow_card_sub_one_sub_one_mod_card hp hcop
  have hquot : p * q = n := by simpa only [hrem, zero_add] using Nat.mod_add_div n p
  have hpow : 1 + n = i ^ (p - 1) := by
    have : 0 < i ^ (p - 1) := pow_pos hi₁ _
    dsimp [n]
    omega
  have he : pDigit1 p i = (q / p) % p := by
    dsimp [pDigit1, q, n]
    rw [Nat.div_div_eq_div_mul, pow_two]
  have hq : pDigit0 p i + p * (pDigit1 p i + p * (q / p / p)) = q := by
    rw [he]
    change q % p + p * ((q / p) % p + p * (q / p / p)) = q
    rw [Nat.mod_add_div, Nat.mod_add_div]
  have hdecomp : i ^ (p - 1) = 1 + p * (pDigit0 p i + p * (pDigit1 p i + p * (q / p / p))) := by
    rw [hq, hquot, hpow]
  have hcast := congrArg (fun m : ℕ ↦ (m : ZMod (p ^ 3))) hdecomp
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hcast
  have hx : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hcast]
  linear_combination (↑(q / p / p) : ZMod (p ^ 3)) * hx

private theorem rhs_twice_eq_in_zmod (p : ℕ) (hp : p.Prime) :
    let R := ZMod (p ^ 3)
    let x : R := p
    let s := Icc 1 (p - 1)
    let S₁ : R := ∑ i ∈ s, (i : R) ^ (p - 1)
    let S₂ : R := ∑ i ∈ s, ((i : R) ^ (p - 1)) ^ 2
    let A : R := ∑ i ∈ s, (pDigit0 p i : R)
    let B : R := ∑ i ∈ s, (pDigit1 p i : R)
    let Q : R := ∑ i ∈ s, (pDigit0 p i : R) ^ 2;
    (-2 : R) - (S₁ ^ 2 + S₂) + 2 * (2 * x + 1) * S₁ - (x - 1) * (3 * x + 2) =
      -2 + 2 * x * A + x ^ 2 * (2 * (A + B) - A ^ 2 - Q) := by
  intro R x s S₁ S₂ A B Q
  have hx : x ^ 3 = 0 := by
    dsimp [x, R]
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcard : (s.card : R) = x - 1 := by
    dsimp [s, x]
    rw [Nat.card_Icc, Nat.sub_add_cancel hp.one_le, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hS₁ : S₁ = (x - 1) + x * A + x ^ 2 * B := by
    calc S₁ = ∑ i ∈ s, (1 + x * (pDigit0 p i : R) + x ^ 2 * (pDigit1 p i : R)) :=
          Finset.sum_congr rfl fun i hi => pow_eq_pDigits hp hi
      _ = (∑ _i ∈ s, (1 : R)) + x * A + x ^ 2 * B := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, B]
      _ = (x - 1) + x * A + x ^ 2 * B := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hS₂ : S₂ = (x - 1) + 2 * x * A + x ^ 2 * (2 * B + Q) := by
    have hterm : ∀ i ∈ s, ((i : R) ^ (p - 1)) ^ 2 =
        1 + 2 * x * (pDigit0 p i : R) +
          x ^ 2 * (2 * (pDigit1 p i : R) + (pDigit0 p i : R) ^ 2) := by
      intro i hi
      rw [pow_eq_pDigits hp hi]
      linear_combination
        (2 * (pDigit0 p i : R) * (pDigit1 p i : R) + x * (pDigit1 p i : R) ^ 2) * hx
    calc S₂ = ∑ i ∈ s, (1 + 2 * x * (pDigit0 p i : R) +
          x ^ 2 * (2 * (pDigit1 p i : R) + (pDigit0 p i : R) ^ 2)) :=
          Finset.sum_congr rfl hterm
      _ = (∑ _i ∈ s, (1 : R)) + 2 * x * A + x ^ 2 * (2 * B + Q) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, B, Q]
      _ = (x - 1) + 2 * x * A + x ^ 2 * (2 * B + Q) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  rw [hS₁, hS₂]
  linear_combination (2 * B - x * B ^ 2 - 2 * A * B) * hx

/-- **Lemma 3**: for an odd prime `p`, with `S₁ = ∑_{i=1}^{p-1} i^(p-1)` and
`S₂ = ∑_{i=1}^{p-1} (i^(p-1))^2`,
`(p - 1)! ≡ -1 - (S₁^2 + S₂)/2 + (2p + 1) S₁ - (p - 1)(3p/2 + 1) (mod p^3)`,
read in `ℚ` through the `p`-adic norm. `p ≠ 2` is added (the formula divides by
`2`; at `p = 2` the difference is `2`).

Source: Claire Levaillant, *Wilson's Theorem Modulo p^2 Derived from Faulhaber
Polynomials*, INTEGERS 24 (2024), Article A87, Lemma 3. -/
public theorem wilson_mod_prime_cube_power_sums (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    padicNorm p ((Nat.factorial (p - 1) : ℚ) -
      (-1 - ((∑ i ∈ Finset.Icc 1 (p - 1), (i : ℚ) ^ (p - 1)) ^ 2 +
          ∑ i ∈ Finset.Icc 1 (p - 1), ((i : ℚ) ^ (p - 1)) ^ 2) / 2 +
        (2 * p + 1) * ∑ i ∈ Finset.Icc 1 (p - 1), (i : ℚ) ^ (p - 1) -
        (p - 1) * (3 / 2 * p + 1))) ≤
      (p : ℚ) ^ (-3 : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let s := Icc 1 (p - 1)
  let S₁Z : ℤ := ∑ i ∈ s, (i : ℤ) ^ (p - 1)
  let S₂Z : ℤ := ∑ i ∈ s, ((i : ℤ) ^ (p - 1)) ^ 2
  let AZ : ℤ := ∑ i ∈ s, (pDigit0 p i : ℤ)
  let BZ : ℤ := ∑ i ∈ s, (pDigit1 p i : ℤ)
  let QZ : ℤ := ∑ i ∈ s, (pDigit0 p i : ℤ) ^ 2
  let z : ℤ :=
    (-2 - (S₁Z ^ 2 + S₂Z) + 2 * (2 * (p : ℤ) + 1) * S₁Z - ((p : ℤ) - 1) * (3 * (p : ℤ) + 2)) -
      (-2 + 2 * (p : ℤ) * AZ + (p : ℤ) ^ 2 * (2 * (AZ + BZ) - AZ ^ 2 - QZ))
  have hz : (↑(p ^ 3 : ℕ) : ℤ) ∣ z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [z, S₁Z, S₂Z, AZ, BZ, QZ]
    push_cast
    exact sub_eq_zero.mpr (rhs_twice_eq_in_zmod p hp)
  have hnorm := (padicNorm.dvd_iff_norm_le (p := p)).mp hz
  have htwo : padicNorm p (2 : ℚ) = 1 := by
    apply (padicNorm.nat_eq_one_iff (p := p) 2).mpr
    exact fun hd ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  let R₁ : ℚ :=
    -1 + p * ∑ i ∈ s, (pDigit0 p i : ℚ) +
      p ^ 2 * ∑ i ∈ s, ((pDigit0 p i : ℚ) + (pDigit1 p i : ℚ)) -
      p ^ 2 / 2 * ((∑ i ∈ s, (pDigit0 p i : ℚ)) ^ 2 + ∑ i ∈ s, (pDigit0 p i : ℚ) ^ 2)
  let R₂ : ℚ :=
    -1 - ((∑ i ∈ s, (i : ℚ) ^ (p - 1)) ^ 2 + ∑ i ∈ s, ((i : ℚ) ^ (p - 1)) ^ 2) / 2 +
      (2 * p + 1) * ∑ i ∈ s, (i : ℚ) ^ (p - 1) - (p - 1) * (3 / 2 * p + 1)
  have hdiff : (z : ℚ) = 2 * (R₂ - R₁) := by
    dsimp [z, R₁, R₂, S₁Z, S₂Z, AZ, BZ, QZ]
    push_cast
    rw [Finset.sum_add_distrib]
    ring
  have hR_norm : padicNorm p (R₂ - R₁) ≤ (p : ℚ) ^ (-3 : ℤ) := by
    rwa [hdiff, padicNorm.mul, htwo, one_mul] at hnorm
  have hW : padicNorm p ((Nat.factorial (p - 1) : ℚ) - R₁) ≤ (p : ℚ) ^ (-3 : ℤ) :=
    wilson_mod_prime_cube_digits p hp hp2
  have hsplit : (Nat.factorial (p - 1) : ℚ) - R₂ =
      ((Nat.factorial (p - 1) : ℚ) - R₁) + -(R₂ - R₁) := by ring
  change padicNorm p ((Nat.factorial (p - 1) : ℚ) - R₂) ≤ _
  rw [hsplit]
  exact le_trans padicNorm.nonarchimedean (max_le hW (by rw [padicNorm.neg]; exact hR_norm))

end MathlibExt.NumberTheory.WilsonFaulhaberWanted
