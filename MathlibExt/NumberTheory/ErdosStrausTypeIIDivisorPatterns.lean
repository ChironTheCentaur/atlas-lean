/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Type II divisor criterion for Erdős–Straus triples

Proves `MetaMathlibExt.erdosStraus_typeII_exists_dvd_sq` (Kyle Bradford, *Elementary Patterns from
the Erdős-Straus Conjecture*, INTEGERS 25 (2025), Article A54, Proposition 4): for a prime `p` and
positive integers `x ≤ y ≤ z` satisfying `4/p = 1/x + 1/y + 1/z` with `p ∣ y`, writing `y = p y'`
and `d = (4 x - p) y' - x` yields `d z = x y`, hence `0 < d ≤ x < p`, `p ∤ d`, `d ∣ x²`,
`⌈p/4⌉ ≤ x ≤ ⌈p/2⌉`, and the two divisor equations.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Divisor criterion necessary for type II Erdős–Straus solutions.** Let $p$ be a prime and let
$x \le y \le z$ be positive integers with $4/p = 1/x + 1/y + 1/z$ and $p \mid y$. Then
$\lceil p/4 \rceil \le x \le \lceil p/2 \rceil$, and there is a positive divisor $d$ of $x^2$ with
$d \le x$, $d \equiv -x \pmod{4x - p}$, $(4x - p)\,y = p(x + d)$ and $(4x - p)\,d\,z = px(x + d)$.

Since $4x > p$, the last two equations say $y = p(x + d)/(4x - p)$ and
$z = p(x + x^2/d)/(4x - p)$.

Source: Kyle Bradford, *Elementary Patterns from the Erdős-Straus Conjecture*, INTEGERS 25 (2025),
Article A54, Proposition 4 (`integers-2025-A54-prop-4`). -/
public theorem erdosStraus_typeII_exists_dvd_sq {p x y z : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y ≤ z) (h : (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) (hpy : p ∣ y) :
    (p + 3) / 4 ≤ x ∧ x ≤ (p + 1) / 2 ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ d ≤ x ∧ (4 * x - p : ℤ) ∣ d + x ∧
        (4 * x - p : ℤ) * y = p * (x + d) ∧ (4 * x - p : ℤ) * d * z = p * x * (x + d) := by
  have hy : 0 < y := hx.trans_le hxy
  have hz : 0 < z := hy.trans_le hyz
  have key : 4 * x * y * z = p * (y * z + x * z + x * y) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
    have hz0 : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
    field_simp at h
    exact_mod_cast (by linear_combination h : (4 * x * y * z : ℚ) = p * (y * z + x * z + x * y))
  have hp4x : p < 4 * x := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_right (y * z) hle, Nat.mul_pos hx hz, Nat.mul_pos hx hy]
  have hxp : x < p := by
    have : 4 * x * (y * z) ≤ 3 * p * (y * z) := by
      nlinarith [Nat.mul_le_mul_left p (Nat.mul_le_mul_right z hxy),
        Nat.mul_le_mul_left p (Nat.mul_le_mul_right y (hxy.trans hyz))]
    have := Nat.le_of_mul_le_mul_right this (Nat.mul_pos hy hz)
    omega
  obtain ⟨y', hy'⟩ := hpy
  have hy'0 : 0 < y' := by
    rcases Nat.eq_zero_or_pos y' with rfl | hpos
    · simp at hy'; omega
    · exact hpos
  have key1 : 4 * x * (p * y') * z = p * (p * y' * z + x * z + x * (p * y')) := by
    rw [← hy']; exact key
  have key2 : 4 * x * y' * z = p * y' * z + x * z + p * x * y' :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by linear_combination key1)
  have key' : ((4 * x - p : ℤ) * y' - x) * z = p * x * y' := by
    have : (4 * x * y' * z : ℤ) = p * y' * z + x * z + p * x * y' := by exact_mod_cast key2
    linear_combination this
  have hD0 : 0 < (4 * x - p : ℤ) * y' - x := by
    have h1 : (0 : ℤ) < p * x * y' := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hp.pos hx) hy'0
    have h2 : (0 : ℤ) < z := by exact_mod_cast hz
    by_contra! hle
    nlinarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = (4 * x - p : ℤ) * y' - x :=
    ⟨_, Int.toNat_of_nonneg hD0.le⟩
  have hdy' : (4 * x - p : ℤ) * y' = x + d := by rw [hd]; ring
  have hdy : (4 * x - p : ℤ) * y = p * (x + d) := by
    rw [hy']; push_cast; linear_combination (p : ℤ) * hdy'
  have hdz' : (d : ℤ) * z = p * x * y' := by rw [hd]; exact key'
  have hdz : (d : ℤ) * z = x * y := by rw [hy']; push_cast; linear_combination hdz'
  have hd0 : 0 < d := by rw [← hd] at hD0; exact_mod_cast hD0
  have hdx_le : d ≤ x := by
    have hdzN : d * z = x * y := by exact_mod_cast hdz
    exact Nat.le_of_mul_le_mul_right (by rw [← hdzN]; exact Nat.mul_le_mul_left d hyz) hy
  have hpd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd0 (hdx_le.trans_lt hxp)
  have hdsq : (d : ℤ) * ((4 * x - p) * z - p * x) = p * x ^ 2 := by
    linear_combination (4 * x - p : ℤ) * hdz' + (p * x : ℤ) * hdy'
  have hdx : d ∣ x ^ 2 := by
    have h1 : d ∣ p * x ^ 2 := by
      have : (d : ℤ) ∣ ((p * x ^ 2 : ℕ) : ℤ) := ⟨_, by push_cast; exact hdsq.symm⟩
      exact_mod_cast this
    exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left h1
  have h2x : 2 * x ≤ p := by
    have hpos : (0 : ℤ) ≤ 4 * x - p := by
      have : (p : ℤ) < 4 * x := by exact_mod_cast hp4x
      linarith
    have h1 : (4 * x - p : ℤ) * 1 ≤ (4 * x - p) * y' :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hy'0) hpos
    have hdxZ : (d : ℤ) ≤ x := by exact_mod_cast hdx_le
    have : (2 * x : ℤ) ≤ p := by linarith
    exact_mod_cast this
  refine ⟨by omega, by omega, d, hd0, hdx, hdx_le, ⟨y', by rw [hdy']; ring⟩, hdy, ?_⟩
  linear_combination (4 * x - p : ℤ) * hdz' + (p * x : ℤ) * hdy'

end

end MetaMathlibExt
