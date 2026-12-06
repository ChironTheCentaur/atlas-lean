/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_FreyPackage_of_counterexample.lean` (statement only;
https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_of_counterexample.lean):
Copyright (c) 2026 Anthropic, PBC (adapted statement).
Released under the Apache License, Version 2.0; see the upstream LICENSE:
https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/LICENSE
Authors: Anthropic (project attribution in `formalization.yaml`; no per-file author list).
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FreyCurve
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Normalizing a prime-exponent Fermat solution to a Frey package

Given any nontrivial integer solution `a ^ p + b ^ p = c ^ p` with prime `p ≥ 5`, divides out
`gcd a b`, places the unique even entry in the `b`-slot (using oddness of `p` to negate if
needed), and chooses the overall sign so that `a ≡ 3 (mod 4)`.

## Main results

* `FreyPackage.exists_of_fermat_counterexample`: existence of a normalized `FreyPackage` from a
  nonzero prime-exponent (`p ≥ 5`) counterexample to Fermat's Last Theorem.
-/

@[expose] public section

private lemma mk_freyPackage_of_even_b {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpodd : Odd p)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hflt : x ^ p + y ^ p = z ^ p) (hgcd : gcd x y = 1) (hy2 : (y : ZMod 2) = 0) :
    Nonempty FreyPackage := by
  have h2y : (2 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp hy2
  have h2nx : ¬ (2 : ℤ) ∣ x := by
    intro h2x
    have hd : (2 : ℤ) ∣ gcd x y := dvd_gcd h2x h2y
    rw [hgcd] at hd
    omega
  have hxmod : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hcast4 : ∀ r : ℤ, x % 4 = r → (x : ZMod 4) = (r : ZMod 4) := by
    intro r hr
    have hdiv : 4 * (x / 4) + r = x := by omega
    have h4 : (4 : ZMod 4) = 0 := rfl
    calc (x : ZMod 4) = ((4 * (x / 4) + r : ℤ) : ZMod 4) := by rw [hdiv]
      _ = (r : ZMod 4) := by push_cast; rw [h4, zero_mul, zero_add]
  rcases hxmod with h1 | h3
  · have hx4 : (x : ZMod 4) = 1 := by simpa using hcast4 1 h1
    refine ⟨⟨-x, -y, -z, neg_ne_zero.mpr hx, neg_ne_zero.mpr hy, neg_ne_zero.mpr hz,
      p, hp, hp5, ?_, ?_, ?_, ?_⟩⟩
    · rw [hpodd.neg_pow, hpodd.neg_pow, hpodd.neg_pow, ← neg_add, hflt]
    · change (Int.gcd (-x) (-y) : ℤ) = 1
      change (Int.gcd x y : ℤ) = 1 at hgcd
      simpa using hgcd
    · rw [Int.cast_neg, hx4]
      decide
    · rw [Int.cast_neg, hy2, neg_zero]
  · have hx4 : (x : ZMod 4) = 3 := by simpa using hcast4 3 h3
    exact ⟨⟨x, y, z, hx, hy, hz, p, hp, hp5, hflt, hgcd, hx4, hy2⟩⟩

/-- **Normalizing a prime-exponent Fermat solution.** Suppose $a,b,c$ are nonzero integers,
$p$ is a natural prime with $p\ge5$, and $a^p+b^p=c^p$. Then a Frey package exists: a tuple
of nonzero integers $a',b',c'$ satisfying the Fermat equation at a prime exponent at least five,
with $\gcd(a',b')=1$, $a'\equiv3\pmod4$, and $b'\equiv0\pmod2$. The conclusion is existence
of a package, without an explicit equality identifying its exponent with $p$.

Sources: the Frey–Serre proof strategy and the [Imperial College London Fermat project](https://github.com/ImperialCollegeLondon/FLT) for the normalized package and curve model; Anthropic's [Frey package normalization statement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_of_counterexample.lean). -/
public theorem FreyPackage.exists_of_fermat_counterexample (a b c : ℤ) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : a ^ p + b ^ p = c ^ p) : Nonempty FreyPackage := by
  have hp0 : p ≠ 0 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  let g : ℕ := Int.gcd a b
  have hg0 : g ≠ 0 := fun h0 => ha (Int.gcd_eq_zero_iff.mp h0).1
  have hgZ0 : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
  have hgc : (g : ℤ) ∣ c := by
    rw [← Int.pow_dvd_pow_iff hp0, ← h]
    exact dvd_add ((Int.pow_dvd_pow_iff hp0).mpr hga) ((Int.pow_dvd_pow_iff hp0).mpr hgb)
  obtain ⟨a₁, ha₁⟩ := hga
  obtain ⟨b₁, hb₁⟩ := hgb
  obtain ⟨c₁, hc₁⟩ := hgc
  have ha₁_ne : a₁ ≠ 0 := fun h0 => ha (by rw [ha₁, h0, mul_zero])
  have hb₁_ne : b₁ ≠ 0 := fun h0 => hb (by rw [hb₁, h0, mul_zero])
  have hc₁_ne : c₁ ≠ 0 := fun h0 => hc (by rw [hc₁, h0, mul_zero])
  have hFLT₁ : a₁ ^ p + b₁ ^ p = c₁ ^ p := by
    have hmul : (g : ℤ) ^ p * (a₁ ^ p + b₁ ^ p) = (g : ℤ) ^ p * c₁ ^ p := by
      rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← ha₁, ← hb₁, ← hc₁, h]
    exact mul_left_cancel₀ (pow_ne_zero p hgZ0) hmul
  have hgcdab₁ : gcd a₁ b₁ = 1 := by
    let d : ℕ := Int.gcd a₁ b₁
    have hda : (d : ℤ) ∣ a₁ := Int.gcd_dvd_left a₁ b₁
    have hdb : (d : ℤ) ∣ b₁ := Int.gcd_dvd_right a₁ b₁
    have hgda : ((g * d : ℕ) : ℤ) ∣ a := by
      rw [ha₁, Nat.cast_mul]
      exact mul_dvd_mul_left (g : ℤ) hda
    have hgdb : ((g * d : ℕ) : ℤ) ∣ b := by
      rw [hb₁, Nat.cast_mul]
      exact mul_dvd_mul_left (g : ℤ) hdb
    have hgdg : g * d ∣ g := Int.dvd_gcd hgda hgdb
    have hd1 : d ∣ 1 := by
      obtain ⟨k, hk⟩ := hgdg
      refine ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) ?_⟩
      linarith
    have hdeq : d = 1 := Nat.dvd_one.mp hd1
    change (d : ℤ) = 1
    exact_mod_cast hdeq
  have hgcdac₁ : gcd a₁ c₁ = 1 := by
    let d : ℕ := Int.gcd a₁ c₁
    have hda : (d : ℤ) ∣ a₁ := Int.gcd_dvd_left a₁ c₁
    have hdc : (d : ℤ) ∣ c₁ := Int.gcd_dvd_right a₁ c₁
    have hdb : (d : ℤ) ∣ b₁ := by
      rw [← Int.pow_dvd_pow_iff hp0]
      have hbp : b₁ ^ p = c₁ ^ p - a₁ ^ p := eq_sub_of_add_eq' hFLT₁
      rw [hbp]
      exact dvd_sub ((Int.pow_dvd_pow_iff hp0).mpr hdc) ((Int.pow_dvd_pow_iff hp0).mpr hda)
    have hdd : (d : ℤ) ∣ gcd a₁ b₁ := dvd_gcd hda hdb
    rw [hgcdab₁] at hdd
    have hd1 : d = 1 := Nat.dvd_one.mp (Int.ofNat_dvd.mp hdd)
    change (d : ℤ) = 1
    exact_mod_cast hd1
  have hpow2 : ∀ u : ZMod 2, u ^ p = u := by
    intro u
    fin_cases u
    · exact zero_pow hp0
    · exact one_pow p
  have hmod2 : (a₁ : ZMod 2) + (b₁ : ZMod 2) = (c₁ : ZMod 2) := by
    have hc := congrArg (Int.cast (R := ZMod 2)) hFLT₁
    push_cast at hc
    rw [hpow2, hpow2, hpow2] at hc
    exact hc
  have heven : (a₁ : ZMod 2) = 0 ∨ (b₁ : ZMod 2) = 0 ∨ (c₁ : ZMod 2) = 0 := by
    have haux : ∀ x y z : ZMod 2, x + y = z → x = 0 ∨ y = 0 ∨ z = 0 := by decide
    exact haux _ _ _ hmod2
  rcases heven with ha2 | hb2 | hc2
  · exact mk_freyPackage_of_even_b hp hp5 hpodd hb₁_ne ha₁_ne hc₁_ne
      (by rw [add_comm]; exact hFLT₁) (by rw [gcd_comm]; exact hgcdab₁) ha2
  · exact mk_freyPackage_of_even_b hp hp5 hpodd ha₁_ne hb₁_ne hc₁_ne hFLT₁ hgcdab₁ hb2
  · exact mk_freyPackage_of_even_b hp hp5 hpodd ha₁_ne (neg_ne_zero.mpr hc₁_ne)
      (neg_ne_zero.mpr hb₁_ne)
      (by rw [hpodd.neg_pow, hpodd.neg_pow]; linarith)
      (by
        change (Int.gcd a₁ (-c₁) : ℤ) = 1
        change (Int.gcd a₁ c₁ : ℤ) = 1 at hgcdac₁
        simpa using hgcdac₁)
      (by rw [Int.cast_neg, hc2, neg_zero])
