/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.EvenOddCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedResiduePartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedLargePartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedMinimumPartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedResidueClassCompositions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Even and odd compositions and restricted partition identities

Closes all remaining statements in `WantedExt.Combinatorics.Enumerative.EvenOddCompositionsWanted`
from Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal of Integer Sequences 27
(2024), Article 24.6.5:

* Legendre's pentagonal number theorem (`sum_distincts_neg_one_pow_card`, Theorem 1) and
  Nyirenda's distinct-part congruence identities (`sum_distincts_mod_four_mul_neg_one_pow_card`,
  `sum_distincts_mod_two_mul_add_one_neg_one_pow_card`, Theorem 9), proved uniformly via a pure
  polynomial finite Jacobi triple product and formal power series coefficient extraction;
* Corollary 13 (`compositionOddMinusEven_parts_ge_modEq_two_mul_sub`) by scaling reduction to
  `compositionOddMinusEven_parts_gt_one`;
* Franklin's partition identity (`card_partition_franklin`, Theorem 14) via bivariate generating
  functions in `PowerSeries (Polynomial ℤ)`;
* Theorem 16 (`compositionOddMinusEven_huang_eq_sum_monomial`) and Theorem 17
  (`compositionOddMinusEven_parts_lt_eq_sum`) via formal power series in `PowerSeries ℤ`.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

namespace EvenOddCompositionsClosed

open PowerSeries

/-! ### Part 1: Modular PowerSeries helpers (agreement up to degree `N`) -/

private theorem coeff_X_pow_mul_ite {R : Type*} [CommRing R]
    (F : PowerSeries R) (k n : ℕ) :
    coeff n ((X : PowerSeries R) ^ k * F) = if k ≤ n then coeff (n - k) F else 0 :=
  coeff_X_pow_mul' F k n

private theorem coeff_mul_X_pow_ite {R : Type*} [CommRing R]
    (F : PowerSeries R) (k n : ℕ) :
    coeff n (F * (X : PowerSeries R) ^ k) = if k ≤ n then coeff (n - k) F else 0 := by
  rw [mul_comm]
  exact coeff_X_pow_mul_ite F k n

private theorem coeff_X_mul_ite {R : Type*} [CommRing R]
    (F : PowerSeries R) (n : ℕ) :
    coeff n ((X : PowerSeries R) * F) = if 1 ≤ n then coeff (n - 1) F else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul_ite F 1 n

private theorem eq_coeff_le_of_mul_eq_coeff_le {R : Type*} [CommRing R]
    {F G Q : PowerSeries R} {N : ℕ}
    (hQ : PowerSeries.constantCoeff Q = 1)
    (h : ∀ r ≤ N, coeff r (F * Q) = coeff r (G * Q)) :
    ∀ r ≤ N, coeff r F = coeff r G := by
  intro r hr
  suffices h0 : coeff r (F - G) = 0 by
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have hc : coeff r ((F - G) * Q) = 0 := by
      rw [sub_mul, map_sub, h r hr, sub_self]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at hc
    have hprev : ∑ k ∈ Finset.range r, coeff k (F - G) * coeff (r - k) Q = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hkr : k < r := Finset.mem_range.mp hk
        rw [ih k hkr (le_trans (Nat.le_of_lt hkr) hr), zero_mul]
    rw [hprev, zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff, hQ, mul_one] at hc
    exact hc

private theorem coeff_le_mul_congr {R : Type*} [CommRing R]
    {A B C D : PowerSeries R} {N : ℕ}
    (hAB : ∀ r ≤ N, coeff r A = coeff r B)
    (hCD : ∀ r ≤ N, coeff r C = coeff r D) :
    ∀ r ≤ N, coeff r (A * C) = coeff r (B * D) := by
  intro r hr
  rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hAB k (le_trans hkr hr), hCD (r - k) (le_trans (Nat.sub_le r k) hr)]

private theorem coeff_le_one_sub_X_pow {R : Type*} [CommRing R]
    {m N : ℕ} (hm : N < m) :
    ∀ r ≤ N, coeff r (1 - (X : PowerSeries R) ^ m) = coeff r (1 : PowerSeries R) := by
  intro r hr
  rw [map_sub, coeff_X_pow, ite_eq_right (by omega : r ≠ m), sub_zero]

private theorem coeff_le_prod_one_sub_X_pow {R : Type*} [CommRing R]
    {ι : Type*} (s : Finset ι) (e : ι → ℕ) {N : ℕ} (he : ∀ i ∈ s, N < e i) :
    ∀ r ≤ N, coeff r (∏ i ∈ s, (1 - (X : PowerSeries R) ^ e i)) =
      coeff r (1 : PowerSeries R) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r _; simp
  | insert a s ha ih =>
    intro r hr
    rw [Finset.prod_insert ha]
    have h1 := coeff_le_one_sub_X_pow (R := R) (he a (Finset.mem_insert_self a s))
    have h2 := ih (fun i hi => he i (Finset.mem_insert_of_mem hi))
    have hmul := coeff_le_mul_congr h1 h2 r hr
    simpa only [one_mul] using hmul

private def geomSeries : PowerSeries ℤ := PowerSeries.mk fun _ => 1

private theorem one_sub_X_mul_geomSeries :
    (1 - (X : PowerSeries ℤ)) * geomSeries = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_mul_ite]
  cases n with
  | zero => simp [geomSeries]
  | succ n => simp [geomSeries]

private theorem coeff_geomSeries_pow (i j : ℕ) :
    coeff j (geomSeries ^ i) = ((i + j - 1).choose j : ℤ) := by
  cases i with
  | zero =>
    rw [pow_zero, coeff_one]
    cases j with
    | zero => simp
    | succ j =>
      have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
      rw [ite_eq_right hne, show 0 + (j + 1) - 1 = j by omega,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero]
  | succ r =>
    rw [show r + 1 + j - 1 = j + r by omega, Nat.choose_symm_add]
    induction r generalizing j with
    | zero =>
      rw [pow_one, geomSeries, coeff_mk, Nat.choose_zero_right]
      rfl
    | succ r ih =>
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hg : ∀ k : ℕ, coeff k geomSeries = 1 := fun k => by simp [geomSeries]
      simp only [hg, mul_one]
      have hsum : ∑ k ∈ Finset.range (j + 1), coeff k (geomSeries ^ (r + 1)) =
          ∑ k ∈ Finset.range (j + 1), ((k + r).choose r : ℤ) :=
        Finset.sum_congr rfl fun k _ => ih k
      rw [hsum]
      norm_cast
      clear hsum ih hg
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [Finset.sum_range_succ, ihj]
        have h1 : j + 1 + (r + 1) = (j + r + 1) + 1 := by omega
        have h2 : j + 1 + r = j + r + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ', add_comm, Nat.add_assoc]

/-! ### Part 2: Finite polynomial Jacobi triple product (Theorems 1 and 9) -/

private def qBinom {R : Type*} [CommRing R] (Q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom Q n (k + 1) + Q ^ (n - k) * qBinom Q n k

private theorem qBinom_eq_zero_of_lt {R : Type*} [CommRing R] (Q : R) :
    ∀ {n k : ℕ}, n < k → qBinom Q n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [qBinom, qBinom_eq_zero_of_lt Q (by omega), qBinom_eq_zero_of_lt Q (by omega)]
    ring

private theorem qBinom_self {R : Type*} [CommRing R] (Q : R) :
    ∀ n : ℕ, qBinom Q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qBinom, qBinom_eq_zero_of_lt Q (Nat.lt_succ_self n), Nat.sub_self, pow_zero,
      qBinom_self Q n, one_mul, zero_add]

private theorem qBinom_pascal2 {R : Type*} [CommRing R] (Q : R) :
    ∀ n k : ℕ, qBinom Q (n + 1) (k + 1) = Q ^ (k + 1) * qBinom Q n (k + 1) + qBinom Q n k
  | 0, k => by
    cases k with
    | zero => simp [qBinom]
    | succ k => simp [qBinom]
  | n + 1, 0 => by
    have ih := qBinom_pascal2 Q n 0
    have hr : qBinom Q (n + 1) 1 = qBinom Q n 1 + Q ^ n * 1 := by simp [qBinom]
    change qBinom Q (n + 1) 1 + Q ^ (n + 1) * 1 = Q ^ 1 * qBinom Q (n + 1) 1 + 1
    rw [pow_one, pow_succ']
    have ih' : qBinom Q (n + 1) 1 = Q * qBinom Q n 1 + 1 := by simpa [qBinom] using ih
    linear_combination ih' - Q * hr
  | n + 1, j + 1 => by
    by_cases hjn : j ≤ n
    · have hL : qBinom Q (n + 2) (j + 2) =
          qBinom Q (n + 1) (j + 2) + Q ^ (n + 1 - (j + 1)) * qBinom Q (n + 1) (j + 1) := rfl
      have h1 := qBinom_pascal2 Q n (j + 1)
      have h2 := qBinom_pascal2 Q n j
      have hR1 : qBinom Q (n + 1) (j + 2) =
          qBinom Q n (j + 2) + Q ^ (n - (j + 1)) * qBinom Q n (j + 1) := rfl
      have hR2 : qBinom Q (n + 1) (j + 1) =
          qBinom Q n (j + 1) + Q ^ (n - j) * qBinom Q n j := rfl
      calc qBinom Q (n + 2) (j + 2)
        _ = qBinom Q (n + 1) (j + 2) + Q ^ (n + 1 - (j + 1)) * qBinom Q (n + 1) (j + 1) := hL
        _ = (Q ^ (j + 2) * qBinom Q n (j + 2) + qBinom Q n (j + 1)) +
            Q ^ (n - j) * (Q ^ (j + 1) * qBinom Q n (j + 1) + qBinom Q n j) := by
          rw [h1, h2, show n + 1 - (j + 1) = n - j by omega]
        _ = Q ^ (j + 2) * (qBinom Q n (j + 2) + Q ^ (n - (j + 1)) * qBinom Q n (j + 1)) +
            (qBinom Q n (j + 1) + Q ^ (n - j) * qBinom Q n j) := by
          by_cases hj1 : j + 1 ≤ n
          · have he2 : Q ^ (n - j) * Q ^ (j + 1) = Q ^ (j + 2) * Q ^ (n - (j + 1)) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            linear_combination qBinom Q n (j + 1) * he2
          · have hjeq : j = n := by omega
            subst hjeq
            rw [qBinom_eq_zero_of_lt Q (Nat.lt_succ_self j)]
            ring
        _ = Q ^ (j + 2) * qBinom Q (n + 1) (j + 2) + qBinom Q (n + 1) (j + 1) := by
          rw [← hR1, ← hR2]
    · rw [qBinom_eq_zero_of_lt Q (by omega), qBinom_eq_zero_of_lt Q (by omega),
        qBinom_eq_zero_of_lt Q (by omega)]
      ring

private theorem qBinom_two_step {R : Type*} [CommRing R] (Q : R) (N r : ℕ) :
    qBinom Q (2 * N + 2) (r + 2) =
      Q ^ (r + 2) * qBinom Q (2 * N) (r + 2) +
        (1 + Q ^ (2 * N + 1)) * qBinom Q (2 * N) (r + 1) +
        Q ^ (2 * N - r) * qBinom Q (2 * N) r := by
  rw [qBinom, show 2 * N + 1 - (r + 1) = 2 * N - r by omega,
    qBinom_pascal2 Q (2 * N) (r + 1), qBinom_pascal2 Q (2 * N) r]
  by_cases hr : r ≤ 2 * N
  · have hexp : Q ^ (2 * N - r) * Q ^ (r + 1) = Q ^ (2 * N + 1) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination qBinom Q (2 * N) (r + 1) * hexp
  · rw [qBinom_eq_zero_of_lt Q (by omega : 2 * N < r + 1),
      qBinom_eq_zero_of_lt Q (by omega : 2 * N < r),
      qBinom_eq_zero_of_lt Q (by omega : 2 * N < r + 2)]
    ring

private def qPoch {R : Type*} [CommRing R] (Q : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (1 - Q ^ (i + 1))

private theorem qPoch_zero {R : Type*} [CommRing R] (Q : R) : qPoch Q 0 = 1 := rfl

private theorem qPoch_succ {R : Type*} [CommRing R] (Q : R) (n : ℕ) :
    qPoch Q (n + 1) = qPoch Q n * (1 - Q ^ (n + 1)) :=
  Finset.prod_range_succ (fun i => 1 - Q ^ (i + 1)) n

private theorem qPoch_mul_qBinom {R : Type*} [CommRing R] (Q : R) :
    ∀ {n k : ℕ}, k ≤ n → qPoch Q k * qPoch Q (n - k) * qBinom Q n k = qPoch Q n
  | 0, 0, _ => by simp [qPoch, qBinom]
  | n + 1, 0, _ => by simp [qPoch_zero, qBinom]
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      simp [qPoch_zero, qBinom_self]
    · have hklt : k + 1 ≤ n := by omega
      have h1 := qPoch_mul_qBinom Q hklt
      have h2 := qPoch_mul_qBinom Q (k := k) (n := n) (by omega)
      have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [qBinom, mul_add, hsub1, qPoch_succ Q (n - (k + 1)), qPoch_succ Q k]
      rw [show (qPoch Q k * (1 - Q ^ (k + 1))) *
          (qPoch Q (n - (k + 1)) * (1 - Q ^ (n - (k + 1) + 1))) * qBinom Q n (k + 1) =
          (1 - Q ^ (n - (k + 1) + 1)) *
            (qPoch Q (k + 1) * qPoch Q (n - (k + 1)) * qBinom Q n (k + 1)) by
        rw [qPoch_succ Q k]; ring]
      rw [show (qPoch Q k * (1 - Q ^ (k + 1))) *
          (qPoch Q (n - (k + 1)) * (1 - Q ^ (n - (k + 1) + 1))) * (Q ^ (n - k) * qBinom Q n k) =
          Q ^ (n - k) * (1 - Q ^ (k + 1)) *
            (qPoch Q k * qPoch Q (n - k) * qBinom Q n k) by
        rw [hsub2, qPoch_succ Q (n - (k + 1))]; ring]
      rw [h1, h2, qPoch_succ Q n]
      have he1 : n - (k + 1) + 1 = n - k := by omega
      have he2 : Q ^ (n - k) * Q ^ (k + 1) = Q ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he1]
      linear_combination -qPoch Q n * he2

private def jtpMon {R : Type*} [CommRing R] (u v : R) : ℤ → R
  | Int.ofNat j => (u * v) ^ (j * (j - 1) / 2) * u ^ j
  | Int.negSucc m => (u * v) ^ ((m + 1) * m / 2) * v ^ (m + 1)

private theorem jtpMon_zero {R : Type*} [CommRing R] (u v : R) :
    jtpMon u v 0 = 1 := by
  simp [jtpMon]

private theorem jtpMon_mul_u {R : Type*} [CommRing R] (u v : R) (N : ℕ) (j : ℤ)
    (hj : j ≤ N) :
    (u * v) ^ N * u * jtpMon u v j =
      (u * v) ^ (N - j).toNat * jtpMon u v (j + 1) := by
  cases j with
  | ofNat k =>
    change (u * v) ^ N * u * ((u * v) ^ (k * (k - 1) / 2) * u ^ k) =
      (u * v) ^ ((N : ℤ) - k).toNat * ((u * v) ^ ((k + 1) * k / 2) * u ^ (k + 1))
    have hk : k ≤ N := Int.ofNat_le.mp hj
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        simp
    have hto : ((N : ℤ) - k).toNat = N - k := by omega
    rw [hto, htri, pow_add, pow_succ]
    have hpow : (u * v) ^ (N - k) * (u * v) ^ k = (u * v) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    linear_combination u * u ^ k * (u * v) ^ (k * (k - 1) / 2) * hpow.symm
  | negSucc m =>
    cases m with
    | zero =>
      change (u * v) ^ N * u * ((u * v) ^ (1 * 0 / 2) * v ^ 1) =
        (u * v) ^ ((N : ℤ) - (-1 : ℤ)).toNat * jtpMon u v 0
      rw [jtpMon_zero, show ((N : ℤ) - (-1 : ℤ)).toNat = N + 1 by omega, pow_succ]
      ring
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [hsucc]
      change (u * v) ^ N * u * ((u * v) ^ ((m + 2) * (m + 1) / 2) * v ^ (m + 2)) =
        (u * v) ^ ((N : ℤ) - Int.negSucc (m + 1)).toNat *
          ((u * v) ^ ((m + 1) * m / 2) * v ^ (m + 1))
      have hto : ((N : ℤ) - Int.negSucc (m + 1)).toNat = N + m + 2 := by omega
      have htri : (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
        have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [hto, htri, pow_add, pow_succ]
      have hpow : (u * v) ^ N * (u * v) ^ (m + 1) * (u * v) = (u * v) ^ (N + m + 2) := by
        rw [← pow_add, ← pow_succ, show N + (m + 1) + 1 = N + m + 2 by omega]
      linear_combination (u * v) ^ ((m + 1) * m / 2) * v ^ (m + 1) * hpow

private theorem jtpMon_mul_v {R : Type*} [CommRing R] (u v : R) (N : ℕ) (j : ℤ)
    (hj : -(N : ℤ) ≤ j) :
    (u * v) ^ N * v * jtpMon u v j =
      (u * v) ^ (N + j).toNat * jtpMon u v (j - 1) := by
  have hsymm : ∀ z : ℤ, jtpMon u v z = jtpMon v u (-z) := by
    intro z
    cases z with
    | ofNat k =>
      cases k with
      | zero => simp [jtpMon]
      | succ m =>
        change (u * v) ^ ((m + 1) * m / 2) * u ^ (m + 1) =
          (v * u) ^ ((m + 1) * m / 2) * u ^ (m + 1)
        rw [mul_comm u v]
    | negSucc m =>
      change (u * v) ^ ((m + 1) * m / 2) * v ^ (m + 1) =
        (v * u) ^ ((m + 1) * m / 2) * v ^ (m + 1)
      rw [mul_comm u v]
  rw [hsymm j, hsymm (j - 1), show -(j - 1) = -j + 1 by ring,
    show (N : ℤ) + j = (N : ℤ) - (-j) by ring, mul_comm u v]
  exact jtpMon_mul_u v u N (-j) (by omega)

private theorem finite_jtp {R : Type*} [CommRing R] (u v : R) (N : ℕ) :
    ∏ k ∈ Finset.range N, (1 - u * (u * v) ^ k) * (1 - v * (u * v) ^ k) =
      ∑ i ∈ Finset.range (2 * N + 1),
        (-1 : R) ^ (i + N) * qBinom (u * v) (2 * N) i * jtpMon u v ((i : ℤ) - N) := by
  set Q := u * v
  induction N with
  | zero => simp [qBinom, jtpMon_zero]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have hfac : (1 - u * Q ^ N) * (1 - v * Q ^ N) =
        (1 + Q ^ (2 * N + 1)) - Q ^ N * u - Q ^ N * v := by
      have h1 : (u * Q ^ N) * (v * Q ^ N) = Q ^ (2 * N + 1) := by
        have h2 : Q ^ N * Q ^ N = Q ^ (2 * N) := by rw [← pow_add, two_mul]
        rw [show (u * Q ^ N) * (v * Q ^ N) = (Q ^ N * Q ^ N) * Q by dsimp [Q]; ring, h2,
          ← pow_succ]
      linear_combination h1
    rw [hfac, mul_sub, mul_sub, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    -- Rewrite the three sums into index `t ∈ range (2*N + 3)` for `j = t - (N + 1)`:
    have hS0 : ∑ i ∈ Finset.range (2 * N + 1),
        (-1 : R) ^ (i + N) * qBinom Q (2 * N) i * jtpMon u v ((i : ℤ) - N) *
          (1 + Q ^ (2 * N + 1)) =
        ∑ t ∈ Finset.range (2 * N + 3),
          (-1 : R) ^ (t + (N + 1)) *
            (if 1 ≤ t then (1 + Q ^ (2 * N + 1)) * qBinom Q (2 * N) (t - 1) else 0) *
            jtpMon u v ((t : ℤ) - (N + 1)) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [show ¬ 1 ≤ 0 by omega, ite_false, mul_zero, zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ]
      have htop : qBinom Q (2 * N) (2 * N + 1) = 0 := qBinom_eq_zero_of_lt Q (Nat.lt_succ_self _)
      simp only [show 1 ≤ 2 * N + 2 by omega, show 2 * N + 2 - 1 = 2 * N + 1 by omega,
        htop, ite_true, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (by omega : 1 ≤ i + 1), Nat.add_sub_cancel,
        show ((i + 1 : ℕ) : ℤ) - (N + 1) = (i : ℤ) - N by omega,
        show i + 1 + (N + 1) = (i + N) + 2 by omega, pow_add]
      ring
    have hSu : ∑ i ∈ Finset.range (2 * N + 1),
        (-1 : R) ^ (i + N) * qBinom Q (2 * N) i * jtpMon u v ((i : ℤ) - N) * (Q ^ N * u) =
        - ∑ t ∈ Finset.range (2 * N + 3),
          (-1 : R) ^ (t + (N + 1)) *
            (if 2 ≤ t then Q ^ (2 * N + 2 - t) * qBinom Q (2 * N) (t - 2) else 0) *
            jtpMon u v ((t : ℤ) - (N + 1)) := by
      conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, ite_false, mul_zero, zero_mul,
        add_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ite_eq_left (by omega : 2 ≤ i + 1 + 1),
        show i + 1 + 1 - 2 = i by omega,
        show 2 * N + 2 - (i + 1 + 1) = 2 * N - i by omega,
        show ((i + 1 + 1 : ℕ) : ℤ) - (N + 1) = ((i : ℤ) - N) + 1 by omega]
      have hmu := jtpMon_mul_u u v N ((i : ℤ) - N) (by omega)
      have hto : ((N : ℤ) - ((i : ℤ) - N)).toNat = 2 * N - i := by omega
      rw [hto] at hmu
      have hsgn : (-1 : R) ^ (i + 1 + 1 + (N + 1)) = -((-1 : R) ^ (i + N)) := by
        rw [show i + 1 + 1 + (N + 1) = (i + N) + 3 by omega, pow_add]; ring
      rw [hsgn]
      linear_combination (-1 : R) ^ (i + N) * qBinom Q (2 * N) i * hmu
    have hSv : ∑ i ∈ Finset.range (2 * N + 1),
        (-1 : R) ^ (i + N) * qBinom Q (2 * N) i * jtpMon u v ((i : ℤ) - N) * (Q ^ N * v) =
        - ∑ t ∈ Finset.range (2 * N + 3),
          (-1 : R) ^ (t + (N + 1)) * (Q ^ t * qBinom Q (2 * N) t) *
            jtpMon u v ((t : ℤ) - (N + 1)) := by
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [qBinom_eq_zero_of_lt Q (by omega : 2 * N < 2 * N + 2),
        qBinom_eq_zero_of_lt Q (by omega : 2 * N < 2 * N + 1)]
      simp only [mul_zero, zero_mul, add_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmv := jtpMon_mul_v u v N ((i : ℤ) - N) (by omega)
      have hto : ((N : ℤ) + ((i : ℤ) - N)).toNat = i := by omega
      rw [hto, show ((i : ℤ) - N) - 1 = (i : ℤ) - (N + 1) by omega] at hmv
      have hsgn : (-1 : R) ^ (i + (N + 1)) = -((-1 : R) ^ (i + N)) := by
        rw [show i + (N + 1) = (i + N) + 1 by omega, pow_succ]; ring
      rw [hsgn]
      linear_combination (-1 : R) ^ (i + N) * qBinom Q (2 * N) i * hmv
    rw [hS0, hSu, hSv, sub_neg_eq_add, sub_neg_eq_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, show 2 * (N + 1) + 1 = 2 * N + 3 by omega]
    refine Finset.sum_congr rfl fun t _ => ?_
    match t with
    | 0 =>
      simp only [show ¬ 1 ≤ 0 by omega, show ¬ 2 ≤ 0 by omega, ite_false, pow_zero, one_mul,
        qBinom, Nat.cast_add, Nat.cast_one]
      ring
    | 1 =>
      simp only [show 1 ≤ 1 by decide, show ¬ 2 ≤ 1 by decide, ite_true, ite_false,
        Nat.sub_self, pow_one, Nat.cast_add, Nat.cast_one,
        show 2 * (N + 1) = 2 * N + 2 by omega]
      have hq0 : qBinom Q (2 * N) 0 = 1 := by cases N <;> rfl
      have hq1 : qBinom Q (2 * N + 2) 1 = Q * qBinom Q (2 * N) 1 + (1 + Q ^ (2 * N + 1)) := by
        have h1 : qBinom Q (2 * N + 2) 1 = qBinom Q (2 * N + 1) 1 + Q ^ (2 * N + 1) * 1 := by
          simp [qBinom]
        have h2 := qBinom_pascal2 Q (2 * N) 0
        have h2' : qBinom Q (2 * N + 1) 1 = Q * qBinom Q (2 * N) 1 + 1 := by
          simpa [qBinom] using h2
        rw [h1, h2']; ring
      rw [hq0, hq1]
      ring
    | r + 2 =>
      simp only [show 1 ≤ r + 2 by omega, show 2 ≤ r + 2 by omega, ite_true,
        show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega,
        show 2 * N + 2 - (r + 2) = 2 * N - r by omega, Nat.cast_add, Nat.cast_one,
        show 2 * (N + 1) = 2 * N + 2 by omega]
      rw [qBinom_two_step Q N r]
      ring

private theorem qPoch_mul_qBinom_coeff_le {a N i n : ℕ} (ha : 1 ≤ a)
    (hi : i ≤ 2 * N) (hlo : n < i) (hhi : n < 2 * N - i) :
    ∀ r ≤ n,
      coeff r (qPoch ((X : PowerSeries ℤ) ^ a) N * qBinom ((X : PowerSeries ℤ) ^ a) (2 * N) i) =
        coeff r (1 : PowerSeries ℤ) := by
  set Q : PowerSeries ℤ := X ^ a
  have hQ0 : constantCoeff Q = 0 := by simp [Q, show a ≠ 0 by omega]
  have hpoch_c : ∀ m : ℕ, constantCoeff (qPoch Q m) = 1 := by
    intro m
    induction m with
    | zero => simp [qPoch]
    | succ m ih =>
      rw [qPoch_succ, map_mul, ih, map_sub, map_one, map_pow, hQ0,
        zero_pow (Nat.succ_ne_zero m), sub_zero, mul_one]
  have hmul_id := qPoch_mul_qBinom Q hi
  have hsplit : ∀ m k : ℕ, m ≤ k →
      qPoch Q k = qPoch Q m * ∏ t ∈ Finset.Ico m k, (1 - Q ^ (t + 1)) := by
    intro m k hmk
    unfold qPoch
    rw [← Finset.prod_range_mul_prod_Ico _ hmk]
  have hprod_one : ∀ m k : ℕ, n < m →
      ∀ r ≤ n, coeff r (∏ t ∈ Finset.Ico m k, (1 - Q ^ (t + 1))) = coeff r (1 : PowerSeries ℤ) := by
    intro m k hm
    have hpow : ∀ t ∈ Finset.Ico m k, (1 - Q ^ (t + 1)) = 1 - (X : PowerSeries ℤ) ^ (a * (t + 1)) :=
      fun t _ => by simp [Q, ← pow_mul]
    rw [Finset.prod_congr rfl hpow]
    exact coeff_le_prod_one_sub_X_pow (Finset.Ico m k) (fun t => a * (t + 1)) fun t ht => by
      have hmt : m ≤ t := (Finset.mem_Ico.mp ht).1
      have : t + 1 ≤ a * (t + 1) := Nat.le_mul_of_pos_left (t + 1) ha
      omega
  by_cases hNi : N ≤ i
  · have hleft : qPoch Q (2 * N - i) *
        ((∏ t ∈ Finset.Ico N i, (1 - Q ^ (t + 1))) * (qPoch Q N * qBinom Q (2 * N) i)) =
        qPoch Q (2 * N - i) * ∏ t ∈ Finset.Ico (2 * N - i) (2 * N), (1 - Q ^ (t + 1)) := by
      rw [← hsplit (2 * N - i) (2 * N) (by omega), ← hmul_id, hsplit N i hNi]
      ring
    have hcancel :
        (∏ t ∈ Finset.Ico N i, (1 - Q ^ (t + 1))) * (qPoch Q N * qBinom Q (2 * N) i) =
          ∏ t ∈ Finset.Ico (2 * N - i) (2 * N), (1 - Q ^ (t + 1)) := by
      ext r
      exact eq_coeff_le_of_mul_eq_coeff_le (Q := qPoch Q (2 * N - i)) (hpoch_c _)
        (fun s _ => by
          rw [mul_comm _ (qPoch Q (2 * N - i)), mul_comm _ (qPoch Q (2 * N - i)), hleft])
        r le_rfl
    have hcP : constantCoeff (∏ t ∈ Finset.Ico N i, (1 - Q ^ (t + 1))) = 1 := by
      have h := hprod_one N i (by omega) 0 (Nat.zero_le n)
      simpa only [coeff_zero_eq_constantCoeff, map_one] using h
    refine eq_coeff_le_of_mul_eq_coeff_le (Q := ∏ t ∈ Finset.Ico N i, (1 - Q ^ (t + 1))) hcP ?_
    intro r hr
    rw [mul_comm, hcancel, one_mul, hprod_one (2 * N - i) (2 * N) hhi r hr,
      hprod_one N i (by omega) r hr]
  · have hleft : qPoch Q i *
        ((∏ t ∈ Finset.Ico N (2 * N - i), (1 - Q ^ (t + 1))) * (qPoch Q N * qBinom Q (2 * N) i)) =
        qPoch Q i * ∏ t ∈ Finset.Ico i (2 * N), (1 - Q ^ (t + 1)) := by
      rw [← hsplit i (2 * N) hi, ← hmul_id, hsplit N (2 * N - i) (by omega)]
      ring
    have hcancel :
        (∏ t ∈ Finset.Ico N (2 * N - i), (1 - Q ^ (t + 1))) * (qPoch Q N * qBinom Q (2 * N) i) =
          ∏ t ∈ Finset.Ico i (2 * N), (1 - Q ^ (t + 1)) := by
      ext r
      exact eq_coeff_le_of_mul_eq_coeff_le (Q := qPoch Q i) (hpoch_c _)
        (fun s _ => by rw [mul_comm _ (qPoch Q i), mul_comm _ (qPoch Q i), hleft]) r le_rfl
    have hcP : constantCoeff (∏ t ∈ Finset.Ico N (2 * N - i), (1 - Q ^ (t + 1))) = 1 := by
      have h := hprod_one N (2 * N - i) (by omega) 0 (Nat.zero_le n)
      simpa only [coeff_zero_eq_constantCoeff, map_one] using h
    refine eq_coeff_le_of_mul_eq_coeff_le
      (Q := ∏ t ∈ Finset.Ico N (2 * N - i), (1 - Q ^ (t + 1))) hcP ?_
    intro r hr
    rw [mul_comm, hcancel, one_mul, hprod_one i (2 * N) hlo r hr,
      hprod_one N (2 * N - i) (by omega) r hr]

private theorem jtpMon_X_pow (a b : ℕ) (hb : b ≤ a) (z : ℤ) :
    jtpMon ((X : PowerSeries ℤ) ^ b) ((X : PowerSeries ℤ) ^ (a - b)) z =
      (X : PowerSeries ℤ) ^
        (match z with
        | Int.ofNat j => a * (j * (j - 1) / 2) + b * j
        | Int.negSucc m => a * ((m + 1) * m / 2) + (a - b) * (m + 1)) := by
  have huv : (X : PowerSeries ℤ) ^ b * X ^ (a - b) = X ^ a := by
    rw [← pow_add, Nat.add_sub_of_le hb]
  cases z with
  | ofNat j =>
    simp only [jtpMon, huv, ← pow_mul, ← pow_add]
  | negSucc m =>
    simp only [jtpMon, huv, ← pow_mul, ← pow_add]

private theorem coeff_prod_one_sub_X_pow_eq_distincts (S : Finset ℕ) (h0 : 0 ∉ S) (n : ℕ) :
    coeff n (∏ m ∈ S, (1 - (X : PowerSeries ℤ) ^ m)) =
      ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ m ∈ p.parts, m ∈ S),
        (-1 : ℤ) ^ p.parts.card := by
  rw [Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, map_sum]
  have hterm : ∀ t ∈ S.powerset,
      coeff n ((-1 : PowerSeries ℤ) ^ t.card * ∏ m ∈ t, (X : PowerSeries ℤ) ^ m) =
        if t.sum id = n then (-1 : ℤ) ^ t.card else 0 := by
    intro t _
    rw [show (-1 : PowerSeries ℤ) ^ t.card = C ((-1 : ℤ) ^ t.card) by simp, coeff_C_mul,
      Finset.prod_pow_eq_pow_sum, coeff_X_pow]
    change (-1 : ℤ) ^ t.card * (if n = t.sum id then 1 else 0) = _
    by_cases h : t.sum id = n
    · rw [ite_eq_left h.symm, ite_eq_left h]; ring
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun t =>
    if ht : t ∈ S.powerset.filter (fun t => t.sum id = n) then
      ⟨t.val, fun {m} hm => by
          have htS : t ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
          have hmS : m ∈ S := htS hm
          exact Nat.pos_of_ne_zero fun h => h0 (h ▸ hmS),
        by simpa using (Finset.mem_filter.mp ht).2⟩
    else Nat.Partition.indiscrete n) ?_ ?_ ?_ ?_
  · intro t ht
    rw [dite_eq_left ht]
    have htS : t ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.nodup⟩, ?_⟩
    intro m hm
    exact htS hm
  · intro t1 ht1 t2 ht2 h
    dsimp only at h
    rw [dite_eq_left (Finset.mem_coe.mp ht1), dite_eq_left (Finset.mem_coe.mp ht2)] at h
    exact Finset.val_inj.mp (congrArg Nat.Partition.parts h)
  · intro p hp
    have hpd : p.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hpS : ∀ m ∈ p.parts, m ∈ S := (Finset.mem_filter.mp hp).2
    let t : Finset ℕ := ⟨p.parts, hpd⟩
    have htmem : t ∈ S.powerset.filter (fun t => t.sum id = n) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr fun m hm => hpS m hm, by simpa [t] using p.parts_sum⟩
    refine ⟨t, htmem, ?_⟩
    dsimp only
    rw [dite_eq_left htmem]
  · intro t ht
    rw [dite_eq_left ht]
    rfl

private theorem jtp_distincts_sum (a b n : ℕ) (hb : 1 ≤ b) (hba : 2 * b < a) :
    let P (m : ℕ) : Prop := m % a = 0 ∨ m % a = b ∨ m % a = a - b
    ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ m ∈ p.parts, P m),
        (-1 : ℤ) ^ p.parts.card =
      ∑ j ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ),
        if n = (match j with
          | Int.ofNat k => a * (k * (k - 1) / 2) + b * k
          | Int.negSucc m => a * ((m + 1) * m / 2) + (a - b) * (m + 1)) then
          (-1 : ℤ) ^ j.natAbs
        else 0 := by
  intro P
  set N : ℕ := 2 * n + 2
  set Q : PowerSeries ℤ := X ^ a
  have hprod_eq :
      qPoch Q N *
        ∏ k ∈ Finset.range N, (1 - X ^ b * Q ^ k) * (1 - X ^ (a - b) * Q ^ k) =
        ∏ k ∈ Finset.range N,
          ((1 - (X : PowerSeries ℤ) ^ (a * k + b)) *
            (1 - X ^ (a * k + (a - b))) * (1 - X ^ (a * (k + 1)))) := by
    rw [qPoch, mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Q, ← pow_mul, ← pow_add, add_comm]
  -- Collect all indices of factors into a single Finset `S`:
  let S1 := (Finset.range N).image (fun k => a * k + b)
  let S2 := (Finset.range N).image (fun k => a * k + (a - b))
  let S3 := (Finset.range N).image (fun k => a * (k + 1))
  let S := S1 ∪ S2 ∪ S3
  have h12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨k2, _, h⟩ := Finset.mem_image.mp hx2
    have hm1 : (a * k1 + b) % a = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (a * k2 + (a - b)) % a = a - b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod := congrArg (· % a) h
    rw [hm1, hm2] at hmod
    omega
  have h13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨k3, _, h⟩ := Finset.mem_image.mp hx3
    have hm1 : (a * k1 + b) % a = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hm3 : (a * (k3 + 1)) % a = 0 := Nat.mul_mod_right a (k3 + 1)
    have hmod := congrArg (· % a) h
    rw [hm1, hm3] at hmod
    omega
  have h23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp hx2
    obtain ⟨k3, _, h⟩ := Finset.mem_image.mp hx3
    have hm2 : (a * k2 + (a - b)) % a = a - b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hm3 : (a * (k3 + 1)) % a = 0 := Nat.mul_mod_right a (k3 + 1)
    have hmod := congrArg (· % a) h
    rw [hm2, hm3] at hmod
    omega
  have hprodS : ∏ m ∈ S, (1 - (X : PowerSeries ℤ) ^ m) =
      ∏ k ∈ Finset.range N,
        ((1 - (X : PowerSeries ℤ) ^ (a * k + b)) *
          (1 - X ^ (a * k + (a - b))) * (1 - X ^ (a * (k + 1)))) := by
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), Finset.prod_union h12,
      Finset.prod_image (fun k1 _ k2 _ h =>
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (by omega : a * k1 = a * k2)),
      Finset.prod_image (fun k1 _ k2 _ h =>
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (by omega : a * k1 = a * k2)),
      Finset.prod_image (fun k1 _ k2 _ h => by
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h; omega),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have h0S : 0 ∉ S := by
    intro h0
    simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_image] at h0
    rcases h0 with (⟨k, _, hk⟩ | ⟨k, _, hk⟩) | ⟨k, _, hk⟩
    · omega
    · omega
    · have := Nat.mul_pos (by omega : 0 < a) (by omega : 0 < k + 1); omega
  have hfilt_eq :
      (Nat.Partition.distincts n).filter (fun p => ∀ m ∈ p.parts, P m) =
        (Nat.Partition.distincts n).filter (fun p => ∀ m ∈ p.parts, m ∈ S) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => forall₂_congr fun m hm => ?_
    have hmpos : 0 < m := p.parts_pos hm
    have hmle : m ≤ n := by
      have := Multiset.le_sum_of_mem hm
      rwa [p.parts_sum] at this
    constructor
    · intro hP
      simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      rcases hP with h0 | hmb | hmab
      · right
        refine ⟨m / a - 1, ?_, ?_⟩
        · have : m / a ≤ n := (Nat.div_le_self m a).trans hmle
          omega
        · have hdiv : a * (m / a) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
          have hpos : 1 ≤ m / a := Nat.pos_of_ne_zero fun hz => by
            rw [hz, mul_zero] at hdiv; omega
          rw [Nat.sub_add_cancel hpos, hdiv]
      · left; left
        refine ⟨m / a, by have := Nat.div_le_self m a; omega, ?_⟩
        have hdm := Nat.div_add_mod m a
        omega
      · left; right
        refine ⟨m / a, by have := Nat.div_le_self m a; omega, ?_⟩
        have hdm := Nat.div_add_mod m a
        omega
    · intro hmS
      simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_image] at hmS
      rcases hmS with (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
      · right; left; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · right; right; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · left; exact Nat.mul_mod_right a (k + 1)
  rw [hfilt_eq, ← coeff_prod_one_sub_X_pow_eq_distincts S h0S n, hprodS, ← hprod_eq]
  have huv : (X : PowerSeries ℤ) ^ b * (X : PowerSeries ℤ) ^ (a - b) = Q := by
    dsimp only [Q]
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hjtp := finite_jtp ((X : PowerSeries ℤ) ^ b) ((X : PowerSeries ℤ) ^ (a - b)) N
  rw [huv] at hjtp
  rw [hjtp, Finset.mul_sum, map_sum]
  -- Evaluate each term `i ∈ range (2 * N + 1)`:
  have hterm_eval : ∀ i ∈ Finset.range (2 * N + 1),
      coeff n (qPoch Q N *
        ((-1 : PowerSeries ℤ) ^ (i + N) * qBinom Q (2 * N) i *
          jtpMon ((X : PowerSeries ℤ) ^ b) ((X : PowerSeries ℤ) ^ (a - b)) ((i : ℤ) - N))) =
        if n < i ∧ n < 2 * N - i then
          if n = (match ((i : ℤ) - N) with
            | Int.ofNat k => a * (k * (k - 1) / 2) + b * k
            | Int.negSucc m => a * ((m + 1) * m / 2) + (a - b) * (m + 1)) then
            (-1 : ℤ) ^ ((i : ℤ) - N).natAbs
          else 0
        else 0 := by
    intro i hi
    have hi_le : i ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [jtpMon_X_pow a b (by omega)]
    set E : ℕ := match ((i : ℤ) - N) with
      | Int.ofNat k => a * (k * (k - 1) / 2) + b * k
      | Int.negSucc m => a * ((m + 1) * m / 2) + (a - b) * (m + 1)
    rw [show qPoch Q N * ((-1 : PowerSeries ℤ) ^ (i + N) * qBinom Q (2 * N) i * X ^ E) =
        C ((-1 : ℤ) ^ (i + N)) * (X ^ E * (qPoch Q N * qBinom Q (2 * N) i)) by
      have hs : (-1 : PowerSeries ℤ) ^ (i + N) = C ((-1 : ℤ) ^ (i + N)) := by simp
      rw [hs]; ring]
    rw [coeff_C_mul, coeff_X_pow_mul_ite]
    by_cases hmid : n < i ∧ n < 2 * N - i
    · rw [ite_eq_left hmid]
      by_cases hEn : E ≤ n
      · rw [ite_eq_left hEn,
          qPoch_mul_qBinom_coeff_le (by omega : 1 ≤ a) hi_le hmid.1 hmid.2 (n - E) (by omega),
          coeff_one]
        have hpar : (-1 : ℤ) ^ (i + N) = (-1 : ℤ) ^ ((i : ℤ) - N).natAbs := by
          have hdvd : Even ((i + N) + ((i : ℤ) - N).natAbs) := by
            rw [Nat.even_iff]
            omega
          have h1 : (i + N) % 2 = ((i : ℤ) - N).natAbs % 2 := by omega
          rw [neg_one_pow_eq_pow_mod_two, h1, ← neg_one_pow_eq_pow_mod_two]
        rw [hpar]
        by_cases hEq : n = E
        · rw [ite_eq_left hEq, show n - E = 0 by omega, ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hEq, ite_eq_right (by omega : n - E ≠ 0), mul_zero]
      · rw [ite_eq_right hEn, mul_zero, ite_eq_right (by omega : n ≠ E)]
    · rw [ite_eq_right hmid]
      have hEgt : n < E := by
        cases hz : ((i : ℤ) - N) with
        | ofNat k =>
          have hzk : (i : ℤ) - N = (k : ℤ) := hz
          have hk : n + 1 ≤ k := by omega
          have hkb : k ≤ b * k := Nat.le_mul_of_pos_left k hb
          have hEz : E = a * (k * (k - 1) / 2) + b * k := by dsimp only [E]; rw [hz]
          omega
        | negSucc m =>
          have hzm : (i : ℤ) - N = -((m : ℤ) + 1) := by rw [hz]; omega
          have hm : n + 1 ≤ m + 1 := by omega
          have hmab : m + 1 ≤ (a - b) * (m + 1) := Nat.le_mul_of_pos_left (m + 1) (by omega)
          have hEz : E = a * ((m + 1) * m / 2) + (a - b) * (m + 1) := by dsimp only [E]; rw [hz]
          omega
      rw [ite_eq_right (by omega : ¬ E ≤ n), mul_zero]
  rw [Finset.sum_congr rfl hterm_eval, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun i => (i : ℤ) - N) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_lt : i < 2 * N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have h1 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i1 _ i2 _ h
    dsimp only at h
    omega
  · intro j hj
    have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    refine ⟨(j + N).toNat, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩, by dsimp only; omega⟩
  · intro i _; rfl

private theorem jtp_exponents_unique (a b : ℕ) (hb : 1 ≤ b) (hba : 2 * b < a) :
    Function.Injective (fun j : ℤ =>
      match j with
      | Int.ofNat k => a * (k * (k - 1) / 2) + b * k
      | Int.negSucc m => a * ((m + 1) * m / 2) + (a - b) * (m + 1)) := by
  -- Compare `2 * E(j)` which equals `a * k^2 - (a - 2b) * k` for `j = k ≥ 0` and
  -- `a * m^2 + (a - 2b) * m` for `j = -m < 0`.
  have h2E : ∀ j : ℤ,
      (2 : ℤ) * ((match j with
        | Int.ofNat k => a * (k * (k - 1) / 2) + b * k
        | Int.negSucc m => a * ((m + 1) * m / 2) + (a - b) * (m + 1) : ℕ) : ℤ) =
        (a : ℤ) * j ^ 2 - ((a : ℤ) - 2 * b) * j := by
    intro j
    cases j with
    | ofNat k =>
      have heven : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact dvd_mul_of_dvd_left ⟨t, by ring⟩ _
        · exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
      have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' heven
      have hsub : (k : ℤ) * ((k - 1 : ℕ) : ℤ) = (k : ℤ) * (k - 1) := by
        cases k with
        | zero => simp
        | succ m => push_cast; ring
      have hnat : 2 * (a * (k * (k - 1) / 2) + b * k) = a * (k * (k - 1)) + 2 * b * k := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_assoc, hmul]; ring
      change (2 : ℤ) * ((a * (k * (k - 1) / 2) + b * k : ℕ) : ℤ) = _
      rw [show (2 : ℤ) * ((a * (k * (k - 1) / 2) + b * k : ℕ) : ℤ) =
          ((2 * (a * (k * (k - 1) / 2) + b * k) : ℕ) : ℤ) by push_cast; ring, hnat]
      push_cast
      rw [hsub]
      simp only [Int.ofNat_eq_natCast]
      ring
    | negSucc m =>
      have heven : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact dvd_mul_of_dvd_right ⟨t, by ring⟩ _
        · exact dvd_mul_of_dvd_left ⟨t + 1, by ring⟩ _
      have hmul : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' heven
      have hnat : 2 * (a * ((m + 1) * m / 2) + (a - b) * (m + 1)) =
          a * ((m + 1) * m) + 2 * (a - b) * (m + 1) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_assoc, hmul]; ring
      change 2 * ((a * ((m + 1) * m / 2) + (a - b) * (m + 1) : ℕ) : ℤ) = _
      rw [show 2 * ((a * ((m + 1) * m / 2) + (a - b) * (m + 1) : ℕ) : ℤ) =
          ((2 * (a * ((m + 1) * m / 2) + (a - b) * (m + 1)) : ℕ) : ℤ) by push_cast; ring, hnat]
      have hba' : b ≤ a := by omega
      push_cast [Int.ofNat_sub hba']
      have hns : Int.negSucc m = -((m : ℤ) + 1) := by omega
      rw [hns]
      ring
  intro j1 j2 h
  have h2 := congrArg (fun x : ℕ => (2 : ℤ) * (x : ℤ)) h
  dsimp only at h2
  rw [h2E j1, h2E j2] at h2
  by_contra hne
  have hfac : (j1 - j2) * ((a : ℤ) * (j1 + j2) - ((a : ℤ) - 2 * b)) = 0 := by linarith
  have hsum : (a : ℤ) * (j1 + j2) = (a : ℤ) - 2 * b := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    linarith
  have hdvd : (a : ℤ) ∣ (a : ℤ) - 2 * b := ⟨j1 + j2, hsum.symm⟩
  have hpos : (0 : ℤ) < (a : ℤ) - 2 * b := by omega
  have hlt : (a : ℤ) - 2 * b < (a : ℤ) := by omega
  have hle : (a : ℤ) ≤ (a : ℤ) - 2 * b := Int.le_of_dvd hpos hdvd
  omega

private theorem jtp_dichotomy (a b n : ℕ) (hb : 1 ≤ b) (hba : 2 * b < a) :
    let P (m : ℕ) : Prop := m % a = 0 ∨ m % a = b ∨ m % a = a - b
    let E (j : ℤ) : ℕ := match j with
      | Int.ofNat k => a * (k * (k - 1) / 2) + b * k
      | Int.negSucc m => a * ((m + 1) * m / 2) + (a - b) * (m + 1)
    (∀ j : ℤ, n = E j →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ m ∈ p.parts, P m),
          (-1 : ℤ) ^ p.parts.card = (-1) ^ j.natAbs) ∧
      ((∀ j : ℤ, n ≠ E j) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ m ∈ p.parts, P m),
          (-1 : ℤ) ^ p.parts.card = 0) := by
  intro P E
  have hsum := jtp_distincts_sum a b n hb hba
  have hinj := jtp_exponents_unique a b hb hba
  constructor
  · intro j0 hj0
    have hmem : j0 ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) := by
      have hle : j0.natAbs ≤ E j0 := by
        cases j0 with
        | ofNat k =>
          have : k ≤ b * k := Nat.le_mul_of_pos_left k hb
          change k ≤ a * (k * (k - 1) / 2) + b * k; omega
        | negSucc m =>
          have : m + 1 ≤ (a - b) * (m + 1) := Nat.le_mul_of_pos_left (m + 1) (by omega)
          dsimp only [E]; omega
      rw [← hj0] at hle
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hsum, Finset.sum_eq_single j0]
    · exact ite_eq_left hj0
    · intro j _ hjne
      exact ite_eq_right fun h => hjne (hinj (h.symm.trans hj0))
    · intro h
      exact False.elim (h hmem)
  · intro hnone
    rw [hsum]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (hnone j)

/-! ### Part 3: Scaling equivalence for Corollary 13 -/

private theorem map_div_mul_cancel {r : ℕ} {l : List ℕ} (h : ∀ a ∈ l, r ∣ a) :
    (l.map (· / r)).map (r * ·) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun a ha => Nat.mul_div_cancel' (h a ha)

private def scaleLargeComp {r q : ℕ} (hr : 0 < r) :
    { c : Composition q // ∀ a ∈ c.blocks, 1 < a } ≃
      { c : Composition (r * q) // ∀ a ∈ c.blocks, 2 * r ≤ a ∧ r ∣ a } where
  toFun c :=
    ⟨⟨c.val.blocks.map (r * ·),
      by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact Nat.mul_pos hr (c.val.blocks_pos hb),
      by simpa using List.sum_map_mul_left c.val.blocks id r⟩,
     by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hb2 : 2 ≤ b := c.property b hb
      exact ⟨by nlinarith, dvd_mul_right r b⟩⟩
  invFun c :=
    ⟨⟨c.val.blocks.map (· / r),
      by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        have hbr := (c.property b hb).1
        exact Nat.div_pos (by omega) hr,
      by
        apply Nat.eq_of_mul_eq_mul_left hr
        have h := congrArg List.sum (map_div_mul_cancel fun a ha => (c.property a ha).2)
        rwa [List.map_map, Function.comp_def, List.sum_map_mul_left, c.val.blocks_sum] at h⟩,
     by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have ⟨h2r, hdvd⟩ := c.property b hb
      have hmul : r * (b / r) = b := Nat.mul_div_cancel' hdvd
      nlinarith⟩
  left_inv c := Subtype.ext (Composition.ext (by
    change (c.val.blocks.map (r * ·)).map (· / r) = c.val.blocks
    rw [List.map_map]
    conv_rhs => rw [← List.map_id c.val.blocks]
    exact List.map_congr_left fun a _ => Nat.mul_div_cancel_left a hr))
  right_inv c := Subtype.ext (Composition.ext
    (map_div_mul_cancel fun a ha => (c.property a ha).2))

private theorem signedCount_large_multiples {r q : ℕ} (hr : 0 < r) :
    compositionOddMinusEven (r * q) (fun c => ∀ a ∈ c.blocks, 2 * r ≤ a ∧ r ∣ a) =
      compositionOddMinusEven q (fun c => ∀ a ∈ c.blocks, 1 < a) := by
  classical
  let P (c : Composition (r * q)) := ∀ a ∈ c.blocks, 2 * r ≤ a ∧ r ∣ a
  let Q (c : Composition q) := ∀ a ∈ c.blocks, 1 < a
  let _ : DecidablePred P := fun _ => Classical.propDecidable _
  let _ : DecidablePred Q := fun _ => Classical.propDecidable _
  change compositionOddMinusEven (r * q) P = compositionOddMinusEven q Q
  simp only [compositionOddMinusEven]
  rw [← Finset.sum_filter (s := Finset.univ) P (fun c => (-1 : ℤ) ^ (c.length + 1)),
    ← Finset.sum_filter (s := Finset.univ) Q (fun c => (-1 : ℤ) ^ (c.length + 1)),
    Finset.sum_subtype _ (by simp : ∀ c, c ∈ Finset.univ.filter P ↔ P c),
    Finset.sum_subtype _ (by simp : ∀ c, c ∈ Finset.univ.filter Q ↔ Q c)]
  refine (Fintype.sum_equiv (scaleLargeComp hr) _ _ fun c => ?_).symm
  change (-1 : ℤ) ^ (c.val.length + 1) = (-1) ^ ((c.val.blocks.map (r * ·)).length + 1)
  rw [List.length_map, Composition.length]

/-! ### Part 4: Bivariate generating functions for Franklin's identity (Theorem 14) -/

private noncomputable def polyGeomStep (a : ℕ) (w : ℕ → Polynomial ℤ) :
    PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun r => if a ∣ r then w (r / a) else 0

private theorem one_sub_X_pow_mul_franklinLHS (k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    (1 - (X : PowerSeries (Polynomial ℤ)) ^ a) *
      polyGeomStep a (fun c => if k ≤ c then Polynomial.X else 1) =
      1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ (a * k) := by
  ext r
  rw [sub_mul, one_mul, map_sub, map_add, coeff_X_pow_mul_ite, coeff_C_mul,
    coeff_one, coeff_X_pow]
  simp only [polyGeomStep, coeff_mk]
  by_cases ha_r : a ∣ r
  · obtain ⟨c, rfl⟩ := ha_r
    have hd1 : a ∣ a * c := dvd_mul_right a c
    have hdiv1 : a * c / a = c := Nat.mul_div_cancel_left c ha
    rw [ite_eq_left hd1, hdiv1]
    cases c with
    | zero =>
      simp only [mul_zero, show ¬ k ≤ 0 by omega, show ¬ a ≤ 0 by omega,
        show (0 : ℕ) ≠ a * k by have := Nat.mul_pos ha hk; omega, ite_true, ite_false,
        sub_zero, mul_zero, add_zero]
    | succ c =>
      have hpos : a ≤ a * (c + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos c)
      have hsub : a * (c + 1) - a = a * c := by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
      have hdiv2 : a * c / a = c := Nat.mul_div_cancel_left c ha
      rw [ite_eq_left hpos, hsub, ite_eq_left (dvd_mul_right a c), hdiv2,
        ite_eq_right (by have := Nat.mul_pos ha (Nat.succ_pos c); omega : a * (c + 1) ≠ 0),
        zero_add]
      by_cases hck : c + 1 = k
      · have hne : ¬ k ≤ c := by omega
        rw [hck, ite_eq_left le_rfl, ite_eq_right hne, ite_eq_left rfl, mul_one]
      · have hne : a * (c + 1) ≠ a * k := fun h => hck (Nat.eq_of_mul_eq_mul_left ha h)
        rw [ite_eq_right hne, mul_zero]
        by_cases hgt : k ≤ c
        · rw [ite_eq_left (by omega : k ≤ c + 1), ite_eq_left hgt, sub_self]
        · rw [ite_eq_right (by omega : ¬ k ≤ c + 1), ite_eq_right hgt, sub_self]
  · rw [ite_eq_right ha_r]
    have hne0 : r ≠ 0 := fun h => ha_r (h ▸ dvd_zero a)
    have hneak : r ≠ a * k := fun h => ha_r (h ▸ dvd_mul_right a k)
    rw [ite_eq_right hne0, ite_eq_right hneak, mul_zero, add_zero]
    by_cases har : a ≤ r
    · rw [ite_eq_left har]
      have hndvd : ¬ a ∣ r - a := fun h => ha_r (by
        have := dvd_add h (dvd_refl a)
        rwa [Nat.sub_add_cancel har] at this)
      rw [ite_eq_right hndvd, sub_self]
    · rw [ite_eq_right har, sub_self]

private theorem one_sub_X_pow_mul_franklinRHS (k a : ℕ) (ha : 1 ≤ a) :
    (1 - (X : PowerSeries (Polynomial ℤ)) ^ a) *
      polyGeomStep a (fun c => if k ∣ a ∧ 1 ≤ c then Polynomial.X else 1) =
      if k ∣ a then 1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ a else 1 := by
  by_cases hka : k ∣ a
  · rw [ite_eq_left hka]
    have hfun : (fun c => if k ∣ a ∧ 1 ≤ c then (Polynomial.X : Polynomial ℤ) else 1) =
        (fun c => if 1 ≤ c then Polynomial.X else 1) := by
      funext c; simp [hka]
    rw [hfun]
    simpa only [mul_one] using one_sub_X_pow_mul_franklinLHS 1 a le_rfl ha
  · rw [ite_eq_right hka]
    have hfun : (fun c => if k ∣ a ∧ 1 ≤ c then (Polynomial.X : Polynomial ℤ) else 1) =
        (fun _ => 1) := by
      funext c; simp [hka]
    rw [hfun]
    ext r
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_ite, coeff_one]
    simp only [polyGeomStep, coeff_mk]
    by_cases ha_r : a ∣ r
    · obtain ⟨c, rfl⟩ := ha_r
      cases c with
      | zero => simp [show ¬ a ≤ 0 by omega]
      | succ c =>
        have hpos : a ≤ a * (c + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos c)
        have hsub : a * (c + 1) - a = a * c := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
        rw [ite_eq_left (dvd_mul_right a (c + 1)), ite_eq_left hpos, hsub,
          ite_eq_left (dvd_mul_right a c),
          ite_eq_right (by have := Nat.mul_pos ha (Nat.succ_pos c); omega), sub_self]
    · have hne0 : r ≠ 0 := fun h => ha_r (h ▸ dvd_zero a)
      rw [ite_eq_right ha_r, ite_eq_right hne0]
      by_cases har : a ≤ r
      · have hndvd : ¬ a ∣ r - a := fun h => ha_r (by
          have := dvd_add h (dvd_refl a)
          rwa [Nat.sub_add_cancel har] at this)
        rw [ite_eq_left har, ite_eq_right hndvd, sub_self]
      · rw [ite_eq_right har, sub_self]

private theorem coeff_prod_polyGeomStep_eq_partition_sum (n : ℕ)
    (w : ℕ → ℕ → Polynomial ℤ) :
    coeff n (∏ a ∈ Finset.Icc 1 n, polyGeomStep a (w a)) =
      ∑ p : n.Partition, ∏ a ∈ Finset.Icc 1 n, w a (p.parts.count a) := by
  let s := Finset.Icc 1 n
  rw [PowerSeries.coeff_prod]
  have hzero : ∀ l ∈ Finset.finsuppAntidiag s n,
      (∏ a ∈ s, coeff (l a) (polyGeomStep a (w a))) =
        if ∀ a ∈ s, a ∣ l a then ∏ a ∈ s, w a (l a / a) else 0 := by
    intro l _
    by_cases hdiv : ∀ a ∈ s, a ∣ l a
    · rw [ite_eq_left hdiv]
      refine Finset.prod_congr rfl fun a ha => ?_
      simp [polyGeomStep, hdiv a ha]
    · rw [ite_eq_right hdiv]
      push Not at hdiv
      obtain ⟨a, ha, hna⟩ := hdiv
      exact Finset.prod_eq_zero ha (by simp [polyGeomStep, hna])
  rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter]
  let F := (Finset.finsuppAntidiag s n).filter (fun l => ∀ a ∈ s, a ∣ l a)
  have hmemF : ∀ l, l ∈ F ↔ l ∈ Finset.finsuppAntidiag s n ∧ ∀ a ∈ s, a ∣ l a := fun l => by
    simp [F]
  refine Finset.sum_nbij (fun l =>
    if hl : l ∈ F then
      ⟨∑ a ∈ s, Multiset.replicate (l a / a) a,
        by
          intro b hb
          rw [Multiset.mem_sum] at hb
          obtain ⟨a, ha, hba⟩ := hb
          rw [Multiset.mem_replicate] at hba
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          omega,
        by
          rw [Multiset.sum_sum]
          have h1 : ∑ a ∈ s, (Multiset.replicate (l a / a) a).sum = ∑ a ∈ s, l a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Multiset.sum_replicate, smul_eq_mul, mul_comm,
              Nat.mul_div_cancel' (((hmemF l).mp hl).2 a ha)]
          rw [h1]
          exact (Finset.mem_finsuppAntidiag.mp ((hmemF l).mp hl).1).1⟩
    else Nat.Partition.indiscrete n) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro l1 hl1 l2 hl2 h
    have hl1' : l1 ∈ F := Finset.mem_coe.mp hl1
    have hl2' : l2 ∈ F := Finset.mem_coe.mp hl2
    dsimp only at h
    rw [dite_eq_left hl1', dite_eq_left hl2'] at h
    have hparts : ∑ a ∈ s, Multiset.replicate (l1 a / a) a =
        ∑ a ∈ s, Multiset.replicate (l2 a / a) a := congrArg Nat.Partition.parts h
    have hsupp1 : l1.support ⊆ s := (Finset.mem_finsuppAntidiag.mp ((hmemF l1).mp hl1').1).2
    have hsupp2 : l2.support ⊆ s := (Finset.mem_finsuppAntidiag.mp ((hmemF l2).mp hl2').1).2
    ext b
    by_cases hbs : b ∈ s
    · have hcnt := congrArg (Multiset.count b) hparts
      simp only [Multiset.count_sum', Multiset.count_replicate] at hcnt
      rw [Finset.sum_eq_single b (fun a _ hab => by rw [ite_eq_right hab]) (fun h => (h hbs).elim),
        Finset.sum_eq_single b (fun a _ hab => by rw [ite_eq_right hab]) (fun h => (h hbs).elim),
        ite_eq_left rfl, ite_eq_left rfl] at hcnt
      have hd1 := ((hmemF l1).mp hl1').2 b hbs
      have hd2 := ((hmemF l2).mp hl2').2 b hbs
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hcnt]
    · have hb1 : l1 b = 0 := Finsupp.notMem_support_iff.mp fun h => hbs (hsupp1 h)
      have hb2 : l2 b = 0 := Finsupp.notMem_support_iff.mp fun h => hbs (hsupp2 h)
      rw [hb1, hb2]
  · intro p _
    let l : ℕ →₀ ℕ := Finsupp.onFinset s (fun a => if a ∈ s then a * p.parts.count a else 0)
      fun a ha => by
        by_contra hns
        exact ha (ite_eq_right hns)
    have hl_apply : ∀ a ∈ s, l a = a * p.parts.count a := fun a ha => by
      simp [l, ha]
    have hsum_l : ∑ a ∈ s, l a = n := by
      have hcongr : ∑ a ∈ s, l a = ∑ a ∈ s, a * p.parts.count a :=
        Finset.sum_congr rfl hl_apply
      rw [hcongr]
      have hparts_eq : ∑ a ∈ s, Multiset.replicate (p.parts.count a) a = p.parts := by
        ext b
        rw [Multiset.count_sum']
        simp only [Multiset.count_replicate]
        by_cases hbs : b ∈ s
        · rw [Finset.sum_eq_single b (fun a _ hab => ite_eq_right hab) (fun h => (h hbs).elim),
            ite_eq_left rfl]
        · rw [Finset.sum_eq_zero fun a ha => ite_eq_right (fun (h : a = b) => hbs (h ▸ ha))]
          symm
          rw [Multiset.count_eq_zero]
          intro hbp
          have h1 : 1 ≤ b := p.parts_pos hbp
          have h2 : b ≤ n := by have := Multiset.le_sum_of_mem hbp; rwa [p.parts_sum] at this
          exact hbs (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      have hsum_parts := congrArg Multiset.sum hparts_eq
      rw [Multiset.sum_sum, p.parts_sum] at hsum_parts
      simpa only [Multiset.sum_replicate, smul_eq_mul, mul_comm] using hsum_parts
    have hl_mem : l ∈ F := by
      refine (hmemF l).mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨hsum_l, ?_⟩, ?_⟩
      · intro a ha
        by_contra hns
        exact Finsupp.mem_support_iff.mp ha (by simp [l, hns])
      · intro a ha
        rw [hl_apply a ha]
        exact dvd_mul_right a _
    refine ⟨l, Finset.mem_coe.mpr hl_mem, ?_⟩
    dsimp only
    rw [dite_eq_left hl_mem]
    apply Nat.Partition.ext
    change ∑ a ∈ s, Multiset.replicate (l a / a) a = p.parts
    have hcongr : ∑ a ∈ s, Multiset.replicate (l a / a) a =
        ∑ a ∈ s, Multiset.replicate (p.parts.count a) a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hl_apply a ha, Nat.mul_div_cancel_left _ (Finset.mem_Icc.mp ha).1]
    rw [hcongr]
    ext b
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    by_cases hbs : b ∈ s
    · rw [Finset.sum_eq_single b (fun a _ hab => ite_eq_right hab) (fun h => (h hbs).elim),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun a ha => ite_eq_right (fun (h : a = b) => hbs (h ▸ ha))]
      symm
      rw [Multiset.count_eq_zero]
      intro hbp
      have h1 : 1 ≤ b := p.parts_pos hbp
      have h2 : b ≤ n := by have := Multiset.le_sum_of_mem hbp; rwa [p.parts_sum] at this
      exact hbs (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  · intro l hl
    rw [dite_eq_left hl]
    refine Finset.prod_congr rfl fun b hb => ?_
    change w b (l b / b) = w b ((∑ a ∈ s, Multiset.replicate (l a / a) a).count b)
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [Finset.sum_eq_single b (fun a _ hab => ite_eq_right hab) (fun h => (h hb).elim),
      ite_eq_left rfl]

/-! ### Part 5: Bounded-digit count for Theorem 16 -/

private theorem coeff_geomTrunc_pow (r m M : ℕ) :
    coeff M ((∑ d ∈ Finset.range r, (X : PowerSeries ℤ) ^ d) ^ m) =
      (Fintype.card { g : Fin m → Fin r // ∑ t, (g t : ℕ) = M } : ℤ) := by
  induction m generalizing M with
  | zero =>
    rw [pow_zero, coeff_one]
    by_cases hM : M = 0
    · subst hM
      rw [ite_eq_left rfl]
      have e : { g : Fin 0 → Fin r // ∑ t, (g t : ℕ) = 0 } ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨Fin.elim0, by simp⟩
          left_inv := fun ⟨g, _⟩ => Subtype.ext (funext fun i => i.elim0)
          right_inv := fun u => by cases u; rfl }
      rw [Fintype.card_congr e, Fintype.card_unit, Nat.cast_one]
    · rw [ite_eq_right hM]
      have : IsEmpty { g : Fin 0 → Fin r // ∑ t, (g t : ℕ) = M } :=
        ⟨fun ⟨_, hg⟩ => hM (by simpa using hg.symm)⟩
      rw [Fintype.card_eq_zero, Nat.cast_zero]
  | succ m ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcoeff_sum : ∀ k : ℕ,
        coeff k (∑ d ∈ Finset.range r, (X : PowerSeries ℤ) ^ d) = if k < r then 1 else 0 := by
      intro k
      rw [map_sum]
      simp only [coeff_X_pow]
      by_cases hkr : k < r
      · rw [ite_eq_left hkr, Finset.sum_eq_single k (fun d _ hdk => ite_eq_right (Ne.symm hdk))
          (fun h => (h (Finset.mem_range.mpr hkr)).elim), ite_eq_left rfl]
      · rw [ite_eq_right hkr]
        exact Finset.sum_eq_zero fun d hd => ite_eq_right (by have := Finset.mem_range.mp hd; omega)
    simp_rw [hcoeff_sum, ih]
    have hsplit :
        { g : Fin (m + 1) → Fin r // ∑ t, (g t : ℕ) = M } ≃
          Σ d : Fin r, { g : Fin m → Fin r // ∑ t, (g t : ℕ) = M - d.val ∧ d.val ≤ M } :=
      { toFun := fun ⟨g, hg⟩ =>
          ⟨g 0, ⟨g ∘ Fin.succ, by
            rw [Fin.sum_univ_succ] at hg
            change (∑ t, (g (Fin.succ t) : ℕ)) = M - (g 0 : ℕ) ∧ (g 0 : ℕ) ≤ M
            omega⟩⟩
        invFun := fun ⟨d, ⟨g, hg1, hg2⟩⟩ =>
          ⟨Fin.cons d g, by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega⟩
        left_inv := fun ⟨g, _⟩ => Subtype.ext (by ext i; cases i using Fin.cases <;> simp)
        right_inv := fun ⟨d, ⟨g, _⟩⟩ => by
          apply Sigma.ext
          · simp
          · refine heq_of_eq (Subtype.ext (funext fun i => by simp)) }
    rw [Fintype.card_congr hsplit, Fintype.card_sigma, Nat.cast_sum]
    rw [Fin.sum_univ_eq_sum_range (fun d =>
      (Fintype.card { g : Fin m → Fin r // ∑ t, (g t : ℕ) = M - d ∧ d ≤ M } : ℤ))]
    have htrunc : ∀ d : ℕ,
        (if d < r then (1 : ℤ) else 0) *
            (Fintype.card { g : Fin m → Fin r // ∑ t, (g t : ℕ) = M - d } : ℤ) =
          if d < r then
            (Fintype.card { g : Fin m → Fin r // ∑ t, (g t : ℕ) = M - d } : ℤ)
          else 0 := fun d => by split_ifs <;> ring
    simp_rw [htrunc]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (M + 1)).filter (· < r) =
        (Finset.range r).filter (· ≤ M) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    symm
    rw [← Finset.sum_subset (Finset.filter_subset (· ≤ M) (Finset.range r))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdM : d ≤ M := (Finset.mem_filter.mp hd).2
      congr 1
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [hdM])
    · intro d hd hnd
      have hgt : ¬ d ≤ M := fun h => hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
      have : IsEmpty { g : Fin m → Fin r // ∑ t, (g t : ℕ) = M - d ∧ d ≤ M } :=
        ⟨fun ⟨_, _, h⟩ => hgt h⟩
      simp

private theorem card_fin_fun_sum_eq (r m M : ℕ) (_hr : 1 ≤ r) :
    (Fintype.card { g : Fin m → Fin r // ∑ t, (g t : ℕ) = M } : ℤ) =
      ∑ l ∈ Finset.range (m + 1), ∑ h ∈ Finset.range (M + 1),
        if l * r + h = M then
          (-1 : ℤ) ^ l * (m.choose l : ℤ) * ((m + h - 1).choose h : ℤ)
        else 0 := by
  rw [← coeff_geomTrunc_pow]
  have h1 : (1 - (X : PowerSeries ℤ)) * ∑ d ∈ Finset.range r, (X : PowerSeries ℤ) ^ d =
      1 - X ^ r := by
    clear _hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      ring
  have h2 : (∑ d ∈ Finset.range r, (X : PowerSeries ℤ) ^ d) = (1 - X ^ r) * geomSeries := by
    have h3 := congrArg (geomSeries * ·) h1
    rw [← mul_assoc, mul_comm geomSeries (1 - X), one_sub_X_mul_geomSeries, one_mul,
      mul_comm] at h3
    exact h3
  rw [h2, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hpow1 : (1 - (X : PowerSeries ℤ) ^ r) ^ m =
      ∑ l ∈ Finset.range (m + 1),
        C ((-1 : ℤ) ^ l * (m.choose l : ℤ)) * (X : PowerSeries ℤ) ^ (l * r) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm r l]
    have hc : (-1 : PowerSeries ℤ) ^ l * (m.choose l : PowerSeries ℤ) =
        C ((-1 : ℤ) ^ l * (m.choose l : ℤ)) := by simp
    rw [← hc]
    ring
  have hcoeff1 : ∀ k : ℕ,
      coeff k ((1 - (X : PowerSeries ℤ) ^ r) ^ m) =
        ∑ l ∈ Finset.range (m + 1),
          if l * r = k then (-1 : ℤ) ^ l * (m.choose l : ℤ) else 0 := by
    intro k
    rw [hpow1, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : l * r = k
    · rw [ite_eq_left h.symm, ite_eq_left h]; ring
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; ring
  simp_rw [hcoeff1, coeff_geomSeries_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hlr : l * r ≤ M
  · rw [Finset.sum_eq_single (l * r)
      (fun k _ hk => by rw [ite_eq_right (Ne.symm hk), zero_mul])
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
      ite_eq_left rfl]
    symm
    rw [Finset.sum_eq_single (M - l * r)
      (fun h _ hh => ite_eq_right (by omega))
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
      ite_eq_left (by omega)]
  · rw [Finset.sum_eq_zero fun k hk => by
        have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ite_eq_right (by omega), zero_mul]]
    symm
    exact Finset.sum_eq_zero fun h _ => ite_eq_right (by omega)

/-! ### Part 6: Generating function for compositions with `m` small parts (Theorem 17) -/

private noncomputable def compLtSeries (k m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun N =>
    compositionOddMinusEven N (fun c => (c.blocks.filter (· < k)).length = m)

private def compHeadSplitEquiv (N : ℕ) (hN : 1 ≤ N) :
    Composition N ≃ Σ i : Fin N, Composition (N - (i.val + 1)) where
  toFun c :=
    match h : c.blocks with
    | [] => False.elim (by have hs := c.blocks_sum; rw [h] at hs; simp at hs; omega)
    | a :: bs =>
      have ha : 1 ≤ a := c.blocks_pos (by simp [h])
      have hsum : a + bs.sum = N := by have hs := c.blocks_sum; rw [h] at hs; simpa using hs
      ⟨⟨a - 1, by omega⟩,
        ⟨bs, fun {b} hb => c.blocks_pos (by simp [h, hb]), by dsimp only; omega⟩⟩
  invFun
    | ⟨i, c⟩ =>
      ⟨(i.val + 1) :: c.blocks,
        by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact c.blocks_pos hb,
        by
          simp only [List.sum_cons, c.blocks_sum]
          have hi : i.val + 1 ≤ N := i.isLt
          omega⟩
  left_inv c := by
    apply Composition.ext
    dsimp only
    split
    · exfalso; have hs := c.blocks_sum; simp_all
    · rename_i a bs h
      have ha : 1 ≤ a := c.blocks_pos (by simp [h])
      simp [h, Nat.sub_add_cancel ha]
  right_inv := by
    rintro ⟨⟨i, hi⟩, c⟩
    apply Sigma.ext
    · simp
    · simp

private theorem compLt_head_recurrence (k m N : ℕ) (hN : 1 ≤ N) :
    coeff N (compLtSeries k m) =
      - ∑ a ∈ Finset.Icc 1 N,
        if a < k then
          if 1 ≤ m then coeff (N - a) (compLtSeries k (m - 1)) else 0
        else coeff (N - a) (compLtSeries k m) := by
  classical
  simp only [compLtSeries, coeff_mk, compositionOddMinusEven]
  rw [← (compHeadSplitEquiv N hN).symm.sum_comp, Fintype.sum_sigma]
  trans (∑ i : Fin N, ∑ c : Composition (N - (i.val + 1)),
      if (((i.val + 1) :: c.blocks).filter (· < k)).length = m then
        (-1 : ℤ) ^ (c.length + 1 + 1)
      else 0)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases h : (((i.val + 1) :: c.blocks).filter (· < k)).length = m <;>
      simp [compHeadSplitEquiv, Composition.length, h]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ∑ c : Composition (N - (i + 1)),
      if (((i + 1) :: c.blocks).filter (· < k)).length = m then
        (-1 : ℤ) ^ (c.length + 1 + 1)
      else 0)]
  have hnbij : ∑ i ∈ Finset.range N,
      ∑ c : Composition (N - (i + 1)),
        (if (((i + 1) :: c.blocks).filter (· < k)).length = m then
          (-1 : ℤ) ^ (c.length + 1 + 1) else 0) =
      - ∑ a ∈ Finset.Icc 1 N,
        if a < k then
          if 1 ≤ m then
            ∑ c : Composition (N - a),
              if (c.blocks.filter (· < k)).length = m - 1 then (-1 : ℤ) ^ (c.length + 1) else 0
          else 0
        else
          ∑ c : Composition (N - a),
            if (c.blocks.filter (· < k)).length = m then (-1 : ℤ) ^ (c.length + 1) else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i1 _ i2 _ h; dsimp only at h; omega
    · intro a ha
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
      exact ⟨a - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro i _
      by_cases hik : i + 1 < k
      · rw [ite_eq_left hik]
        by_cases hm1 : 1 ≤ m
        · rw [ite_eq_left hm1, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [List.filter_cons, decide_eq_true hik, ↓reduceIte, List.length_cons]
          have heq : (c.blocks.filter (· < k)).length + 1 = m ↔
              (c.blocks.filter (· < k)).length = m - 1 := by omega
          simp only [heq]
          split_ifs
          · rw [pow_succ]; ring
          · ring
        · rw [ite_eq_right hm1, neg_zero]
          refine Finset.sum_eq_zero fun c _ => ?_
          simp only [List.filter_cons, decide_eq_true hik, ↓reduceIte, List.length_cons]
          exact ite_eq_right (by omega)
      · rw [ite_eq_right hik, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [List.filter_cons, decide_eq_false hik, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · rw [pow_succ]; ring
        · ring
  refine hnbij.trans (congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_))
  split_ifs
  · exact Finset.sum_congr rfl fun c _ => by
      by_cases h : (c.blocks.filter (· < k)).length = m - 1 <;> simp [h]
  · rfl
  · exact Finset.sum_congr rfl fun c _ => by
      by_cases h : (c.blocks.filter (· < k)).length = m <;> simp [h]

private theorem compLtSeries_eq (k m : ℕ) (hk : 1 ≤ k) :
    compLtSeries k m * (1 - X + X ^ k) ^ (m + 1) =
      (-1 : PowerSeries ℤ) ^ (m + 1) * (1 - X) * X ^ m * (1 - X ^ (k - 1)) ^ m := by
  let Wbig : PowerSeries ℤ := PowerSeries.mk fun a => if k ≤ a then (1 : ℤ) else 0
  let Wsmall : PowerSeries ℤ := PowerSeries.mk fun a => if 1 ≤ a ∧ a < k then (1 : ℤ) else 0
  have hWbig : (1 - (X : PowerSeries ℤ)) * Wbig = X ^ k := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_mul_ite, coeff_mk, coeff_mk, coeff_X_pow]
    by_cases hnk : n = k
    · rw [hnk, ite_eq_left rfl, ite_eq_left le_rfl, ite_eq_left hk,
        ite_eq_right (by omega : ¬ k ≤ k - 1), sub_zero]
    · rw [ite_eq_right hnk]
      by_cases hlt : n < k
      · rw [ite_eq_right (by omega : ¬ k ≤ n)]
        by_cases h1 : 1 ≤ n
        · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ k ≤ n - 1), sub_self]
        · rw [ite_eq_right h1, sub_self]
      · rw [ite_eq_left (by omega : k ≤ n), ite_eq_left (by omega : 1 ≤ n),
          ite_eq_left (by omega : k ≤ n - 1), sub_self]
  have hWsmall : (1 - (X : PowerSeries ℤ)) * Wsmall = X * (1 - X ^ (k - 1)) := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_mul_ite, coeff_mk, coeff_mk,
      mul_sub, mul_one, map_sub, coeff_X, coeff_X_mul_ite, coeff_X_pow]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hn1 : n = 1
      · subst hn1
        by_cases hk1 : k = 1
        · subst hk1; simp
        · simp [show 1 < k by omega, show (0 : ℕ) ≠ k - 1 by omega]
      · by_cases hnk : n = k
        · subst n
          have hk2 : 2 ≤ k := by omega
          simp [show 1 ≤ k by omega, show 1 ≤ k - 1 by omega, show k - 1 < k by omega,
            show k ≠ 1 by omega]
        · by_cases hlt : n < k <;>
            simp [hn1, show 1 ≤ n by omega, show n - 1 ≠ k - 1 by omega,
              show 1 ≤ n - 1 by omega, hlt, show n - 1 < k ↔ n < k by omega]
  have h0_val : coeff 0 (compLtSeries k 0) = -1 := by
    simp only [compLtSeries, coeff_mk]
    have hP : (fun c : Composition 0 => (c.blocks.filter (· < k)).length = 0) =
        (fun _ => True) := by
      funext c
      simp [c.blocks_eq_nil.mpr rfl]
    rw [hP]
    exact compositionOddMinusEven_zero_true
  have hm_val : ∀ m : ℕ, coeff 0 (compLtSeries k (m + 1)) = 0 := by
    intro m
    simp only [compLtSeries, coeff_mk, compositionOddMinusEven]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [c.blocks_eq_nil.mpr rfl]
  have hbase : compLtSeries k 0 * (1 + Wbig) = -1 := by
    ext N
    rw [mul_add, mul_one, map_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    cases N with
    | zero =>
      simp [h0_val, Wbig, show ¬ k ≤ 0 by omega]
    | succ N =>
      rw [map_neg, coeff_one, ite_eq_right (Nat.succ_ne_zero N), neg_zero,
        compLt_head_recurrence k 0 (N + 1) (Nat.succ_pos N)]
      have hsum : ∑ x ∈ Finset.range (N + 2),
          coeff x (compLtSeries k 0) * coeff (N + 1 - x) Wbig =
          ∑ a ∈ Finset.Icc 1 (N + 1),
            if a < k then 0 else coeff (N + 1 - a) (compLtSeries k 0) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Wbig, coeff_mk, show ¬ k ≤ 0 by omega, ite_false, mul_zero,
          add_zero]
        refine Finset.sum_nbij (fun x => N + 1 - x) ?_ ?_ ?_ ?_
        · intro x hx; have := Finset.mem_range.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro x1 hx1 x2 hx2 h
          have := Finset.mem_range.mp hx1; have := Finset.mem_range.mp hx2; dsimp only at h; omega
        · intro a ha
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
          exact ⟨N + 1 - a, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro x hx
          have := Finset.mem_range.mp hx
          rw [show N + 1 - (N + 1 - x) = x by omega]
          by_cases hlt : N + 1 - x < k
          · rw [ite_eq_right (by omega : ¬ k ≤ N + 1 - x), ite_eq_left hlt, mul_zero]
          · rw [ite_eq_left (by omega : k ≤ N + 1 - x), ite_eq_right hlt, mul_one]
      rw [hsum]
      have hite0 : ∀ a ∈ Finset.Icc 1 (N + 1),
          (if a < k then if 1 ≤ 0 then coeff (N + 1 - a) (compLtSeries k (0 - 1)) else 0
            else coeff (N + 1 - a) (compLtSeries k 0)) =
          (if a < k then 0 else coeff (N + 1 - a) (compLtSeries k 0)) := by
        intro a _; simp
      rw [Finset.sum_congr rfl hite0]
      ring
  have hstep : ∀ m : ℕ, compLtSeries k (m + 1) * (1 + Wbig) = - (compLtSeries k m * Wsmall) := by
    intro m
    ext N
    rw [mul_add, mul_one, map_add, map_neg, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    cases N with
    | zero => simp [hm_val, Wbig, Wsmall, show ¬ k ≤ 0 by omega]
    | succ N =>
      rw [compLt_head_recurrence k (m + 1) (N + 1) (Nat.succ_pos N)]
      have hconv : ∀ (F G : PowerSeries ℤ), coeff 0 G = 0 →
          ∑ x ∈ Finset.range (N + 2), coeff x F * coeff (N + 1 - x) G =
            ∑ a ∈ Finset.Icc 1 (N + 1), coeff (N + 1 - a) F * coeff a G := by
        intro F G hG0
        rw [Finset.sum_range_succ, Nat.sub_self, hG0, mul_zero, add_zero]
        refine Finset.sum_nbij (fun x => N + 1 - x) ?_ ?_ ?_ ?_
        · intro x hx; have := Finset.mem_range.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro x1 hx1 x2 hx2 h
          have := Finset.mem_range.mp hx1; have := Finset.mem_range.mp hx2; dsimp only at h; omega
        · intro a ha
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
          exact ⟨N + 1 - a, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro x hx
          have := Finset.mem_range.mp hx
          rw [show N + 1 - (N + 1 - x) = x by omega]
      rw [hconv _ Wbig (by simp [Wbig, show ¬ k ≤ 0 by omega]),
        hconv _ Wsmall (by simp [Wsmall])]
      have hcomb :
          ∑ a ∈ Finset.Icc 1 (N + 1),
              (coeff (N + 1 - a) (compLtSeries k (m + 1)) * coeff a Wbig +
                coeff (N + 1 - a) (compLtSeries k m) * coeff a Wsmall) =
            ∑ a ∈ Finset.Icc 1 (N + 1),
              if a < k then
                if 1 ≤ m + 1 then coeff (N + 1 - a) (compLtSeries k (m + 1 - 1)) else 0
              else coeff (N + 1 - a) (compLtSeries k (m + 1)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
        simp only [Wbig, Wsmall, coeff_mk, show 1 ≤ m + 1 by omega, Nat.add_sub_cancel, ite_true]
        by_cases hak : a < k
        · rw [ite_eq_left hak, ite_eq_right (by omega : ¬ k ≤ a), ite_eq_left ⟨ha1, hak⟩]
          ring
        · rw [ite_eq_right hak, ite_eq_left (by omega : k ≤ a),
            ite_eq_right (by omega : ¬ (1 ≤ a ∧ a < k))]
          ring
      rw [Finset.sum_add_distrib] at hcomb
      linarith
  have hfac : (1 - (X : PowerSeries ℤ)) * (1 + Wbig) = 1 - X + X ^ k := by
    rw [mul_add, mul_one, hWbig]
  induction m with
  | zero =>
    rw [pow_one, pow_one, pow_zero, pow_zero, mul_one, mul_one, ← hfac,
      mul_comm (1 - X) (1 + Wbig), ← mul_assoc, hbase]
  | succ m ih =>
    have hmul : compLtSeries k (m + 1) * (1 - X + X ^ k) =
        - (compLtSeries k m * (X * (1 - X ^ (k - 1)))) := by
      rw [← hfac, mul_comm (1 - X) (1 + Wbig), ← mul_assoc, hstep m, ← hWsmall]
      ring
    rw [pow_succ', ← mul_assoc, hmul, neg_mul, mul_right_comm, ih]
    rw [pow_succ, pow_succ, pow_succ]
    ring

private theorem negBinom_trunc_mul {R : Type*} [CommRing R] (Z : R) (m B : ℕ) :
    ∃ rem : R,
      (1 + Z) ^ (m + 1) *
          (∑ r ∈ Finset.range (B + 1), (-1 : R) ^ r * ((m + r).choose m : R) * Z ^ r) =
        1 + Z ^ (B + 1) * rem := by
  induction m with
  | zero =>
    refine ⟨(-1 : R) ^ B, ?_⟩
    simp only [Nat.zero_add, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one]
    induction B with
    | zero => simp
    | succ B ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ, pow_succ]
      ring
  | succ m ih =>
    have hdiff : (1 + Z) *
        (∑ r ∈ Finset.range (B + 1), (-1 : R) ^ r * ((m + 1 + r).choose (m + 1) : R) * Z ^ r) =
        (∑ r ∈ Finset.range (B + 1), (-1 : R) ^ r * ((m + r).choose m : R) * Z ^ r) +
          (-1 : R) ^ B * ((m + 1 + B).choose (m + 1) : R) * Z ^ (B + 1) := by
      clear ih
      induction B with
      | zero => simp
      | succ B ihB =>
        rw [Finset.sum_range_succ (n := B + 1), mul_add, ihB, Finset.sum_range_succ (n := B + 1)]
        have hpas : ((m + 1 + (B + 1)).choose (m + 1) : R) =
            ((m + 1 + B).choose m : R) + ((m + 1 + B).choose (m + 1) : R) := by
          norm_cast
        rw [show m + (B + 1) = m + 1 + B by omega, hpas, pow_succ, pow_succ]
        ring
    obtain ⟨rem, hrem⟩ := ih
    refine ⟨rem + (1 + Z) ^ (m + 1) * ((-1 : R) ^ B * ((m + 1 + B).choose (m + 1) : R)), ?_⟩
    rw [pow_succ, mul_assoc, hdiff, mul_add, hrem]
    ring

end EvenOddCompositionsClosed

open EvenOddCompositionsClosed PowerSeries

/-- **Legendre's identity for partitions into distinct parts.** For a natural number $n$, let
$E(n)$ and $O(n)$ be the numbers of partitions of $n$ into distinct parts with an even and an
odd number of parts, respectively. If $2n = j(3j + 1)$ or $2n = j(3j - 1)$ for some integer
$j \ge 0$, then $E(n) - O(n) = (-1)^j$; otherwise $E(n) - O(n) = 0$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 1 (Legendre)
(`jis-2024-24.6.5-thm-1`). -/
public theorem sum_distincts_neg_one_pow_card (n : ℕ) :
    (∀ j : ℕ, 2 * n = j * (3 * j + 1) ∨ 2 * n = j * (3 * j - 1) →
        ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card = (-1) ^ j) ∧
      ((∀ j : ℕ, 2 * n ≠ j * (3 * j + 1) ∧ 2 * n ≠ j * (3 * j - 1)) →
        ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card = 0) := by
  have hfilt : (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
      a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) = Nat.Partition.distincts n := by
    rw [Finset.filter_eq_self]
    intro p _ a _
    omega
  have h := jtp_dichotomy 3 1 n le_rfl (by decide)
  dsimp only at h
  rw [show 3 - 1 = 2 by decide, hfilt] at h
  have hE_nat : ∀ k : ℕ, 2 * (3 * (k * (k - 1) / 2) + 1 * k) = k * (3 * k - 1) := by
    intro k
    have hev : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨t, by ring⟩ _
      · exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
    have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hev
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel] at hmul ⊢
      have h1 : 2 * (3 * ((m + 1) * m / 2) + 1 * (m + 1)) =
          3 * (2 * ((m + 1) * m / 2)) + 2 * (m + 1) := by ring
      rw [h1, hmul]
      have : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      rw [this]; ring
  have hE_neg : ∀ m : ℕ, 2 * (3 * ((m + 1) * m / 2) + 2 * (m + 1)) =
      (m + 1) * (3 * (m + 1) + 1) := by
    intro m
    have hev : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact dvd_mul_of_dvd_right ⟨t, by ring⟩ _
      · exact dvd_mul_of_dvd_left ⟨t + 1, by ring⟩ _
    have hmul : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' hev
    have h1 : 2 * (3 * ((m + 1) * m / 2) + 2 * (m + 1)) =
        3 * (2 * ((m + 1) * m / 2)) + 4 * (m + 1) := by ring
    rw [h1, hmul]; ring
  constructor
  · intro j hj
    rcases hj with hj | hj
    · cases j with
      | zero =>
        exact h.1 0 (by simp at hj ⊢; omega)
      | succ m =>
        have := h.1 (Int.negSucc m) (by
          dsimp only
          have hm := hE_neg m
          omega)
        simpa [Int.natAbs_negSucc] using this
    · exact h.1 j (by dsimp only; have hm := hE_nat j; omega)
  · intro hnone
    refine h.2 fun z hz => ?_
    cases z with
    | ofNat k =>
      exact (hnone k).2 (by have hm := hE_nat k; dsimp only at hz; omega)
    | negSucc m =>
      exact (hnone (m + 1)).1 (by have hm := hE_neg m; dsimp only at hz; omega)

/-- **Nyirenda's identity for distinct parts modulo a multiple of four.** Let $r \ge 1$ and $n$
be natural numbers, and let $E(n)$ and $O(n)$ be the numbers of partitions of $n$ into distinct
parts, each congruent to $0$, $2r + 1$ or $2r - 1$ modulo $4r$, with an even and an odd number
of parts, respectively. If $n = j(2rj + 1)$ or $n = j(2rj - 1)$ for some integer $j \ge 0$, then
$E(n) - O(n) = (-1)^j$; otherwise $E(n) - O(n) = 0$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 9 (Nyirenda)
(`jis-2024-24.6.5-thm-9`). -/
public theorem sum_distincts_mod_four_mul_neg_one_pow_card (r n : ℕ) (hr : 1 ≤ r) :
    (∀ j : ℕ, n = j * (2 * r * j + 1) ∨ n = j * (2 * r * j - 1) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (4 * r) = 0 ∨ a % (4 * r) = 2 * r + 1 ∨ a % (4 * r) = 2 * r - 1),
          (-1 : ℤ) ^ p.parts.card = (-1) ^ j) ∧
      ((∀ j : ℕ, n ≠ j * (2 * r * j + 1) ∧ n ≠ j * (2 * r * j - 1)) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (4 * r) = 0 ∨ a % (4 * r) = 2 * r + 1 ∨ a % (4 * r) = 2 * r - 1),
          (-1 : ℤ) ^ p.parts.card = 0) := by
  have h := jtp_dichotomy (4 * r) (2 * r - 1) n (by omega) (by omega)
  have hfilt : (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
        a % (4 * r) = 0 ∨ a % (4 * r) = 2 * r + 1 ∨ a % (4 * r) = 2 * r - 1) =
      (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
        a % (4 * r) = 0 ∨ a % (4 * r) = 2 * r - 1 ∨ a % (4 * r) = 4 * r - (2 * r - 1)) := by
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => forall₂_congr fun a _ => ?_
    have : 4 * r - (2 * r - 1) = 2 * r + 1 := by omega
    rw [this]; tauto
  rw [hfilt]
  have hE_nat : ∀ k : ℕ,
      4 * r * (k * (k - 1) / 2) + (2 * r - 1) * k = k * (2 * r * k - 1) := by
    intro k
    have hev : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨t, by ring⟩ _
      · exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
    have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hev
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel] at hmul ⊢
      have h1 : 4 * r * ((m + 1) * m / 2) = 2 * r * (2 * ((m + 1) * m / 2)) := by ring
      rw [h1, hmul]
      zify [show 1 ≤ 2 * r by omega, show 1 ≤ 2 * r * (m + 1) by nlinarith]
      ring
  have hE_neg : ∀ m : ℕ,
      4 * r * ((m + 1) * m / 2) + (4 * r - (2 * r - 1)) * (m + 1) =
        (m + 1) * (2 * r * (m + 1) + 1) := by
    intro m
    have hev : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact dvd_mul_of_dvd_right ⟨t, by ring⟩ _
      · exact dvd_mul_of_dvd_left ⟨t + 1, by ring⟩ _
    have hmul : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' hev
    have h1 : 4 * r * ((m + 1) * m / 2) = 2 * r * (2 * ((m + 1) * m / 2)) := by ring
    have h2 : 4 * r - (2 * r - 1) = 2 * r + 1 := by omega
    rw [h1, hmul, h2]; ring
  constructor
  · intro j hj
    rcases hj with hj | hj
    · cases j with
      | zero =>
        exact h.1 0 (by simp at hj ⊢; omega)
      | succ m =>
        have := h.1 (Int.negSucc m) (by dsimp only; rw [hE_neg m]; exact hj)
        simpa [Int.natAbs_negSucc] using this
    · exact h.1 j (by dsimp only; rw [hE_nat j]; exact hj)
  · intro hnone
    refine h.2 fun z hz => ?_
    cases z with
    | ofNat k =>
      dsimp only at hz; rw [hE_nat k] at hz; exact (hnone k).2 hz
    | negSucc m =>
      dsimp only at hz; rw [hE_neg m] at hz; exact (hnone (m + 1)).1 hz

/-- **Nyirenda's identity for distinct parts modulo an odd number.** Let $r \ge 1$ and $n$ be
natural numbers, and let $E(n)$ and $O(n)$ be the numbers of partitions of $n$ into distinct
parts, each congruent to $0$, $r$ or $r + 1$ modulo $2r + 1$, with an even and an odd number of
parts, respectively. If $2n = j((2r + 1)j + 1)$ or $2n = j((2r + 1)j - 1)$ for some integer
$j \ge 0$, then $E(n) - O(n) = (-1)^j$; otherwise $E(n) - O(n) = 0$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 9 (Nyirenda)
(`jis-2024-24.6.5-thm-9`). -/
public theorem sum_distincts_mod_two_mul_add_one_neg_one_pow_card (r n : ℕ)
    (hr : 1 ≤ r) :
    (∀ j : ℕ, 2 * n = j * ((2 * r + 1) * j + 1) ∨ 2 * n = j * ((2 * r + 1) * j - 1) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (2 * r + 1) = 0 ∨ a % (2 * r + 1) = r ∨ a % (2 * r + 1) = r + 1),
          (-1 : ℤ) ^ p.parts.card = (-1) ^ j) ∧
      ((∀ j : ℕ, 2 * n ≠ j * ((2 * r + 1) * j + 1) ∧ 2 * n ≠ j * ((2 * r + 1) * j - 1)) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (2 * r + 1) = 0 ∨ a % (2 * r + 1) = r ∨ a % (2 * r + 1) = r + 1),
          (-1 : ℤ) ^ p.parts.card = 0) := by
  have h := jtp_dichotomy (2 * r + 1) r n hr (by omega)
  have hsub : 2 * r + 1 - r = r + 1 := by omega
  rw [hsub] at h
  have hE_nat : ∀ k : ℕ,
      2 * ((2 * r + 1) * (k * (k - 1) / 2) + r * k) = k * ((2 * r + 1) * k - 1) := by
    intro k
    have hev : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨t, by ring⟩ _
      · exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
    have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hev
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel] at hmul ⊢
      have h1 : 2 * ((2 * r + 1) * ((m + 1) * m / 2) + r * (m + 1)) =
          (2 * r + 1) * (2 * ((m + 1) * m / 2)) + 2 * r * (m + 1) := by ring
      rw [h1, hmul]
      zify [show 1 ≤ (2 * r + 1) * (m + 1) by nlinarith]
      ring
  have hE_neg : ∀ m : ℕ,
      2 * ((2 * r + 1) * ((m + 1) * m / 2) + (r + 1) * (m + 1)) =
        (m + 1) * ((2 * r + 1) * (m + 1) + 1) := by
    intro m
    have hev : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact dvd_mul_of_dvd_right ⟨t, by ring⟩ _
      · exact dvd_mul_of_dvd_left ⟨t + 1, by ring⟩ _
    have hmul : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' hev
    have h1 : 2 * ((2 * r + 1) * ((m + 1) * m / 2) + (r + 1) * (m + 1)) =
        (2 * r + 1) * (2 * ((m + 1) * m / 2)) + 2 * (r + 1) * (m + 1) := by ring
    rw [h1, hmul]; ring
  constructor
  · intro j hj
    rcases hj with hj | hj
    · cases j with
      | zero => exact h.1 0 (by simp at hj ⊢; omega)
      | succ m =>
        have := h.1 (Int.negSucc m) (by dsimp only; have hm := hE_neg m; omega)
        simpa [Int.natAbs_negSucc] using this
    · exact h.1 j (by dsimp only; have hm := hE_nat j; omega)
  · intro hnone
    refine h.2 fun z hz => ?_
    cases z with
    | ofNat k =>
      exact (hnone k).2 (by dsimp only at hz; have hm := hE_nat k; omega)
    | negSucc m =>
      exact (hnone (m + 1)).1 (by dsimp only at hz; have hm := hE_neg m; omega)

/-- **Signed count of residue-class compositions with parts at least $2r - s$.** Let $r > s \ge 0$,
let $k = 2r - s$ and let $n \ge 1$. Among the compositions of $n + k - 1$ whose parts are all at
least $k$ and congruent to $k + s$ modulo $r$, let $b^{r,s}_{k,n}$ be the number with an odd
number of parts minus the number with an even number of parts. Then $b^{r,s}_{k,n} = (-1)^j$ if
$n = 3rj + s + 1$ or $n = 3rj + r + s + 1$ for some $j \ge 0$, and $b^{r,s}_{k,n} = 0$ otherwise.

The source record writes this quantity as $d^{r,s}_{k,n}$; the paper's proof computes
$b^{r,s}_{k,n}$, the quantity stated here.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Corollary 13
(`jis-2024-24.6.5-cor-13`). -/
public theorem compositionOddMinusEven_parts_ge_modEq_two_mul_sub (n r s : ℕ)
    (hn : 1 ≤ n) (hsr : s < r) :
    (∀ j : ℕ, n = 3 * r * j + s + 1 ∨ n = 3 * r * j + r + s + 1 →
        compositionOddMinusEven (n + (2 * r - s) - 1)
          (fun c => ∀ a ∈ c.blocks, 2 * r - s ≤ a ∧ a % r = (2 * r - s + s) % r)
          = (-1) ^ j) ∧
      ((∀ j : ℕ, n ≠ 3 * r * j + s + 1 ∧ n ≠ 3 * r * j + r + s + 1) →
        compositionOddMinusEven (n + (2 * r - s) - 1)
          (fun c => ∀ a ∈ c.blocks, 2 * r - s ≤ a ∧ a % r = (2 * r - s + s) % r) = 0) := by
  have hr : 0 < r := Nat.zero_lt_of_lt hsr
  have hpred : (fun c : Composition (n + (2 * r - s) - 1) =>
      ∀ a ∈ c.blocks, 2 * r - s ≤ a ∧ a % r = (2 * r - s + s) % r) =
      (fun c => ∀ a ∈ c.blocks, 2 * r ≤ a ∧ r ∣ a) := by
    funext c
    apply propext
    refine forall₂_congr fun a _ => ?_
    rw [show 2 * r - s + s = 2 * r by omega, Nat.mul_mod_left, ← Nat.dvd_iff_mod_eq_zero]
    refine ⟨fun ⟨hge, hdvd⟩ => ⟨?_, hdvd⟩, fun ⟨hge, hdvd⟩ => ⟨by omega, hdvd⟩⟩
    obtain ⟨t, rfl⟩ := hdvd
    have ht : 2 ≤ t := by
      by_contra hlt
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl <;> omega
    nlinarith
  rw [hpred]
  by_cases hdvd : r ∣ n + (2 * r - s) - 1
  · obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 1 ≤ q := by
      by_contra hlt
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hred : compositionOddMinusEven (n + (2 * r - s) - 1)
        (fun c => ∀ a ∈ c.blocks, 2 * r ≤ a ∧ r ∣ a) =
        compositionOddMinusEven ((q - 1) + 1) (fun c => ∀ a ∈ c.blocks, 1 < a) := by
      rw [hq, signedCount_large_multiples hr, Nat.sub_add_cancel hq_pos]
    rw [hred]
    have hgt := compositionOddMinusEven_parts_gt_one (q - 1)
    constructor
    · intro j hj
      refine hgt.1 j ?_
      rcases hj with rfl | rfl
      · left
        have h1 : 3 * r * j + s + 1 + (2 * r - s) - 1 = r * (3 * j + 2) := by
          rw [show 3 * r * j + s + 1 + (2 * r - s) - 1 = 3 * r * j + 2 * r by omega]; ring
        have : r * q = r * (3 * j + 2) := by rw [← hq, h1]
        have := Nat.eq_of_mul_eq_mul_left hr this
        omega
      · right
        have h2 : 3 * r * j + r + s + 1 + (2 * r - s) - 1 = r * (3 * j + 3) := by
          rw [show 3 * r * j + r + s + 1 + (2 * r - s) - 1 = 3 * r * j + 3 * r by omega]; ring
        have : r * q = r * (3 * j + 3) := by rw [← hq, h2]
        have := Nat.eq_of_mul_eq_mul_left hr this
        omega
    · intro hnone
      refine hgt.2 fun j => ⟨?_, ?_⟩
      · intro h1
        apply (hnone j).1
        have : q = 3 * j + 2 := by omega
        rw [this] at hq
        have hmul : r * (3 * j + 2) = 3 * r * j + 2 * r := by ring
        rw [hmul] at hq
        omega
      · intro h2
        apply (hnone j).2
        have : q = 3 * j + 3 := by omega
        rw [this] at hq
        have hmul : r * (3 * j + 3) = 3 * r * j + 3 * r := by ring
        rw [hmul] at hq
        omega
  · have hzero : compositionOddMinusEven (n + (2 * r - s) - 1)
        (fun c => ∀ a ∈ c.blocks, 2 * r ≤ a ∧ r ∣ a) = 0 := by
      unfold compositionOddMinusEven
      refine Finset.sum_eq_zero fun c _ => ite_eq_right fun hc => hdvd ?_
      rw [← c.blocks_sum]
      exact List.dvd_sum fun a ha => (hc a ha).2
    rw [hzero]
    constructor
    · intro j hj
      exfalso
      apply hdvd
      rcases hj with rfl | rfl
      · refine ⟨3 * j + 2, ?_⟩
        rw [show 3 * r * j + s + 1 + (2 * r - s) - 1 = 3 * r * j + 2 * r by omega]; ring
      · refine ⟨3 * j + 3, ?_⟩
        rw [show 3 * r * j + r + s + 1 + (2 * r - s) - 1 = 3 * r * j + 3 * r by omega]; ring
    · intro _; rfl

/-- **Franklin's partition identity.** Let $k \ge 1$ and let $m$ and $n$ be natural numbers. The
number of partitions of $n$ in which exactly $m$ distinct part sizes occur at least $k$ times
equals the number of partitions of $n$ in which exactly $m$ distinct part sizes are divisible by
$k$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 14 (Franklin)
(`jis-2024-24.6.5-thm-14`). -/
public theorem card_partition_franklin (k m n : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun p : n.Partition =>
        (p.parts.toFinset.filter fun a => k ≤ p.parts.count a).card = m).card
      = (Finset.univ.filter fun p : n.Partition =>
        (p.parts.toFinset.filter fun a => k ∣ a).card = m).card := by
  classical
  let s := Finset.Icc 1 n
  let L : PowerSeries (Polynomial ℤ) :=
    ∏ a ∈ s, polyGeomStep a (fun c => if k ≤ c then Polynomial.X else 1)
  let R : PowerSeries (Polynomial ℤ) :=
    ∏ a ∈ s, polyGeomStep a (fun c => if k ∣ a ∧ 1 ≤ c then Polynomial.X else 1)
  let D : PowerSeries (Polynomial ℤ) :=
    ∏ a ∈ s, (1 - (X : PowerSeries (Polynomial ℤ)) ^ a)
  have hD0 : constantCoeff D = 1 := by
    dsimp only [D]
    rw [map_prod]
    exact Finset.prod_eq_one fun a ha => by
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      simp [show a ≠ 0 by omega]
  have hDL : D * L = ∏ a ∈ s,
      (1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ (a * k)) := by
    dsimp only [D, L]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a ha =>
      one_sub_X_pow_mul_franklinLHS k a hk (Finset.mem_Icc.mp ha).1
  have hDR : D * R = ∏ a ∈ s.filter (k ∣ ·),
      (1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ a) := by
    dsimp only [D, R]
    rw [← Finset.prod_mul_distrib]
    have h1 : ∏ a ∈ s, (1 - (X : PowerSeries (Polynomial ℤ)) ^ a) *
          polyGeomStep a (fun c => if k ∣ a ∧ 1 ≤ c then Polynomial.X else 1) =
        ∏ a ∈ s, if k ∣ a then
          1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ a else 1 :=
      Finset.prod_congr rfl fun a ha =>
        one_sub_X_pow_mul_franklinRHS k a (Finset.mem_Icc.mp ha).1
    rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one]
  -- Split `s` into `{ a ∈ s | a * k ≤ n }` and `{ a ∈ s | n < a * k }`:
  have hL_split : D * L =
      (∏ a ∈ s.filter (fun a => a * k ≤ n),
          (1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ (a * k))) *
        (∏ a ∈ s.filter (fun a => ¬ a * k ≤ n),
          (1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ (a * k))) := by
    rw [hDL, ← Finset.prod_filter_mul_prod_filter_not s (fun a => a * k ≤ n)]
  have hL_match : ∏ a ∈ s.filter (fun a => a * k ≤ n),
        (1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ (a * k)) =
      D * R := by
    rw [hDR]
    refine Finset.prod_nbij (· * k) ?_ ?_ ?_ ?_
    · intro a ha
      have ⟨has, hak⟩ := Finset.mem_filter.mp ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp has).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hk, hak⟩, dvd_mul_left k a⟩
    · intro a1 _ a2 _ h
      dsimp only at h
      exact Nat.eq_of_mul_eq_mul_right hk h
    · intro b hb
      have ⟨hbs, hkb⟩ := Finset.mem_filter.mp hb
      have ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbs
      obtain ⟨a, rfl⟩ := hkb
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h => by
        rw [h, mul_zero] at hb1; omega
      have han : a ≤ n := le_trans (Nat.le_mul_of_pos_left a hk) hbn
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, han⟩, by rwa [mul_comm]⟩, ?_⟩
      dsimp only; rw [mul_comm]
    · intro a _; rfl
  have htail_one : ∀ r ≤ n,
      coeff r (∏ a ∈ s.filter (fun a => ¬ a * k ≤ n),
          (1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ (a * k))) =
        coeff r (1 : PowerSeries (Polynomial ℤ)) := by
    have haux : ∀ t : Finset ℕ, (∀ a ∈ t, n < a * k) →
        ∀ r ≤ n, coeff r (∏ a ∈ t,
            (1 + C (Polynomial.X - 1) * (X : PowerSeries (Polynomial ℤ)) ^ (a * k))) =
          coeff r (1 : PowerSeries (Polynomial ℤ)) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => intro r _; simp
      | insert a t hat ih =>
        intro r hr
        rw [Finset.prod_insert hat]
        have h1 : ∀ u ≤ n, coeff u (1 + C (Polynomial.X - 1) *
            (X : PowerSeries (Polynomial ℤ)) ^ (a * k)) =
            coeff u (1 : PowerSeries (Polynomial ℤ)) := by
          intro u hu
          have hlt := ht a (Finset.mem_insert_self a t)
          rw [map_add, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : u ≠ a * k),
            mul_zero, add_zero]
        have h2 := ih (fun b hb => ht b (Finset.mem_insert_of_mem hb))
        simpa only [one_mul] using coeff_le_mul_congr h1 h2 r hr
    exact haux _ fun a ha => by have := (Finset.mem_filter.mp ha).2; omega
  have hLR_coeff : coeff n L = coeff n R := by
    refine eq_coeff_le_of_mul_eq_coeff_le hD0 ?_ n le_rfl
    intro r hr
    rw [mul_comm L D, mul_comm R D, hL_split, hL_match]
    simpa only [mul_one] using
      coeff_le_mul_congr (fun u _ => rfl) htail_one r hr
  -- Expand both `coeff n L` and `coeff n R` as partition sums of `Polynomial.X ^ (...)`:
  have hL_sum : coeff n L = ∑ p : n.Partition,
      (Polynomial.X : Polynomial ℤ) ^
        (p.parts.toFinset.filter fun a => k ≤ p.parts.count a).card := by
    dsimp only [L]
    rw [coeff_prod_polyGeomStep_eq_partition_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    ext a
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hka⟩
      have hpos : 0 < p.parts.count a := lt_of_lt_of_le hk hka
      exact ⟨Multiset.count_pos.mp hpos, hka⟩
    · rintro ⟨hap, hka⟩
      have ha1 : 1 ≤ a := p.parts_pos hap
      have han : a ≤ n := by have := Multiset.le_sum_of_mem hap; rwa [p.parts_sum] at this
      exact ⟨⟨ha1, han⟩, hka⟩
  have hR_sum : coeff n R = ∑ p : n.Partition,
      (Polynomial.X : Polynomial ℤ) ^
        (p.parts.toFinset.filter fun a => k ∣ a).card := by
    dsimp only [R]
    rw [coeff_prod_polyGeomStep_eq_partition_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    ext a
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hka, hc1⟩
      exact ⟨Multiset.count_pos.mp hc1, hka⟩
    · rintro ⟨hap, hka⟩
      have ha1 : 1 ≤ a := p.parts_pos hap
      have han : a ≤ n := by have := Multiset.le_sum_of_mem hap; rwa [p.parts_sum] at this
      exact ⟨⟨ha1, han⟩, hka, Multiset.count_pos.mpr hap⟩
  rw [hL_sum, hR_sum] at hLR_coeff
  have hpoly := congrArg (Polynomial.lcoeff ℤ m) hLR_coeff
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] at hpoly
  have hcard : ∀ (f : n.Partition → ℕ),
      (∑ p : n.Partition, if m = f p then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun p : n.Partition => f p = m).card : ℤ) := by
    intro f
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : f p = m
    · rw [ite_eq_left h.symm, ite_eq_left h, Nat.cast_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Nat.cast_zero]
  rw [hcard, hcard] at hpoly
  exact Int.ofNat.inj hpoly

/-- **Signed count of Huang's compositions, monomial form.** Let $k \ge 2$, $m \ge 0$ and
$n \ge 1$. Among the compositions of $n + k - 1$ with exactly $m$ parts less than $k$ in which
every part less than $k$ is preceded by a part at least $k$ and followed by a part that is either
the last part or greater than $k$, let $b^{(m)}_{k,n}$ be the number with an odd number of parts
minus the number with an even number of parts. Then $b^{(m)}_{k,n}$ is the sum of
$(-1)^j \binom{i}{m} \binom{i+j-1}{j}$ over all $i, j \ge 0$ and all functions
$g \colon \{1, \dots, m\} \to \{0, 1, \dots, k-2\}$ with
$i + (k+1)m + jk + g(1) + \dots + g(m) = n$, where $\binom{-1}{0} = 1$.

Grouping the functions $g$ by the partition $\lambda$ formed by their nonzero values gives the
paper's form of the sum: over partitions $\lambda$ with at most $m$ parts, each at most $k-2$
(written $\lambda \subseteq (k-2)^m$), of size $|\lambda| = n - i - (k+1)m - jk$, each weighted
by $m_\lambda(1^m)$, the monomial symmetric function $m_\lambda$ in $m$ variables evaluated at
$x_1 = \dots = x_m = 1$, which is the number of functions $g$ in the group.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 16
(`jis-2024-24.6.5-thm-16`). -/
public theorem compositionOddMinusEven_huang_eq_sum_monomial (k m n : ℕ)
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    compositionOddMinusEven (n + k - 1)
        (fun c => (c.blocks.filter fun a => a < k).length = m ∧
          IsHuangSmallPartPlacement k c.blocks)
      = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ g : Fin m → Fin (k - 1),
          if i + (k + 1) * m + j * k + ∑ t, (g t : ℕ) = n then
            (-1 : ℤ) ^ j * (i.choose m : ℤ) * ((i + j - 1).choose j : ℤ)
          else 0 := by
  classical
  rw [compositionOddMinusEven_huang_eq_sum k m n (by omega) hn]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  set a := i + (k + 1) * m + j * k
  set C0 : ℤ := (-1 : ℤ) ^ j * (i.choose m : ℤ) * ((i + j - 1).choose j : ℤ)
  have hrhs : (∑ g : Fin m → Fin (k - 1), if a + ∑ t, (g t : ℕ) = n then C0 else 0) =
      C0 * (Fintype.card { g : Fin m → Fin (k - 1) // a + ∑ t, (g t : ℕ) = n } : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [Fintype.card_subtype]
  rw [hrhs]
  by_cases ha : a ≤ n
  · have hcard : Fintype.card { g : Fin m → Fin (k - 1) // a + ∑ t, (g t : ℕ) = n } =
        Fintype.card { g : Fin m → Fin (k - 1) // ∑ t, (g t : ℕ) = n - a } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by omega)
    rw [hcard, card_fin_fun_sum_eq (k - 1) m (n - a) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    by_cases hl : l * (k - 1) ≤ n - a
    · let h0 := n - a - l * (k - 1)
      rw [Finset.sum_eq_single h0
        (fun h _ hh => ite_eq_right (by dsimp [h0] at hh; omega))
        (fun hh => (hh (Finset.mem_range.mpr (by dsimp [h0]; omega))).elim),
        Finset.sum_eq_single h0
        (fun h _ hh => by rw [ite_eq_right (by dsimp [h0] at hh; omega), mul_zero])
        (fun hh => (hh (Finset.mem_range.mpr (by dsimp [h0]; omega))).elim),
        ite_eq_left (by dsimp [h0]; omega), ite_eq_left (by dsimp [h0]; omega)]
      dsimp only [C0]
      rw [pow_add]
      ring
    · rw [Finset.sum_eq_zero fun h _ => ite_eq_right (by omega),
        Finset.sum_eq_zero fun h _ => by rw [ite_eq_right (by omega), mul_zero]]
  · have : IsEmpty { g : Fin m → Fin (k - 1) // a + ∑ t, (g t : ℕ) = n } :=
      ⟨fun ⟨_, hg⟩ => ha (by omega)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ => ite_eq_right (by omega)

/-- **Signed count of compositions with exactly $m$ parts less than $k$.** Let $k, n \ge 1$ and
$m \ge 0$. Among the compositions of $n + k - 1$ with exactly $m$ parts less than $k$, the number
with an odd number of parts minus the number with an even number of parts is the sum of
$(-1)^{i+\ell+1} \binom{i+j-1}{j} \binom{i}{m} \binom{m}{\ell}$ over all $i, j, \ell \ge 0$ with
$i + j + (k-1)(\ell + i - m - 1) = n$, where $\binom{-1}{0} = 1$.

Only finitely many terms are nonzero: a nonzero term has $\ell \le m$ and
$i, j \le n + (k-1)(m+1)$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 17
(`jis-2024-24.6.5-thm-17`). -/
public theorem compositionOddMinusEven_parts_lt_eq_sum (k m n : ℕ) (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    compositionOddMinusEven (n + k - 1) (fun c => (c.blocks.filter fun a => a < k).length = m)
      = ∑ i ∈ Finset.range (n + k * (m + 1) + 1), ∑ j ∈ Finset.range (n + k * (m + 1) + 1),
          ∑ l ∈ Finset.range (m + 1),
            if (i : ℤ) + j + ((k : ℤ) - 1) * ((l : ℤ) + i - m - 1) = n then
              (-1 : ℤ) ^ (i + l + 1) * ((i + j - 1).choose j : ℤ) * (i.choose m : ℤ) *
                (m.choose l : ℤ)
            else 0 := by
  let B := n + k * (m + 1)
  let N := n + k - 1
  let Z : PowerSeries ℤ := X ^ k * geomSeries
  let S : PowerSeries ℤ :=
    (-1 : PowerSeries ℤ) ^ (m + 1) * (1 - X ^ (k - 1)) ^ m * X ^ m * geomSeries ^ m *
      ∑ r ∈ Finset.range (B + 1),
        C ((-1 : ℤ) ^ r * ((m + r).choose m : ℤ)) * Z ^ r
  have hQ0 : constantCoeff ((1 - (X : PowerSeries ℤ) + X ^ k) ^ (m + 1)) = 1 := by
    rw [map_pow, map_add, map_sub, map_one, constantCoeff_X, map_pow, constantCoeff_X]
    cases k with
    | zero => omega
    | succ k' => simp
  have hZ_mul : (1 - (X : PowerSeries ℤ) + X ^ k) * geomSeries = 1 + Z := by
    have h1 : (1 - (X : PowerSeries ℤ) + X ^ k) * geomSeries =
        (1 - X) * geomSeries + X ^ k * geomSeries := by ring
    rw [h1, one_sub_X_mul_geomSeries]
  have hS_mul : S * (1 - X + X ^ k) ^ (m + 1) =
      (-1 : PowerSeries ℤ) ^ (m + 1) * (1 - X) * X ^ m * (1 - X ^ (k - 1)) ^ m *
        ((1 + Z) ^ (m + 1) *
          ∑ r ∈ Finset.range (B + 1), C ((-1 : ℤ) ^ r * ((m + r).choose m : ℤ)) * Z ^ r) := by
    dsimp only [S]
    have hg : geomSeries ^ m * (1 - X + X ^ k) ^ (m + 1) =
        (1 - X) * (1 + Z) ^ (m + 1) := by
      have h1 : (1 - X) * ((1 - X + X ^ k) * geomSeries) ^ (m + 1) =
          (1 - X) * geomSeries * (geomSeries ^ m * (1 - X + X ^ k) ^ (m + 1)) := by
        rw [mul_pow, pow_succ']; ring
      rw [one_sub_X_mul_geomSeries, one_mul, hZ_mul] at h1
      exact h1.symm
    calc
      (-1) ^ (m + 1) * (1 - X ^ (k - 1)) ^ m * X ^ m * geomSeries ^ m *
          (∑ r ∈ Finset.range (B + 1), C ((-1 : ℤ) ^ r * ((m + r).choose m : ℤ)) * Z ^ r) *
          (1 - X + X ^ k) ^ (m + 1)
        = (-1) ^ (m + 1) * (1 - X ^ (k - 1)) ^ m * X ^ m *
            (geomSeries ^ m * (1 - X + X ^ k) ^ (m + 1)) *
            (∑ r ∈ Finset.range (B + 1), C ((-1 : ℤ) ^ r * ((m + r).choose m : ℤ)) * Z ^ r) := by
          ring
      _ = _ := by rw [hg]; ring
  have hcoeff_eq : coeff N (compLtSeries k m) = coeff N S := by
    refine eq_coeff_le_of_mul_eq_coeff_le hQ0 ?_ N le_rfl
    intro t ht
    rw [compLtSeries_eq k m hk, hS_mul]
    obtain ⟨rem, hrem⟩ := negBinom_trunc_mul Z m B
    have hsum_cast : (∑ r ∈ Finset.range (B + 1),
          C ((-1 : ℤ) ^ r * ((m + r).choose m : ℤ)) * Z ^ r) =
        ∑ r ∈ Finset.range (B + 1),
          (-1 : PowerSeries ℤ) ^ r * ((m + r).choose m : PowerSeries ℤ) * Z ^ r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [hsum_cast, hrem, mul_add, mul_one, map_add]
    have hvan : coeff t ((-1 : PowerSeries ℤ) ^ (m + 1) * (1 - X) * X ^ m * (1 - X ^ (k - 1)) ^ m *
        (Z ^ (B + 1) * rem)) = 0 := by
      have hZB : Z ^ (B + 1) = (X : PowerSeries ℤ) ^ (k * (B + 1)) * geomSeries ^ (B + 1) := by
        dsimp only [Z]; rw [mul_pow, ← pow_mul]
      rw [hZB, show (-1 : PowerSeries ℤ) ^ (m + 1) * (1 - X) * X ^ m * (1 - X ^ (k - 1)) ^ m *
          (X ^ (k * (B + 1)) * geomSeries ^ (B + 1) * rem) =
          X ^ (k * (B + 1)) *
            ((-1) ^ (m + 1) * (1 - X) * X ^ m * (1 - X ^ (k - 1)) ^ m *
              geomSeries ^ (B + 1) * rem) by ring, coeff_X_pow_mul_ite]
      have hkB : B + 1 ≤ k * (B + 1) := Nat.le_mul_of_pos_left (B + 1) hk
      have hk1 : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
      have hNB : N ≤ B := by dsimp only [N, B]; omega
      exact ite_eq_right (by omega)
    rw [hvan, add_zero]
  rw [show compositionOddMinusEven (n + k - 1)
      (fun c => (c.blocks.filter fun a => a < k).length = m) = coeff N (compLtSeries k m) by
    simp [compLtSeries, N], hcoeff_eq]
  -- Expand `coeff N S`:
  have hS_exp : S =
      ∑ r ∈ Finset.range (B + 1), ∑ l ∈ Finset.range (m + 1),
        C ((-1 : ℤ) ^ ((m + r) + l + 1) * ((m + r).choose m : ℤ) * (m.choose l : ℤ)) *
          ((X : PowerSeries ℤ) ^ (m + k * r + (k - 1) * l) * geomSeries ^ (m + r)) := by
    have hbinom : (1 - (X : PowerSeries ℤ) ^ (k - 1)) ^ m =
        ∑ l ∈ Finset.range (m + 1),
          C ((-1 : ℤ) ^ l * (m.choose l : ℤ)) * (X : PowerSeries ℤ) ^ ((k - 1) * l) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      have hc : (-1 : PowerSeries ℤ) ^ l * (m.choose l : PowerSeries ℤ) =
          C ((-1 : ℤ) ^ l * (m.choose l : ℤ)) := by simp
      rw [← hc]; ring
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hbinom, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hZpow : Z ^ r = (X : PowerSeries ℤ) ^ (k * r) * geomSeries ^ r := by
      dsimp only [Z]; rw [mul_pow, ← pow_mul]
    rw [hZpow]
    have hX : (X : PowerSeries ℤ) ^ (m + k * r + (k - 1) * l) =
        X ^ m * X ^ (k * r) * X ^ ((k - 1) * l) := by rw [pow_add, pow_add]
    have hG : geomSeries ^ (m + r) = geomSeries ^ m * geomSeries ^ r := pow_add _ _ _
    have hC : C ((-1 : ℤ) ^ ((m + r) + l + 1) * ((m + r).choose m : ℤ) * (m.choose l : ℤ)) =
        (-1 : PowerSeries ℤ) ^ (m + 1) * C ((-1 : ℤ) ^ l * (m.choose l : ℤ)) *
          C ((-1 : ℤ) ^ r * ((m + r).choose m : ℤ)) := by
      rw [show (-1 : PowerSeries ℤ) ^ (m + 1) = C ((-1 : ℤ) ^ (m + 1)) by simp,
        ← map_mul, ← map_mul]
      congr 1
      rw [show m + r + l + 1 = (m + 1) + l + r by omega, pow_add, pow_add]
      ring
    rw [hX, hG, hC]
    ring
  rw [hS_exp, map_sum]
  simp_rw [map_sum, coeff_C_mul, coeff_X_pow_mul_ite, coeff_geomSeries_pow]
  -- Match the `r`-sum (`i = m + r`) with the `i, j, l` triple sum:
  have hreidx : ∀ i ∈ Finset.range (B + 1),
      (∑ j ∈ Finset.range (B + 1), ∑ l ∈ Finset.range (m + 1),
          if (i : ℤ) + j + ((k : ℤ) - 1) * ((l : ℤ) + i - m - 1) = n then
            (-1 : ℤ) ^ (i + l + 1) * ((i + j - 1).choose j : ℤ) * (i.choose m : ℤ) *
              (m.choose l : ℤ)
          else 0) =
      if m ≤ i then
        ∑ l ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (i + l + 1) * (i.choose m : ℤ) * (m.choose l : ℤ) *
            (if m + k * (i - m) + (k - 1) * l ≤ N then
              ((i + (N - (m + k * (i - m) + (k - 1) * l)) - 1).choose
                (N - (m + k * (i - m) + (k - 1) * l)) : ℤ)
            else 0)
      else 0 := by
    intro i _
    by_cases hmi : m ≤ i
    · rw [ite_eq_left hmi, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      set E := m + k * (i - m) + (k - 1) * l
      have hcond : ∀ j : ℕ,
          ((i : ℤ) + j + ((k : ℤ) - 1) * ((l : ℤ) + i - m - 1) = n) ↔ E + j = N := by
        intro j
        have h1 : (E : ℤ) = m + (k : ℤ) * (i - m) + ((k : ℤ) - 1) * l := by
          dsimp only [E]; zify [hk, hmi]
        have h2 : (N : ℤ) = (n : ℤ) + k - 1 := by dsimp only [N]; omega
        have hlin : (E : ℤ) + j - N =
            ((i : ℤ) + j + ((k : ℤ) - 1) * ((l : ℤ) + i - m - 1)) - n := by
          rw [h1, h2]; ring
        have hEQ : E + j = N ↔ (E : ℤ) + j = N := by omega
        rw [hEQ]
        constructor <;> intro h <;> linarith
      by_cases hEN : E ≤ N
      · rw [ite_eq_left hEN]
        have hk1 : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
        have hNB : N - E ≤ B := by dsimp only [N, B]; omega
        rw [Finset.sum_eq_single (N - E)
          (fun j _ hj => ite_eq_right fun h => hj (by rw [hcond] at h; omega))
          (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
          ite_eq_left ((hcond (N - E)).mpr (by omega))]
        ring
      · rw [ite_eq_right hEN, mul_zero]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hEN (by rw [hcond] at h; omega)
    · rw [ite_eq_right hmi]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
      split_ifs
      · rw [Nat.choose_eq_zero_of_lt (by omega : i < m)]; simp
      · rfl
  rw [Finset.sum_congr rfl hreidx, ← Finset.sum_filter]
  -- Drop terms `r` with `m + r > B` (all vanish since `m + k * r ≥ m + r > B ≥ N`):
  have hdrop : ∑ r ∈ Finset.range (B + 1), ∑ l ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m + r + l + 1) * ((m + r).choose m : ℤ) * (m.choose l : ℤ) *
          (if m + k * r + (k - 1) * l ≤ N then
            ((m + r + (N - (m + k * r + (k - 1) * l)) - 1).choose
              (N - (m + k * r + (k - 1) * l)) : ℤ)
          else 0) =
      ∑ r ∈ (Finset.range (B + 1)).filter (fun r => m + r ≤ B), ∑ l ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m + r + l + 1) * ((m + r).choose m : ℤ) * (m.choose l : ℤ) *
          (if m + k * r + (k - 1) * l ≤ N then
            ((m + r + (N - (m + k * r + (k - 1) * l)) - 1).choose
              (N - (m + k * r + (k - 1) * l)) : ℤ)
          else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnr => ?_
    have hgt : B < m + r := by
      by_contra hle
      exact hnr (Finset.mem_filter.mpr ⟨hr, by omega⟩)
    have hk1 : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
    have hNB : N ≤ B := by dsimp only [N, B]; omega
    have hkr : r ≤ k * r := Nat.le_mul_of_pos_left r hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right (by omega), mul_zero]
  rw [hdrop]
  refine Finset.sum_nbij (fun r => m + r) ?_ ?_ ?_ ?_
  · intro r hr
    have hmr := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_add_right m r⟩
  · intro r1 _ r2 _ h; dsimp only at h; omega
  · intro i hi
    have ⟨hir, hmi⟩ := Finset.mem_filter.mp hi
    have hiB := Finset.mem_range.mp hir
    exact ⟨i - m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
      by dsimp only; omega⟩
  · intro r _
    rw [Nat.add_sub_cancel_left]

end

end MetaMathlibExt
