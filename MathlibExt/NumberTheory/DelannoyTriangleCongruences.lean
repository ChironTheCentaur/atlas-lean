/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.NumberTheory.FermatQuotient
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.BinomialHarmonicExpansion
import MathlibExt.NumberTheory.DelannoyHarmonicCongruence

/-!
# Remaining Delannoy triangle and generalized central trinomial congruences

Proves the three remaining results from Djadi and Belbachir (2026) in
`WantedExt.NumberTheory.DelannoyTriangleWanted`:

1. `sum_two_pow_div` (Lemma 6): for prime `p > 3`,
   `∑_{k=1}^{p-1} 2^k / k ≡ -2 q_p(2) (mod p^2)` and
   `∑_{k=1}^{p-1} 2^k / k^2 ≡ -q_p(2)^2 (mod p)`.
2. `centralTrinomial_eq_generalizedCentralTrinomial` (Section 4):
   `centralTrinomial a b n = generalizedCentralTrinomial b (a^2) n`.
3. `sum_generalizedCentralTrinomial_div_pow` (Lemma 12 / Sun 2014 Thm 1.2(i)):
   for odd prime `p` and `p ∤ m`,
   `∑_{k=0}^{p-1} T_k(b, c) / m^k ≡ (((m - b)^2 - 4c) / p) (mod p)`.

## References

* Chahinaze Djadi and Hacène Belbachir, *Congruence Properties for the Delannoy Triangle
  Coefficients*, Journal of Integer Sequences 29 (2026), Article 26.5.2.
* Zhi-Wei Sun, *Congruences involving generalized central trinomial coefficients*,
  Sci. China Math. 57 (2014), Theorem 1.2(i).
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.DelannoyTriangleWanted

open Finset

private theorem sum_shift_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, f (i + 1) = ∑ k ∈ Icc 1 n, f k := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]

private theorem harmonicMod_succ_eq (m n : ℕ) :
    harmonicMod m (n + 1) = harmonicMod m n + (((n + 1 : ℕ) : ZMod m)⁻¹) := by
  unfold harmonicMod
  rw [sum_Icc_succ_top (Nat.succ_pos n)]

private theorem prod_Icc_sub_eq_factorial_mul_choose (p m : ℕ) (hm : m < p) :
    (∏ i ∈ Icc 1 m, ((p : ℤ) - (i : ℤ))) =
      (m.factorial : ℤ) * ((p - 1).choose m : ℤ) := by
  have h1 : (∏ i ∈ Icc 1 m, ((p : ℤ) - (i : ℤ))) =
      ((∏ i ∈ Icc 1 m, (p - i) : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_Icc.mp hi
    rw [Nat.cast_sub (by omega : i ≤ p)]
  rw [h1, ← Nat.cast_mul]
  congr 1
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
  have hdesc : ∀ k ≤ p - 1, ∏ i ∈ range k, (p - (1 + i)) = (p - 1).descFactorial k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, ih (by omega), Nat.descFactorial_succ, mul_comm]
      congr 1
      omega
  exact hdesc m (by omega)

private theorem sum_neg_two_pow_mul_choose (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h2p : IsCoprime (2 : ℤ) (p : ℤ)) :
    (∑ k ∈ Icc 1 (p - 1), (-2 : ℤ) ^ k * (p.choose k : ℤ)) =
      2 * (p : ℤ) * Int.fermatQuotient p hp 2 h2p := by
  have hp1 : 1 ≤ p := hp.one_le
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hbin : ((-2 : ℤ) + 1) ^ p =
      ∑ k ∈ range (p + 1), (-2 : ℤ) ^ k * (1 : ℤ) ^ (p - k) * (p.choose k : ℤ) :=
    add_pow (-2 : ℤ) 1 p
  simp only [one_pow, mul_one] at hbin
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at hbin
  have hsplit : (∑ k ∈ range p, (-2 : ℤ) ^ k * (p.choose k : ℤ)) =
      (∑ k ∈ Icc 1 (p - 1), (-2 : ℤ) ^ k * (p.choose k : ℤ)) + 1 := by
    rw [show range p = range ((p - 1) + 1) by congr 1; omega, sum_range_succ',
      pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      sum_shift_Icc (fun k => (-2 : ℤ) ^ k * (p.choose k : ℤ))]
  rw [hsplit] at hbin
  have hlhs : ((-2 : ℤ) + 1) ^ p = -1 := by
    rw [show (-2 : ℤ) + 1 = -1 by norm_num]
    exact hodd.neg_one_pow
  have hpow : (-2 : ℤ) ^ p = -(2 : ℤ) ^ p := by
    rw [show (-2 : ℤ) = (-1) * 2 by norm_num, mul_pow, hodd.neg_one_pow, neg_one_mul]
  have hfq : (p : ℤ) * Int.fermatQuotient p hp 2 h2p = (2 : ℤ) ^ (p - 1) - 1 :=
    Int.natCast_mul_fermatQuotient p hp 2 h2p
  have h2pow : (2 : ℤ) ^ p = 2 * (2 : ℤ) ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ']
  linarith

private theorem castHom_inv_of_isUnit {m n : ℕ} (h : m ∣ n) {k : ℕ}
    (hu : IsUnit (k : ZMod n)) :
    ZMod.castHom h (ZMod m) ((k : ZMod n)⁻¹) = (k : ZMod m)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_mul, map_natCast, map_one] using
    congrArg (ZMod.castHom h (ZMod m)) (ZMod.mul_inv_of_unit _ hu)

/-- **Sums of $2^k/k$ and $2^k/k^2$ over $1 \le k \le p - 1$.** Let $p > 3$ be a prime and let
$q_p(2) = (2^{p-1} - 1)/p$ be the Fermat quotient of $2$. Then
$$\sum_{k=1}^{p-1} \frac{2^k}{k} \equiv -2\,q_p(2) \pmod{p^2}$$
and
$$\sum_{k=1}^{p-1} \frac{2^k}{k^2} \equiv -q_p(2)^2 \pmod{p},$$
where $1/k$ is the inverse of $k$ modulo $p^2$ and $1/k^2$ the inverse of $k^2$ modulo $p$.

Source: Chahinaze Djadi and Hacène Belbachir,
"Congruence Properties for the Delannoy Triangle
Coefficients", Lemma 6. -/
public theorem sum_two_pow_div (p : ℕ) (hp : p.Prime)
    (hp3 : 3 < p) (h2p : IsCoprime (2 : ℤ) (p : ℤ)) :
    (∑ k ∈ Finset.Icc 1 (p - 1),
        (2 : ZMod (p ^ 2)) ^ k * (k : ZMod (p ^ 2))⁻¹) =
        -2 * (Int.fermatQuotient p hp 2 h2p : ZMod (p ^ 2)) ∧
      (∑ k ∈ Finset.Icc 1 (p - 1),
          (2 : ZMod p) ^ k * ((k : ZMod p) ^ 2)⁻¹) =
        -((Int.fermatQuotient p hp 2 h2p : ZMod p)) ^ 2 := by
  have hp5 : 5 ≤ p := by
    by_contra h
    interval_cases p
    exact absurd hp (by decide)
  have hp2 : p ≠ 2 := by omega
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · -- Part 1: congruence modulo `p ^ 2` via lifting to `ZMod (p ^ 3)`.
    have hunit : ∀ i, 1 ≤ i → i ≤ p - 1 → IsUnit (i : ZMod (p ^ 3)) := fun i hi1 hip =>
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hbin3 :
        (∑ k ∈ Icc 1 (p - 1), (-2 : ZMod (p ^ 3)) ^ k * (p.choose k : ZMod (p ^ 3))) =
          2 * (p : ZMod (p ^ 3)) * (Int.fermatQuotient p hp 2 h2p : ZMod (p ^ 3)) := by
      have h := congrArg (Int.cast (R := ZMod (p ^ 3))) (sum_neg_two_pow_mul_choose p hp hp2 h2p)
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat,
        Int.cast_natCast] using h
    have hp3zero : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        (-2 : ZMod (p ^ 3)) ^ k * (p.choose k : ZMod (p ^ 3)) =
          -(p : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹) +
            (p : ZMod (p ^ 3)) ^ 2 *
              (harmonicMod (p ^ 3) (k - 1) * (2 : ZMod (p ^ 3)) ^ k *
                (k : ZMod (p ^ 3))⁻¹) := by
      intro k hk
      have hk' := mem_Icc.mp hk
      have hk_inv : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (hunit k hk'.1 hk'.2)
      have habs : (p.choose k : ZMod (p ^ 3)) =
          (p : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ * ((p - 1).choose (k - 1) : ZMod (p ^ 3)) := by
        have hnat := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
        rw [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hk'.1] at hnat
        have hcast : (p : ZMod (p ^ 3)) * ((p - 1).choose (k - 1) : ZMod (p ^ 3)) =
            (p.choose k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3)) := by
          have h := congrArg (Nat.cast (R := ZMod (p ^ 3))) hnat
          simpa only [Nat.cast_mul] using h
        calc
          (p.choose k : ZMod (p ^ 3))
              = (p.choose k : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹) := by
                rw [hk_inv, mul_one]
          _ = ((p.choose k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))) * (k : ZMod (p ^ 3))⁻¹ := by
                ring
          _ = ((p : ZMod (p ^ 3)) * ((p - 1).choose (k - 1) : ZMod (p ^ 3))) *
                (k : ZMod (p ^ 3))⁻¹ := by rw [← hcast]
          _ = _ := by ring
      have hsign : (-2 : ZMod (p ^ 3)) ^ k * (-1 : ZMod (p ^ 3)) ^ (k - 1) =
          -((2 : ZMod (p ^ 3)) ^ k) := by
        have hneg2 : (-2 : ZMod (p ^ 3)) ^ k = (-1 : ZMod (p ^ 3)) ^ k * (2 : ZMod (p ^ 3)) ^ k :=
          by rw [← mul_pow, neg_one_mul]
        rw [hneg2, mul_right_comm, ← pow_add,
          show k + (k - 1) = 2 * (k - 1) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
          pow_one]
        ring
      by_cases hk1 : k = 1
      · subst hk1
        have h1inv : (1 : ZMod (p ^ 3))⁻¹ = 1 := by simp
        simp only [pow_one, Nat.choose_one_right, Nat.sub_self, harmonicMod_zero, zero_mul,
          mul_zero, add_zero, Nat.cast_one, h1inv]
        ring
      · have hm1 : 1 ≤ k - 1 ∧ k - 1 ≤ p - 1 := ⟨by omega, by omega⟩
        have hfinv : (((k - 1).factorial : ZMod (p ^ 3))) *
            (((k - 1).factorial : ZMod (p ^ 3)))⁻¹ = 1 :=
          ZMod.coe_mul_inv_eq_one (k - 1).factorial
            ((hp.coprime_factorial_of_lt (by omega)).symm.pow_right 3)
        have hprod_cast :
            (∏ i ∈ Icc 1 (k - 1), (((1 : ℤ) * (p : ℤ) - (i : ℤ)) : ZMod (p ^ 3))) =
              (((k - 1).factorial : ZMod (p ^ 3))) * ((p - 1).choose (k - 1) : ZMod (p ^ 3)) := by
          have h := congrArg (Int.cast (R := ZMod (p ^ 3)))
            (prod_Icc_sub_eq_factorial_mul_choose p (k - 1) (by omega))
          simpa only [one_mul, Int.cast_prod, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
            Int.cast_one] using h
        have hch : ((p - 1).choose (k - 1) : ZMod (p ^ 3)) =
            (-1) ^ (k - 1) * (1 - (1 : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) *
                harmonicMod (p ^ 3) (k - 1) +
              (1 : ZMod (p ^ 3)) ^ 2 * (p : ZMod (p ^ 3)) ^ 2 * (2 : ZMod (p ^ 3))⁻¹ *
                (harmonicMod (p ^ 3) (k - 1) ^ 2 - harmonic2Mod (p ^ 3) (k - 1))) := by
          have hexp := choose_mul_sub_one_mod p hp hp2 1 (k - 1) hm1
          rw [hprod_cast, mul_right_comm, hfinv, one_mul] at hexp
          simpa only [Int.cast_one] using hexp
        rw [habs, hch]
        linear_combination
          (p : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ *
              (1 - (p : ZMod (p ^ 3)) * harmonicMod (p ^ 3) (k - 1) +
                (p : ZMod (p ^ 3)) ^ 2 * (2 : ZMod (p ^ 3))⁻¹ *
                  (harmonicMod (p ^ 3) (k - 1) ^ 2 - harmonic2Mod (p ^ 3) (k - 1))) * hsign -
            (2 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹ * (2 : ZMod (p ^ 3))⁻¹ *
              (harmonicMod (p ^ 3) (k - 1) ^ 2 - harmonic2Mod (p ^ 3) (k - 1)) * hp3zero
    have hsum_split :
        (∑ k ∈ Icc 1 (p - 1), (-2 : ZMod (p ^ 3)) ^ k * (p.choose k : ZMod (p ^ 3))) =
          -(p : ZMod (p ^ 3)) *
              (∑ k ∈ Icc 1 (p - 1), (2 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹) +
            (p : ZMod (p ^ 3)) ^ 2 *
              (∑ k ∈ Icc 1 (p - 1), harmonicMod (p ^ 3) (k - 1) *
                (2 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹) := by
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
    set T : ZMod (p ^ 3) :=
      ∑ k ∈ Icc 1 (p - 1), harmonicMod (p ^ 3) (k - 1) *
        (2 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹
    have hd1 : p ∣ p ^ 3 := dvd_pow_self p (by decide)
    have hTmod : ZMod.castHom hd1 (ZMod p) T = 0 := by
      simp only [T, map_sum, map_mul, map_pow, map_ofNat]
      rw [← sum_shift_Icc]
      have hcongr :
          (∑ j ∈ range (p - 1),
              ZMod.castHom hd1 (ZMod p) (harmonicMod (p ^ 3) (j + 1 - 1)) *
                (2 : ZMod p) ^ (j + 1) *
                ZMod.castHom hd1 (ZMod p) (((j + 1 : ℕ) : ZMod (p ^ 3))⁻¹)) =
            ∑ j ∈ range (p - 1),
              harmonicMod p j * (2 : ZMod p) ^ (j + 1) * ((j + 1 : ℕ) : ZMod p)⁻¹ := by
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        rw [Nat.add_sub_cancel,
          castHom_harmonicMod_of_isUnit hd1 (fun i hi => by
            have hi' := mem_Icc.mp hi
            exact hunit i hi'.1 (by omega)),
          castHom_inv_of_isUnit hd1 (hunit (j + 1) (by omega) (by omega))]
      rw [hcongr]
      exact sum_lagged_harmonic_two_pow_div_eq_zero p hp hp5
    have hTkill : (p : ZMod (p ^ 3)) ^ 2 * T = 0 := by
      have hTval : (T.val : ZMod p) = 0 := by
        rw [← map_natCast (ZMod.castHom hd1 (ZMod p)), ZMod.natCast_zmod_val, hTmod]
      obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff T.val p).mp hTval
      rw [← ZMod.natCast_zmod_val T, hc, Nat.cast_mul, ← mul_assoc, ← pow_succ,
        hp3zero, zero_mul]
    set U : ZMod (p ^ 3) :=
      (∑ k ∈ Icc 1 (p - 1), (2 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹) +
        2 * (Int.fermatQuotient p hp 2 h2p : ZMod (p ^ 3))
    have hpU : (p : ZMod (p ^ 3)) * U = 0 := by
      dsimp only [U]
      linear_combination -hbin3 + hsum_split + hTkill
    have hd2 : p ^ 2 ∣ p ^ 3 := ⟨p, by ring⟩
    have hUmod : ZMod.castHom hd2 (ZMod (p ^ 2)) U = 0 := by
      have hpUval : ((p * U.val : ℕ) : ZMod (p ^ 3)) = 0 := by
        simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hpU
      have hdvd3 : p ^ 3 ∣ p * U.val := (ZMod.natCast_eq_zero_iff (p * U.val) (p ^ 3)).mp hpUval
      have hdvd3' : p * p ^ 2 ∣ p * U.val := by
        have hpeq : p * p ^ 2 = p ^ 3 := by ring
        exact hpeq.symm ▸ hdvd3
      have hdvd2 : p ^ 2 ∣ U.val := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd3'
      have hU0 : (U.val : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff U.val (p ^ 2)).mpr hdvd2
      rw [← ZMod.natCast_zmod_val U, map_natCast, hU0]
    have hUcast :
        ZMod.castHom hd2 (ZMod (p ^ 2)) U =
          (∑ k ∈ Icc 1 (p - 1), (2 : ZMod (p ^ 2)) ^ k * (k : ZMod (p ^ 2))⁻¹) +
            2 * (Int.fermatQuotient p hp 2 h2p : ZMod (p ^ 2)) := by
      simp only [U, map_add, map_sum, map_mul, map_pow, map_ofNat, map_intCast]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_Icc.mp hk
      rw [castHom_inv_of_isUnit hd2 (hunit k hk'.1 hk'.2)]
    rw [hUcast] at hUmod
    linear_combination hUmod
  · -- Part 2: subtract the lagged harmonic sum from Lemma 7 in `ZMod p`.
    have h1 := sum_harmonic_two_pow_div p hp hp5 h2p
    have h2 := sum_lagged_harmonic_two_pow_div_eq_zero p hp hp5
    rw [← sum_shift_Icc] at h1
    have hsplit :
        (∑ j ∈ range (p - 1),
            harmonicMod p (j + 1) * (2 : ZMod p) ^ (j + 1) * ((j + 1 : ℕ) : ZMod p)⁻¹) =
          (∑ j ∈ range (p - 1),
              harmonicMod p j * (2 : ZMod p) ^ (j + 1) * ((j + 1 : ℕ) : ZMod p)⁻¹) +
            ∑ j ∈ range (p - 1),
              (2 : ZMod p) ^ (j + 1) * (((j + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [harmonicMod_succ_eq, ← inv_pow, pow_two]
      ring
    rw [hsplit, h2, zero_add] at h1
    rw [← sum_shift_Icc]
    exact h1

private theorem coeff_C_mul_X_add_C_pow (a b : ℤ) (m k : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ m).coeff k =
      (m.choose k : ℤ) * a ^ k * b ^ (m - k) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  by_cases hkm : k ≤ m
  · rw [sum_eq_single k]
    · rw [Polynomial.coeff_mul_natCast, mul_pow, mul_right_comm, ← Polynomial.C_pow,
        ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
      simp only [↓reduceIte]
      ring
    · intro j _ hjk
      rw [Polynomial.coeff_mul_natCast, mul_pow, mul_right_comm, ← Polynomial.C_pow,
        ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hjk]
    · intro hk
      exact (hk (mem_range.mpr (Nat.lt_succ_of_le hkm))).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    refine sum_eq_zero fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Polynomial.coeff_mul_natCast, mul_pow, mul_right_comm, ← Polynomial.C_pow,
      ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    simp [show k ≠ j by omega]

/-- Bridge to the existing symmetric-case API: the constant
term of `(a x⁻¹ + b + a x)ⁿ`
(`MetaMathlibExt.centralTrinomial a b n`) is `T_n(b, a²)`.

Source: Chahinaze Djadi and Hacène Belbachir,
"Congruence Properties for the Delannoy Triangle
Coefficients", Section 4; Nadav Kohen, *Density and
Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Definitions. -/
public theorem centralTrinomial_eq_generalizedCentralTrinomial
    (a b : ℤ) (n : ℕ) :
    MetaMathlibExt.centralTrinomial a b n =
      MetaMathlibExt.generalizedCentralTrinomial b (a ^ 2) n := by
  let P : Polynomial ℤ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a
  have hL : MetaMathlibExt.trinomialLaurent a b =
      LaurentPolynomial.T (-1) * Polynomial.toLaurent P := by
    simp only [MetaMathlibExt.trinomialLaurent, P, map_add, map_mul, map_pow,
      Polynomial.toLaurent_C, Polynomial.toLaurent_X, LaurentPolynomial.T_pow,
      mul_add, ← mul_assoc]
    rw [mul_comm (LaurentPolynomial.T (-1)) (LaurentPolynomial.C a),
      mul_comm (LaurentPolynomial.T (-1)) (LaurentPolynomial.C b),
      mul_assoc, mul_assoc]
    simp only [← LaurentPolynomial.T_add]
    norm_num
    ring
  have hct : MetaMathlibExt.centralTrinomial a b n = (P ^ n).coeff n := by
    unfold MetaMathlibExt.centralTrinomial
    rw [hL, mul_pow, LaurentPolynomial.T_pow, ← map_pow,
      show (n : ℤ) * -1 = -(n : ℤ) by ring, mul_comm, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_mul_single_apply, zero_add, neg_neg, mul_one,
      LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n
  rw [hct, MetaMathlibExt.generalizedCentralTrinomial_eq_sum_choose_choose_sub]
  have hP : P = Polynomial.C a + Polynomial.X * (Polynomial.C a * Polynomial.X + Polynomial.C b) :=
    by dsimp only [P]; ring
  rw [hP, add_pow, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Polynomial.coeff_mul_natCast, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  simp only [Nat.sub_le, ↓reduceIte]
  rw [Nat.sub_sub_self hkn, coeff_C_mul_X_add_C_pow, show n - k - k = n - 2 * k by omega]
  ring

private theorem choose_double_mul_central_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ j ≤ (p - 1) / 2,
      ((((2 * ((p - 1) / 2)).choose (2 * j) * (2 * j).choose j : ℕ) : ZMod p)) =
        (-4 : ZMod p) ^ j * ((((p - 1) / 2).choose j : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  set q := (p - 1) / 2
  have h2q : 2 * q = p - 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    omega
  have h2q_mod : ((2 * q : ℕ) : ZMod p) = -1 := by
    rw [h2q, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hj_lt : j + 1 < p := by omega
    have hj_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj_lt
        ((ZMod.natCast_eq_zero_iff (j + 1) p).mp h)
    -- Step recurrence in `ℕ`: `(j+1)^2 * C(2q, 2j+2) * C(2j+2, j+1) = (2q-2j)(2q-2j-1) * ...`
    have hrec_nat :
        (j + 1) ^ 2 * ((2 * q).choose (2 * (j + 1)) * (2 * (j + 1)).choose (j + 1)) =
          (2 * q - 2 * j) * (2 * q - 2 * j - 1) * ((2 * q).choose (2 * j) * (2 * j).choose j) := by
      have hc1 : (2 * q).choose (2 * j + 1) * (2 * j + 1) =
          (2 * q).choose (2 * j) * (2 * q - 2 * j) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq (2 * q) (2 * j)
      have hc2 : (2 * q).choose (2 * j + 2) * (2 * j + 2) =
          (2 * q).choose (2 * j + 1) * (2 * q - (2 * j + 1)) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq (2 * q) (2 * j + 1)
      have hc3 : (2 * j + 2).choose (j + 1) * (j + 1) = (2 * j + 2) * (2 * j + 1).choose j := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (2 * j + 1) j).symm
      have hc4 : (2 * j + 1).choose j * (j + 1) = (2 * j + 1) * (2 * j).choose j := by
        have hsym : (2 * j + 1).choose j = (2 * j + 1).choose (j + 1) := by
          rw [← Nat.choose_symm (by omega : j ≤ 2 * j + 1)]
          congr 1
          omega
        rw [hsym]
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (2 * j) j).symm
      have hpos : 0 < (2 * j + 2) * (2 * j + 1) := by positivity
      apply Nat.eq_of_mul_eq_mul_left hpos
      have hstep :
          (2 * j + 2) * (2 * j + 1) *
              ((j + 1) ^ 2 * ((2 * q).choose (2 * j + 2) * (2 * j + 2).choose (j + 1))) =
            (2 * j + 2) * (2 * j + 1) *
              ((2 * q - 2 * j) * (2 * q - (2 * j + 1)) *
                ((2 * q).choose (2 * j) * (2 * j).choose j)) := by
        calc
          (2 * j + 2) * (2 * j + 1) *
              ((j + 1) ^ 2 * ((2 * q).choose (2 * j + 2) * (2 * j + 2).choose (j + 1)))
              = ((2 * q).choose (2 * j + 2) * (2 * j + 2)) * (2 * j + 1) *
                  (((2 * j + 2).choose (j + 1) * (j + 1)) * (j + 1)) := by ring
          _ = ((2 * q).choose (2 * j + 1) * (2 * q - (2 * j + 1))) * (2 * j + 1) *
                  (((2 * j + 2) * (2 * j + 1).choose j) * (j + 1)) := by rw [hc2, hc3]
          _ = ((2 * q).choose (2 * j + 1) * (2 * j + 1)) * (2 * q - (2 * j + 1)) *
                  (2 * j + 2) * ((2 * j + 1).choose j * (j + 1)) := by ring
          _ = ((2 * q).choose (2 * j) * (2 * q - 2 * j)) * (2 * q - (2 * j + 1)) *
                  (2 * j + 2) * ((2 * j + 1) * (2 * j).choose j) := by rw [hc1, hc4]
          _ = _ := by ring
      simpa only [mul_add, mul_one, Nat.sub_sub] using hstep
    have hqrec : (j + 1) * q.choose (j + 1) = q.choose j * (q - j) := by
      simpa [mul_comm] using Nat.choose_succ_right_eq q j
    have hrec_mod :
        (((j + 1 : ℕ) : ZMod p) ^ 2) *
            ((((2 * q).choose (2 * (j + 1)) * (2 * (j + 1)).choose (j + 1) : ℕ) : ZMod p)) =
          (((2 * q - 2 * j : ℕ) : ZMod p) * ((2 * q - 2 * j - 1 : ℕ) : ZMod p)) *
            ((((2 * q).choose (2 * j) * (2 * j).choose j : ℕ) : ZMod p)) := by
      have h := congrArg (Nat.cast (R := ZMod p)) hrec_nat
      simpa only [Nat.cast_mul, Nat.cast_pow] using h
    have hqrec_mod :
        ((j + 1 : ℕ) : ZMod p) * ((q.choose (j + 1) : ℕ) : ZMod p) =
          ((q.choose j : ℕ) : ZMod p) * ((q - j : ℕ) : ZMod p) := by
      have h := congrArg (Nat.cast (R := ZMod p)) hqrec
      simpa only [Nat.cast_mul] using h
    have hf1 : ((2 * q - 2 * j : ℕ) : ZMod p) = -((2 * j + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : 2 * j ≤ 2 * q), h2q_mod]
      push_cast
      ring
    have hf2 : ((2 * q - 2 * j - 1 : ℕ) : ZMod p) = -2 * ((j + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * q - 2 * j), hf1, Nat.cast_one]
      push_cast
      ring
    have hf3 : (2 : ZMod p) * ((q - j : ℕ) : ZMod p) = -((2 * j + 1 : ℕ) : ZMod p) := by
      have h2eq : (2 : ZMod p) = ((2 : ℕ) : ZMod p) := rfl
      rw [← hf1, h2eq, ← Nat.cast_mul, show 2 * (q - j) = 2 * q - 2 * j by omega]
    apply mul_left_cancel₀ (pow_ne_zero 2 hj_ne)
    rw [hrec_mod, hf1, hf2, ih (by omega)]
    calc
      -((2 * j + 1 : ℕ) : ZMod p) * (-2 * ((j + 1 : ℕ) : ZMod p)) *
          ((-4 : ZMod p) ^ j * (q.choose j : ZMod p))
          = ((j + 1 : ℕ) : ZMod p) * (-2) * ((-4 : ZMod p) ^ j * (q.choose j : ZMod p)) *
              (-((2 * j + 1 : ℕ) : ZMod p)) := by ring
      _ = ((j + 1 : ℕ) : ZMod p) * (-2) * ((-4 : ZMod p) ^ j * (q.choose j : ZMod p)) *
            ((2 : ZMod p) * ((q - j : ℕ) : ZMod p)) := by rw [hf3]
      _ = ((j + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (j + 1) *
            ((q.choose j : ZMod p) * ((q - j : ℕ) : ZMod p)) := by rw [pow_succ]; ring
      _ = ((j + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (j + 1) *
            (((j + 1 : ℕ) : ZMod p) * (q.choose (j + 1) : ZMod p)) := by rw [hqrec_mod]
      _ = ((j + 1 : ℕ) : ZMod p) ^ 2 *
            ((-4 : ZMod p) ^ (j + 1) * (q.choose (j + 1) : ZMod p)) := by ring

/-- **Lemma 12** (Sun, Theorem 1.2(i)): for an odd prime
`p`, `b, c ∈ ℤ` and `m ≢ 0 (mod p)`,
`∑_{k=0}^{p-1} T_k(b, c) / m^k ≡ (((m - b)² - 4c)/p) (mod p)`,
with `1/m^k` read as `(m⁻¹)^k` in `ZMod p`.

Source: Chahinaze Djadi and Hacène Belbachir,
"Congruence Properties for the Delannoy Triangle
Coefficients", Journal of Integer Sequences 29 (2026),
Article 26.5.2, Lemma 12 (quoting Z.-W. Sun, Sci. China
Math. 57 (2014), Theorem 1.2(i)). -/
public theorem sum_generalizedCentralTrinomial_div_pow (p : ℕ)
    [Fact p.Prime] (hp2 : p ≠ 2) (b c m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    (∑ k ∈ Finset.range p,
        (MetaMathlibExt.generalizedCentralTrinomial b c k : ZMod p) * ((m : ZMod p)⁻¹) ^ k) =
      (legendreSym p ((m - b) ^ 2 - 4 * c) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hm0 : (m : ZMod p) ≠ 0 := fun h => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h)
  have hflt : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm0
  have hinv_pow : ∀ k ∈ range p, ((m : ZMod p)⁻¹) ^ k = (m : ZMod p) ^ (p - 1 - k) := by
    intro k hk
    have hkp : k ≤ p - 1 := Nat.le_pred_of_lt (mem_range.mp hk)
    apply mul_left_cancel₀ (pow_ne_zero k hm0)
    rw [← mul_pow, mul_inv_cancel₀ hm0, one_pow, ← pow_add, Nat.add_sub_of_le hkp, hflt]
  let A : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 + Polynomial.C (b : ZMod p) * Polynomial.X + Polynomial.C (c : ZMod p)
  let B : Polynomial (ZMod p) := Polynomial.C (m : ZMod p) * Polynomial.X
  let P : Polynomial (ZMod p) := ∑ k ∈ range p, A ^ k * B ^ (p - 1 - k)
  have hgeom : (A - B) * P = A ^ p - B ^ p := by
    have htele :
        (A - B) * P =
          ∑ k ∈ range p, (A ^ (k + 1) * B ^ (p - 1 - k) - A ^ k * B ^ (p - k)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkp : k < p := mem_range.mp hk
      have hsub : p - k = (p - 1 - k) + 1 := by omega
      rw [hsub, pow_succ A k, pow_succ B (p - 1 - k)]
      ring
    rw [htele]
    have hstep :
        (∑ k ∈ range p, (A ^ (k + 1) * B ^ (p - 1 - k) - A ^ k * B ^ (p - k))) =
          ∑ k ∈ range p, (A ^ (k + 1) * B ^ (p - (k + 1)) - A ^ k * B ^ (p - k)) := by
      refine sum_congr rfl fun k _ => ?_
      rw [show p - (k + 1) = p - 1 - k by omega]
    rw [hstep, sum_range_sub (fun k => A ^ k * B ^ (p - k)) p]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, one_mul]
  have hchar : A ^ p - B ^ p = (A - B) ^ p := (sub_pow_char A B).symm
  have hAB_ne : A - B ≠ 0 := by
    intro h
    have hc2 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 2) h
    simp only [A, B, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc2
    norm_num at hc2
  have hPeq : P = (A - B) ^ (p - 1) := by
    apply mul_left_cancel₀ hAB_ne
    rw [hgeom, hchar, ← pow_succ', Nat.sub_add_cancel hp.one_le]
  have hmap_gen (u v : ℤ) (k : ℕ) :
      ((Polynomial.X ^ 2 + Polynomial.C (u : ZMod p) * Polynomial.X +
          Polynomial.C (v : ZMod p)) ^ k).coeff k =
        (MetaMathlibExt.generalizedCentralTrinomial u v k : ZMod p) := by
    unfold MetaMathlibExt.generalizedCentralTrinomial
    have hmap := Polynomial.coeff_map (p := (Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X +
        Polynomial.C v) ^ k) (Int.castRingHom (ZMod p)) k
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom] using hmap
  have hcoeff_eq :
      (∑ k ∈ range p,
          (MetaMathlibExt.generalizedCentralTrinomial b c k : ZMod p) *
            ((m : ZMod p)⁻¹) ^ k) =
        (MetaMathlibExt.generalizedCentralTrinomial (b - m) c (p - 1) : ZMod p) := by
    have hcoeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff (p - 1)) hPeq
    have hlhs : P.coeff (p - 1) =
        ∑ k ∈ range p,
          (MetaMathlibExt.generalizedCentralTrinomial b c k : ZMod p) *
            ((m : ZMod p)⁻¹) ^ k := by
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      refine sum_congr rfl fun k hk => ?_
      have hkp : k ≤ p - 1 := Nat.le_pred_of_lt (mem_range.mp hk)
      dsimp only [B]
      rw [mul_pow, ← Polynomial.C_pow, mul_left_comm, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow']
      simp only [Nat.sub_le, ↓reduceIte]
      rw [Nat.sub_sub_self hkp, hmap_gen b c k, hinv_pow k hk, mul_comm]
    have hrhs : ((A - B) ^ (p - 1)).coeff (p - 1) =
        (MetaMathlibExt.generalizedCentralTrinomial (b - m) c (p - 1) : ZMod p) := by
      have hsub : A - B =
          Polynomial.X ^ 2 + Polynomial.C ((b - m : ℤ) : ZMod p) * Polynomial.X +
            Polynomial.C (c : ZMod p) := by
        dsimp only [A, B]
        rw [Int.cast_sub, map_sub]
        ring
      rw [hsub, hmap_gen (b - m) c (p - 1)]
    rw [← hlhs, hcoeff, hrhs]
  rw [hcoeff_eq, MetaMathlibExt.generalizedCentralTrinomial_eq_sum]
  set q := (p - 1) / 2
  have h2q : 2 * q = p - 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    omega
  have hqp : q = p / 2 := by omega
  have hcast_sum :
      ((∑ k ∈ range ((p - 1) / 2 + 1),
          ((p - 1).choose (2 * k) * (2 * k).choose k : ℤ) *
            (b - m) ^ (p - 1 - 2 * k) * c ^ k : ℤ) : ZMod p) =
        ∑ k ∈ range (q + 1),
          (-4 * (c : ZMod p)) ^ k * ((b - m : ZMod p) ^ 2) ^ (q - k) * (q.choose k : ZMod p) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkq : k ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_sub,
      ← Nat.cast_mul, Int.cast_natCast, ← h2q, choose_double_mul_central_mod p hp2 k hkq,
      show 2 * q - 2 * k = 2 * (q - k) by omega, pow_mul, mul_pow]
    ring
  rw [hcast_sum, ← add_pow, legendreSym.eq_pow, ← hqp]
  congr 1
  push_cast
  ring

end MathlibExt.NumberTheory.DelannoyTriangleWanted
