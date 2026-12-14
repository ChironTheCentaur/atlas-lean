/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Bernoulli
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import MathlibExt.NumberTheory.BernoulliFibonacciExpansion
public import MathlibExt.NumberTheory.BernoulliFibonacciMultinomial
public import MathlibExt.NumberTheory.BernoulliFibonacciVanishing
public import MathlibExt.NumberTheory.EulerLucasBinomialSum
public import MathlibExt.NumberTheory.ForwardDiffPow
public import MathlibExt.NumberTheory.GenocchiNumber
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.ChurchBicknellFibonacciConvolution

/-!
# Finite sums involving Fibonacci and Lucas numbers

Proves all 14 remaining statements from Fatima Zohra Bensaci, Rachid Boumahdi, and Laala Khaldi,
"Finite Sums Involving Fibonacci and Lucas Numbers", *Journal of Integer Sequences* 27 (2024),
Article 24.7.2:

* Bernoulli–Fibonacci specialization (`sum_neg_two_pow_bernoulli_fib`, Corollary 3).
* Euler–Lucas expansion of `(x + 1/2)^m` and its four specializations (Theorem 5, Corollaries 6–9).
* Corrected Genocchi–Lucas coefficients `genLucasCoeff n = 2√5 β^n`, their expansion of `(x + β)^m`,
  and Corollaries 12–14 (Theorem 11, Corollaries 12–14).
* Multinomial expansions of `(x + qβ)^m` and `2^q (x + q/2)^m` via Cauchy products in `ℝ⟦X⟧`
  (Theorems 15, 18, 20).
* Explicit Stirling formula for `G_n / n` via truncated geometric inversion of `exp ℚ + 1`
  (Theorem 22).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open MetaMathlibExt Finset PowerSeries
open scoped goldenRatio

/-- **Genocchi–Lucas coefficients.** For a natural number $n$, the Genocchi–Lucas coefficient is
the real number
$$
c_n = \sum_{k=0}^{n} \sqrt{5}^{\,k} \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2 \sqrt{5}^{\,n+1} \frac{G_{n+1}}{n+1},
$$
where $G_k$ are the Genocchi numbers and $L_k$ the Lucas numbers.

These are the inner coefficients of the corrected Theorem 11 of Bensaci, Boumahdi and Khaldi,
"Finite Sums Involving Fibonacci and Lucas Numbers"; the paper's printed coefficient omits the
last term. -/
public noncomputable def genLucasCoeff (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (Real.sqrt 5) ^ k *
      (Nat.choose n k : ℝ) * (genocchiNumber k : ℝ) *
      ((lucasNumber (n - k + 1) : ℝ) / (n - k + 1 : ℕ))) +
    2 * (Real.sqrt 5) ^ (n + 1) *
      ((genocchiNumber (n + 1) : ℝ) / (n + 1 : ℕ))

section Helpers

private noncomputable abbrev expSeries (a : ℝ) : PowerSeries ℝ :=
  rescale a (exp ℝ)

private lemma coeff_expSeries (a : ℝ) (n : ℕ) :
    coeff n (expSeries a) = a ^ n / (n.factorial : ℝ) := by
  simp [expSeries, coeff_rescale, coeff_exp, div_eq_mul_inv, mul_comm]

private lemma expSeries_pow (a : ℝ) (q : ℕ) :
    expSeries a ^ q = expSeries ((q : ℝ) * a) := by
  induction q with
  | zero =>
    ext n
    simp [expSeries, coeff_one]
  | succ q ih =>
    rw [pow_succ, ih, expSeries, expSeries, exp_mul_exp_eq_exp_add]
    exact congrArg (fun c => rescale c (exp ℝ)) (by push_cast; ring)

private noncomputable def fibDivSeries : PowerSeries ℝ :=
  mk fun j => (Nat.fib (j + 1) : ℝ) / (j + 1 : ℕ) / j.factorial

private noncomputable abbrev bernScaledSeries : PowerSeries ℝ :=
  rescale (Real.sqrt 5) (bernoulliPowerSeries ℝ)

private lemma fibDivSeries_mul_scaled_X :
    fibDivSeries * (C (Real.sqrt 5) * X) = expSeries φ - expSeries ψ := by
  rw [← mul_assoc]
  ext n
  cases n with
  | zero =>
    simp only [coeff_zero_mul_X, map_sub, expSeries, coeff_rescale, pow_zero, one_mul, sub_self]
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mul_C, fibDivSeries, coeff_mk, Real.coe_fib_eq]
    simp [expSeries, Nat.factorial_succ, field]

private lemma fibDivSeries_mul_bernScaledSeries :
    fibDivSeries * bernScaledSeries = expSeries ψ := by
  have hB : bernScaledSeries * (expSeries (Real.sqrt 5) - 1) = C (Real.sqrt 5) * X := by
    simpa [bernScaledSeries, expSeries] using
      congrArg (rescale (Real.sqrt 5)) (bernoulliPowerSeries_mul_exp_sub_one ℝ)
  have hφ : expSeries (Real.sqrt 5) * expSeries ψ = expSeries φ := by
    rw [expSeries, expSeries, exp_mul_exp_eq_exp_add, ← Real.goldenRatio_sub_goldenConj,
      sub_add_cancel]
  have hne : C (Real.sqrt 5) * (X : PowerSeries ℝ) ≠ 0 :=
    mul_ne_zero (by simp [Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (5 : ℝ))]) X_ne_zero
  apply mul_right_cancel₀ hne
  calc
    _ = (expSeries φ - expSeries ψ) * bernScaledSeries := by
      rw [← fibDivSeries_mul_scaled_X]; ring
    _ = expSeries ψ * (bernScaledSeries * (expSeries (Real.sqrt 5) - 1)) := by
      rw [← hφ]; ring
    _ = _ := by rw [hB]

private lemma genocchiPowerSeries_mul_exp_add_one :
    genocchiPowerSeries * (exp ℚ + 1) = 2 * X := by
  rw [genocchiPowerSeries_eq, mul_assoc]
  have hc : constantCoeff (exp ℚ + 1) ≠ 0 := by
    simp [constantCoeff_exp]
  rw [PowerSeries.inv_mul_cancel _ hc, mul_one]

private lemma coeff_zero_genocchiPowerSeries :
    coeff 0 genocchiPowerSeries = 0 := by
  rw [genocchiPowerSeries_eq, mul_comm (2 : PowerSeries ℚ) X, mul_assoc, coeff_zero_X_mul]

private noncomputable def genScaledSeries : PowerSeries ℝ :=
  rescale (Real.sqrt 5) (PowerSeries.map (algebraMap ℚ ℝ) genocchiPowerSeries)

private lemma coeff_genScaledSeries (n : ℕ) :
    coeff n genScaledSeries =
      (Real.sqrt 5) ^ n * (genocchiNumber n : ℝ) / (n.factorial : ℝ) := by
  rw [genScaledSeries, coeff_rescale, coeff_map, eq_ratCast, genocchiNumber_eq, Rat.cast_mul,
    Rat.cast_natCast]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma genScaledSeries_mul_exp_add_one :
    genScaledSeries * (expSeries (Real.sqrt 5) + 1) = C (2 * Real.sqrt 5) * X := by
  have hmap : PowerSeries.map (algebraMap ℚ ℝ) genocchiPowerSeries * (exp ℝ + 1) = 2 * X := by
    have h := congrArg (PowerSeries.map (algebraMap ℚ ℝ)) genocchiPowerSeries_mul_exp_add_one
    have hexp : PowerSeries.map (algebraMap ℚ ℝ) (exp ℚ) = exp ℝ := by
      ext n
      simp [coeff_exp]
    simpa [map_mul, map_add, map_one, map_ofNat, map_X, hexp] using h
  have hres := congrArg (rescale (Real.sqrt 5)) hmap
  rw [map_mul, map_add, map_one, map_mul, map_ofNat, rescale_X] at hres
  rw [genScaledSeries, expSeries, hres, map_mul, map_ofNat]
  ring

private noncomputable def lucasDivSeries : PowerSeries ℝ :=
  mk fun j => (lucasNumber (j + 1) : ℝ) / (j + 1 : ℕ) / j.factorial

private lemma lucasDivSeries_mul_X :
    lucasDivSeries * X = expSeries φ + expSeries ψ - C 2 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_mul_X, map_sub, map_add, coeff_expSeries, coeff_expSeries, coeff_zero_C]
    norm_num
  | succ n =>
    rw [coeff_succ_mul_X, lucasDivSeries, coeff_mk, map_sub, map_add, coeff_expSeries,
      coeff_expSeries, coeff_C, ite_eq_right (Nat.succ_ne_zero n), sub_zero, ← add_div,
      cb_lucas_binet, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp

private noncomputable def genLucasSeries : PowerSeries ℝ :=
  mk fun n => genLucasCoeff n / (n.factorial : ℝ)

private lemma genLucasSeries_mul_X :
    genLucasSeries * X = C (2 * Real.sqrt 5) * expSeries ψ * X := by
  have hlhs : genLucasSeries * X = genScaledSeries * (lucasDivSeries * X + C 2) := by
    ext n
    cases n with
    | zero =>
      have hg0 : constantCoeff genScaledSeries = 0 := by
        rw [← coeff_zero_eq_constantCoeff, genScaledSeries, coeff_rescale, coeff_map,
          coeff_zero_genocchiPowerSeries, map_zero, mul_zero]
      simp [hg0]
    | succ n =>
      rw [coeff_succ_mul_X, genLucasSeries, coeff_mk, mul_add, map_add, ← mul_assoc,
        coeff_succ_mul_X, coeff_mul_C, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        genLucasCoeff, add_div, sum_div]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [coeff_genScaledSeries, lucasDivSeries, coeff_mk,
          Nat.cast_choose ℝ (mem_range_succ_iff.mp hk)]
        have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h2 : ((n - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        have h3 : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp
      · rw [coeff_genScaledSeries, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp
  have hφ : expSeries (Real.sqrt 5) * expSeries ψ = expSeries φ := by
    rw [expSeries, expSeries, exp_mul_exp_eq_exp_add, ← Real.goldenRatio_sub_goldenConj,
      sub_add_cancel]
  rw [hlhs, lucasDivSeries_mul_X, sub_add_cancel, ← hφ]
  calc
    genScaledSeries * (expSeries (Real.sqrt 5) * expSeries ψ + expSeries ψ)
        = (genScaledSeries * (expSeries (Real.sqrt 5) + 1)) * expSeries ψ := by ring
    _ = (C (2 * Real.sqrt 5) * X) * expSeries ψ := by rw [genScaledSeries_mul_exp_add_one]
    _ = C (2 * Real.sqrt 5) * expSeries ψ * X := by ring

private lemma genLucasCoeff_eq (n : ℕ) :
    genLucasCoeff n = 2 * Real.sqrt 5 * fibBeta ^ n := by
  have hser : genLucasSeries = C (2 * Real.sqrt 5) * expSeries ψ :=
    mul_right_cancel₀ X_ne_zero genLucasSeries_mul_X
  have hc := congrArg (coeff n) hser
  rw [genLucasSeries, coeff_mk, coeff_C_mul, coeff_expSeries] at hc
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hβ : ψ = fibBeta := rfl
  rw [hβ] at hc
  field_simp at hc
  linarith

private lemma sum_two_q_coeff (q : ℕ) (f b : PowerSeries ℝ) (n : ℕ) :
    (∑ p ∈ (univ : Finset ((Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1)))).filter
        (fun p => (∑ i, (p.1 i).val) + (∑ i, (p.2 i).val) = n),
        (∏ i, coeff (p.1 i).val f) * ∏ i, coeff (p.2 i).val b) =
      coeff n (f ^ q * b ^ q) := by
  classical
  let series : Fin q ⊕ Fin q → PowerSeries ℝ := Sum.elim (fun _ => f) (fun _ => b)
  have hprod : ∏ i, series i = f ^ q * b ^ q := by
    simp [Fintype.prod_sum_type, series]
  rw [← hprod, coeff_prod]
  let degrees (p : (Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1))) :
      (Fin q ⊕ Fin q) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (p.1 i).val) (fun i => (p.2 i).val))
  apply sum_bij (fun p _ => degrees p)
  · intro p hp
    simpa [degrees, Fintype.sum_sum_type] using (mem_filter.mp hp).2
  · intro p _ r _ h
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => Fin.ext ?_)
    · exact DFunLike.congr_fun h (Sum.inl i)
    · exact DFunLike.congr_fun h (Sum.inr i)
  · intro d hd
    have hsum := (mem_finsuppAntidiag.mp hd).1
    let k (i) : Fin (n + 1) := ⟨d i, Nat.lt_succ_of_le
      (hsum ▸ single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
    refine ⟨(fun i => k (.inl i), fun i => k (.inr i)), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (Fintype.sum_sum_type (fun i => d i)).symm.trans hsum⟩
    · ext (i | i) <;> rfl
  · intro p _
    simp [degrees, series, Fintype.prod_sum_type]

private lemma sum_q_coeff (q : ℕ) (f : PowerSeries ℝ) (n : ℕ) :
    (∑ j ∈ (univ : Finset (Fin q → Fin (n + 1))).filter
        (fun j => ∑ i, (j i).val = n),
        ∏ i, coeff (j i).val f) =
      coeff n (f ^ q) := by
  classical
  have hprod : (∏ _i : Fin q, f) = f ^ q := by simp
  rw [← hprod, coeff_prod]
  let degrees (j : Fin q → Fin (n + 1)) : Fin q →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (j i).val)
  apply sum_bij (fun j _ => degrees j)
  · intro j hj
    simpa [degrees] using (mem_filter.mp hj).2
  · intro j _ r _ h
    exact funext fun i => Fin.ext (DFunLike.congr_fun h i)
  · intro d hd
    have hsum := (mem_finsuppAntidiag.mp hd).1
    let k (i : Fin q) : Fin (n + 1) := ⟨d i, Nat.lt_succ_of_le
      (hsum ▸ single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
    refine ⟨k, mem_filter.mpr ⟨mem_univ _, hsum⟩, ?_⟩
    ext i
    rfl
  · intro j _
    simp [degrees]

private noncomputable def secantScaledSeries : PowerSeries ℝ :=
  mk fun k => ((Real.sqrt 5) / 2) ^ k * (eulerSecNumber k : ℝ) / (k.factorial : ℝ)

private noncomputable def lucasEGFSeries : PowerSeries ℝ :=
  mk fun k => (lucasNumber k : ℝ) / (k.factorial : ℝ)

private lemma lucasEGFSeries_mul_secantScaledSeries :
    lucasEGFSeries * secantScaledSeries = C 2 * expSeries (1 / 2) := by
  ext n
  rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_C_mul, coeff_expSeries]
  have hsum := sum_choose_eulerSec_lucas n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrew : ∑ k ∈ range (n + 1),
        coeff k secantScaledSeries * coeff (n - k) lucasEGFSeries =
      (∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * ((Real.sqrt 5) / 2) ^ k *
          (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ)) / (n.factorial : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [secantScaledSeries, lucasEGFSeries, coeff_mk, coeff_mk,
      Nat.cast_choose ℝ (mem_range_succ_iff.mp hk)]
    have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp
  rw [hrew, hsum, one_div_pow]
  field_simp

private lemma coeff_pow_eq_zero_of_lt {v : PowerSeries ℚ} (hv : constantCoeff v = 0) :
    ∀ {k n : ℕ}, n < k → coeff n (v ^ k) = 0
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | k + 1, n, hn => by
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := mem_antidiagonal.mp hp
    rcases eq_or_ne p.2 0 with h0 | hne
    · rw [h0, coeff_zero_eq_constantCoeff, hv, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hv (by omega : p.1 < k), zero_mul]

private lemma factorial_mul_coeff_exp_sub_one_pow (m j : ℕ) :
    (m.factorial : ℚ) * coeff m ((exp ℚ - 1) ^ j) =
      (j.factorial : ℚ) * (Nat.stirlingSecond m j : ℚ) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      have h0 : constantCoeff (exp ℚ - 1) = 0 := by simp [constantCoeff_exp]
      rw [coeff_pow_eq_zero_of_lt h0 (Nat.zero_lt_succ j), mul_zero, Nat.stirlingSecond_zero_succ,
        Nat.cast_zero, mul_zero]
  | succ m ih =>
    cases j with
    | zero =>
      simp [pow_zero, coeff_one]
    | succ j =>
      have hderiv : d⁄dX ((exp ℚ - 1) ^ (j + 1)) =
          ((j + 1 : ℕ) : PowerSeries ℚ) * (exp ℚ - 1) ^ (j + 1) +
            ((j + 1 : ℕ) : PowerSeries ℚ) * (exp ℚ - 1) ^ j := by
        rw [derivative_pow, Nat.add_sub_cancel, map_sub, derivative_exp, derivative_one, sub_zero]
        have hexp : exp ℚ = (exp ℚ - 1) + 1 := by ring
        rw [hexp, pow_succ]
        ring
      have hcoeff := congrArg (coeff m) hderiv
      rw [coeff_derivative, map_add,
        show ((j + 1 : ℕ) : PowerSeries ℚ) = C ((j + 1 : ℕ) : ℚ) by simp,
        coeff_C_mul, coeff_C_mul] at hcoeff
      have h1 := ih (j + 1)
      have h2 := ih j
      rw [Nat.factorial_succ j] at h1
      rw [Nat.factorial_succ m, Nat.stirlingSecond_succ_succ, Nat.factorial_succ j]
      push_cast at hcoeff h1 ⊢
      linear_combination (m.factorial : ℚ) * hcoeff + ((j + 1 : ℚ)) * h1 + ((j + 1 : ℚ)) * h2

end Helpers

/-- **Bernoulli–Fibonacci double sum with weights $(-2)^n$.** Let $B_k$ be the Bernoulli
numbers, with $B_1 = -1/2$, and let $F_k$ be the Fibonacci numbers ($F_0 = 0$, $F_1 = 1$). For every
natural number $m$,
$$\sum_{n=0}^{m} \sum_{k=0}^{n} (-2)^n (\sqrt{5})^k \binom{n}{k} \binom{m}{n} B_k
\frac{F_{n-k+1}}{n-k+1} = (\sqrt{5})^m.$$

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 3. -/
public theorem sum_neg_two_pow_bernoulli_fib (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (-2 : ℝ) ^ n * (Real.sqrt 5) ^ k * (Nat.choose n k : ℝ) *
          (Nat.choose m n : ℝ) * (bernoulli k : ℝ) *
          ((Nat.fib (n - k + 1) : ℝ) / (n - k + 1 : ℕ)) =
      (Real.sqrt 5) ^ m := by
  have h := congrArg ((-2 : ℝ) ^ m * ·) (add_fibBeta_pow_eq_sum m (-1 / 2))
  have hlhs : (-2 : ℝ) ^ m * (-1 / 2 + fibBeta) ^ m = (Real.sqrt 5) ^ m := by
    rw [← mul_pow]
    congr 1
    unfold fibBeta
    ring
  rw [hlhs, mul_sum] at h
  rw [h]
  refine sum_congr rfl fun n hn => ?_
  have hnm : n ≤ m := mem_range_succ_iff.mp hn
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hpow : (-2 : ℝ) ^ m * (-1 / 2 : ℝ) ^ (m - n) = (-2 : ℝ) ^ n := by
    calc
      (-2 : ℝ) ^ m * (-1 / 2 : ℝ) ^ (m - n)
          = (-2 : ℝ) ^ (n + (m - n)) * (-1 / 2 : ℝ) ^ (m - n) := by
            rw [show n + (m - n) = m by omega]
      _ = (-2 : ℝ) ^ n * ((-2 : ℝ) * (-1 / 2 : ℝ)) ^ (m - n) := by
            rw [pow_add, mul_assoc, ← mul_pow]
      _ = (-2 : ℝ) ^ n := by norm_num
  linear_combination
    -((Real.sqrt 5) ^ k * (Nat.choose n k : ℝ) * (Nat.choose m n : ℝ) * (bernoulli k : ℝ) *
      ((Nat.fib (n - k + 1) : ℝ) / (n - k + 1 : ℕ))) * hpow

/-- **Euler–Lucas expansion of $(x + 1/2)^m$.** Let $E_k$ be the Euler (secant) numbers, which
vanish at odd $k$ and begin $E_0 = 1$, $E_2 = -1$, $E_4 = 5$, and let $L_k$ be the Lucas numbers.
Then for every natural number $m$ and every real number $x$,
$$
\left(x + \frac{1}{2}\right)^m = \frac{1}{2} \sum_{n=0}^{m} \sum_{k=0}^{n}
\left(\frac{\sqrt{5}}{2}\right)^{k} \binom{n}{k} \binom{m}{n} x^{m-n} E_k L_{n-k}.
$$

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 5. -/
public theorem add_half_pow_eq_sum (m : ℕ) (x : ℝ) :
    (x + 1 / 2) ^ m =
      (1 / 2) * ∑ n ∈ Finset.range (m + 1),
        ∑ k ∈ Finset.range (n + 1),
          ((Real.sqrt 5) / 2) ^ k * (Nat.choose n k : ℝ) *
            (Nat.choose m n : ℝ) * x ^ (m - n) *
            (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ) := by
  have hinner : ∀ n ∈ range (m + 1),
      (∑ k ∈ range (n + 1),
          ((Real.sqrt 5) / 2) ^ k * (Nat.choose n k : ℝ) *
            (Nat.choose m n : ℝ) * x ^ (m - n) *
            (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ)) =
        (2 / 2 ^ n) * ((Nat.choose m n : ℝ) * x ^ (m - n)) := by
    intro n _
    rw [← sum_choose_eulerSec_lucas n, sum_mul]
    refine sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl hinner, add_comm, add_pow, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [one_div_pow]
  ring

/-- **The alternating Euler–Lucas double sum vanishes.** Let $E_k$ be the Euler (secant)
numbers, with exponential generating function $2/(e^t + e^{-t})$, and let $L_k$ be the Lucas
numbers ($L_0 = 2$, $L_1 = 1$, $L_{k+2} = L_{k+1} + L_k$). For every natural number $m \ge 1$,
$$\sum_{n=0}^{m} \sum_{k=0}^{n} (-1)^n \frac{(\sqrt{5})^k}{2^{k+m-n}} \binom{n}{k} \binom{m}{n}
E_k L_{n-k} = 0.$$

The hypothesis $m \ge 1$ is needed: for $m = 0$ the sum is $2$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 6. -/
public theorem sum_neg_one_pow_eulerSec_lucas (m : ℕ)
    (hm : 1 ≤ m) :
    ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ n * (Real.sqrt 5) ^ k / 2 ^ (k + m - n) *
          (Nat.choose n k : ℝ) * (Nat.choose m n : ℝ) *
          (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ) = 0 := by
  have h := congrArg (2 * (-1 : ℝ) ^ m * ·) (add_half_pow_eq_sum m (-1 / 2))
  have hlhs : (-1 / 2 + 1 / 2 : ℝ) ^ m = 0 := by
    rw [show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num, zero_pow (by omega)]
  rw [hlhs, mul_zero] at h
  symm
  rw [h, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hnm : n ≤ m := mem_range_succ_iff.mp hn
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - n) = (-1 : ℝ) ^ n := by
    calc
      (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - n)
          = (-1 : ℝ) ^ (n + (m - n)) * (-1 : ℝ) ^ (m - n) := by
            rw [show n + (m - n) = m by omega]
      _ = (-1 : ℝ) ^ n * ((-1 : ℝ) * (-1 : ℝ)) ^ (m - n) := by
            rw [pow_add, mul_assoc, ← mul_pow]
      _ = (-1 : ℝ) ^ n := by norm_num
  have hpow : (2 : ℝ) ^ (k + m - n) = 2 ^ k * 2 ^ (m - n) := by
    rw [Nat.add_sub_assoc hnm, pow_add]
  have hneg : (-1 / 2 : ℝ) ^ (m - n) = (-1 : ℝ) ^ (m - n) / 2 ^ (m - n) := by
    rw [div_pow]
  rw [hpow, hneg, div_pow, ← hsign]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h2mn : (2 : ℝ) ^ (m - n) ≠ 0 := by positivity
  field_simp [h2k, h2mn]

/-- **A double sum of Euler and Lucas numbers equal to two.** Let $L_n$ be the Lucas numbers and
let $E_k$ be the Euler (secant) numbers, given by $2/(e^t + e^{-t}) = \sum_{k \ge 0} E_k t^k / k!$.
For every natural number $m$,
$$\sum_{n=0}^{m} \sum_{k=0}^{n} \frac{\sqrt{5}^{\,k}}{2^{k+m-n}} \binom{n}{k} \binom{m}{n}
E_k L_{n-k} = 2.$$

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 7. -/
public theorem sum_eulerSec_lucas (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (Real.sqrt 5) ^ k / 2 ^ (k + m - n) *
          (Nat.choose n k : ℝ) * (Nat.choose m n : ℝ) *
          (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ) = 2 := by
  have h := congrArg (2 * ·) (add_half_pow_eq_sum m (1 / 2))
  have hlhs : (2 : ℝ) * (1 / 2 + 1 / 2) ^ m = 2 := by norm_num
  rw [hlhs, ← mul_assoc] at h
  norm_num only [mul_one_div_cancel, one_mul] at h
  conv_rhs => rw [h]
  refine sum_congr rfl fun n hn => ?_
  have hnm : n ≤ m := mem_range_succ_iff.mp hn
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_assoc hnm, pow_add, div_pow, one_div_pow]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h2mn : (2 : ℝ) ^ (m - n) ≠ 0 := by positivity
  field_simp [h2k, h2mn]

/-- **Powers of the golden ratio from Euler and Lucas numbers.** Let $\alpha = (1 + \sqrt{5})/2$,
let $L_n$ be the Lucas numbers, and let $E_k$ be the Euler (secant) numbers, given by
$2/(e^t + e^{-t}) = \sum_{k \ge 0} E_k t^k / k!$. For every natural number $m$,
$$\sum_{n=0}^{m} \sum_{k=0}^{n} \left(\frac{\sqrt{5}}{2}\right)^{k+m-n} \binom{n}{k}
\binom{m}{n} E_k L_{n-k} = 2\alpha^m.$$

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 8. -/
public theorem sum_eulerSec_lucas_eq_two_fibAlpha_pow (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        ((Real.sqrt 5) / 2) ^ (k + m - n) *
          (Nat.choose n k : ℝ) * (Nat.choose m n : ℝ) *
          (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ) =
      2 * fibAlpha ^ m := by
  have h := congrArg (2 * ·) (add_half_pow_eq_sum m (Real.sqrt 5 / 2))
  have hα : Real.sqrt 5 / 2 + 1 / 2 = fibAlpha := by unfold fibAlpha; ring
  rw [hα, ← mul_assoc] at h
  norm_num only [mul_one_div_cancel, one_mul] at h
  rw [h]
  refine sum_congr rfl fun n hn => ?_
  have hnm : n ≤ m := mem_range_succ_iff.mp hn
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_assoc hnm, pow_add]
  ring

/-- **Powers of the conjugate golden ratio from Euler and Lucas numbers.** Let
$\beta = (1 - \sqrt{5})/2$, let $L_n$ be the Lucas numbers, and let $E_k$ be the Euler (secant)
numbers, given by $2/(e^t + e^{-t}) = \sum_{k \ge 0} E_k t^k / k!$. For every natural number $m$,
$$\sum_{n=0}^{m} \sum_{k=0}^{n} (-1)^{m-n} \left(\frac{\sqrt{5}}{2}\right)^{k+m-n}
\binom{n}{k} \binom{m}{n} E_k L_{n-k} = 2\beta^m.$$

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 9. -/
public theorem sum_eulerSec_lucas_eq_two_fibBeta_pow (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (m - n) * ((Real.sqrt 5) / 2) ^ (k + m - n) *
          (Nat.choose n k : ℝ) * (Nat.choose m n : ℝ) *
          (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ) =
      2 * fibBeta ^ m := by
  have h := congrArg (2 * ·) (add_half_pow_eq_sum m (-(Real.sqrt 5 / 2)))
  have hβ : -(Real.sqrt 5 / 2) + 1 / 2 = fibBeta := by unfold fibBeta; ring
  rw [hβ, ← mul_assoc] at h
  norm_num only [mul_one_div_cancel, one_mul] at h
  rw [h]
  refine sum_congr rfl fun n hn => ?_
  have hnm : n ≤ m := mem_range_succ_iff.mp hn
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_assoc hnm, pow_add, neg_pow (Real.sqrt 5 / 2) (m - n)]
  ring

/-- **Genocchi–Lucas expansion of $(x + \beta)^m$.** Let $\beta = (1 - \sqrt{5})/2$, and for every
natural number $n$ let
$$
c_n = \sum_{k=0}^{n} \sqrt{5}^{\,k} \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2 \sqrt{5}^{\,n+1} \frac{G_{n+1}}{n+1}
$$
be the Genocchi–Lucas coefficient, where $G_k$ are the Genocchi numbers and $L_k$ the Lucas
numbers. Then for every natural number $m$ and every real number $x$,
$$
(x + \beta)^m = \frac{1}{2\sqrt{5}} \sum_{n=0}^{m} \binom{m}{n} c_n x^{m-n}.
$$

This corrects the paper's Theorem 11, whose inner sum omits the term
$2 \sqrt{5}^{\,n+1} G_{n+1}/(n+1)$; without it the identity already fails at $m = 0$, giving $0$
instead of $1$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 11. -/
public theorem add_fibBeta_pow_eq_sum_genLucasCoeff (m : ℕ)
    (x : ℝ) :
    (x + fibBeta) ^ m =
      (1 / (2 * Real.sqrt 5)) * ∑ n ∈ Finset.range (m + 1),
        (Nat.choose m n : ℝ) * genLucasCoeff n * x ^ (m - n) := by
  simp_rw [genLucasCoeff_eq]
  rw [add_comm, add_pow, mul_sum]
  have hs : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine sum_congr rfl fun n _ => ?_
  field_simp [hs]

/-- **A vanishing sum of the corrected Genocchi–Lucas coefficients.** Let
$\beta = (1 - \sqrt{5})/2$, let $G_k$ be the Genocchi numbers and $L_n$ the Lucas numbers, and for
each natural number $n$ let
$$c_n = \sum_{k=0}^{n} \sqrt{5}^{\,k} \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2\sqrt{5}^{\,n+1} \frac{G_{n+1}}{n+1}.$$
For every natural number $m \ge 1$, $\sum_{n=0}^{m} \binom{m}{n} c_n (-\beta)^{m-n} = 0$.

This is the case $x = -\beta$ of the corrected Theorem 11. As printed, with $\beta^{m-n}$ in place
of $(-\beta)^{m-n}$ and without the last term of $c_n$, the sum at $m = 2$ is $-10 + 4\sqrt{5}$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 12. -/
public theorem sum_genLucasCoeff_neg_fibBeta (m : ℕ)
    (hm : 1 ≤ m) :
    ∑ n ∈ Finset.range (m + 1),
        (Nat.choose m n : ℝ) * genLucasCoeff n *
          (-fibBeta) ^ (m - n) = 0 := by
  have h := congrArg (2 * Real.sqrt 5 * ·) (add_fibBeta_pow_eq_sum_genLucasCoeff m (-fibBeta))
  have hs : 2 * Real.sqrt 5 ≠ 0 := by positivity
  rw [neg_add_cancel, zero_pow (by omega), mul_zero, ← mul_assoc, mul_one_div_cancel hs,
    one_mul] at h
  exact h.symm

/-- **A weighted sum of the corrected Genocchi–Lucas coefficients.** Let $G_k$ be the Genocchi
numbers and $L_n$ the Lucas numbers, and for each natural number $n$ let
$$c_n = \sum_{k=0}^{n} \sqrt{5}^{\,k} \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2\sqrt{5}^{\,n+1} \frac{G_{n+1}}{n+1}.$$
For every natural number $m$,
$$\sum_{n=0}^{m} \left(\frac{2}{\sqrt{5}}\right)^{n} \binom{m}{n} c_n =
\frac{2\sqrt{5}}{\sqrt{5}^{\,m}}.$$

Expanding $c_n$ splits the left side into the paper's printed double sum
$\sum_{n,k} 2^n \sqrt{5}^{\,k-n} \binom{n}{k} \binom{m}{n} G_k \frac{L_{n-k+1}}{n-k+1}$ and a
correction term; the printed double sum alone gives the right side only for odd $m$ (at $m = 2$
it is $12\sqrt{5}/5$, not $2\sqrt{5}/5$).

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 13. -/
public theorem sum_genLucasCoeff_weighted (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1),
        (2 / Real.sqrt 5) ^ n * (Nat.choose m n : ℝ) *
          genLucasCoeff n =
      2 * Real.sqrt 5 / (Real.sqrt 5) ^ m := by
  have hs : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hbase : 2 / Real.sqrt 5 * fibBeta + 1 = 1 / Real.sqrt 5 := by
    unfold fibBeta
    field_simp [hs]
    ring
  calc
    _ = 2 * Real.sqrt 5 * ∑ n ∈ range (m + 1),
          (2 / Real.sqrt 5 * fibBeta) ^ n * (1 : ℝ) ^ (m - n) * (Nat.choose m n : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [genLucasCoeff_eq, one_pow, mul_pow]
      ring
    _ = 2 * Real.sqrt 5 * (2 / Real.sqrt 5 * fibBeta + 1) ^ m := by rw [← add_pow]
    _ = 2 * Real.sqrt 5 / (Real.sqrt 5) ^ m := by
      rw [hbase, one_div_pow, mul_one_div]

/-- **Genocchi–Lucas sum for powers of the conjugate golden ratio.** Let
$\beta = (1 - \sqrt{5})/2$, let $G_k$ be the Genocchi numbers and let $L_k$ be the Lucas numbers
($L_0 = 2$, $L_1 = 1$, $L_{k+2} = L_{k+1} + L_k$). For every natural number $n$,
$$\sum_{k=0}^{n} (\sqrt{5})^k \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2 (\sqrt{5})^{n+1} \frac{G_{n+1}}{n+1} = 2 \sqrt{5} \, \beta^n.$$

This is the paper's printed identity $\sum_{k} (\sqrt{5})^{k-1} \cdots = 2 \beta^n$ multiplied by
$\sqrt{5}$, with the term $2 (\sqrt{5})^{n+1} G_{n+1}/(n+1)$ restored. The printed form holds only
for even $n \ge 2$; at $n = 1$ it gives $1$ instead of $2 \beta = 1 - \sqrt{5}$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 14. -/
public theorem sum_genocchi_lucas_add (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Real.sqrt 5) ^ k *
        (Nat.choose n k : ℝ) * (genocchiNumber k : ℝ) *
        ((lucasNumber (n - k + 1) : ℝ) / (n - k + 1 : ℕ))) +
      2 * (Real.sqrt 5) ^ (n + 1) *
        ((genocchiNumber (n + 1) : ℝ) / (n + 1 : ℕ)) =
    2 * Real.sqrt 5 * fibBeta ^ n :=
  genLucasCoeff_eq n

/-- **Multinomial Bernoulli–Fibonacci expansion of $(x + q\beta)^m$.** Let
$\beta = (1 - \sqrt{5})/2$, let $B_k$ be the Bernoulli numbers with $B_1 = -1/2$, and let $F_k$ be
the Fibonacci numbers. For every natural number $q \ge 1$, every natural number $m$ and every real
number $x$, the power $(x + q\beta)^m$ equals the sum, over $0 \le n \le m$ and over all pairs of
tuples of natural numbers $(j_1, \dots, j_q)$ and $(\ell_1, \dots, \ell_q)$ with
$j_1 + \dots + j_q + \ell_1 + \dots + \ell_q = n$, of
$$
\sqrt{5}^{\,\ell_1 + \dots + \ell_q} \frac{n!}{j_1! \cdots j_q! \, \ell_1! \cdots \ell_q!}
\binom{m}{n} B_{\ell_1} \cdots B_{\ell_q} \frac{F_{j_1+1}}{j_1+1} \cdots \frac{F_{j_q+1}}{j_q+1}
x^{m-n}.
$$

The coefficient is the full multinomial coefficient: the paper's displayed definition omits the
factors $\ell_i!$, and with them omitted the identity fails, for example at $q = 2$,
$x = \sqrt{5}$, $m = 2$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 15. -/
public theorem add_mul_fibBeta_pow_eq_sum (q m : ℕ)
    (hq : 1 ≤ q) (x : ℝ) :
    (x + q * fibBeta) ^ m =
      ∑ n ∈ Finset.range (m + 1),
        ∑ jℓ ∈ (Finset.univ :
            Finset ((Fin q → Fin (n + 1)) ×
              (Fin q → Fin (n + 1)))).filter
            (fun jℓ => (∑ i, (jℓ.1 i).val) +
              (∑ i, (jℓ.2 i).val) = n),
          (Real.sqrt 5) ^ (∑ i, (jℓ.2 i).val) *
            ((n.factorial : ℝ) /
              ((∏ i, ((jℓ.1 i).val.factorial : ℝ)) *
                ∏ i, ((jℓ.2 i).val.factorial : ℝ))) *
            (Nat.choose m n : ℝ) *
            (∏ i, (bernoulli (jℓ.2 i).val : ℝ)) *
            (∏ i, ((Nat.fib ((jℓ.1 i).val + 1) : ℝ) /
              ((jℓ.1 i).val + 1 : ℕ))) *
            x ^ (m - n) := by
  have _ := hq
  have hinner : ∀ n ∈ range (m + 1),
      (∑ jℓ ∈ (univ : Finset ((Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1)))).filter
          (fun jℓ => (∑ i, (jℓ.1 i).val) + (∑ i, (jℓ.2 i).val) = n),
        (Real.sqrt 5) ^ (∑ i, (jℓ.2 i).val) *
          ((n.factorial : ℝ) /
            ((∏ i, ((jℓ.1 i).val.factorial : ℝ)) *
              ∏ i, ((jℓ.2 i).val.factorial : ℝ))) *
          (Nat.choose m n : ℝ) *
          (∏ i, (bernoulli (jℓ.2 i).val : ℝ)) *
          (∏ i, ((Nat.fib ((jℓ.1 i).val + 1) : ℝ) / ((jℓ.1 i).val + 1 : ℕ))) *
          x ^ (m - n)) =
      ((q : ℝ) * fibBeta) ^ n * x ^ (m - n) * (Nat.choose m n : ℝ) := by
    intro n _
    have hpow : fibDivSeries ^ q * bernScaledSeries ^ q = expSeries ((q : ℝ) * fibBeta) := by
      rw [← mul_pow, fibDivSeries_mul_bernScaledSeries, expSeries_pow]
      rfl
    have hc : (n.factorial : ℝ) * coeff n (fibDivSeries ^ q * bernScaledSeries ^ q) =
        ((q : ℝ) * fibBeta) ^ n := by
      rw [hpow, coeff_expSeries]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfac]
    rw [← hc, ← sum_two_q_coeff, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun jℓ _ => ?_
    have hf1 : (∏ i : Fin q, coeff (jℓ.1 i).val fibDivSeries) =
        (∏ i : Fin q, ((Nat.fib ((jℓ.1 i).val + 1) : ℝ) / ((jℓ.1 i).val + 1 : ℕ))) /
          (∏ i : Fin q, ((jℓ.1 i).val.factorial : ℝ)) := by
      simp only [fibDivSeries, coeff_mk, prod_div_distrib]
    have hf2 : (∏ i : Fin q, coeff (jℓ.2 i).val bernScaledSeries) =
        (Real.sqrt 5) ^ (∑ i : Fin q, (jℓ.2 i).val) *
          (∏ i : Fin q, (bernoulli (jℓ.2 i).val : ℝ)) /
          (∏ i : Fin q, ((jℓ.2 i).val.factorial : ℝ)) := by
      simp only [bernScaledSeries, bernoulliPowerSeries, coeff_rescale, coeff_mk, map_div₀,
        map_natCast, eq_ratCast, ← mul_div_assoc, prod_div_distrib, prod_mul_distrib,
        prod_pow_eq_pow_sum]
    rw [hf1, hf2]
    have hd1 : (∏ i : Fin q, ((jℓ.1 i).val.factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : (∏ i : Fin q, ((jℓ.2 i).val.factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hd1, hd2]
  rw [sum_congr rfl hinner, ← add_pow, add_comm]

/-- **Euler–Lucas multinomial expansion of $(x + q/2)^m$.** Let $E_k$ be the Euler (secant)
numbers, with exponential generating function $2/(e^t + e^{-t})$, and let $L_k$ be the Lucas
numbers ($L_0 = 2$, $L_1 = 1$, $L_{k+2} = L_{k+1} + L_k$). For all natural numbers $q \ge 1$ and
$m$ and every real number $x$,
$$2^q \left(x + \frac{q}{2}\right)^m = \sum_{n=0}^{m} \binom{m}{n} x^{m-n}
\sum_{j_1 + \dots + j_q + \ell_1 + \dots + \ell_q = n} \left(\frac{\sqrt{5}}{2}\right)^{\ell_1 +
\dots + \ell_q} \frac{n!}{j_1! \cdots j_q! \, \ell_1! \cdots \ell_q!} E_{\ell_1} \cdots
E_{\ell_q} L_{j_1} \cdots L_{j_q},$$
where the inner sum runs over all tuples $(j_1, \dots, j_q, \ell_1, \dots, \ell_q)$ of natural
numbers with sum $n$.

The coefficient is the full multinomial coefficient; the paper's displayed definition omits the
factors $\ell_i!$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 18. -/
public theorem two_pow_mul_add_half_pow (q m : ℕ)
    (hq : 1 ≤ q) (x : ℝ) :
    (2 : ℝ) ^ q * (x + (q : ℝ) / 2) ^ m =
      ∑ n ∈ Finset.range (m + 1),
        ∑ jℓ ∈ (Finset.univ :
            Finset ((Fin q → Fin (n + 1)) ×
              (Fin q → Fin (n + 1)))).filter
            (fun jℓ => (∑ i, (jℓ.1 i).val) +
              (∑ i, (jℓ.2 i).val) = n),
          ((Real.sqrt 5) / 2) ^ (∑ i, (jℓ.2 i).val) *
            ((n.factorial : ℝ) /
              ((∏ i, ((jℓ.1 i).val.factorial : ℝ)) *
                ∏ i, ((jℓ.2 i).val.factorial : ℝ))) *
            (Nat.choose m n : ℝ) *
            (∏ i, (eulerSecNumber (jℓ.2 i).val : ℝ)) *
            (∏ i, (lucasNumber (jℓ.1 i).val : ℝ)) *
            x ^ (m - n) := by
  have _ := hq
  have hinner : ∀ n ∈ range (m + 1),
      (∑ jℓ ∈ (univ : Finset ((Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1)))).filter
          (fun jℓ => (∑ i, (jℓ.1 i).val) + (∑ i, (jℓ.2 i).val) = n),
        ((Real.sqrt 5) / 2) ^ (∑ i, (jℓ.2 i).val) *
          ((n.factorial : ℝ) /
            ((∏ i, ((jℓ.1 i).val.factorial : ℝ)) *
              ∏ i, ((jℓ.2 i).val.factorial : ℝ))) *
          (Nat.choose m n : ℝ) *
          (∏ i, (eulerSecNumber (jℓ.2 i).val : ℝ)) *
          (∏ i, (lucasNumber (jℓ.1 i).val : ℝ)) *
          x ^ (m - n)) =
      (2 : ℝ) ^ q * (((q : ℝ) / 2) ^ n * x ^ (m - n) * (Nat.choose m n : ℝ)) := by
    intro n _
    have hpow : lucasEGFSeries ^ q * secantScaledSeries ^ q =
        C ((2 : ℝ) ^ q) * expSeries ((q : ℝ) / 2) := by
      rw [← mul_pow, lucasEGFSeries_mul_secantScaledSeries, mul_pow, ← map_pow, expSeries_pow,
        mul_one_div]
    have hc : (n.factorial : ℝ) * coeff n (lucasEGFSeries ^ q * secantScaledSeries ^ q) =
        (2 : ℝ) ^ q * ((q : ℝ) / 2) ^ n := by
      rw [hpow, coeff_C_mul, coeff_expSeries]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfac]
    have hgoal : (2 : ℝ) ^ q * (((q : ℝ) / 2) ^ n * x ^ (m - n) * (Nat.choose m n : ℝ)) =
        ((n.factorial : ℝ) * coeff n (lucasEGFSeries ^ q * secantScaledSeries ^ q)) *
          x ^ (m - n) * (Nat.choose m n : ℝ) := by
      rw [hc]
      ring
    rw [hgoal, ← sum_two_q_coeff, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun jℓ _ => ?_
    have hf1 : (∏ i : Fin q, coeff (jℓ.1 i).val lucasEGFSeries) =
        (∏ i : Fin q, (lucasNumber (jℓ.1 i).val : ℝ)) /
          (∏ i : Fin q, ((jℓ.1 i).val.factorial : ℝ)) := by
      simp only [lucasEGFSeries, coeff_mk, prod_div_distrib]
    have hf2 : (∏ i : Fin q, coeff (jℓ.2 i).val secantScaledSeries) =
        ((Real.sqrt 5) / 2) ^ (∑ i : Fin q, (jℓ.2 i).val) *
          (∏ i : Fin q, (eulerSecNumber (jℓ.2 i).val : ℝ)) /
          (∏ i : Fin q, ((jℓ.2 i).val.factorial : ℝ)) := by
      simp only [secantScaledSeries, coeff_mk, prod_div_distrib, prod_mul_distrib,
        prod_pow_eq_pow_sum]
    rw [hf1, hf2]
    have hd1 : (∏ i : Fin q, ((jℓ.1 i).val.factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : (∏ i : Fin q, ((jℓ.2 i).val.factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hd1, hd2]
  rw [sum_congr rfl hinner, ← mul_sum, ← add_pow, add_comm]

/-- **Multinomial Genocchi–Lucas expansion of $(x + q\beta)^m$.** Let
$\beta = (1 - \sqrt{5})/2$, let $G_k$ be the Genocchi numbers and $L_k$ the Lucas numbers, and for
every natural number $n$ let
$$
c_n = \sum_{k=0}^{n} \sqrt{5}^{\,k} \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2 \sqrt{5}^{\,n+1} \frac{G_{n+1}}{n+1}
$$
be the Genocchi–Lucas coefficient. Then for every natural number $q \ge 1$, every natural number
$m$ and every real number $x$,
$$
(2\sqrt{5})^q (x + q\beta)^m = \sum_{n=0}^{m} \binom{m}{n} x^{m-n}
\sum_{j_1 + \dots + j_q = n} \frac{n!}{j_1! \cdots j_q!} c_{j_1} \cdots c_{j_q},
$$
where the inner sum runs over all $q$-tuples $(j_1, \dots, j_q)$ of natural numbers with
$j_1 + \dots + j_q = n$.

This is the $q$-fold convolution form of the corrected Theorem 11, the Genocchi–Lucas expansion
of $(x + \beta)^m$. As printed, with factors $L_{n-j_i+1}/(n-j_i+1)$, the paper's displayed
multinomial coefficient and no correction terms, the identity fails already at $q = 1$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 20. -/
public theorem two_sqrt5_pow_mul_add (q m : ℕ) (hq : 1 ≤ q)
    (x : ℝ) :
    (2 * Real.sqrt 5) ^ q * (x + q * fibBeta) ^ m =
      ∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℝ) *
        x ^ (m - n) *
        ∑ j ∈ (Finset.univ :
            Finset (Fin q → Fin (n + 1))).filter
            (fun j => ∑ i, (j i).val = n),
          ((n.factorial : ℝ) /
              ∏ i, ((j i).val.factorial : ℝ)) *
            ∏ i, genLucasCoeff (j i).val := by
  have _ := hq
  have hser : genLucasSeries = C (2 * Real.sqrt 5) * expSeries fibBeta :=
    mul_right_cancel₀ X_ne_zero genLucasSeries_mul_X
  have hinner : ∀ n ∈ range (m + 1),
      (∑ j ∈ (univ : Finset (Fin q → Fin (n + 1))).filter (fun j => ∑ i, (j i).val = n),
        ((n.factorial : ℝ) / ∏ i, ((j i).val.factorial : ℝ)) *
          ∏ i, genLucasCoeff (j i).val) =
      (2 * Real.sqrt 5) ^ q * ((q : ℝ) * fibBeta) ^ n := by
    intro n _
    have hpow : genLucasSeries ^ q =
        C ((2 * Real.sqrt 5) ^ q) * expSeries ((q : ℝ) * fibBeta) := by
      rw [hser, mul_pow, ← map_pow, expSeries_pow]
    have hc : (n.factorial : ℝ) * coeff n (genLucasSeries ^ q) =
        (2 * Real.sqrt 5) ^ q * ((q : ℝ) * fibBeta) ^ n := by
      rw [hpow, coeff_C_mul, coeff_expSeries]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfac]
    rw [← hc, ← sum_q_coeff, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hf : (∏ i : Fin q, coeff (j i).val genLucasSeries) =
        (∏ i : Fin q, genLucasCoeff (j i).val) /
          (∏ i : Fin q, ((j i).val.factorial : ℝ)) := by
      simp only [genLucasSeries, coeff_mk, prod_div_distrib]
    rw [hf]
    have hd : (∏ i : Fin q, ((j i).val.factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hd]
  rw [add_comm x, add_pow, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [hinner n hn]
  ring

/-- **Genocchi numbers via Stirling numbers of the second kind.** For every natural number
$n \ge 1$, the Genocchi number $G_n$ satisfies, in $\mathbb{Q}$,
$$
\frac{G_n}{n} = \sum_{j=0}^{n-1} (-1)^j \frac{j!}{2^j} S(n-1, j),
$$
where $S(n-1, j)$ are the Stirling numbers of the second kind.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 22. -/
public theorem genocchiNumber_div_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    genocchiNumber n / (n : ℚ) =
      ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
        (j.factorial : ℚ) / 2 ^ j *
        (Nat.stirlingSecond (n - 1) j : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  let u : PowerSeries ℚ := exp ℚ - 1
  let v : PowerSeries ℚ := C (-1 / 2 : ℚ) * u
  let invS : PowerSeries ℚ := 2 * (exp ℚ + 1)⁻¹
  have hv0 : constantCoeff v = 0 := by
    simp [v, u, constantCoeff_exp]
  have h1sub : (1 - v) * invS = 1 := by
    have hc : constantCoeff (exp ℚ + 1) ≠ 0 := by simp [constantCoeff_exp]
    have h1v : 1 - v = C (1 / 2 : ℚ) * (exp ℚ + 1) := by
      have hhalf : (1 : PowerSeries ℚ) = C (1 / 2 : ℚ) * 2 := by
        rw [← map_ofNat C 2, ← map_mul]
        norm_num
      dsimp only [v, u]
      have hneg : C (-1 / 2 : ℚ) = -C (1 / 2 : ℚ) := by
        rw [← map_neg]; norm_num
      rw [hneg]
      linear_combination hhalf
    calc
      (1 - v) * invS = (C (1 / 2 : ℚ) * 2) * ((exp ℚ + 1) * (exp ℚ + 1)⁻¹) := by
        rw [h1v]; dsimp only [invS]; ring
      _ = 1 := by
        rw [PowerSeries.mul_inv_cancel _ hc, mul_one, ← map_ofNat C 2, ← map_mul]
        norm_num
  have hgeom : (∑ j ∈ range (m + 1), v ^ j) * (1 - v) = 1 - v ^ (m + 1) := by
    have h := geom_sum_mul v (m + 1)
    linear_combination -h
  have hinv_eq : invS = (∑ j ∈ range (m + 1), v ^ j) + v ^ (m + 1) * invS := by
    calc
      invS = 1 * invS := (one_mul _).symm
      _ = ((∑ j ∈ range (m + 1), v ^ j) * (1 - v) + v ^ (m + 1)) * invS := by
        rw [hgeom, sub_add_cancel]
      _ = (∑ j ∈ range (m + 1), v ^ j) * ((1 - v) * invS) + v ^ (m + 1) * invS := by ring
      _ = (∑ j ∈ range (m + 1), v ^ j) + v ^ (m + 1) * invS := by rw [h1sub, mul_one]
  have htail : coeff m (v ^ (m + 1) * invS) = 0 := by
    rw [coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = m := mem_antidiagonal.mp hp
    rw [coeff_pow_eq_zero_of_lt hv0 (by omega : p.1 < m + 1), zero_mul]
  have hcoeff_inv : coeff m invS = ∑ j ∈ range (m + 1), (-1 / 2 : ℚ) ^ j * coeff m (u ^ j) := by
    rw [hinv_eq, map_add, htail, add_zero, map_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [v]
    rw [mul_pow, ← map_pow, coeff_C_mul]
  have hlhs : genocchiNumber (m + 1) / ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ) * coeff m invS := by
    rw [genocchiNumber_eq, genocchiPowerSeries_eq, mul_comm (2 : PowerSeries ℚ) X, mul_assoc,
      coeff_succ_X_mul, Nat.factorial_succ]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast
    dsimp only [invS]
    field_simp [hm1]
  rw [hlhs, hcoeff_inv, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hst := factorial_mul_coeff_exp_sub_one_pow m j
  rw [div_pow]
  have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity
  field_simp [h2j]
  exact hst

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
