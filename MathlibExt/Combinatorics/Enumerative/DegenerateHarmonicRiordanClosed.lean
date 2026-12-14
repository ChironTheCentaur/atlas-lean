/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRiordan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed proofs for generalized degenerate harmonic numbers and Riordan arrays

Proves Theorems 1, 3, 6, 7, 8, and 9 of Ömer Duran, Neşe Ömür and Sibel Koparal,
*Generalized Degenerate Harmonic Numbers and Their Applications with Riordan Arrays*,
INTEGERS 24 (2024), Article A41, via formal power series substitution and the differential
equation for the degenerate logarithmic series.
-/

namespace MetaMathlibExt

@[expose] public section

namespace DegenerateHarmonicRiordanClosed

open PowerSeries

private noncomputable abbrev logSeries (lam α : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (degenerateHarmonicTerm lam α)

private noncomputable abbrev geomSeries : PowerSeries ℝ :=
  PowerSeries.mk fun _ => (1 : ℝ)

private lemma constantCoeff_logSeries (lam α : ℝ) :
    constantCoeff (logSeries lam α) = 0 := by
  simp [logSeries, degenerateHarmonicTerm_zero]

private lemma constantCoeff_neg_logSeries (lam α : ℝ) :
    constantCoeff (-logSeries lam α) = 0 := by
  simp [logSeries, degenerateHarmonicTerm_zero]

private lemma coeff_mul_geomSeries (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (f * geomSeries) = ∑ k ∈ Finset.range (n + 1), coeff k f := by
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, geomSeries]

private lemma geomSeries_mul_one_sub_X : geomSeries * (1 - X) = 1 := by
  ext n
  cases n with
  | zero =>
    simp [mul_sub, geomSeries]
  | succ n =>
    rw [mul_sub, mul_one, mul_comm geomSeries X, map_sub, coeff_succ_X_mul]
    simp [geomSeries]

private lemma one_add_X_mul_geomSeries : 1 + X * geomSeries = geomSeries := by
  have h := geomSeries_mul_one_sub_X
  rw [mul_sub, mul_one, mul_comm geomSeries X] at h
  linear_combination -h

private lemma coeff_X_pow_mul_of_le (k m : ℕ) (hkm : k ≤ m) (f : PowerSeries ℝ) :
    coeff m (X ^ k * f) = coeff (m - k) f := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ', mul_assoc, coeff_succ_X_mul, ih m' (by omega), Nat.succ_sub_succ]

private lemma sum_Icc_one_eq_sum_range_of_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [hf0]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_range_succ, ih]

private lemma hockey_stick (r k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (j + r).choose r = (k + (r + 1)).choose (r + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + (r + 1) = (k + (r + 1)) + 1 by omega,
      Nat.choose_succ_succ', show k + (r + 1) = k + 1 + r by omega, add_comm]

private lemma coeff_geomSeries_pow (r k : ℕ) :
    coeff k (geomSeries ^ (r + 1)) = ((k + r).choose r : ℝ) := by
  induction r generalizing k with
  | zero => simp [geomSeries]
  | succ r ih =>
    rw [pow_succ, coeff_mul_geomSeries]
    simp_rw [ih]
    exact_mod_cast hockey_stick r k

private lemma generalizedDegenerateHyperharmonic_zero (lam α : ℝ) (r : ℕ) :
    generalizedDegenerateHyperharmonic lam α r 0 = 0 := by
  cases r with
  | zero => exact degenerateHarmonicTerm_zero lam α
  | succ r => exact generalizedDegenerateHyperharmonic_succ_zero lam α r

private lemma generalizedDegenerateHyperharmonic_eq_coeff (lam α : ℝ) (r n : ℕ) :
    generalizedDegenerateHyperharmonic lam α r n =
      coeff n (logSeries lam α * geomSeries ^ r) := by
  induction r generalizing n with
  | zero => simp [generalizedDegenerateHyperharmonic, logSeries]
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_geomSeries]
    simp_rw [← ih]
    rw [generalizedDegenerateHyperharmonic]
    exact sum_Icc_one_eq_sum_range_of_zero
      (generalizedDegenerateHyperharmonic_zero lam α r) n

private lemma coeff_logSeries_mul_geomSeries (lam α : ℝ) (n : ℕ) :
    coeff n (logSeries lam α * geomSeries) = generalizedDegenerateHarmonic lam α n := by
  rw [← pow_one geomSeries, ← generalizedDegenerateHyperharmonic_eq_coeff,
    generalizedDegenerateHyperharmonic_one]

private lemma degenerateHarmonicRank_eq_coeff (lam α : ℝ) (n r : ℕ) :
    degenerateHarmonicRank lam α n r =
      coeff n (logSeries lam α ^ (r + 1) * geomSeries) :=
  (coeff_mul_geomSeries _ _).symm

private lemma coeff_subst_eq_sum_range {b : PowerSeries ℝ} (hb0 : constantCoeff b = 0)
    (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (subst b f) = ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (b ^ d) := by
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero' hb0
  rw [coeff_subst' hb, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    push Not at h
    have hzero : coeff n (b ^ d) = 0 :=
      nat_le_order_iff.mp (le_order_pow_of_constantCoeff_eq_zero d hb0) n (by omega)
    exact hd (by simp [hzero])

private lemma coeff_pow_neg_logSeries (lam α : ℝ) (d n : ℕ) :
    coeff n ((-logSeries lam α) ^ d) = (-1 : ℝ) ^ d * coeff n (logSeries lam α ^ d) := by
  rw [neg_eq_neg_one_mul, mul_pow, show (-1 : PowerSeries ℝ) ^ d = C ((-1 : ℝ) ^ d) by simp,
    coeff_C_mul]

private lemma coeff_subst_neg_logSeries (lam α : ℝ) (f : PowerSeries ℝ) (m N : ℕ)
    (hm : m ≤ N) :
    coeff m (subst (-logSeries lam α) f) =
      ∑ d ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ d * coeff d f * coeff m (logSeries lam α ^ d) := by
  rw [coeff_subst_eq_sum_range (constantCoeff_neg_logSeries lam α) f m]
  simp_rw [coeff_pow_neg_logSeries, ← mul_assoc, mul_comm (coeff _ f) ((-1 : ℝ) ^ _)]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_
  have hgt : m < d := by simp only [Finset.mem_range] at hd; omega
  have hzero : coeff m (logSeries lam α ^ d) = 0 :=
    nat_le_order_iff.mp
      (le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_logSeries lam α)) m hgt
  simp [hzero]

private lemma coeff_geomSeries_mul_subst_neg_logSeries_sub (lam α : ℝ)
    (f : PowerSeries ℝ) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (geomSeries * (subst (-logSeries lam α) f - C (constantCoeff f))) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k * coeff k f * degenerateHarmonicRank lam α n (k - 1) := by
  rw [mul_comm, coeff_mul_geomSeries]
  have hterm (m : ℕ) (hm : m ∈ Finset.range (n + 1)) :
      coeff m (subst (-logSeries lam α) f - C (constantCoeff f)) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ k * coeff k f * coeff m (logSeries lam α ^ k) := by
    rw [map_sub, coeff_subst_neg_logSeries lam α f m n (Finset.mem_range_succ_iff.mp hm),
      Finset.sum_range_eq_add_Ico _ (by omega : 0 < n + 1)]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := rfl
    rw [hIco]
    cases m with
    | zero =>
      simp [coeff_zero_eq_constantCoeff]
    | succ m =>
      simp [coeff_one]
  calc
    _ = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ k * coeff k f * coeff m (logSeries lam α ^ k) :=
      Finset.sum_congr rfl hterm
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * coeff k f * coeff m (logSeries lam α ^ k) :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← Finset.mul_sum, degenerateHarmonicRank, show k - 1 + 1 = k by omega]

private lemma logSeries_derivative {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    (C α - X) * derivative (logSeries lam α) = 1 - C lam * logSeries lam α := by
  ext n
  rw [sub_mul, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_derivative]
  cases n with
  | zero =>
    simp [logSeries, coeff_zero_X_mul, degenerateHarmonicTerm_zero,
      degenerateHarmonicTerm_one hlam.ne', hα.ne']
  | succ n =>
    have h := Ring.choose_smul_choose lam (n := n + 1 + 1) (k := n + 1) (Nat.le_succ _)
    simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_succ] at h
    rw [coeff_succ_X_mul, coeff_derivative]
    simp only [logSeries, coeff_mk, degenerateHarmonicTerm, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel, coeff_one, Nat.cast_succ, zero_sub]
    rw [pow_succ (-1 : ℝ), pow_succ α (n + 1)]
    field_simp
    linear_combination -h

private noncomputable abbrev expWeight (lam : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * generalizedFallingFactorial 1 lam (k + 1) / (k + 1).factorial

private lemma expWeight_succ (lam : ℝ) (k : ℕ) :
    (↑(k + 1 + 1) : ℝ) * expWeight lam (k + 1) =
      ((k + 1 : ℝ) * lam - 1) * expWeight lam k := by
  unfold expWeight
  rw [generalizedFallingFactorial]
  simp only [Nat.factorial_succ (k + 1), pow_succ (-1 : ℝ) k, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

private lemma weighted_derivative {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (k : ℕ) :
    (C α - X) * derivative (C (expWeight lam k) * logSeries lam α ^ (k + 1)) +
        C (expWeight lam k) * logSeries lam α ^ (k + 1) =
      C ((k + 1 : ℝ) * expWeight lam k) * logSeries lam α ^ k -
        C ((↑(k + 1 + 1) : ℝ) * expWeight lam (k + 1)) * logSeries lam α ^ (k + 1) := by
  rw [expWeight_succ, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
    derivative_pow, Nat.add_sub_cancel, pow_succ (logSeries lam α) k]
  simp only [map_sub, map_mul, map_one, map_add, map_natCast, Nat.cast_succ]
  linear_combination
    C (expWeight lam k) * ((k : PowerSeries ℝ) + 1) * logSeries lam α ^ k *
      logSeries_derivative hlam hα

private lemma coeff_X_derivative (f : PowerSeries ℝ) (m : ℕ) :
    coeff m (X * derivative f) = m * coeff m f := by
  cases m with
  | zero => simp [coeff_zero_X_mul]
  | succ m => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma subst_neg_logSeries_degenerateExpSeries {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) :
    subst (-logSeries lam α) (degenerateExpSeries lam) = 1 - C α⁻¹ * X := by
  ext n
  cases n with
  | zero =>
    rw [coeff_subst_neg_logSeries lam α (degenerateExpSeries lam) 0 0 le_rfl]
    simp [degenerateExpSeries, generalizedFallingFactorial]
  | succ n =>
    let P : PowerSeries ℝ :=
      ∑ k ∈ Finset.range (n + 1), C (expWeight lam k) * logSeries lam α ^ (k + 1)
    let boundary (k : ℕ) := C (↑(k + 1) * expWeight lam k) * logSeries lam α ^ k
    have telescope : (C α - X) * derivative P + P = 1 - boundary (n + 1) := by
      calc
        _ = ∑ k ∈ Finset.range (n + 1), (boundary k - boundary (k + 1)) := by
          simp only [P, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simpa only [boundary, Nat.cast_succ] using weighted_derivative hlam hα k
        _ = _ := by
          rw [Finset.sum_range_sub']
          simp [boundary, expWeight, generalizedFallingFactorial]
    let R := P - C α⁻¹ * X
    have equation : (C α - X) * derivative R + R = -boundary (n + 1) := by
      dsimp only [R]
      rw [map_sub, derivative_C_mul_X, mul_sub, sub_mul (C α) X (C α⁻¹), ← map_mul,
        mul_inv_cancel₀ hα.ne', map_one]
      linear_combination telescope
    have vanish (m : ℕ) (hm : m ≤ n + 1) : coeff m R = 0 := by
      induction m with
      | zero =>
        simp [R, P, coeff_zero_eq_constantCoeff, degenerateHarmonicTerm_zero]
      | succ m ih =>
        have hpow := nat_le_order_iff.mp
          (le_order_pow_of_constantCoeff_eq_zero (n + 1) (constantCoeff_logSeries lam α))
          m (by omega)
        have hb : coeff m (boundary (n + 1)) = 0 := by
          simp only [boundary, coeff_C_mul, hpow, mul_zero]
        have h := congrArg (coeff m) equation
        simpa [hb, sub_mul, coeff_C_mul, coeff_derivative, coeff_X_derivative,
          ih (by omega), hα.ne', show (m : ℝ) + 1 ≠ 0 by positivity] using h
    have hP : coeff (n + 1) P = coeff (n + 1) (C α⁻¹ * X) :=
      sub_eq_zero.mp (by simpa only [R, map_sub] using vanish (n + 1) le_rfl)
    rw [coeff_subst_neg_logSeries lam α (degenerateExpSeries lam) (n + 1) (n + 1) le_rfl,
      Finset.sum_range_succ']
    have hzero0 : coeff (n + 1) (logSeries lam α ^ 0) = 0 := by simp [coeff_one]
    simp only [hzero0, mul_zero, add_zero, degenerateExpSeries, coeff_mk]
    have hneg :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (k + 1) * (generalizedFallingFactorial 1 lam (k + 1) / (k + 1).factorial) *
              coeff (n + 1) (logSeries lam α ^ (k + 1)) =
          -coeff (n + 1) P := by
      simp only [P, map_sum, coeff_C_mul, expWeight, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      ring
    rw [hneg, hP, map_sub, coeff_one]
    simp

private lemma isUnit_of_constantCoeff_ne_zero {f : PowerSeries ℝ}
    (hf : constantCoeff f ≠ 0) : IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)

private lemma mul_inv_cancel_of_constantCoeff_ne_zero {f : PowerSeries ℝ}
    (hf : constantCoeff f ≠ 0) : f * f⁻¹ = 1 := by
  have hu := isUnit_of_constantCoeff_ne_zero hf
  exact PowerSeries.mul_inv_cancel f (isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hu))

private lemma subst_mul_apply {a : PowerSeries ℝ} (ha : HasSubst a) (f g : PowerSeries ℝ) :
    subst a (f * g) = subst a f * subst a g :=
  PowerSeries.subst_mul ha f g

private lemma subst_sub_apply {a : PowerSeries ℝ} (ha : HasSubst a) (f g : PowerSeries ℝ) :
    subst a (f - g) = subst a f - subst a g :=
  PowerSeries.subst_sub ha f g

private lemma subst_add_apply {a : PowerSeries ℝ} (ha : HasSubst a) (f g : PowerSeries ℝ) :
    subst a (f + g) = subst a f + subst a g :=
  PowerSeries.subst_add ha f g

private lemma subst_pow_apply {a : PowerSeries ℝ} (ha : HasSubst a) (f : PowerSeries ℝ)
    (k : ℕ) :
    subst a (f ^ k) = subst a f ^ k :=
  PowerSeries.subst_pow ha f k

private lemma subst_one_apply {a : PowerSeries ℝ} : subst a (1 : PowerSeries ℝ) = 1 := by
  simpa using PowerSeries.subst_C (a := a) (1 : ℝ)

private lemma geom_sum_powerSeries (u : PowerSeries ℝ) (n : ℕ) :
    (1 - u) * ∑ k ∈ Finset.range (n + 1), u ^ k = 1 - u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

end DegenerateHarmonicRiordanClosed

open PowerSeries DegenerateHarmonicRiordanClosed in
/-- **Alternating and binomial sums of degenerate hyperharmonic numbers.** Let $\lambda > 0$ and
$\alpha > 0$ be real numbers and let $n$ be a natural number. Write $H_{m,\lambda}(\alpha)$ for the
generalized degenerate harmonic numbers, $H^s_{m,\lambda}(\alpha)$ for the generalized degenerate
hyperharmonic numbers of order $s$, and $D_{n,\lambda}$ for the degenerate Daehee numbers. Then
$$
\sum_{k=0}^{n} (-1)^k H^{k+1}_{n-k+1,\lambda}(\alpha) =
\frac{(-1)^n D_{n,\lambda}}{\alpha^{n+1}\, n!},
$$
and for every natural number $r$,
$$
\sum_{k=0}^{n} \binom{k+r}{r} H_{n-k+1,\lambda}(\alpha) = H^{r+2}_{n+1,\lambda}(\alpha).
$$

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 1
(`integers-2024-A41-thm-1`). -/
public theorem degenerateHyperharmonic_alternating_and_binomial_sums {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * generalizedDegenerateHyperharmonic lam α (k + 1) (n - k + 1) =
      (-1) ^ n * degenerateDaehee lam n / (α ^ (n + 1) * n.factorial) ∧
    ∀ r : ℕ, ∑ k ∈ Finset.range (n + 1),
        ((k + r).choose r : ℝ) * generalizedDegenerateHarmonic lam α (n - k + 1) =
      generalizedDegenerateHyperharmonic lam α (r + 2) (n + 1) := by
  constructor
  · have hgeom := geom_sum_powerSeries (-(X * geomSeries)) n
    rw [sub_neg_eq_add, one_add_X_mul_geomSeries] at hgeom
    have hmul :
        logSeries lam α * (geomSeries * ∑ k ∈ Finset.range (n + 1), (-(X * geomSeries)) ^ k) =
          logSeries lam α - logSeries lam α * (-(X * geomSeries)) ^ (n + 1) := by
      rw [hgeom, mul_sub, mul_one]
    have hcoeff := congrArg (coeff (n + 1)) hmul
    rw [← mul_assoc, Finset.mul_sum, map_sum, map_sub] at hcoeff
    have hlhs :
        ∑ k ∈ Finset.range (n + 1),
            coeff (n + 1) (logSeries lam α * geomSeries * (-(X * geomSeries)) ^ k) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * generalizedDegenerateHyperharmonic lam α (k + 1) (n - k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      have hpow :
          logSeries lam α * geomSeries * (-(X * geomSeries)) ^ k =
            C ((-1 : ℝ) ^ k) * (X ^ k * (logSeries lam α * geomSeries ^ (k + 1))) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow,
          show (-1 : PowerSeries ℝ) ^ k = C ((-1 : ℝ) ^ k) by simp, pow_succ]
        ring
      rw [hpow, coeff_C_mul, coeff_X_pow_mul_of_le k (n + 1) (by omega),
        show n + 1 - k = n - k + 1 by omega, generalizedDegenerateHyperharmonic_eq_coeff]
    have htail : coeff (n + 1) (logSeries lam α * (-(X * geomSeries)) ^ (n + 1)) = 0 := by
      have hpow :
          logSeries lam α * (-(X * geomSeries)) ^ (n + 1) =
            C ((-1 : ℝ) ^ (n + 1)) * (X ^ (n + 1) * (logSeries lam α * geomSeries ^ (n + 1))) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow,
          show (-1 : PowerSeries ℝ) ^ (n + 1) = C ((-1 : ℝ) ^ (n + 1)) by simp]
        ring
      rw [hpow, coeff_C_mul, coeff_X_pow_mul_of_le (n + 1) (n + 1) le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff, map_mul, constantCoeff_logSeries, zero_mul, mul_zero]
    rw [hlhs, htail, sub_zero] at hcoeff
    rw [hcoeff]
    simp only [logSeries, coeff_mk, degenerateHarmonicTerm, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel, degenerateDaehee]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hαp : α ^ (n + 1) ≠ 0 := pow_ne_zero _ hα.ne'
    field_simp [hlam.ne', hαp, hfac]
  · intro r
    rw [generalizedDegenerateHyperharmonic_eq_coeff]
    have hprod :
        logSeries lam α * geomSeries ^ (r + 2) =
          geomSeries ^ (r + 1) * (logSeries lam α * geomSeries) := by
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
      ring
    rw [hprod, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    conv_rhs => rw [Finset.sum_range_succ]
    have hlast : coeff (n + 1 - (n + 1)) (logSeries lam α * geomSeries) = 0 := by
      rw [Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_logSeries, zero_mul]
    rw [hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    rw [coeff_geomSeries_pow, show n + 1 - k = n - k + 1 by omega,
      coeff_logSeries_mul_geomSeries]

open PowerSeries DegenerateHarmonicRiordanClosed in
/-- **Alternating degenerate exponential sum of degenerate harmonic numbers of rank.** Let
$\lambda > 0$ and $\alpha > 0$ be real and let $n$ be a natural number. Write
$(1)_{k,\lambda} = 1 \cdot (1 - \lambda) \cdots (1 - (k-1)\lambda)$ for the generalized falling
factorial (so $(1)_{0,\lambda} = 1$), $H_\lambda(m, r, \alpha)$ for the generalized degenerate
harmonic numbers of rank $r$, and $H_{m,\lambda}(\alpha)$ for the generalized degenerate harmonic
numbers. Then
$$\sum_{k=0}^{n} (-1)^k \frac{(1)_{k,\lambda}}{k!} H_\lambda(n+1, k, \alpha) =
H_{n+1,\lambda}(\alpha) - \frac{H_{n,\lambda}(\alpha)}{\alpha}.$$

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 3
(`integers-2024-A41-thm-3`). -/
public theorem degenerateHarmonicRank_exp_weighted_sum {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * generalizedFallingFactorial 1 lam k / k.factorial *
          degenerateHarmonicRank lam α (n + 1) k =
      generalizedDegenerateHarmonic lam α (n + 1) -
        generalizedDegenerateHarmonic lam α n / α := by
  have hsub := subst_neg_logSeries_degenerateExpSeries hlam hα
  have hcalc :
      coeff (n + 1)
          ((logSeries lam α * geomSeries) * subst (-logSeries lam α) (degenerateExpSeries lam)) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * generalizedFallingFactorial 1 lam k / k.factorial *
            degenerateHarmonicRank lam α (n + 1) k := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    rw [Finset.sum_range_succ']
    have h0 : coeff 0 (logSeries lam α * geomSeries) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_logSeries, zero_mul]
    rw [h0, zero_mul, add_zero]
    have hinner (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
        coeff (i + 1) (logSeries lam α * geomSeries) *
            coeff (n + 1 - (i + 1)) (subst (-logSeries lam α) (degenerateExpSeries lam)) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * generalizedFallingFactorial 1 lam k / k.factorial *
              (coeff (i + 1) (logSeries lam α * geomSeries) *
                coeff (n + 1 - (i + 1)) (logSeries lam α ^ k)) := by
      rw [coeff_subst_neg_logSeries lam α (degenerateExpSeries lam) (n + 1 - (i + 1)) n (by omega),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [degenerateExpSeries, coeff_mk]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [degenerateHarmonicRank_eq_coeff,
      show logSeries lam α ^ (k + 1) * geomSeries =
        (logSeries lam α * geomSeries) * logSeries lam α ^ k by rw [pow_succ]; ring,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    conv_rhs => rw [Finset.sum_range_succ']
    rw [h0, zero_mul, add_zero]
  rw [← hcalc, hsub, mul_sub, mul_one, map_sub,
    show logSeries lam α * geomSeries * (C α⁻¹ * X) =
      C α⁻¹ * (X * (logSeries lam α * geomSeries)) by ring,
    coeff_C_mul, coeff_succ_X_mul, coeff_logSeries_mul_geomSeries, coeff_logSeries_mul_geomSeries,
    div_eq_inv_mul]

open PowerSeries DegenerateHarmonicRiordanClosed in
/-- **A binomial sum equal to a degenerate hyperharmonic number.** Let $\lambda > 0$ and
$\alpha > 0$ be real numbers and let $r \le n$ be natural numbers. Write
$\binom{\lambda}{j} = \lambda(\lambda - 1)\cdots(\lambda - j + 1)/j!$ and $H^s_{m,\lambda}(\alpha)$
for the generalized degenerate hyperharmonic numbers of order $s$. Then
$$
\sum_{k=r}^{n} (-1)^{n-k} \frac{\binom{\lambda}{n-k+1}}{\lambda\, \alpha^{n-k+1}} \binom{k}{r} =
H^{r+1}_{n-r+1,\lambda}(\alpha).
$$

The hypothesis $r \le n$ makes the summation range $r \le k \le n$ nonempty, as in the paper.

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 6
(`integers-2024-A41-thm-6`). -/
public theorem degenerateHyperharmonic_eq_binomial_sum {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) {n r : ℕ} (hrn : r ≤ n) :
    ∑ k ∈ Finset.Icc r n,
        (-1 : ℝ) ^ (n - k) * Ring.choose lam (n - k + 1) / (lam * α ^ (n - k + 1)) *
          (k.choose r : ℝ) =
      generalizedDegenerateHyperharmonic lam α (r + 1) (n - r + 1) := by
  have _ := hlam
  have _ := hα
  rw [generalizedDegenerateHyperharmonic_eq_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  rw [Finset.sum_range_succ']
  have h0 : coeff 0 (logSeries lam α) = 0 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_logSeries]
  rw [h0, zero_mul, add_zero]
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    have hk₁' := Finset.mem_Icc.mp hk₁
    have hk₂' := Finset.mem_Icc.mp hk₂
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [coeff_geomSeries_pow, show n - r + 1 - (n - k + 1) + r = k by omega]
    simp [logSeries, degenerateHarmonicTerm]

open PowerSeries DegenerateHarmonicRiordanClosed in
/-- **Degenerate harmonic numbers of rank and degenerate Stirling numbers of the first kind.** Let
$\lambda > 0$ and $\alpha > 0$ be real and let $n \ge 1$ be a natural number. Write
$(1)_{k,\lambda} = 1 \cdot (1 - \lambda) \cdots (1 - (k-1)\lambda)$ for the generalized falling
factorial, $H_\lambda(m, r, \alpha)$ for the generalized degenerate harmonic numbers of rank $r$,
and $S_{1,\lambda}(k, i)$ for the degenerate Stirling numbers of the first kind. Then
$$\sum_{k=1}^{n} \frac{(1)_{k,\lambda}}{k!} H_\lambda(n, k-1, \alpha) =
\sum_{k=1}^{n} \sum_{i=1}^{k} \frac{(-1)^{k+i} (1)_{i,\lambda} S_{1,\lambda}(k, i)}{\alpha^k k!}.$$

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 7
(`integers-2024-A41-thm-7`). -/
public theorem degenerateHarmonicRank_exp_sum_eq_stirlingFirst {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        generalizedFallingFactorial 1 lam k / k.factorial *
          degenerateHarmonicRank lam α n (k - 1) =
      ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 lam i *
          degenerateStirlingFirst lam k i / (α ^ k * k.factorial) := by
  have _ := hlam
  have _ := hn
  let log1 : PowerSeries ℝ := PowerSeries.mk fun m => if m = 0 then 0 else Ring.choose lam m / lam
  have hnegpow (k : ℕ) : (-α⁻¹) ^ k = (-1 : ℝ) ^ k / α ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow, inv_pow, ← div_eq_mul_inv]
  have hres : logSeries lam α = -PowerSeries.rescale (-α⁻¹) log1 := by
    ext m
    cases m with
    | zero =>
      rw [map_neg, coeff_rescale]
      simp [logSeries, log1, degenerateHarmonicTerm_zero]
    | succ m =>
      simp only [logSeries, log1, map_neg, coeff_rescale, coeff_mk, degenerateHarmonicTerm,
        Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hnegpow, pow_succ (-1 : ℝ) m]
      field_simp [pow_ne_zero (m + 1) hα.ne']
  have hpow (i k : ℕ) :
      coeff k (logSeries lam α ^ i) = (-1 : ℝ) ^ (k + i) / α ^ k * coeff k (log1 ^ i) := by
    rw [hres, neg_eq_neg_one_mul, mul_pow, ← map_pow,
      show (-1 : PowerSeries ℝ) ^ i = C ((-1 : ℝ) ^ i) by simp, coeff_C_mul, coeff_rescale,
      hnegpow, pow_add]
    field_simp [pow_ne_zero k hα.ne']
  have hterm (k i : ℕ) (hk : 1 ≤ k) :
      (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 lam i *
          degenerateStirlingFirst lam k i / (α ^ k * k.factorial) =
        generalizedFallingFactorial 1 lam i / i.factorial *
          coeff k (logSeries lam α ^ i) := by
    rw [hpow]
    simp only [degenerateStirlingFirst, log1]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hαk : α ^ k ≠ 0 := pow_ne_zero k hα.ne'
    have _ := hk
    field_simp [hkf, hif, hαk]
  calc
    _ = ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (n + 1),
          generalizedFallingFactorial 1 lam i / i.factorial *
            coeff k (logSeries lam α ^ i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [degenerateHarmonicRank, show i - 1 + 1 = i by omega, Finset.mul_sum]
    _ = ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          generalizedFallingFactorial 1 lam i / i.factorial *
            coeff k (logSeries lam α ^ i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      refine (sum_Icc_one_eq_sum_range_of_zero ?_ n).symm
      rw [coeff_zero_eq_constantCoeff, map_pow, constantCoeff_logSeries,
        zero_pow (by omega), mul_zero]
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
          generalizedFallingFactorial 1 lam i / i.factorial *
            coeff k (logSeries lam α ^ i) := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 k,
          generalizedFallingFactorial 1 lam i / i.factorial *
            coeff k (logSeries lam α ^ i) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hkn) fun i hi hik => ?_).symm
      have hgt : k < i := by
        simp only [Finset.mem_Icc] at hi hik
        omega
      have hzero : coeff k (logSeries lam α ^ i) = 0 :=
        nat_le_order_iff.mp
          (le_order_pow_of_constantCoeff_eq_zero i (constantCoeff_logSeries lam α)) k hgt
      simp [hzero]
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      refine Finset.sum_congr rfl fun i _ => (hterm k i hk1).symm

open PowerSeries DegenerateHarmonicRiordanClosed in
/-- **Degenerate Bernoulli and Euler sums of higher-rank degenerate harmonic numbers.** Let
$\lambda > 0$ and $\alpha > 0$ be real and let $n \ge 1$ be an integer. Write $\beta_{k,\lambda}$
and $\varepsilon_{k,\lambda}$ for the degenerate Bernoulli and Euler numbers,
$H_{m,\lambda}(\alpha)$ for the generalized degenerate harmonic numbers, and
$H_\lambda(m, r, \alpha)$ for the generalized degenerate harmonic numbers of rank $r$. Then
$\sum_{k=1}^{n} (-1)^k \beta_{k,\lambda} H_\lambda(n, k - 1, \alpha) / k! =
\alpha H_{n+1,\lambda}(\alpha) - 1$, and if moreover $\alpha \ne 1/2$, then
$\sum_{k=1}^{n} (-1)^{k+1} \varepsilon_{k,\lambda} H_\lambda(n, k - 1, \alpha) / k! =
((2\alpha)^{-n} - 1) / (2\alpha - 1)$.

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 8
(`integers-2024-A41-thm-8`). -/
public theorem degenerateHarmonicRank_bernoulli_euler_sums {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k * degenerateBernoulli lam k * degenerateHarmonicRank lam α n (k - 1) /
          k.factorial =
      α * generalizedDegenerateHarmonic lam α (n + 1) - 1 ∧
    (α ≠ 1 / 2 →
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k + 1) * degenerateEuler lam k / k.factorial *
            degenerateHarmonicRank lam α n (k - 1) =
        (((2 * α) ^ n)⁻¹ - 1) / (2 * α - 1)) := by
  have ha : HasSubst (-logSeries lam α) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_neg_logSeries lam α)
  have hexp := subst_neg_logSeries_degenerateExpSeries hlam hα
  constructor
  · let B0 : PowerSeries ℝ :=
      PowerSeries.mk fun m => generalizedFallingFactorial 1 lam (m + 1) / (m + 1).factorial
    have hB0_c : constantCoeff B0 = 1 := by simp [B0, generalizedFallingFactorial]
    have hXB0 : X * B0 = degenerateExpSeries lam - 1 := by
      ext m
      cases m with
      | zero =>
        simp [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_degenerateExpSeries]
      | succ m =>
        simp [B0, degenerateExpSeries, coeff_succ_X_mul, coeff_one]
    have hBinv : B0⁻¹ * (degenerateExpSeries lam - 1) = X := by
      rw [← hXB0, mul_left_comm, mul_comm B0⁻¹ B0,
        mul_inv_cancel_of_constantCoeff_ne_zero (by rw [hB0_c]; norm_num), mul_one]
    have hsubB : subst (-logSeries lam α) B0⁻¹ * (-(C α⁻¹ * X)) = -logSeries lam α := by
      have h := congrArg (subst (-logSeries lam α)) hBinv
      rw [subst_mul_apply ha, subst_sub_apply ha, hexp, subst_one_apply,
        PowerSeries.subst_X ha] at h
      simpa only [sub_sub_cancel_left] using h
    have hXsubB : X * subst (-logSeries lam α) B0⁻¹ = C α * logSeries lam α := by
      have h1 : C α⁻¹ * (X * subst (-logSeries lam α) B0⁻¹) = logSeries lam α := by
        linear_combination -hsubB
      have h2 := congrArg (C α * ·) h1
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα.ne', map_one, one_mul] at h2
      exact h2
    have hBinv_c : constantCoeff B0⁻¹ = 1 := by
      rw [PowerSeries.constantCoeff_inv, hB0_c, inv_one]
    have hXdiff :
        X * (geomSeries * (subst (-logSeries lam α) B0⁻¹ - C (constantCoeff B0⁻¹))) =
          C α * (logSeries lam α * geomSeries) - X * geomSeries := by
      rw [hBinv_c, map_one]
      linear_combination geomSeries * hXsubB
    have hcoeff := congrArg (coeff (n + 1)) hXdiff
    rw [coeff_succ_X_mul, coeff_geomSeries_mul_subst_neg_logSeries_sub lam α B0⁻¹ hn,
      map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_logSeries_mul_geomSeries] at hcoeff
    simp only [geomSeries, coeff_mk] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [degenerateBernoulli, B0]
    field_simp [hkf]
  · intro hα2
    let E : PowerSeries ℝ := C (2 : ℝ) * (degenerateExpSeries lam + 1)⁻¹
    have hE_den : constantCoeff (degenerateExpSeries lam + 1) = 2 := by
      rw [map_add, constantCoeff_degenerateExpSeries, map_one]
      norm_num
    have hE_mul : E * (degenerateExpSeries lam + 1) = C (2 : ℝ) := by
      dsimp only [E]
      rw [mul_assoc, mul_comm (degenerateExpSeries lam + 1)⁻¹,
        mul_inv_cancel_of_constantCoeff_ne_zero (by rw [hE_den]; norm_num), mul_one]
    have hsubE_mul : subst (-logSeries lam α) E * (1 - C (2 * α)⁻¹ * X) = 1 := by
      have h := congrArg (subst (-logSeries lam α)) hE_mul
      rw [subst_mul_apply ha, subst_add_apply ha, hexp, subst_one_apply,
        PowerSeries.subst_C] at h
      change subst (-logSeries lam α) E * (1 - C α⁻¹ * X + 1) = C (2 : ℝ) at h
      have h2 := congrArg (C (2⁻¹ : ℝ) * ·) h
      rw [← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), map_one] at h2
      have hfac : C (2⁻¹ : ℝ) * (1 - C α⁻¹ * X + 1) = 1 - C (2 * α)⁻¹ * X := by
        rw [mul_add, mul_sub, mul_one, ← mul_assoc, ← map_mul,
          show (2⁻¹ : ℝ) * α⁻¹ = (2 * α)⁻¹ by ring, ← add_sub_right_comm, ← map_add]
        norm_num
      rw [mul_left_comm, hfac] at h2
      exact h2
    let R : PowerSeries ℝ := PowerSeries.mk fun k => ((2 * α)⁻¹) ^ k
    have hR_mul : (1 - C (2 * α)⁻¹ * X) * R = 1 := by
      ext m
      cases m with
      | zero => simp [sub_mul, R]
      | succ m =>
        rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
        simp [R, pow_succ']
    have hsubE : subst (-logSeries lam α) E = R := by
      calc
        subst (-logSeries lam α) E = subst (-logSeries lam α) E * ((1 - C (2 * α)⁻¹ * X) * R) := by
          rw [hR_mul, mul_one]
        _ = (subst (-logSeries lam α) E * (1 - C (2 * α)⁻¹ * X)) * R := (mul_assoc _ _ _).symm
        _ = R := by rw [hsubE_mul, one_mul]
    have hE_c : constantCoeff E = 1 := by
      simp [E, PowerSeries.constantCoeff_inv, hE_den]
    have hsum := coeff_geomSeries_mul_subst_neg_logSeries_sub lam α E hn
    rw [hsubE, hE_c, map_one, mul_comm, coeff_mul_geomSeries] at hsum
    have hlhs :
        ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ (k + 1) * degenerateEuler lam k / k.factorial *
              degenerateHarmonicRank lam α n (k - 1) =
          -∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ k * coeff k E * degenerateHarmonicRank lam α n (k - 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [degenerateEuler, E]
      rw [pow_succ]
      field_simp [hkf]
    rw [hlhs, ← hsum]
    have htail :
        ∑ k ∈ Finset.range (n + 1), coeff k (R - 1) =
          ∑ k ∈ Finset.Icc 1 n, ((2 * α)⁻¹) ^ k := by
      rw [← sum_Icc_one_eq_sum_range_of_zero (by simp [R])]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [R, coeff_one, hk0]
    rw [htail]
    have hden : (2 : ℝ) * α - 1 ≠ 0 := by intro h; apply hα2; linarith
    have h2α : (2 : ℝ) * α ≠ 0 := by positivity
    rw [eq_div_iff hden]
    clear hsum hlhs htail hsubE hR_mul hsubE_mul hE_mul hE_c hE_den E R hexp ha hn hlam hα2 hden
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), neg_add, add_mul, ih, pow_succ, inv_pow]
      field_simp [pow_ne_zero n h2α, h2α]
      ring

open PowerSeries DegenerateHarmonicRiordanClosed in
/-- **Degenerate harmonic numbers of rank and degenerate Stirling numbers of the second kind.**
Let $\lambda > 0$ and $\alpha > 0$ be real and let $m$ and $n$ be natural numbers with
$1 \le m \le n$. Write $S_{2,\lambda}(k, m)$ for the degenerate Stirling numbers of the second kind
and $H_\lambda(n, r, \alpha)$ for the generalized degenerate harmonic numbers of rank $r$. Then
$$\sum_{k=m}^{n} \frac{(-1)^k S_{2,\lambda}(k, m) H_\lambda(n, k-1, \alpha)}{k!} =
\frac{(-1)^m}{m! \, \alpha^m}.$$

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 9
(`integers-2024-A41-thm-9`). -/
public theorem degenerateHarmonicRank_stirlingSecond_sum {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n,
        (-1 : ℝ) ^ k * degenerateStirlingSecond lam k m *
          degenerateHarmonicRank lam α n (k - 1) / k.factorial =
      (-1) ^ m / (m.factorial * α ^ m) := by
  have ha : HasSubst (-logSeries lam α) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_neg_logSeries lam α)
  have hexp := subst_neg_logSeries_degenerateExpSeries hlam hα
  let F : PowerSeries ℝ := (degenerateExpSeries lam - 1) ^ m
  have hF0 : constantCoeff F = 0 := by
    simp [F, constantCoeff_degenerateExpSeries, zero_pow (by omega : m ≠ 0)]
  have hsubF : subst (-logSeries lam α) F = C ((-1 : ℝ) ^ m * (α ^ m)⁻¹) * X ^ m := by
    dsimp only [F]
    rw [subst_pow_apply ha, subst_sub_apply ha, hexp, subst_one_apply, sub_sub_cancel_left,
      neg_eq_neg_one_mul, mul_pow, mul_pow, show (-1 : PowerSeries ℝ) ^ m = C ((-1 : ℝ) ^ m) by
        simp,
      ← map_pow, inv_pow, ← mul_assoc, ← map_mul]
  have hsum := coeff_geomSeries_mul_subst_neg_logSeries_sub lam α F (by omega : 1 ≤ n)
  rw [hF0, map_zero, sub_zero, hsubF] at hsum
  have hrhs :
      coeff n (geomSeries * (C ((-1 : ℝ) ^ m * (α ^ m)⁻¹) * X ^ m)) =
        (-1 : ℝ) ^ m * (α ^ m)⁻¹ := by
    rw [show geomSeries * (C ((-1 : ℝ) ^ m * (α ^ m)⁻¹) * X ^ m) =
      C ((-1 : ℝ) ^ m * (α ^ m)⁻¹) * (X ^ m * geomSeries) by ring,
      coeff_C_mul, coeff_X_pow_mul_of_le m n hmn]
    simp [geomSeries]
  rw [hrhs] at hsum
  have hIcc :
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ k * coeff k F * degenerateHarmonicRank lam α n (k - 1) =
        ∑ k ∈ Finset.Icc m n,
          (-1 : ℝ) ^ k * coeff k F * degenerateHarmonicRank lam α n (k - 1) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_left hm) fun k hk hkm => ?_).symm
    have hlt : k < m := by
      simp only [Finset.mem_Icc] at hk hkm
      omega
    have hzero : coeff k F = 0 :=
      nat_le_order_iff.mp
        (le_order_pow_of_constantCoeff_eq_zero m
          (by simp [constantCoeff_degenerateExpSeries])) k hlt
    simp [hzero]
  rw [hIcc] at hsum
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hαm : α ^ m ≠ 0 := pow_ne_zero m hα.ne'
  calc
    _ = (m.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.Icc m n,
          (-1 : ℝ) ^ k * coeff k F * degenerateHarmonicRank lam α n (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [degenerateStirlingSecond, F]
      field_simp [hkf, hmf]
    _ = (m.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ m * (α ^ m)⁻¹) := by rw [← hsum]
    _ = _ := by field_simp [hmf, hαm]

end

end MetaMathlibExt
