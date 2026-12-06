/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Power sums with infinitely many runs of zeros (Erdős Problem 974)

Proves Turán's conjecture / Erdős Problem 974 (Tijdeman 1966 for distinct `zᵢ`, extended without
assuming distinctness by Hu–Tang–Zhang): if `z₀, …, zₙ ∈ ℂ` satisfy `z₀ = 1` and infinitely many
`k ∈ ℕ` start a run of `n` consecutive vanishing power sums `∑ᵢ zᵢ ^ (k + j) = 0` (`0 ≤ j < n`),
then the `zᵢ` lie on the unit circle and form a regular `(n + 1)`-gon (if `n + 1` is odd) or two
distinct regular `((n + 1) / 2)`-gons inscribed in the unit circle (if `n + 1` is even).

## Proof overview

1. **Distinctness and nonvanishing:** Every vanishing run starts at `k ≥ 1` (since
   `s₀ = n + 1 ≠ 0`), and grouping equal nonzero values reduces to a square Vandermonde system
   forcing `n + 1` distinct nonzero values.
2. **Lagrange interpolation and unit-circle rigidity:** For `P(X) = ∏ᵢ (X - zᵢ)`, the Lagrange
   identity `∑ᵢ zᵢ^j / P'(zᵢ) = 0` (`0 ≤ j < n`) and the Vandermonde system on `z₁, …, zₙ` force
   `zᵢ^k = P'(1) / P'(zᵢ)` for every vanishing run `k`. Comparing two distinct runs gives `‖zᵢ‖ = 1`
   and `‖P'(zᵢ)‖ = ‖P'(1)‖` for all `i`.
3. **Angular phase identity:** Ordering `zᵢ = e^{i θᵢ}` with `0 = θ₀ < θ₁ < … < θₙ < 2π`, the
   factorization `e^{iθᵣ} - e^{iθₛ} = 2i sin((θᵣ - θₛ)/2) e^{i(θᵣ + θₛ)/2}` and constant modulus
   `‖P'(zᵢ)‖ = ‖P'(1)‖` yield `P'(e^{iθᵣ}) / P'(1) = (-1)^r e^{i ((n - 1)/2) θᵣ}`.
4. **Newton's identities and self-reciprocity:** Substituting the phase identity into the Lagrange
   vanishing identities forces equal power sums between the even- and odd-indexed roots (for even
   `n + 1`) or between `vᵣ = (-1)^r e^{i θᵣ / 2}` and `-vᵣ` (for odd `n + 1`). By Newton's
   identities the two monic polynomials agree in all positive-degree coefficients, and
   self-reciprocity on the unit circle forces all intermediate coefficients to vanish.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.VanishingPowerSumRuns

open Finset Polynomial Matrix

/-- The configuration in Tijdeman's theorem, a configuration on the unit circle: if `n` is odd, the
values of `z` are exactly the `n`-th roots of unity; if `n` is even, they are the vertices of two
distinct regular `(n / 2)`-gons inscribed in the unit circle, one of them the `(n / 2)`-th roots of
unity and the other the `(n / 2)`-th roots of some `c ≠ 1` with `‖c‖ = 1`. -/
def IsTuranConfiguration {n : ℕ} (z : Fin n → ℂ) : Prop :=
  (Odd n → Set.range z = {ζ : ℂ | ζ ^ n = 1}) ∧
    (Even n → ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 1 ∧
      Set.range z = {ζ : ℂ | ζ ^ (n / 2) = 1} ∪ {ζ : ℂ | ζ ^ (n / 2) = c})

section PolynomialHelpers

/-- The monic polynomial with roots `u : Fin m → ℂ`. -/
private noncomputable def rootPoly {m : ℕ} (u : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i : Fin m, (X - C (u i))

/-- The reciprocal polynomial `∏ i, (1 - u i * X)`. -/
private noncomputable def revRootPoly {m : ℕ} (u : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i : Fin m, (1 - C (u i) * X)

private lemma natDegree_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ i ∈ s, (X - C (f i))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hm1 : (X - C (f a)).Monic := monic_X_sub_C _
      have hm2 : (∏ i ∈ s, (X - C (f i))).Monic :=
        monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
      rw [hm1.natDegree_mul hm2, natDegree_X_sub_C, ih]
      omega

private lemma monic_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ i ∈ s, (X - C (f i))).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private lemma natDegree_prod_one_sub_C_mul_X_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ i ∈ s, (1 - C (f i) * X)).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      calc ((1 - C (f a) * X) * ∏ i ∈ s, (1 - C (f i) * X)).natDegree
          ≤ (1 - C (f a) * X).natDegree + (∏ i ∈ s, (1 - C (f i) * X)).natDegree :=
            natDegree_mul_le
        _ ≤ 1 + s.card := by
            have h1 : (1 - C (f a) * X).natDegree ≤ 1 := by
              refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
              exact (natDegree_C_mul_le _ _).trans (by simp)
            omega
        _ = s.card + 1 := by omega

private lemma coeff_prod_one_sub_mul_X {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ∀ d ≤ s.card,
      (∏ i ∈ s, (1 - C (f i) * X)).coeff d =
        (∏ i ∈ s, (X - C (f i))).coeff (s.card - d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro d hd
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero (by simpa using hd)
      subst hd0
      simp
  | insert a s ha ih =>
      intro d hd
      rw [Finset.card_insert_of_notMem ha] at hd ⊢
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      set A := ∏ i ∈ s, (1 - C (f i) * X)
      set P := ∏ i ∈ s, (X - C (f i))
      have hdegA : A.natDegree ≤ s.card := natDegree_prod_one_sub_C_mul_X_le s f
      have hdegP : P.natDegree = s.card := natDegree_prod_X_sub_C s f
      have hL : ((1 - C (f a) * X) * A).coeff d =
          A.coeff d - f a * (if d = 0 then 0 else A.coeff (d - 1)) := by
        rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
        cases d with
        | zero => simp
        | succ d' => simp [coeff_X_mul]
      have hR : ((X - C (f a)) * P).coeff (s.card + 1 - d) =
          (if s.card + 1 - d = 0 then 0 else P.coeff (s.card - d)) -
            f a * P.coeff (s.card + 1 - d) := by
        rw [sub_mul, coeff_sub, coeff_C_mul]
        cases hsd : s.card + 1 - d with
        | zero => simp
        | succ m =>
            have hm : m = s.card - d := by omega
            simp [coeff_X_mul, hm]
      rw [hL, hR]
      rcases eq_or_ne d 0 with rfl | hd0
      · have hP0 : P.coeff (s.card + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        simp [ih 0 (Nat.zero_le _), hP0]
      · rcases eq_or_lt_of_le hd with rfl | hdlt
        · have hA0 : A.coeff (s.card + 1) = 0 :=
            coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hA0, ih s.card le_rfl]
        · have h1 : s.card + 1 - d ≠ 0 := by omega
          have h2 : s.card + 1 - d = s.card - (d - 1) := by omega
          simp only [hd0, h1, ↓reduceIte]
          rw [ih d (by omega), ih (d - 1) (by omega), h2]

private lemma coeff_zero_revRootPoly {m : ℕ} (u : Fin m → ℂ) :
    (revRootPoly u).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, revRootPoly, eval_prod]
  simp

private lemma coeff_zero_rootPoly {m : ℕ} (u : Fin m → ℂ) :
    (rootPoly u).coeff 0 = ∏ i : Fin m, (-u i) := by
  rw [coeff_zero_eq_eval_zero, rootPoly, eval_prod]
  simp

/-- Newton's identity in polynomial form for `revRootPoly u`. -/
private lemma newton_revRootPoly {m : ℕ} (u : Fin m → ℂ) (d : ℕ) (hd : 1 ≤ d) :
    (d : ℂ) * (revRootPoly u).coeff d =
      -∑ r ∈ Finset.range d,
        (revRootPoly u).coeff (d - 1 - r) * (∑ i : Fin m, u i ^ (r + 1)) := by
  classical
  set A := revRootPoly u
  set Q : Polynomial ℂ := ∑ r ∈ Finset.range d, C (∑ i : Fin m, u i ^ (r + 1)) * X ^ r
  have hid : A * Q + A.derivative =
      -(X ^ d * ∑ i : Fin m, C (u i ^ (d + 1)) *
        ∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X)) := by
    have hderiv : A.derivative =
        ∑ i : Fin m, (-C (u i)) * ∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X) := by
      simp only [A, revRootPoly, Polynomial.derivative_prod_finset]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [derivative_sub, derivative_mul]
      ring
    have hAQ : A * Q =
        ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X)) *
          (C (u i) * (1 - (C (u i) * X) ^ d)) := by
      have hQ : Q = ∑ i : Fin m, C (u i) * ∑ r ∈ Finset.range d, (C (u i) * X) ^ r := by
        simp only [Q, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, pow_succ']
      rw [hQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfac : A = (∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X)) * (1 - C (u i) * X) := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase Finset.univ (fun j => 1 - C (u j) * X) (mem_univ i)).symm
      have hgeom : (1 - C (u i) * X) * ∑ r ∈ Finset.range d, (C (u i) * X) ^ r =
          1 - (C (u i) * X) ^ d := by
        have h := geom_sum_mul (C (u i) * X) d
        linear_combination -h
      calc A * (C (u i) * ∑ r ∈ Finset.range d, (C (u i) * X) ^ r)
          = (∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X)) *
              (C (u i) * ((1 - C (u i) * X) * ∑ r ∈ Finset.range d, (C (u i) * X) ^ r)) := by
            rw [hfac]; ring
        _ = (∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X)) *
              (C (u i) * (1 - (C (u i) * X) ^ d)) := by
            rw [hgeom]
    rw [hAQ, hderiv, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow]
    have hpow : C (u i) * C (u i ^ d) = C (u i ^ (d + 1)) := by
      rw [← map_mul, pow_succ']
    linear_combination -(∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X)) * X ^ d * hpow
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (d - 1)) hid
  have hrhs : (-(X ^ d * ∑ i : Fin m, C (u i ^ (d + 1)) *
      ∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X))).coeff (d - 1) = 0 := by
    rw [coeff_neg, coeff_X_pow_mul']
    simp [show ¬ d ≤ d - 1 by omega]
  rw [hrhs, coeff_add, coeff_derivative] at hcoeff
  have hsub1 : d - 1 + 1 = d := by omega
  rw [hsub1] at hcoeff
  have hmul : (A * Q).coeff (d - 1) =
      ∑ r ∈ Finset.range d, A.coeff (d - 1 - r) * (∑ i : Fin m, u i ^ (r + 1)) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => A.coeff k * Q.coeff l) (d - 1)]
    rw [show (d - 1).succ = d by omega, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrd : r < d := Finset.mem_range.1 hr
    have hQr : Q.coeff r = ∑ i : Fin m, u i ^ (r + 1) := by
      simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.range d) r]
      simp [hrd]
    have hidx : d - 1 - (d - 1 - r) = r := by omega
    rw [hidx, hQr]
  rw [hmul] at hcoeff
  have hcast : ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) := by exact_mod_cast hsub1
  rw [hcast] at hcoeff
  linear_combination hcoeff

/-- If two `m`-tuples have identical power sums for exponents `1, …, m - 1`, then their monic root
polynomials agree in every positive-degree coefficient. -/
private lemma rootPoly_coeff_eq_of_powerSums_eq {m : ℕ} {u v : Fin m → ℂ}
    (hpow : ∀ r : ℕ, 1 ≤ r → r < m → ∑ i, u i ^ r = ∑ i, v i ^ r) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m → (rootPoly u).coeff k = (rootPoly v).coeff k := by
  have hrev : ∀ d : ℕ, d < m → (revRootPoly u).coeff d = (revRootPoly v).coeff d := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
        intro hdm
        rcases eq_or_ne d 0 with rfl | hd0
        · rw [coeff_zero_revRootPoly, coeff_zero_revRootPoly]
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hu := newton_revRootPoly u d hd1
          have hv := newton_revRootPoly v d hd1
          have hsum_eq : (∑ r ∈ Finset.range d,
                (revRootPoly u).coeff (d - 1 - r) * (∑ i : Fin m, u i ^ (r + 1))) =
              ∑ r ∈ Finset.range d,
                (revRootPoly v).coeff (d - 1 - r) * (∑ i : Fin m, v i ^ (r + 1)) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrd : r < d := Finset.mem_range.1 hr
            rw [ih (d - 1 - r) (by omega) (by omega), hpow (r + 1) (by omega) (by omega)]
          have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd0
          exact mul_left_cancel₀ hdC (by rw [hu, hv, hsum_eq])
  intro k hk1 hkm
  have h1 := coeff_prod_one_sub_mul_X Finset.univ u (m - k) (by simp)
  have h2 := coeff_prod_one_sub_mul_X Finset.univ v (m - k) (by simp)
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  have hsub : m - (m - k) = k := by omega
  rw [hsub] at h1 h2
  simp only [rootPoly, ← h1, ← h2]
  exact hrev (m - k) (by omega)

/-- Self-reciprocity of a monic polynomial all of whose roots lie on the unit circle:
`a_k = a_0 * conj(a_{m - k})` for `0 ≤ k ≤ m`. -/
private lemma self_reciprocal_rootPoly {m : ℕ} {u : Fin m → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    {k : ℕ} (hkm : k ≤ m) :
    (rootPoly u).coeff k =
      (rootPoly u).coeff 0 * starRingEnd ℂ ((rootPoly u).coeff (m - k)) := by
  have hfac : rootPoly u =
      C ((rootPoly u).coeff 0) * revRootPoly (fun i => starRingEnd ℂ (u i)) := by
    rw [coeff_zero_rootPoly, rootPoly, revRootPoly, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnorm : u i * starRingEnd ℂ (u i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu i]
      norm_num
    have hmul : C (-u i) * (1 - C (starRingEnd ℂ (u i)) * X) =
        C (-u i) + C (u i * starRingEnd ℂ (u i)) * X := by
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul]
      simp only [neg_mul, map_neg, sub_neg_eq_add]
    rw [hmul, hnorm, map_one, one_mul, add_comm, sub_eq_add_neg, map_neg]
  conv_lhs => rw [hfac]
  rw [coeff_C_mul]
  congr 1
  have hrev := coeff_prod_one_sub_mul_X Finset.univ (fun i => starRingEnd ℂ (u i)) k
    (by simp [hkm])
  simp only [Finset.card_univ, Fintype.card_fin] at hrev
  rw [revRootPoly, hrev]
  have hmap : (rootPoly u).map (starRingEnd ℂ) =
      ∏ i : Fin m, (X - C (starRingEnd ℂ (u i))) := by
    simp [rootPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [← hmap, Polynomial.coeff_map]

/-- If two monic polynomials with roots on the unit circle agree in all positive-degree
coefficients and have distinct constant terms, then both are binomials `X^m + C a₀`. -/
private lemma rootPoly_eq_X_pow_add_C_of_same_pos_coeffs {m : ℕ} {u v : Fin m → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hcoeff : ∀ k : ℕ, 1 ≤ k → k ≤ m → (rootPoly u).coeff k = (rootPoly v).coeff k)
    (h0 : (rootPoly u).coeff 0 ≠ (rootPoly v).coeff 0) :
    rootPoly u = X ^ m + C ((rootPoly u).coeff 0) ∧
      rootPoly v = X ^ m + C ((rootPoly v).coeff 0) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact h0 (by simp [rootPoly])
  have hmid : ∀ k : ℕ, 1 ≤ k → k < m → (rootPoly u).coeff k = 0 := by
    intro k hk1 hkm
    have h1 := self_reciprocal_rootPoly hu (k := m - k) (by omega)
    have h2 := self_reciprocal_rootPoly hv (k := m - k) (by omega)
    have hsub : m - (m - k) = k := by omega
    rw [hsub] at h1 h2
    rw [← hcoeff k hk1 (by omega), ← hcoeff (m - k) (by omega) (by omega)] at h2
    have hdiff : ((rootPoly u).coeff 0 - (rootPoly v).coeff 0) *
        starRingEnd ℂ ((rootPoly u).coeff k) = 0 := by
      linear_combination h2 - h1
    have hconj : starRingEnd ℂ ((rootPoly u).coeff k) = 0 :=
      (mul_eq_zero.1 hdiff).resolve_left (sub_ne_zero.2 h0)
    exact (map_eq_zero (starRingEnd ℂ)).1 hconj
  have hdeg_u : (rootPoly u).natDegree = m := by
    simp [rootPoly]
  have hdeg_v : (rootPoly v).natDegree = m := by
    simp [rootPoly]
  have hmon_u : (rootPoly u).Monic := monic_prod_X_sub_C Finset.univ u
  have hmon_v : (rootPoly v).Monic := monic_prod_X_sub_C Finset.univ v
  constructor <;> ext k
  · rw [coeff_add, coeff_X_pow, coeff_C]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [Ne.symm hm0]
    · rcases lt_trichotomy k m with hlt | rfl | hgt
      · simp [hk0, ne_of_lt hlt, hmid k (Nat.pos_of_ne_zero hk0) hlt]
      · simp only [↓reduceIte, hk0, add_zero]
        have hc := hmon_u.coeff_natDegree
        rw [hdeg_u] at hc
        exact hc
      · have hzero : (rootPoly u).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hk0, ne_of_gt hgt, hzero]
  · rw [coeff_add, coeff_X_pow, coeff_C]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [Ne.symm hm0]
    · rcases lt_trichotomy k m with hlt | rfl | hgt
      · simp [hk0, ne_of_lt hlt, ← hcoeff k (Nat.pos_of_ne_zero hk0) (by omega),
          hmid k (Nat.pos_of_ne_zero hk0) hlt]
      · simp only [↓reduceIte, hk0, add_zero]
        have hc := hmon_v.coeff_natDegree
        rw [hdeg_v] at hc
        exact hc
      · have hzero : (rootPoly v).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hk0, ne_of_gt hgt, hzero]

end PolynomialHelpers

section LagrangeAndRigidity

/-- The derivative of `rootPoly z` at `z i` is `∏ j ≠ i, (z i - z j)`. -/
private lemma deriv_rootPoly_eval {m : ℕ} (z : Fin m → ℂ) (i : Fin m) :
    (rootPoly z).derivative.eval (z i) = ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
  classical
  simp only [rootPoly, Polynomial.derivative_prod_finset, eval_finsetSum,
    derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod,
    eval_sub, eval_X, eval_C]
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, mem_univ i⟩) (sub_self _)
  · intro hi; exact absurd (mem_univ i) hi

/-- **Lagrange vanishing identity:** for `n + 1` distinct points `z₀, …, zₙ ∈ ℂ` and every
`0 ≤ j < n`, `∑ i, z i ^ j / P'(z i) = 0`. -/
private lemma lagrange_sum_inv_deriv {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    {j : ℕ} (hj : j < n) :
    ∑ i : Fin (n + 1), z i ^ j / (rootPoly z).derivative.eval (z i) = 0 := by
  classical
  let L : Polynomial ℂ := ∑ i : Fin (n + 1),
    C (z i ^ j / (rootPoly z).derivative.eval (z i)) *
      ∏ r ∈ Finset.univ.erase i, (X - C (z r))
  have hdegL : L.natDegree ≤ n := by
    refine (natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i _ => ?_
    calc (C (z i ^ j / (rootPoly z).derivative.eval (z i)) *
            ∏ r ∈ Finset.univ.erase i, (X - C (z r))).natDegree
        ≤ (∏ r ∈ Finset.univ.erase i, (X - C (z r))).natDegree := natDegree_C_mul_le _ _
      _ = (Finset.univ.erase i).card := natDegree_prod_X_sub_C _ _
      _ = n := by simp
  have heval : ∀ m : Fin (n + 1), L.eval (z m) = (X ^ j : Polynomial ℂ).eval (z m) := by
    intro m
    have hderiv_ne : (rootPoly z).derivative.eval (z m) ≠ 0 := by
      rw [deriv_rootPoly_eval]
      exact Finset.prod_ne_zero_iff.2 fun r hr =>
        sub_ne_zero.2 fun h => (Finset.mem_erase.1 hr).1 (hz h.symm)
    simp only [L, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_pow]
    rw [Finset.sum_eq_single m]
    · rw [← deriv_rootPoly_eval z m, div_mul_cancel₀ _ hderiv_ne]
    · intro i _ him
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨him.symm, mem_univ m⟩) (sub_self _), mul_zero]
    · intro hm; exact absurd (mem_univ m) hm
  have hL_eq : L = X ^ j := by
    by_contra hne
    have hsub_ne : L - X ^ j ≠ 0 := sub_ne_zero.2 hne
    have hdeg_sub : (L - X ^ j).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le hdegL (by rw [natDegree_X_pow]; omega))
    have hroots : Finset.univ.image z ⊆ (L - X ^ j).roots.toFinset := by
      intro w hw
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hw
      rw [Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot, eval_sub, heval m, sub_self]
    have hcard1 : (Finset.univ.image z).card = n + 1 := by
      rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (L - X ^ j).roots.toFinset.card ≤ (L - X ^ j).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    have hle := Finset.card_le_card hroots
    omega
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff n) hL_eq
  rw [coeff_X_pow, ite_eq_right (by omega : n ≠ j)] at hcoeff
  rw [← hcoeff]
  simp only [L, finsetSum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : (∏ r ∈ Finset.univ.erase i, (X - C (z r))).Monic := monic_prod_X_sub_C _ _
  have hd : (∏ r ∈ Finset.univ.erase i, (X - C (z r))).natDegree = n := by
    rw [natDegree_prod_X_sub_C]; simp
  have hc := hm.coeff_natDegree
  rw [hd] at hc
  rw [hc, mul_one]

/-- One vanishing run of length `n` starting at `k ≥ 1` forces `z₀, …, zₙ` to be pairwise distinct
and nonzero (Hu–Tang–Zhang, Proposition 1). -/
private lemma injective_and_ne_zero_of_run {n : ℕ} {z : Fin (n + 1) → ℂ} (hz0 : z 0 = 1)
    {k : ℕ} (hk : 1 ≤ k) (hrun : ∀ j < n, ∑ i : Fin (n + 1), z i ^ (k + j) = 0) :
    Function.Injective z ∧ ∀ i : Fin (n + 1), z i ≠ 0 := by
  classical
  let W : Finset ℂ := (Finset.univ.image z).erase 0
  have h1W : (1 : ℂ) ∈ W :=
    Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_image.2 ⟨0, mem_univ 0, hz0⟩⟩
  have hcardW_ge : n + 1 ≤ W.card := by
    by_contra hlt
    have hle : W.card ≤ n := by omega
    let e : Fin W.card ≃ W := W.equivFin.symm
    let mult : ℂ → ℕ := fun w => (Finset.univ.filter (fun i : Fin (n + 1) => z i = w)).card
    let vec : Fin W.card → ℂ := fun t => (mult (e t).1 : ℂ) * (e t).1 ^ k
    have hvec : vec ᵥ* vandermonde (fun t : Fin W.card => (e t).1) = 0 := by
      funext j
      simp only [vecMul, dotProduct, vandermonde_apply, Pi.zero_apply, vec]
      have hsum1 : ∑ t : Fin W.card, (mult (e t).1 : ℂ) * (e t).1 ^ k * (e t).1 ^ j.1 =
          ∑ w ∈ W, (mult w : ℂ) * w ^ (k + j.1) := by
        calc ∑ t : Fin W.card, (mult (e t).1 : ℂ) * (e t).1 ^ k * (e t).1 ^ j.1
            = ∑ t : Fin W.card, (mult (e t).1 : ℂ) * (e t).1 ^ (k + j.1) := by
              refine Finset.sum_congr rfl fun t _ => by rw [mul_assoc, ← pow_add]
          _ = ∑ w : W, (mult w.1 : ℂ) * w.1 ^ (k + j.1) :=
              Fintype.sum_equiv e _ (fun w : W => (mult w.1 : ℂ) * w.1 ^ (k + j.1)) fun _ => rfl
          _ = ∑ w ∈ W, (mult w : ℂ) * w ^ (k + j.1) :=
              Finset.sum_coe_sort W (fun w => (mult w : ℂ) * w ^ (k + j.1))
      rw [hsum1]
      have hgroup : ∑ w ∈ W, (mult w : ℂ) * w ^ (k + j.1) =
          ∑ i : Fin (n + 1), z i ^ (k + j.1) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.univ.image z) (g := z) (f := fun i => z i ^ (k + j.1))
          (fun i _ => Finset.mem_image_of_mem z (mem_univ i))
        rw [← hfib]
        have hsplit : ∑ w ∈ Finset.univ.image z, ∑ i ∈ Finset.univ.filter (fun i => z i = w),
            z i ^ (k + j.1) = ∑ w ∈ W, ∑ i ∈ Finset.univ.filter (fun i => z i = w),
            z i ^ (k + j.1) := by
          by_cases h0 : (0 : ℂ) ∈ Finset.univ.image z
          · rw [← Finset.add_sum_erase _ _ h0]
            have hzero : ∑ i ∈ Finset.univ.filter (fun i => z i = 0), z i ^ (k + j.1) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [(Finset.mem_filter.1 hi).2, zero_pow (by omega)]
            rw [hzero, zero_add]
          · simp [W, Finset.erase_eq_of_notMem h0]
        rw [hsplit]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hconst : ∑ i ∈ Finset.univ.filter (fun i => z i = w), z i ^ (k + j.1) =
            ∑ _i ∈ Finset.univ.filter (fun i => z i = w), w ^ (k + j.1) :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hgroup]
      exact hrun j.1 (by omega)
    have he_inj : Function.Injective (fun t : Fin W.card => (e t).1) :=
      Subtype.val_injective.comp e.injective
    have hvec0 : vec = 0 :=
      eq_zero_of_vecMul_eq_zero (det_vandermonde_ne_zero_iff.2 he_inj) hvec
    let t1 : Fin W.card := e.symm ⟨1, h1W⟩
    have ht1 := congrFun hvec0 t1
    simp only [vec, t1, Equiv.apply_symm_apply, one_pow, mul_one, Pi.zero_apply] at ht1
    have hmult1 : 0 < mult 1 :=
      Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨mem_univ 0, hz0⟩⟩
    exact absurd (Nat.cast_eq_zero.1 ht1) (Nat.pos_iff_ne_zero.1 hmult1)
  have hcard_img : (Finset.univ.image z).card ≤ n + 1 :=
    (Finset.card_image_le).trans (by simp)
  have hW_sub : W ⊆ Finset.univ.image z := Finset.erase_subset _ _
  have hW_eq : W = Finset.univ.image z :=
    Finset.eq_of_subset_of_card_le hW_sub (by omega)
  have hinj : Function.Injective z := by
    have hcard_eq : (Finset.univ.image z).card = (Finset.univ : Finset (Fin (n + 1))).card := by
      have h1 : W.card ≤ (Finset.univ.image z).card := Finset.card_le_card hW_sub
      simp; omega
    exact fun a b hab => Finset.card_image_iff.1 hcard_eq (mem_univ a) (mem_univ b) hab
  have hne0 : ∀ i : Fin (n + 1), z i ≠ 0 := by
    intro i hi
    have h0mem : (0 : ℂ) ∈ W := hW_eq ▸ Finset.mem_image.2 ⟨i, mem_univ i, hi⟩
    exact (Finset.mem_erase.1 h0mem).1 rfl
  exact ⟨hinj, hne0⟩

/-- At any vanishing run `k`, `z i ^ k = P'(1) / P'(z i)` for all `i`. -/
private lemma pow_eq_deriv_div_of_run {n : ℕ} {z : Fin (n + 1) → ℂ} (hz0 : z 0 = 1)
    (hz : Function.Injective z) {k : ℕ}
    (hrun : ∀ j < n, ∑ i : Fin (n + 1), z i ^ (k + j) = 0) :
    ∀ i : Fin (n + 1),
      z i ^ k = (rootPoly z).derivative.eval 1 / (rootPoly z).derivative.eval (z i) := by
  have hderiv_ne : ∀ i, (rootPoly z).derivative.eval (z i) ≠ 0 := fun i => by
    rw [deriv_rootPoly_eval]
    exact Finset.prod_ne_zero_iff.2 fun r hr =>
      sub_ne_zero.2 fun h => (Finset.mem_erase.1 hr).1 (hz h.symm)
  let v : Fin (n + 1) → ℂ := fun i =>
    z i ^ k - (rootPoly z).derivative.eval 1 / (rootPoly z).derivative.eval (z i)
  have hv0 : v 0 = 0 := by
    simp only [v, hz0, one_pow, div_self (hz0 ▸ hderiv_ne 0), sub_self]
  let w : Fin n → ℂ := fun t => v t.succ
  have hvec : w ᵥ* vandermonde (fun t : Fin n => z t.succ) = 0 := by
    funext j
    simp only [vecMul, dotProduct, vandermonde_apply, Pi.zero_apply, w]
    have hfull : ∑ i : Fin (n + 1), v i * z i ^ j.1 = 0 := by
      simp only [v, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin (n + 1), z i ^ k * z i ^ j.1 = 0 := by
        simpa [pow_add] using hrun j.1 j.2
      have h2 : ∑ i : Fin (n + 1),
          (rootPoly z).derivative.eval 1 / (rootPoly z).derivative.eval (z i) * z i ^ j.1 = 0 := by
        have hrew : ∀ i : Fin (n + 1),
            (rootPoly z).derivative.eval 1 / (rootPoly z).derivative.eval (z i) * z i ^ j.1 =
              (rootPoly z).derivative.eval 1 * (z i ^ j.1 / (rootPoly z).derivative.eval (z i)) :=
          fun i => by ring
        simp_rw [hrew, ← Finset.mul_sum]
        rw [lagrange_sum_inv_deriv hz j.2, mul_zero]
      rw [h1, h2, sub_zero]
    rw [Fin.sum_univ_succ, hv0, zero_mul, zero_add] at hfull
    exact hfull
  have hw0 : w = 0 :=
    eq_zero_of_vecMul_eq_zero (det_vandermonde_ne_zero_iff.2 (hz.comp (Fin.succ_injective n))) hvec
  intro i
  refine Fin.cases ?_ ?_ i
  · exact sub_eq_zero.1 hv0
  · intro t
    exact sub_eq_zero.1 (congrFun hw0 t)

/-- Elementary trigonometric identity `e^{ia} - e^{ib} = 2i sin((a - b)/2) e^{i(a + b)/2}`. -/
private lemma exp_I_sub_exp_I (a b : ℝ) :
    Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I) =
      2 * Complex.I * ↑(Real.sin ((a - b) / 2)) *
        Complex.exp (↑((a + b) / 2) * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin]
  push_cast
  have h1 : Complex.exp (-((↑a - ↑b) / 2) * Complex.I) *
      Complex.exp ((↑a + ↑b) / 2 * Complex.I) = Complex.exp (↑b * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp ((↑a - ↑b) / 2 * Complex.I) *
      Complex.exp ((↑a + ↑b) / 2 * Complex.I) = Complex.exp (↑a * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h3 : 2 * Complex.I * ((Complex.exp (-((↑a - ↑b) / 2) * Complex.I) -
      Complex.exp ((↑a - ↑b) / 2 * Complex.I)) * Complex.I / 2) *
      Complex.exp ((↑a + ↑b) / 2 * Complex.I) =
      Complex.exp ((↑a - ↑b) / 2 * Complex.I) * Complex.exp ((↑a + ↑b) / 2 * Complex.I) -
      Complex.exp (-((↑a - ↑b) / 2) * Complex.I) * Complex.exp ((↑a + ↑b) / 2 * Complex.I) := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((Complex.exp (-((↑a - ↑b) / 2) * Complex.I) -
      Complex.exp ((↑a - ↑b) / 2 * Complex.I)) * Complex.exp ((↑a + ↑b) / 2 * Complex.I)) * hI
  rw [h3, h1, h2]

/-- **Angular phase identity:** if `0 = θ₀ < θ₁ < … < θₙ < 2π`, `w r = e^{i θᵣ}`, and
`‖P'(w r)‖ = ‖P'(1)‖` for all `r`, then `P'(w r) / P'(1) = (-1)^r e^{i ((n - 1)/2) θᵣ}`. -/
private lemma deriv_div_deriv_one_eq_phase {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ0 : θ 0 = 0) (hθ_lt : ∀ r, θ r < 2 * Real.pi) (hθ_mono : StrictMono θ)
    (hnorm : ∀ r : Fin (n + 1),
      ‖(rootPoly (fun s => Complex.exp (↑(θ s) * Complex.I))).derivative.eval
          (Complex.exp (↑(θ r) * Complex.I))‖ =
      ‖(rootPoly (fun s => Complex.exp (↑(θ s) * Complex.I))).derivative.eval 1‖) :
    ∀ r : Fin (n + 1),
      (rootPoly (fun s => Complex.exp (↑(θ s) * Complex.I))).derivative.eval
          (Complex.exp (↑(θ r) * Complex.I)) /
        (rootPoly (fun s => Complex.exp (↑(θ s) * Complex.I))).derivative.eval 1 =
      (-1 : ℂ) ^ r.1 * Complex.exp (↑(((n : ℝ) - 1) / 2 * θ r) * Complex.I) := by
  classical
  let w : Fin (n + 1) → ℂ := fun s => Complex.exp (↑(θ s) * Complex.I)
  have hw0 : w 0 = 1 := by simp [w, hθ0]
  have hθ_nonneg : ∀ r : Fin (n + 1), 0 ≤ θ r := fun r => by
    rcases eq_or_lt_of_le (Fin.zero_le r) with rfl | hpos
    · simp [hθ0]
    · exact le_of_lt (hθ0 ▸ hθ_mono hpos)
  let R : Fin (n + 1) → ℝ := fun r =>
    ∏ s ∈ Finset.univ.erase r, |Real.sin ((θ r - θ s) / 2)|
  let C0 : ℂ := (2 * Complex.I) ^ n * Complex.exp (↑((∑ s : Fin (n + 1), θ s) / 2) * Complex.I)
  have hfac : ∀ r : Fin (n + 1),
      (rootPoly w).derivative.eval (w r) =
        (-1 : ℂ) ^ (n - r.1) * C0 * Complex.exp (↑(((n : ℝ) - 1) / 2 * θ r) * Complex.I) *
          ↑(R r) := by
    intro r
    rw [deriv_rootPoly_eval]
    have hterm : ∀ s ∈ Finset.univ.erase r,
        w r - w s = (2 * Complex.I) * ((if r < s then (-1 : ℂ) else 1) *
          ↑(|Real.sin ((θ r - θ s) / 2)|)) * Complex.exp (↑((θ r + θ s) / 2) * Complex.I) := by
      intro s hs
      have hsr : s ≠ r := (Finset.mem_erase.1 hs).1
      have hsin : (↑(Real.sin ((θ r - θ s) / 2)) : ℂ) =
          (if r < s then (-1 : ℂ) else 1) * ↑(|Real.sin ((θ r - θ s) / 2)|) := by
        rcases lt_or_gt_of_ne hsr with hlt | hgt
        · simp only [not_lt.2 hlt.le, ↓reduceIte, one_mul]
          have hpos : 0 < (θ r - θ s) / 2 := by linarith [hθ_mono hlt]
          have hltpi : (θ r - θ s) / 2 < Real.pi := by linarith [hθ_lt r, hθ_nonneg s]
          rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hltpi)]
        · simp only [hgt, ↓reduceIte]
          have hpos : 0 < (θ s - θ r) / 2 := by linarith [hθ_mono hgt]
          have hltpi : (θ s - θ r) / 2 < Real.pi := by linarith [hθ_lt s, hθ_nonneg r]
          have hneg : Real.sin ((θ r - θ s) / 2) < 0 := by
            have : Real.sin ((θ r - θ s) / 2) = -Real.sin ((θ s - θ r) / 2) := by
              rw [← Real.sin_neg]; congr 1; ring
            linarith [Real.sin_pos_of_pos_of_lt_pi hpos hltpi]
          rw [abs_of_neg hneg, Complex.ofReal_neg]
          ring
      change Complex.exp (↑(θ r) * Complex.I) - Complex.exp (↑(θ s) * Complex.I) = _
      rw [exp_I_sub_exp_I, hsin]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hsplit_mid : ∏ s ∈ Finset.univ.erase r,
        ((if r < s then (-1 : ℂ) else 1) * ↑(|Real.sin ((θ r - θ s) / 2)|)) =
        (∏ s ∈ Finset.univ.erase r, (if r < s then (-1 : ℂ) else 1)) *
          (∏ s ∈ Finset.univ.erase r, (↑(|Real.sin ((θ r - θ s) / 2)|) : ℂ)) :=
      Finset.prod_mul_distrib
    rw [hsplit_mid]
    have hcard : (Finset.univ.erase r).card = n := by simp
    have h2I : ∏ _s ∈ Finset.univ.erase r, (2 * Complex.I) = (2 * Complex.I) ^ n := by
      rw [Finset.prod_const, hcard]
    have hsign : ∏ s ∈ Finset.univ.erase r, (if r < s then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (n - r.1) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      have hfilt : ((Finset.univ.erase r).filter (fun s => r < s)).card = n - r.1 := by
        rw [← Finset.card_range (n - r.1)]
        refine Finset.card_bij (fun (s : Fin (n + 1)) _ => s.1 - r.1 - 1) ?_ ?_ ?_
        · intro s hs
          have hlt : r < s := (Finset.mem_filter.1 hs).2
          rw [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ h
          have h1 : r < s₁ := (Finset.mem_filter.1 hs₁).2
          have h2 : r < s₂ := (Finset.mem_filter.1 hs₂).2
          exact Fin.ext (by omega)
        · intro k hk
          have hk' : k < n - r.1 := Finset.mem_range.1 hk
          refine ⟨⟨r.1 + 1 + k, by omega⟩, Finset.mem_filter.2
            ⟨Finset.mem_erase.2 ⟨Fin.ne_of_gt (by change r.1 < r.1 + 1 + k; omega), mem_univ _⟩,
              by change r.1 < r.1 + 1 + k; omega⟩, by dsimp; omega⟩
      exact hfilt
    have hR : ∏ s ∈ Finset.univ.erase r, (↑(|Real.sin ((θ r - θ s) / 2)|) : ℂ) = ↑(R r) := by
      simp [R, Complex.ofReal_prod]
    have hexp : ∏ s ∈ Finset.univ.erase r, Complex.exp (↑((θ r + θ s) / 2) * Complex.I) =
        Complex.exp (↑((∑ s : Fin (n + 1), θ s) / 2) * Complex.I) *
          Complex.exp (↑(((n : ℝ) - 1) / 2 * θ r) * Complex.I) := by
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← add_mul, ← Complex.ofReal_add]
      congr 1
      apply congrArg Complex.ofReal
      have hsum_er : ∑ s ∈ Finset.univ.erase r, θ s = (∑ s : Fin (n + 1), θ s) - θ r :=
        eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ θ (mem_univ r))
      have hsum2 : ∑ s ∈ Finset.univ.erase r, (θ r + θ s) / 2 =
          (n : ℝ) / 2 * θ r + ((∑ s : Fin (n + 1), θ s) - θ r) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
        have hdiv : ∑ s ∈ Finset.univ.erase r, θ s / 2 = (∑ s ∈ Finset.univ.erase r, θ s) / 2 := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [hdiv, hsum_er]
        ring
      linarith
    rw [h2I, hsign, hR, hexp]
    simp only [C0]
    ring
  have hR_pos : ∀ r : Fin (n + 1), 0 < R r := fun r => by
    refine Finset.prod_pos fun s hs => abs_pos.2 ?_
    have hsr : s ≠ r := (Finset.mem_erase.1 hs).1
    rcases lt_or_gt_of_ne hsr with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_mono hlt])
        (by linarith [hθ_lt r, hθ_nonneg s])).ne'
    · have hneg : Real.sin ((θ r - θ s) / 2) = -Real.sin ((θ s - θ r) / 2) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hneg]
      exact neg_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_mono hgt])
        (by linarith [hθ_lt s, hθ_nonneg r])).ne'
  have hC0_norm : ‖C0‖ = 2 ^ n := by
    simp only [C0, norm_mul, norm_pow, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hnorm_eq : ∀ r : Fin (n + 1),
      ‖(rootPoly w).derivative.eval (w r)‖ = 2 ^ n * R r := fun r => by
    rw [hfac r, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hC0_norm, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hR_pos r).le]
  have hR_eq : ∀ r : Fin (n + 1), R r = R 0 := fun r => by
    have h1 := hnorm r
    rw [← hw0, hnorm_eq r, hnorm_eq 0] at h1
    exact mul_left_cancel₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne' h1
  have hC0_ne : C0 ≠ 0 := by
    intro h0
    have := hC0_norm
    rw [h0, norm_zero] at this
    exact (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne this
  intro r
  conv_lhs =>
    rw [← hw0, hfac r, hfac 0, hR_eq r, hθ0, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, show n - (0 : Fin (n + 1)).1 = n from Nat.sub_zero n]
  have hR0_ne : (↑(R 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hR_pos 0).ne'
  have hden_ne : (-1 : ℂ) ^ n * C0 * ↑(R 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num)) hC0_ne) hR0_ne
  rw [div_eq_iff hden_ne]
  have h1 : (-1 : ℂ) ^ r.1 * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - r.1) := by
    calc (-1 : ℂ) ^ r.1 * (-1 : ℂ) ^ n
        = (-1 : ℂ) ^ (n - r.1) * (-1 : ℂ) ^ (2 * r.1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ = (-1 : ℂ) ^ (n - r.1) := by rw [pow_mul, neg_one_sq, one_pow, mul_one]
  linear_combination (C0 * Complex.exp (↑(((n : ℝ) - 1) / 2 * θ r) * Complex.I) * ↑(R 0)) * h1.symm

end LagrangeAndRigidity

/-- **Erdős Problem 974 (Tijdeman 1966; Hu–Tang–Zhang):** if `z₀, …, zₙ ∈ ℂ` with `z₀ = 1` have
infinitely many runs of `n` consecutive vanishing power sums `s_k = … = s_{k + n - 1} = 0`, then
`z` forms a Turán configuration on the unit circle. -/
theorem vanishingPowerSumRunsConfiguration_holds :
    ∀ (n : ℕ) (z : Fin (n + 1) → ℂ), z 0 = 1 →
      {k : ℕ | ∀ j < n, ∑ i, z i ^ (k + j) = 0}.Infinite → IsTuranConfiguration z := by
  classical
  intro n z hz0 hinf
  -- Base case `n = 0`: `Fin 1`, `z 0 = 1`.
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    ext ζ
    simp only [Set.mem_range, Set.mem_ofPred_eq, Nat.zero_add, pow_one]
    constructor
    · rintro ⟨i, rfl⟩
      rw [Fin.eq_zero i, hz0]
    · intro hζ
      exact ⟨0, by rw [hz0, hζ]⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Every vanishing run starts at `k ≥ 1` because `s₀ = n + 1 ≠ 0`.
  have hk_pos : ∀ k ∈ {k : ℕ | ∀ j < n, ∑ i, z i ^ (k + j) = 0}, 1 ≤ k := by
    intro k hk
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 := hk 0 hn_pos
    simp only [add_zero, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h0
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero n) h0
  -- Pick two distinct runs `k₁ < k₂`.
  obtain ⟨k₁, hk₁⟩ := hinf.nonempty
  obtain ⟨k₂, hk₂, hk₂_gt⟩ := hinf.exists_gt k₁
  obtain ⟨hz_inj, hz_ne0⟩ := injective_and_ne_zero_of_run hz0 (hk_pos k₁ hk₁) hk₁
  have hpow₁ := pow_eq_deriv_div_of_run hz0 hz_inj hk₁
  have hpow₂ := pow_eq_deriv_div_of_run hz0 hz_inj hk₂
  -- Every `z i` is a root of unity (hence `‖z i‖ = 1`) and `‖P'(z i)‖ = ‖P'(1)‖`.
  have hnorm_z : ∀ i : Fin (n + 1), ‖z i‖ = 1 := by
    intro i
    have heq : z i ^ k₁ = z i ^ k₂ := (hpow₁ i).trans (hpow₂ i).symm
    have hd_pos : 0 < k₂ - k₁ := by omega
    have hpow_d : z i ^ (k₂ - k₁) = 1 := by
      have h1 : z i ^ k₁ * z i ^ (k₂ - k₁) = z i ^ k₁ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hk₂_gt.le, mul_one, ← heq]
      exact mul_left_cancel₀ (pow_ne_zero k₁ (hz_ne0 i)) h1
    have hnp : ‖z i‖ ^ (k₂ - k₁) = 1 := by
      rw [← norm_pow, hpow_d, norm_one]
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact ne_of_lt (pow_lt_one₀ (norm_nonneg _) hlt hd_pos.ne') hnp
    · exact ne_of_gt (one_lt_pow₀ hgt hd_pos.ne') hnp
  have hnorm_deriv : ∀ i : Fin (n + 1),
      ‖(rootPoly z).derivative.eval (z i)‖ = ‖(rootPoly z).derivative.eval 1‖ := by
    intro i
    have h1 := congrArg norm (hpow₁ i)
    rw [norm_pow, hnorm_z i, one_pow, norm_div] at h1
    have hne : ‖(rootPoly z).derivative.eval (z i)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, deriv_rootPoly_eval]
      exact Finset.prod_ne_zero_iff.2 fun r hr =>
        sub_ne_zero.2 fun h => (Finset.mem_erase.1 hr).1 (hz_inj h.symm)
    have h2 := (eq_div_iff hne).1 h1
    linarith
  -- Represent `z i = exp (i * α i)` with `α i ∈ [0, 2π)` and sort into `0 = θ₀ < … < θₙ < 2π`.
  let α : Fin (n + 1) → ℝ := fun i =>
    if 0 ≤ Complex.arg (z i) then Complex.arg (z i) else Complex.arg (z i) + 2 * Real.pi
  have hα_exp : ∀ i, Complex.exp (↑(α i) * Complex.I) = z i := by
    intro i
    have hbase := Complex.norm_mul_exp_arg_mul_I (z i)
    rw [hnorm_z i, Complex.ofReal_one, one_mul] at hbase
    simp only [α]
    split_ifs
    · exact hbase
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I, mul_one]
      exact hbase
  have hα0 : α 0 = 0 := by simp [α, hz0, Complex.arg_one]
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i => by
    simp only [α]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg (z i)]
  have hα_lt : ∀ i, α i < 2 * Real.pi := fun i => by
    simp only [α]
    split_ifs with h
    · linarith [Complex.arg_le_pi (z i), Real.pi_pos]
    · linarith [Real.pi_pos]
  have hα_inj : Function.Injective α := fun a b hab =>
    hz_inj (by rw [← hα_exp a, ← hα_exp b, hab])
  let Sα : Finset ℝ := Finset.univ.image α
  let vals : List ℝ := Sα.sort (· ≤ ·)
  have hvals_len : vals.length = n + 1 := by
    rw [Finset.length_sort, Finset.card_image_of_injective _ hα_inj, Finset.card_univ,
      Fintype.card_fin]
  have hvals_sorted : vals.Pairwise (· < ·) :=
    ((Sα.pairwise_sort (· ≤ ·)).and (Sα.sort_nodup (· ≤ ·))).imp fun h =>
      lt_of_le_of_ne h.1 h.2
  let θ : Fin (n + 1) → ℝ := fun r => vals[r.1]'(by omega)
  have hθ_mono : StrictMono θ := fun a b hab =>
    List.pairwise_iff_getElem.1 hvals_sorted a.1 b.1 (by omega) (by omega) hab
  have hθ_mem : ∀ r : Fin (n + 1), θ r ∈ Sα := fun r => by
    have hr : r.1 < vals.length := by omega
    exact (Sα.mem_sort (· ≤ ·)).1 (List.getElem_mem hr)
  let σ_fun : Fin (n + 1) → Fin (n + 1) := fun r => (Finset.mem_image.1 (hθ_mem r)).choose
  have hσ_α : ∀ r, α (σ_fun r) = θ r := fun r =>
    (Finset.mem_image.1 (hθ_mem r)).choose_spec.2
  have hσ_inj : Function.Injective σ_fun := fun a b hab =>
    hθ_mono.injective (by rw [← hσ_α a, ← hσ_α b, hab])
  let σ : Fin (n + 1) ≃ Fin (n + 1) :=
    Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.1 hσ_inj)
  have hσ_z : ∀ r, z (σ r) = Complex.exp (↑(θ r) * Complex.I) := fun r => by
    rw [← hα_exp (σ r), show σ r = σ_fun r from rfl, hσ_α r]
  have hθ_lt : ∀ r, θ r < 2 * Real.pi := fun r => by
    rw [← hσ_α r]; exact hα_lt _
  have hθ0 : θ 0 = 0 := by
    have h0mem : (0 : ℝ) ∈ vals :=
      (Sα.mem_sort (· ≤ ·)).2 (Finset.mem_image.2 ⟨0, mem_univ 0, hα0⟩)
    obtain ⟨idx, hidx, hval0⟩ := List.getElem_of_mem h0mem
    have hidx' : idx < n + 1 := hvals_len ▸ hidx
    have hle : θ 0 ≤ θ ⟨idx, hidx'⟩ := hθ_mono.monotone (Fin.zero_le _)
    have hge : 0 ≤ θ 0 := by rw [← hσ_α 0]; exact hα_nonneg _
    have heq0 : θ ⟨idx, hidx'⟩ = 0 := hval0
    linarith
  -- Transfer `rootPoly z` and `hnorm_deriv` to the sorted points `w r = e^{i θᵣ}`.
  let w : Fin (n + 1) → ℂ := fun r => Complex.exp (↑(θ r) * Complex.I)
  have hpoly_eq : rootPoly w = rootPoly z := by
    simp only [rootPoly]
    calc ∏ r : Fin (n + 1), (X - C (w r))
        = ∏ r : Fin (n + 1), (X - C (z (σ r))) :=
          Finset.prod_congr rfl fun r _ => by rw [hσ_z r]
      _ = ∏ i : Fin (n + 1), (X - C (z i)) :=
          Fintype.prod_equiv σ _ (fun i => X - C (z i)) fun _ => rfl
  have hw_inj : Function.Injective w := fun a b hab =>
    σ.injective (hz_inj (by rw [hσ_z a, hσ_z b]; exact hab))
  have hnorm_w : ∀ r : Fin (n + 1),
      ‖(rootPoly w).derivative.eval (w r)‖ = ‖(rootPoly w).derivative.eval 1‖ := fun r => by
    rw [hpoly_eq, show w r = z (σ r) from (hσ_z r).symm]
    exact hnorm_deriv (σ r)
  have hphase := deriv_div_deriv_one_eq_phase hθ0 hθ_lt hθ_mono hnorm_w
  -- Combine Lagrange vanishing with the phase identity.
  have hphase_sum : ∀ j < n,
      ∑ r : Fin (n + 1), (-1 : ℂ) ^ r.1 *
        Complex.exp (↑(((j : ℝ) - ((n : ℝ) - 1) / 2) * θ r) * Complex.I) = 0 := by
    intro j hj
    have hlag := lagrange_sum_inv_deriv hw_inj hj
    have hmul := congrArg (fun x => (rootPoly w).derivative.eval 1 * x) hlag
    rw [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpr := hphase r
    have hinv : (rootPoly w).derivative.eval 1 / (rootPoly w).derivative.eval (w r) =
        (-1 : ℂ) ^ r.1 * Complex.exp (↑(-(((n : ℝ) - 1) / 2 * θ r)) * Complex.I) := by
      have h1 : ((rootPoly w).derivative.eval (w r) / (rootPoly w).derivative.eval 1)⁻¹ =
          (rootPoly w).derivative.eval 1 / (rootPoly w).derivative.eval (w r) := inv_div _ _
      rw [← h1, hpr, mul_inv, ← Complex.exp_neg]
      congr 1
      · rw [← inv_pow, inv_neg, inv_one]
      · congr 1; push_cast; ring
    have hwj : w r ^ j = Complex.exp (↑((j : ℝ) * θ r) * Complex.I) := by
      simp only [w, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    calc (-1 : ℂ) ^ r.1 * Complex.exp (↑(((j : ℝ) - ((n : ℝ) - 1) / 2) * θ r) * Complex.I)
        = (-1 : ℂ) ^ r.1 * Complex.exp (↑(-(((n : ℝ) - 1) / 2 * θ r)) * Complex.I) *
            Complex.exp (↑((j : ℝ) * θ r) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = ((rootPoly w).derivative.eval 1 / (rootPoly w).derivative.eval (w r)) * w r ^ j := by
          rw [hinv, hwj]
      _ = (rootPoly w).derivative.eval 1 * (w r ^ j / (rootPoly w).derivative.eval (w r)) := by
          ring
  have hrange_eq : Set.range z = Set.range w := by
    ext ζ
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, by rw [show w (σ.symm i) = z (σ (σ.symm i)) from (hσ_z _).symm,
        Equiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩; exact ⟨σ r, hσ_z r⟩
  -- Split into odd and even `n + 1`.
  constructor
  · -- Odd `n + 1`, so `n = 2 * m`.
    rintro ⟨m, hm⟩
    have hn_eq : n = 2 * m := by omega
    let v : Fin (n + 1) → ℂ := fun r => (-1 : ℂ) ^ r.1 * Complex.exp (↑(θ r / 2) * Complex.I)
    have hv_norm : ∀ r, ‖v r‖ = 1 := fun r => by
      simp only [v, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_exp_ofReal_mul_I]
    have hv_sq : ∀ r, v r ^ 2 = w r := fun r => by
      simp only [v, w, mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
      have hneg : (-1 : ℂ) ^ (r.1 * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      rw [hneg, one_mul]
      congr 1; push_cast; ring
    have hv0 : v 0 = 1 := by simp [v, hθ0]
    have hpow_eq : ∀ d : ℕ, 1 ≤ d → d < n + 1 →
        ∑ r : Fin (n + 1), v r ^ d = ∑ r : Fin (n + 1), (-v r) ^ d := by
      intro d hd1 hdn
      rcases Nat.even_or_odd d with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [hq, ← two_mul, pow_mul, pow_mul, neg_sq]
      · have hsum0 : ∑ r : Fin (n + 1), v r ^ d = 0 := by
          have hqlt : m + q < n := by omega
          have hps := hphase_sum (m + q) hqlt
          rw [← hps]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [v, mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
          have hsign : (-1 : ℂ) ^ (r.1 * d) = (-1 : ℂ) ^ r.1 := by
            rw [hq, mul_add, mul_one, pow_add, mul_comm r.1 (2 * q), mul_assoc, pow_mul]
            norm_num
          rw [hsign]
          congr 2
          have hcast : ((m + q : ℕ) : ℝ) - ((n : ℝ) - 1) / 2 = (d : ℝ) / 2 := by
            have : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn_eq
            have : (d : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
            push_cast; linarith
          rw [hcast]
          push_cast
          ring
        have hsum_neg : ∑ r : Fin (n + 1), (-v r) ^ d = -∑ r : Fin (n + 1), v r ^ d := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [Odd.neg_pow ⟨q, hq⟩]
        rw [hsum_neg, hsum0, neg_zero]
    have hcoeff := rootPoly_coeff_eq_of_powerSums_eq hpow_eq
    have h0_ne : (rootPoly v).coeff 0 ≠ (rootPoly (fun r => -v r)).coeff 0 := by
      rw [coeff_zero_rootPoly, coeff_zero_rootPoly]
      have hneg_prod : ∏ r : Fin (n + 1), (-(-v r)) = -(∏ r : Fin (n + 1), (-v r)) := by
        simp only [neg_neg]
        have h1 : ∏ r : Fin (n + 1), (-v r) = (-1 : ℂ) ^ (n + 1) * ∏ r : Fin (n + 1), v r := by
          simp_rw [show ∀ r, -v r = (-1 : ℂ) * v r from fun r => by ring,
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hpow_neg : (-1 : ℂ) ^ (n + 1) = -1 := by
          rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        rw [h1, hpow_neg]
        ring
      rw [hneg_prod]
      intro heq
      have hprod0 : ∏ r : Fin (n + 1), (-v r) = 0 := by
        have : (2 : ℂ) * ∏ r : Fin (n + 1), (-v r) = 0 := by linear_combination heq
        exact (mul_eq_zero.1 this).resolve_left (by norm_num)
      obtain ⟨r, _, hr0⟩ := Finset.prod_eq_zero_iff.1 hprod0
      have := hv_norm r
      rw [neg_eq_zero.1 hr0, norm_zero] at this
      norm_num at this
    have hbin := (rootPoly_eq_X_pow_add_C_of_same_pos_coeffs hv_norm
      (fun r => by rw [norm_neg]; exact hv_norm r) hcoeff h0_ne).1
    have hroot1 : (rootPoly v).eval 1 = 0 := by
      rw [rootPoly, eval_prod]
      exact Finset.prod_eq_zero (mem_univ 0) (by simp [hv0])
    have hc0 : (rootPoly v).coeff 0 = -1 := by
      have h1 := hroot1
      rw [hbin, eval_add, eval_pow, eval_X, one_pow, eval_C] at h1
      linear_combination h1
    rw [hc0, map_neg, map_one, ← sub_eq_add_neg] at hbin
    rw [hrange_eq]
    ext ζ
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, rfl⟩
      have hvr : (rootPoly v).eval (v r) = 0 := by
        rw [rootPoly, eval_prod]
        exact Finset.prod_eq_zero (mem_univ r) (by simp)
      rw [hbin, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hvr
      rw [← hv_sq r, ← pow_mul, mul_comm, pow_mul, hvr, one_pow]
    · intro hζ
      let η : ℂ := ζ ^ (m + 1)
      have hη_pow : η ^ (n + 1) = 1 := by
        change (ζ ^ (m + 1)) ^ (n + 1) = 1
        rw [← pow_mul, mul_comm (m + 1) (n + 1), pow_mul, hζ, one_pow]
      have hη_root : (rootPoly v).eval η = 0 := by
        rw [hbin, eval_sub, eval_pow, eval_X, eval_one, hη_pow, sub_self]
      rw [rootPoly, eval_prod] at hη_root
      obtain ⟨r, _, hr⟩ := Finset.prod_eq_zero_iff.1 hη_root
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hr
      refine ⟨r, ?_⟩
      rw [← hv_sq r, ← hr]
      change (ζ ^ (m + 1)) ^ 2 = ζ
      rw [← pow_mul]
      have hexp : (m + 1) * 2 = (n + 1) + 1 := by omega
      rw [hexp, pow_succ, hζ, one_mul]
  · -- Even `n + 1`, so `n + 1 = 2 * m` with `m ≥ 1`.
    rintro ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by omega
    have hdiv : (n + 1) / 2 = m := by omega
    let u : Fin m → ℂ := fun t => w ⟨2 * t.1, by omega⟩
    let v : Fin m → ℂ := fun t => w ⟨2 * t.1 + 1, by omega⟩
    have hu_norm : ∀ t, ‖u t‖ = 1 := fun t => by simp [u, w, Complex.norm_exp_ofReal_mul_I]
    have hv_norm : ∀ t, ‖v t‖ = 1 := fun t => by simp [v, w, Complex.norm_exp_ofReal_mul_I]
    have hpow_eq : ∀ d : ℕ, 1 ≤ d → d < m → ∑ t : Fin m, u t ^ d = ∑ t : Fin m, v t ^ d := by
      intro d hd1 hdm
      have hjlt : m - 1 + d < n := by omega
      have hps := hphase_sum (m - 1 + d) hjlt
      have hterm : ∀ r : Fin (n + 1),
          (-1 : ℂ) ^ r.1 * Complex.exp (↑((((m - 1 + d : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) * θ r) *
            Complex.I) = (-1 : ℂ) ^ r.1 * w r ^ d := by
        intro r
        congr 1
        simp only [w, ← Complex.exp_nat_mul]
        congr 1
        have hcast : ((m - 1 + d : ℕ) : ℝ) - ((n : ℝ) - 1) / 2 = (d : ℝ) := by
          have h1 : (n : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast (show n + 1 = 2 * m by omega)
          have h2 : ((m - 1 + d : ℕ) : ℝ) = (m : ℝ) - 1 + (d : ℝ) := by
            rw [Nat.cast_add, Nat.cast_sub hm_pos]; simp
          linarith
        rw [hcast]
        push_cast; ring
      simp_rw [hterm] at hps
      -- Split `∑ r : Fin (n + 1)` into even and odd indices.
      have hsplit : ∑ r : Fin (n + 1), (-1 : ℂ) ^ r.1 * w r ^ d =
          (∑ t : Fin m, u t ^ d) - (∑ t : Fin m, v t ^ d) := by
        let f : Fin (n + 1) → ℂ := fun r => (-1 : ℂ) ^ r.1 * w r ^ d
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (n + 1) => Even r.1) f]
        have heven : ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => Even r.1), f r =
            ∑ t : Fin m, u t ^ d := by
          refine Finset.sum_bij (fun r _ => (⟨r.1 / 2, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro r₁ hr₁ r₂ hr₂ h
            have h1 : Even r₁.1 := (Finset.mem_filter.1 hr₁).2
            have h2 : Even r₂.1 := (Finset.mem_filter.1 hr₂).2
            have hv : r₁.1 / 2 = r₂.1 / 2 := congrArg Fin.val h
            exact Fin.ext (by obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; omega)
          · intro t _
            refine ⟨⟨2 * t.1, by omega⟩,
              Finset.mem_filter.2 ⟨mem_univ _, ⟨t.1, by dsimp; omega⟩⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro r hr
            obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hr).2
            have hidx : (⟨2 * (r.1 / 2), by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
            simp only [f, u, hidx]
            rw [ha, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        have hodd : ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => ¬ Even r.1), f r =
            -∑ t : Fin m, v t ^ d := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun r _ => (⟨r.1 / 2, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro r₁ hr₁ r₂ hr₂ h
            have h1 : ¬ Even r₁.1 := (Finset.mem_filter.1 hr₁).2
            have h2 : ¬ Even r₂.1 := (Finset.mem_filter.1 hr₂).2
            have hv : r₁.1 / 2 = r₂.1 / 2 := congrArg Fin.val h
            exact Fin.ext (by
              rw [Nat.not_even_iff_odd] at h1 h2
              obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; omega)
          · intro t _
            refine ⟨⟨2 * t.1 + 1, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, by
              rw [Nat.not_even_iff_odd]; exact ⟨t.1, rfl⟩⟩, Fin.ext (by dsimp; omega)⟩
          · intro r hr
            have hodd_r : Odd r.1 := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hr).2
            obtain ⟨a, ha⟩ := hodd_r
            have hidx : (⟨2 * (r.1 / 2) + 1, by omega⟩ : Fin (n + 1)) = r :=
              Fin.ext (by dsimp; omega)
            simp only [f, v, hidx]
            rw [ha, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
            ring
        rw [heven, hodd, sub_eq_add_neg]
      rw [hsplit] at hps
      exact sub_eq_zero.1 hps
    have hcoeff := rootPoly_coeff_eq_of_powerSums_eq hpow_eq
    have hu0 : u ⟨0, hm_pos⟩ = 1 := by simp [u, w, hθ0]
    have hPu1 : (rootPoly u).eval 1 = 0 := by
      rw [rootPoly, eval_prod]
      exact Finset.prod_eq_zero (mem_univ ⟨0, hm_pos⟩) (by simp [hu0])
    have hPv1 : (rootPoly v).eval 1 ≠ 0 := by
      rw [rootPoly, eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun t _ => ?_
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro h1
      have h0eq : (⟨0, by omega⟩ : Fin (n + 1)) = ⟨2 * t.1 + 1, by omega⟩ :=
        hw_inj (by rw [show w ⟨0, by omega⟩ = 1 from by simp [w, hθ0]]; exact h1)
      have hval : (0 : ℕ) = 2 * t.1 + 1 := congrArg Fin.val h0eq
      omega
    have h0_ne : (rootPoly u).coeff 0 ≠ (rootPoly v).coeff 0 := by
      intro h0eq
      have hpoly_uv : rootPoly u = rootPoly v := by
        ext k
        rcases eq_or_ne k 0 with rfl | hk0
        · exact h0eq
        · rcases le_or_gt k m with hle | hgt
          · exact hcoeff k (Nat.pos_of_ne_zero hk0) hle
          · have hdu : (rootPoly u).natDegree = m := by
              simp [rootPoly]
            have hdv : (rootPoly v).natDegree = m := by
              simp [rootPoly]
            rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      rw [hpoly_uv] at hPu1
      exact hPv1 hPu1
    obtain ⟨hbin_u, hbin_v⟩ :=
      rootPoly_eq_X_pow_add_C_of_same_pos_coeffs hu_norm hv_norm hcoeff h0_ne
    have hcu0 : (rootPoly u).coeff 0 = -1 := by
      have h1 := hPu1
      rw [hbin_u, eval_add, eval_pow, eval_X, one_pow, eval_C] at h1
      linear_combination h1
    rw [hcu0, map_neg, map_one, ← sub_eq_add_neg] at hbin_u
    let c : ℂ := -((rootPoly v).coeff 0)
    have hc_norm : ‖c‖ = 1 := by
      simp only [c, norm_neg, coeff_zero_rootPoly, norm_prod, hv_norm, Finset.prod_const_one]
    have hc_ne1 : c ≠ 1 := by
      intro h1
      have : (rootPoly v).coeff 0 = -1 := by linear_combination -h1
      exact h0_ne (hcu0.trans this.symm)
    have hbin_v' : rootPoly v = X ^ m - C c := by
      rw [hbin_v, sub_eq_add_neg, ← map_neg]
      simp [c]
    refine ⟨c, hc_norm, hc_ne1, ?_⟩
    rw [hrange_eq, hdiv]
    ext ζ
    simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, rfl⟩
      rcases Nat.even_or_odd r.1 with ⟨a, ha⟩ | ⟨a, ha⟩
      · left
        have hr_eq : w r = u ⟨a, by omega⟩ := by
          simp only [u]; congr 1; exact Fin.ext (by dsimp; omega)
        have hroot : (rootPoly u).eval (w r) = 0 := by
          rw [hr_eq, rootPoly, eval_prod]
          exact Finset.prod_eq_zero (mem_univ ⟨a, by omega⟩) (by simp)
        rw [hbin_u, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hroot
        exact hroot
      · right
        have hr_eq : w r = v ⟨a, by omega⟩ := by
          simp only [v]; congr 1; exact Fin.ext (by dsimp; omega)
        have hroot : (rootPoly v).eval (w r) = 0 := by
          rw [hr_eq, rootPoly, eval_prod]
          exact Finset.prod_eq_zero (mem_univ ⟨a, by omega⟩) (by simp)
        rw [hbin_v', eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot
        exact hroot
    · rintro (hζ | hζ)
      · have hroot : (rootPoly u).eval ζ = 0 := by
          rw [hbin_u, eval_sub, eval_pow, eval_X, eval_one, hζ, sub_self]
        rw [rootPoly, eval_prod] at hroot
        obtain ⟨t, _, ht⟩ := Finset.prod_eq_zero_iff.1 hroot
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at ht
        exact ⟨⟨2 * t.1, by omega⟩, ht.symm⟩
      · have hroot : (rootPoly v).eval ζ = 0 := by
          rw [hbin_v', eval_sub, eval_pow, eval_X, eval_C, hζ, sub_self]
        rw [rootPoly, eval_prod] at hroot
        obtain ⟨t, _, ht⟩ := Finset.prod_eq_zero_iff.1 hroot
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at ht
        exact ⟨⟨2 * t.1 + 1, by omega⟩, ht.symm⟩

end MathlibExt.Analysis.Complex.VanishingPowerSumRuns
