/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Nullstellensatz
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# The Dias da Silva–Hamidoune theorem

For a prime `p`, a nonempty `A ⊆ ℤ/pℤ` with `|A| = k` and `1 ≤ h ≤ k`, the restricted sumset
`h^∧ A` of sums of `h` distinct elements of `A` has at least `min(p, hk - h² + 1)` elements
(`MetaMathlibExt.dias_da_silva_hamidoune`). The case `h = 2` is
`MathlibExt.Combinatorics.Additive.ErdosHeilbronn.min_le_card_restrictedSumset`.

## Proof

The polynomial method of Alon, Nathanson and Ruzsa (N. Alon, "Combinatorial Nullstellensatz",
Combin. Probab. Comput. 8 (1999), Section 4). Suppose `M = |h^∧ A| < min(p, h(k - h) + 1)`.
Choose exponents `c₀ < c₁ < ⋯ < c_{h-1} < k` with `∑ cᵢ = M + ∑ i`, sets `Sᵢ ⊆ A` with
`|Sᵢ| = cᵢ + 1`, and put
`Q = ∏_{i<j} (x_j - x_i) · ∏_{s ∈ h^∧ A} (x₀ + ⋯ + x_{h-1} - s)`.
`Q` vanishes on `∏ Sᵢ`: a point with two equal coordinates kills the Vandermonde factor, and
one with distinct coordinates is an `h`-subset of `A`, whose sum is in `h^∧ A`. The total degree
of `Q` is `∑ cᵢ`, and the coefficient `N` of `∏ xᵢ^{cᵢ}` is that of the Vandermonde product
times `(∑ xᵢ)^M`. Expanding the Vandermonde determinant and the multinomial power gives
`(∏ cᵢ!) · N = M! · det (c_a)^{\underline{b}} = M! · ∏_{i<j} (c_j - c_i)`, the last step because
the falling factorials are monic of degree `b` (Mathlib's
`Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`). Every factor on the right is a
nonzero integer below `p`, so `N ≠ 0` in `ℤ/pℤ`, and the Combinatorial Nullstellensatz gives a
point of `∏ Sᵢ` where `Q` does not vanish, a contradiction.
-/

namespace MetaMathlibExt

open Finset MvPolynomial

namespace dias_da_silva_hamidoune

/-- The Vandermonde product `∏_{i<j} (X j - X i)` in `h` variables. -/
noncomputable def vandermondePoly (R : Type*) [CommRing R] (h : ℕ) : MvPolynomial (Fin h) R :=
  ∏ i : Fin h, ∏ j ∈ Ioi i, (X j - X i)

/-- The exponent vector `j ↦ σ⁻¹ j` of the monomial `∏ i, X (σ i) ^ i`. -/
noncomputable def permExp {h : ℕ} (σ : Equiv.Perm (Fin h)) : Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => ((σ.symm j : Fin h) : ℕ)

/-- The natural number that the term of `σ` contributes to the coefficient of `t`. -/
noncomputable def termVal {h : ℕ} (M : ℕ) (t : Fin h →₀ ℕ) (σ : Equiv.Perm (Fin h)) : ℕ :=
  if permExp σ ≤ t then
    (if (t - permExp σ).sum (fun _ m => m) = M then (t - permExp σ).multinomial else 0)
  else 0

private theorem prod_X_pow_perm {R : Type*} [CommRing R] {h : ℕ} (σ : Equiv.Perm (Fin h)) :
    ∏ i : Fin h, (X (σ i) : MvPolynomial (Fin h) R) ^ (i : ℕ) = monomial (permExp σ) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rw [← Equiv.prod_comp σ (fun j => (X j : MvPolynomial (Fin h) R) ^ ((permExp σ) j))]
  simp [permExp]

/-- The coefficient of `t` in `V · (∑ X i)^M` as a signed sum of natural numbers. -/
theorem coeff_vandermonde_mul_pow {R : Type*} [CommRing R] {h : ℕ} (M : ℕ)
    (t : Fin h →₀ ℕ) :
    (vandermondePoly R h * (∑ i, X i) ^ M).coeff t =
      ((∑ σ : Equiv.Perm (Fin h), ((Equiv.Perm.sign σ : ℤ) * (termVal M t σ : ℤ)) : ℤ) : R) := by
  have hV : vandermondePoly R h =
      (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin h) R))).det :=
    (Matrix.det_vandermonde _).symm
  rw [hV, Matrix.det_apply, Finset.sum_mul, coeff_sum]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.vandermonde_apply]
  rw [Units.smul_def, zsmul_eq_mul, mul_assoc, ← map_intCast (C : R →+* MvPolynomial (Fin h) R),
    coeff_C_mul, prod_X_pow_perm, coeff_monomial_mul', coeff_sum_X_pow_of_fintype]
  congr 1
  unfold termVal
  split_ifs <;> simp

/-- Clearing the factorials of the exponents: the term of `σ` times `∏ cⱼ!` is
`M! · ∏ⱼ cⱼ^{\underline{σ⁻¹ j}}`. -/
theorem prod_factorial_mul_termVal {h M : ℕ} (c : Fin h → ℕ)
    (hc : ∑ j, c j = M + ∑ i : Fin h, (i : ℕ)) (σ : Equiv.Perm (Fin h)) :
    (∏ j, (c j).factorial) * termVal M (Finsupp.equivFunOnFinite.symm c) σ =
      M.factorial * ∏ j, (c j).descFactorial (σ.symm j) := by
  have hσsum : ∑ j, ((σ.symm j : Fin h) : ℕ) = ∑ i : Fin h, (i : ℕ) :=
    Equiv.sum_comp σ.symm (fun i => (i : ℕ))
  unfold termVal
  by_cases hle : permExp σ ≤ Finsupp.equivFunOnFinite.symm c
  · have hle' : ∀ j, ((σ.symm j : Fin h) : ℕ) ≤ c j := fun j => by
      simpa [permExp] using hle j
    set d := Finsupp.equivFunOnFinite.symm c - permExp σ with hd_def
    have hd : ∀ j, d j = c j - σ.symm j := fun j => by simp [d, permExp]
    have hdsum : d.sum (fun _ m => m) = M := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp_rw [hd]
      rw [sum_tsub_distrib _ (fun j _ => hle' j), hc, hσsum]
      omega
    rw [ite_eq_left hle, ite_eq_left hdsum]
    have hspec := Nat.multinomial_spec univ (fun j => d j)
    rw [← Finsupp.multinomial_eq_of_support_subset (subset_univ d.support)] at hspec
    have hdsum' : ∑ j, d j = M := by
      rw [Finsupp.sum_fintype _ _ (by simp)] at hdsum
      exact hdsum
    rw [hdsum'] at hspec
    have hfac : (∏ j, (c j).factorial) =
        (∏ j, (d j).factorial) * ∏ j, (c j).descFactorial (σ.symm j) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [hd, Nat.factorial_mul_descFactorial (hle' j)]
    rw [hfac, ← hspec]
    ring
  · rw [ite_eq_right hle, mul_zero]
    have : ∃ j, c j < σ.symm j := by
      by_contra! hcon
      exact hle fun j => by simpa [permExp] using hcon j
    obtain ⟨j, hj⟩ := this
    rw [prod_eq_zero (mem_univ j) (Nat.descFactorial_eq_zero_iff_lt.mpr hj), mul_zero]

/-- The signed sum of falling-factorial products is a Vandermonde determinant. -/
theorem sum_sign_mul_prod_descFactorial {h : ℕ} (c : Fin h → ℕ) :
    ∑ σ : Equiv.Perm (Fin h), (Equiv.Perm.sign σ : ℤ) *
        ∏ j, ((c j).descFactorial (σ.symm j) : ℤ) =
      ∏ i : Fin h, ∏ j ∈ Ioi i, ((c j : ℤ) - c i) := by
  rw [← Matrix.det_vandermonde, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
    (fun b => descPochhammer ℤ b) (fun i => descPochhammer_natDegree _ _)
    (fun i => monic_descPochhammer _ _), Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  rw [← Equiv.prod_comp σ]
  simp [descPochhammer_eval_eq_descFactorial]

/-- The coefficient of `∏ xⱼ^{cⱼ}` in `V · (∑ xᵢ)^M` is nonzero modulo `p` when the `cⱼ` are
distinct, below `p`, sum to `M + ∑ i`, and `M < p`. -/
theorem coeff_ne_zero {p : ℕ} [Fact p.Prime] {h M : ℕ} (c : Fin h → ℕ)
    (hc : ∑ j, c j = M + ∑ i : Fin h, (i : ℕ)) (hmono : StrictMono c) (hcp : ∀ j, c j < p)
    (hMp : M < p) :
    (vandermondePoly (ZMod p) h * (∑ i, X i) ^ M).coeff (Finsupp.equivFunOnFinite.symm c) ≠ 0 := by
  rw [coeff_vandermonde_mul_pow]
  intro h0
  have key : (∏ j, ((c j).factorial : ℤ)) *
      ∑ σ : Equiv.Perm (Fin h), ((Equiv.Perm.sign σ : ℤ) *
        (termVal M (Finsupp.equivFunOnFinite.symm c) σ : ℤ)) =
      (M.factorial : ℤ) * ∏ i : Fin h, ∏ j ∈ Ioi i, ((c j : ℤ) - c i) := by
    rw [← sum_sign_mul_prod_descFactorial, mul_sum, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have := congrArg (Nat.cast : ℕ → ℤ) (prod_factorial_mul_termVal c hc σ)
    push_cast at this
    linear_combination (Equiv.Perm.sign σ : ℤ) * this
  have hR : (((M.factorial : ℤ) * ∏ i : Fin h, ∏ j ∈ Ioi i, ((c j : ℤ) - c i) : ℤ) : ZMod p)
      ≠ 0 := by
    have hp : p.Prime := Fact.out
    push_cast
    refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_)
    · rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial hp]
      omega
    · have hij : c i < c j := hmono (mem_Ioi.mp hj)
      rw [← Nat.cast_sub hij.le, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      have := hcp j
      omega
  apply hR
  rw [← key, Int.cast_mul, h0, mul_zero]

/-- Exponents for the Nullstellensatz: `h` strictly increasing numbers below `k` summing to
`M + ∑ i`, for any `M ≤ h (k - h)`. Write `M = h q + r` and take `q + i`, shifted up by one for
the top `r` indices. -/
theorem exists_exponents {h k M : ℕ} (hh : 1 ≤ h) (hhk : h ≤ k) (hM : M ≤ h * (k - h)) :
    ∃ c : Fin h → ℕ, StrictMono c ∧ (∀ j, c j < k) ∧ ∑ j, c j = M + ∑ i : Fin h, (i : ℕ) := by
  set q := M / h with hq_def
  set r := M % h with hr_def
  have hr : r < h := Nat.mod_lt _ (by omega)
  have hqr : h * q + r = M := Nat.div_add_mod M h
  have hq : q ≤ k - h := Nat.le_of_mul_le_mul_left (by linarith) (by omega : 0 < h)
  have hq' : 0 < r → q < k - h := fun hr0 =>
    Nat.lt_of_mul_lt_mul_left (a := h) (by linarith)
  refine ⟨fun i => q + i + if h - r ≤ (i : ℕ) then 1 else 0, ?_, ?_, ?_⟩
  · intro i j hij
    have : (i : ℕ) < j := hij
    dsimp only
    split_ifs <;> omega
  · intro j
    have hj := j.isLt
    dsimp only
    split_ifs with hs
    · have := hq' (by omega)
      omega
    · omega
  · rw [Fin.sum_univ_eq_sum_range (fun i => q + i + if h - r ≤ i then 1 else 0),
      Fin.sum_univ_eq_sum_range (fun i => i), sum_add_distrib, sum_add_distrib, sum_const,
      card_range, smul_eq_mul]
    have hcount : ∑ i ∈ range h, (if h - r ≤ i then 1 else 0) = r := by
      rw [sum_boole]
      have : (range h).filter (fun i => h - r ≤ i) = Ico (h - r) h := by
        ext i
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [this, Nat.card_Ico]
      push_cast
      omega
    rw [hcount, ← hqr]
    ring

/-- The Vandermonde product in `h` variables has total degree at most `∑_{i<h} i`. -/
theorem totalDegree_vandermondePoly_le (R : Type*) [CommRing R] [Nontrivial R] (h : ℕ) :
    (vandermondePoly R h).totalDegree ≤ ∑ i : Fin h, (i : ℕ) := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin h, (∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin h) R)).totalDegree
      ≤ ∑ i : Fin h, (Ioi i).card := by
        refine sum_le_sum fun i _ => (totalDegree_finsetProd _ _).trans ?_
        calc ∑ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin h) R).totalDegree
            ≤ ∑ _j ∈ Ioi i, 1 :=
              sum_le_sum fun j _ => (totalDegree_sub _ _).trans (by simp [totalDegree_X])
          _ = (Ioi i).card := by simp
    _ = ∑ i : Fin h, ((Fin.revPerm i : Fin h) : ℕ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Fin.card_Ioi, Fin.revPerm_apply, Fin.val_rev]
        omega
    _ = ∑ i : Fin h, (i : ℕ) := Equiv.sum_comp Fin.revPerm (fun i => (i : ℕ))

end dias_da_silva_hamidoune

open dias_da_silva_hamidoune

set_option linter.unusedVariables false in
/-- **Dias da Silva–Hamidoune theorem.** Let $p$ be a prime, $A$ a nonempty subset of
$\mathbb{Z}/p\mathbb{Z}$ with $|A| = k$, and $h$ a natural number with $1 \le h \le k$. Then the
restricted sumset $h^{\wedge}A$ of sums of $h$ distinct elements of $A$ satisfies
$|h^{\wedge}A| \ge \min(p,\ hk - h^2 + 1)$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 2 (Dias da Silva–Hamidoune theorem) (`integers-2025-A12-thm-2`). -/
public theorem dias_da_silva_hamidoune {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hA : A.Nonempty) (h : ℕ) (hh : 1 ≤ h) (hhk : h ≤ A.card) :
    min p (h * A.card - h ^ 2 + 1) ≤ (restrictedSumset h A).card := by
  have := Fact.mk hp
  have hsub : h * A.card - h ^ 2 = h * (A.card - h) := by rw [Nat.mul_sub, pow_two]
  rw [hsub]
  by_contra hlt
  rw [not_le] at hlt
  set k := A.card with hk
  set C := restrictedSumset h A with hC
  set M := C.card with hM
  have hMp : M < p := lt_of_lt_of_le hlt (min_le_left _ _)
  have hMk : M ≤ h * (k - h) := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    omega
  have hkp : k ≤ p := by
    have := card_le_univ A
    rwa [ZMod.card] at this
  obtain ⟨c, hmono, hck, hcsum⟩ := exists_exponents hh hhk hMk
  have hS : ∀ i, ∃ S ⊆ A, S.card = c i + 1 := fun i =>
    exists_subset_card_eq (by have := hck i; omega)
  choose S hSA hScard using hS
  set Y : MvPolynomial (Fin h) (ZMod p) := ∑ i, X i with hY
  set Q : MvPolynomial (Fin h) (ZMod p) :=
    vandermondePoly (ZMod p) h * ∏ x ∈ C, (Y - MvPolynomial.C x) with hQ
  set t : Fin h →₀ ℕ := Finsupp.equivFunOnFinite.symm c with ht
  have htdeg : t.degree = M + ∑ i : Fin h, (i : ℕ) := by
    rw [Finsupp.degree_eq_sum]
    simpa [t] using hcsum
  have hVdeg := totalDegree_vandermondePoly_le (ZMod p) h
  have hYdeg : Y.totalDegree ≤ 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp [totalDegree_X])
  -- `Q` vanishes on `∏ Sᵢ`.
  have hvanish : ∀ s : Fin h → ZMod p, (∀ i, s i ∈ S i) → eval s Q = 0 := by
    intro s hs
    simp only [hQ, hY, vandermondePoly, map_mul, map_prod, map_sub, map_sum, eval_X, eval_C]
    by_cases hinj : Function.Injective s
    · refine mul_eq_zero_of_right _ (prod_eq_zero (i := ∑ i, s i) ?_ (sub_self _))
      refine mem_image.2 ⟨univ.image s, mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := mem_image.1 hx
        exact hSA i (hs i)
      · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      · rw [sum_image fun a _ b _ hab => hinj hab]
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hinj
      refine mul_eq_zero_of_left ?_ _
      rcases lt_or_gt_of_ne hne with hlt' | hlt'
      · exact prod_eq_zero (mem_univ a) (prod_eq_zero (mem_Ioi.2 hlt') (by rw [hab, sub_self]))
      · exact prod_eq_zero (mem_univ b) (prod_eq_zero (mem_Ioi.2 hlt') (by rw [hab, sub_self]))
  -- `∏ (Y - x) = Y^M + R(Y)` with `deg R < M`.
  set g : Polynomial (ZMod p) := ∏ x ∈ C, (Polynomial.X - Polynomial.C x) with hg
  have hgmon : g.Monic := Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
  have hgdeg : g.natDegree = M := by
    rw [hg, Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]
    simp [hM]
  set g' := g - Polynomial.X ^ M with hg'
  have haeval : ∏ x ∈ C, (Y - MvPolynomial.C x) = Y ^ M + Polynomial.aeval Y g' := by
    rw [hg', map_sub, map_pow, Polynomial.aeval_X, add_sub_cancel, hg, map_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hdegR : (Polynomial.aeval Y g').totalDegree ≤ g'.natDegree := by
    rw [Polynomial.aeval_eq_sum_range]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    rw [Finset.mem_range] at hi
    refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
    calc i * Y.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hYdeg
      _ ≤ g'.natDegree := by omega
  have hprod_deg : (∏ x ∈ C, (Y - MvPolynomial.C x)).totalDegree ≤ M := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun x _ =>
      (totalDegree_sub _ _).trans (max_le hYdeg (by simp [totalDegree_C]))).trans ?_
    simp [hM]
  have hzero : (vandermondePoly (ZMod p) h * Polynomial.aeval Y g').coeff t = 0 := by
    by_cases h0 : g' = 0
    · rw [h0, map_zero, mul_zero]
      rfl
    have hM0 : M ≠ 0 := by
      intro hM0
      apply h0
      have hC0 : C = ∅ := by rw [← card_eq_zero]; omega
      rw [hg', hM0, pow_zero, hg, hC0, prod_empty, sub_self]
    have hlt'' : g'.natDegree < M := by
      have hdeg : g'.degree < g.degree := by
        refine Polynomial.degree_sub_lt_left ?_ hgmon.ne_zero ?_
        · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hgmon.ne_zero, hgdeg]
        · rw [hgmon.leadingCoeff, Polynomial.leadingCoeff_X_pow]
      rw [Polynomial.degree_eq_natDegree hgmon.ne_zero, hgdeg] at hdeg
      exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 hdeg
    apply coeff_eq_zero_of_totalDegree_lt
    have : t.degree = ∑ i ∈ t.support, t i := rfl
    rw [← this, htdeg]
    calc (vandermondePoly (ZMod p) h * Polynomial.aeval Y g').totalDegree
        ≤ (vandermondePoly (ZMod p) h).totalDegree + (Polynomial.aeval Y g').totalDegree :=
          totalDegree_mul _ _
      _ < M + ∑ i : Fin h, (i : ℕ) := by omega
  have hcoeff_ne : Q.coeff t ≠ 0 := by
    rw [hQ, haeval, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hzero, add_zero]
    exact coeff_ne_zero c hcsum hmono (fun j => (hck j).trans_le hkp) hMp
  have htot : Q.totalDegree = t.degree := by
    refine le_antisymm ?_ ?_
    · rw [htdeg, hQ]
      refine (totalDegree_mul _ _).trans ?_
      omega
    · have : t.degree = ∑ i ∈ t.support, t i := rfl
      rw [this]
      exact le_totalDegree (mem_support_iff.2 hcoeff_ne)
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero Q t hcoeff_ne htot S
    (fun i => by simp [t, hScard])
  exact hne (hvanish s hs)

end MetaMathlibExt
