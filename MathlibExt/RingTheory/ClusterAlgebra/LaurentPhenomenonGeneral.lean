/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenon
public import MathlibExt.RingTheory.ClusterAlgebra.Mutation
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Laurent phenomenon for skew-symmetrizable cluster algebras

Proves the Fomin–Zelevinsky Laurent phenomenon (`laurent_phenomenon`, Fomin and Zelevinsky,
*Cluster algebras I*, J. Amer. Math. Soc. 15 (2002), Theorem 3.1; Fomin, Williams and Zelevinsky,
*Introduction to cluster algebras, Chapters 1–3*, arXiv:1608.05735v5, Theorem 3.3.1) for every
coefficient-free skew-symmetrizable seed pattern.

## Proof outline

1. **Principal-coefficient lift:** Embed the $n \times n$ skew-symmetrizable exchange matrix `B`
   into the $(n \oplus n) \times n$ extended matrix `M₀ = [B; I_n]` with frozen variables
   `Y_i = X (Sum.inr i)`. Extended mutation satisfies `extMatrixMutation k M = J * M * E` with
   involutive integer matrices `J^2 = 1`, `E^2 = 1`, preserving full column rank over `ℚ`.
2. **Coprimality in the UFD `MvPolynomial (n ⊕ n) ℤ`:**
   - Every exchange polynomial `P_j = M_{j,+} + M_{j,-}` is coprime to every variable `X r`.
   - Full column rank implies any two columns `j ≠ k` are `ℚ`-linearly independent, which makes
     `P_j` and `P_k` coprime in `MvPolynomial (n ⊕ n) ℤ`.
   - When `B_{jk} > 0`, the 3-step cluster variables `x₂` and `x₃` along `j → k → j` lie in
     `laurentSubalgebra (n ⊕ n)` with numerators `R₂`, `R₃` coprime to `P_j`.
3. **Strong induction on word length:** For `w = j :: k :: w''` (`j ≠ k`), Case A (`B_{jk} = 0`)
   commutes `j` and `k` and intersects the Laurent rings at `μ_j` and `μ_k`; Case B (`B_{jk} ≠ 0`)
   reduces to `B_{jk} > 0` by negating `M` and intersects the Laurent rings at `μ_j` and
   `μ_j μ_k μ_j`.
4. **Specialization `Y_i ↦ 1`:** Positivity at the all-ones point guarantees nonzero denominators
   at every step, allowing specialization from `laurentSubalgebra (n ⊕ n)` to `laurentSubalgebra n`.
-/

namespace MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonGeneral

open MathlibExt.RingTheory.ClusterAlgebra
open MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted

/-! ### Section 1: Extended exchange matrices and full column rank -/

section ExtendedMutation

variable {n : Type*} [DecidableEq n]

/-- Top `n × n` mutable block of an extended `(n ⊕ n) × n` exchange matrix. -/
private def topBlock (M : Matrix (n ⊕ n) n ℤ) : Matrix n n ℤ :=
  Matrix.of fun i j => M (Sum.inl i) j

/-- Extended matrix mutation in mutable direction `k : n`. -/
private def extMatrixMutation (k : n) (M : Matrix (n ⊕ n) n ℤ) : Matrix (n ⊕ n) n ℤ :=
  Matrix.of fun r j =>
    if r = Sum.inl k ∨ j = k then -M r j
    else if 0 < M r k ∧ 0 < M (Sum.inl k) j then M r j + M r k * M (Sum.inl k) j
    else if M r k < 0 ∧ M (Sum.inl k) j < 0 then M r j - M r k * M (Sum.inl k) j
    else M r j

private lemma extMatrixMutation_apply_of_ne {k : n} {M : Matrix (n ⊕ n) n ℤ}
    {r : n ⊕ n} {j : n} (hr : r ≠ Sum.inl k) (hj : j ≠ k) :
    extMatrixMutation k M r j =
      M r j + (max 0 (M r k) * max 0 (M (Sum.inl k) j) -
        max 0 (-M r k) * max 0 (-M (Sum.inl k) j)) := by
  simp only [extMatrixMutation, Matrix.of_apply, hr, hj, or_self, ite_false]
  rcases lt_trichotomy (M r k) 0 with ha | ha | ha <;>
    rcases lt_trichotomy (M (Sum.inl k) j) 0 with hb | hb | hb <;>
    simp [ha, hb, ha.le, hb.le, not_lt.mpr, neg_nonpos.mpr]
  ring

private lemma topBlock_extMatrixMutation (k : n) (M : Matrix (n ⊕ n) n ℤ) :
    topBlock (extMatrixMutation k M) = matrixMutation k (topBlock M) := by
  ext i j
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp [topBlock, extMatrixMutation, matrixMutation, hi, hj]
  · simp [topBlock, extMatrixMutation, matrixMutation, hi, hj]
  · simp [topBlock, extMatrixMutation, matrixMutation, hi, hj]
  · simp only [topBlock, extMatrixMutation, matrixMutation, Matrix.of_apply,
      Sum.inl.injEq, hi, hj, or_self, ite_false]
    by_cases h1 : 0 < M (Sum.inl i) k ∧ 0 < M (Sum.inl k) j
    · simp [h1]
    · by_cases h2 : M (Sum.inl i) k < 0 ∧ M (Sum.inl k) j < 0 <;> simp [h1, h2]

omit [DecidableEq n] in
private lemma skew_diag_zero {B : Matrix n n ℤ} (hB : IsSkewSymmetrizable B) (k : n) :
    B k k = 0 := by
  obtain ⟨d, hd, hdB⟩ := hB
  have h1 := hdB k k
  have hdk := hd k
  nlinarith

omit [DecidableEq n] in
private lemma skew_sign_iff {B : Matrix n n ℤ} (hB : IsSkewSymmetrizable B) (i j : n) :
    (0 < B i j ↔ B j i < 0) ∧ (B i j < 0 ↔ 0 < B j i) ∧ (B i j = 0 ↔ B j i = 0) := by
  obtain ⟨d, hd, hdB⟩ := hB
  have hdi := hd i
  have hdj := hd j
  have hij := hdB i j
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩

private lemma extMatrixMutation_extMatrixMutation (k : n) (M : Matrix (n ⊕ n) n ℤ) :
    extMatrixMutation k (extMatrixMutation k M) = M := by
  ext r j
  by_cases hrk : r = Sum.inl k
  · subst hrk; simp [extMatrixMutation]
  by_cases hjk : j = k
  · subst hjk; simp [extMatrixMutation]
  rw [extMatrixMutation_apply_of_ne hrk hjk, extMatrixMutation_apply_of_ne hrk hjk]
  have h1 : extMatrixMutation k M r k = -M r k := by simp [extMatrixMutation]
  have h2 : extMatrixMutation k M (Sum.inl k) j = -M (Sum.inl k) j := by simp [extMatrixMutation]
  rw [h1, h2, neg_neg, neg_neg]
  ring

private lemma extMatrixMutation_neg (k : n) (M : Matrix (n ⊕ n) n ℤ) :
    extMatrixMutation k (-M) = -extMatrixMutation k M := by
  ext r j
  by_cases hrk : r = Sum.inl k
  · subst hrk; simp [extMatrixMutation]
  by_cases hjk : j = k
  · subst hjk; simp [extMatrixMutation]
  rw [Matrix.neg_apply, extMatrixMutation_apply_of_ne hrk hjk,
    extMatrixMutation_apply_of_ne hrk hjk]
  simp only [Matrix.neg_apply, neg_neg]
  ring

private lemma extMatrixMutation_comm_of_zero {j k : n} {M : Matrix (n ⊕ n) n ℤ}
    (hjk : M (Sum.inl j) k = 0) (hkj : M (Sum.inl k) j = 0) :
    extMatrixMutation j (extMatrixMutation k M) = extMatrixMutation k (extMatrixMutation j M) := by
  by_cases heq : j = k
  · subst heq; rfl
  ext r s
  have hcol_j : ∀ t, (extMatrixMutation k M) t j = M t j := fun t => by
    by_cases htk : t = Sum.inl k
    · subst htk; simp [extMatrixMutation, hkj]
    · rw [extMatrixMutation_apply_of_ne htk heq, hkj]; simp
  have hcol_k : ∀ t, (extMatrixMutation j M) t k = M t k := fun t => by
    by_cases htj : t = Sum.inl j
    · subst htj; simp [extMatrixMutation, hjk]
    · rw [extMatrixMutation_apply_of_ne htj (Ne.symm heq), hjk]; simp
  have hrow_j : ∀ t, (extMatrixMutation k M) (Sum.inl j) t = M (Sum.inl j) t := fun t => by
    by_cases htk : t = k
    · subst htk; simp [extMatrixMutation, hjk]
    · have hjl : (Sum.inl j : n ⊕ n) ≠ Sum.inl k := fun h => heq (Sum.inl.inj h)
      rw [extMatrixMutation_apply_of_ne hjl htk, hjk]; simp
  have hrow_k : ∀ t, (extMatrixMutation j M) (Sum.inl k) t = M (Sum.inl k) t := fun t => by
    by_cases htj : t = j
    · subst htj; simp [extMatrixMutation, hkj]
    · have hkl : (Sum.inl k : n ⊕ n) ≠ Sum.inl j := fun h => heq (Sum.inl.inj h).symm
      rw [extMatrixMutation_apply_of_ne hkl htj, hkj]; simp
  by_cases hrj : r = Sum.inl j
  · subst hrj
    have h1 : extMatrixMutation j (extMatrixMutation k M) (Sum.inl j) s =
        -(extMatrixMutation k M) (Sum.inl j) s := by simp [extMatrixMutation]
    rw [h1, hrow_j s]
    by_cases hsk : s = k
    · rw [hsk]; simp [extMatrixMutation, hjk]
    · have hjl : (Sum.inl j : n ⊕ n) ≠ Sum.inl k := fun h => heq (Sum.inl.inj h)
      rw [extMatrixMutation_apply_of_ne hjl hsk, hcol_k]
      simp [extMatrixMutation, hjk]
  by_cases hrk : r = Sum.inl k
  · subst hrk
    have h2 : extMatrixMutation k (extMatrixMutation j M) (Sum.inl k) s =
        -(extMatrixMutation j M) (Sum.inl k) s := by simp [extMatrixMutation]
    rw [h2, hrow_k s]
    by_cases hsj : s = j
    · rw [hsj]; simp [extMatrixMutation, hkj]
    · have hkl : (Sum.inl k : n ⊕ n) ≠ Sum.inl j := fun h => heq (Sum.inl.inj h).symm
      rw [extMatrixMutation_apply_of_ne hkl hsj, hcol_j]
      simp [extMatrixMutation, hkj]
  by_cases hsj : s = j
  · rw [hsj]
    have h1 : extMatrixMutation j (extMatrixMutation k M) r j =
        -(extMatrixMutation k M) r j := by simp [extMatrixMutation]
    rw [h1, hcol_j r, extMatrixMutation_apply_of_ne hrk heq, hrow_k j]
    simp [extMatrixMutation, hkj]
  by_cases hsk : s = k
  · rw [hsk]
    have h2 : extMatrixMutation k (extMatrixMutation j M) r k =
        -(extMatrixMutation j M) r k := by simp [extMatrixMutation]
    rw [h2, hcol_k r, extMatrixMutation_apply_of_ne hrj (Ne.symm heq), hrow_j k]
    simp [extMatrixMutation, hjk]
  rw [extMatrixMutation_apply_of_ne hrj hsj, extMatrixMutation_apply_of_ne hrk hsk,
    extMatrixMutation_apply_of_ne hrk hsk, extMatrixMutation_apply_of_ne hrj hsj,
    hcol_j, hcol_k, hrow_j, hrow_k]
  ring

private def mutJ (k : n) (M : Matrix (n ⊕ n) n ℤ) : Matrix (n ⊕ n) (n ⊕ n) ℤ :=
  Matrix.of fun r s =>
    if r = s then (if r = Sum.inl k then -1 else 1)
    else if s = Sum.inl k then max 0 (M r k)
    else 0

private def mutE (k : n) (M : Matrix (n ⊕ n) n ℤ) : Matrix n n ℤ :=
  Matrix.of fun i j =>
    if i = j then (if i = k then -1 else 1)
    else if i = k then max 0 (-M (Sum.inl k) j)
    else 0

private lemma mutJ_mul_mutJ [Fintype n] (k : n) (M : Matrix (n ⊕ n) n ℤ) :
    mutJ k M * mutJ k M = 1 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.one_apply, mutJ, Matrix.of_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single r]
    · by_cases hrk : r = Sum.inl k <;> simp [hrk]
    · intro t _ htr
      by_cases htk : t = Sum.inl k
      · subst htk; simp [htr, htr.symm]
      · simp [htr, htr.symm, htk]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · by_cases hsk : s = Sum.inl k
    · subst hsk
      have hrk : r ≠ Sum.inl k := hrs
      rw [Finset.sum_eq_add r (Sum.inl k) hrk]
      · simp [hrk]
      · intro t _ ⟨htr, htk⟩
        simp [htr.symm, htk]
      · intro h; exact absurd (Finset.mem_univ r) h
      · intro h; exact absurd (Finset.mem_univ (Sum.inl k)) h
    · rw [Finset.sum_eq_zero]
      · simp [hrs]
      · intro t _
        by_cases hts : t = s
        · subst hts; simp [hrs, hsk]
        · simp [hts, hsk]

private lemma mutE_mul_mutE [Fintype n] (k : n) (M : Matrix (n ⊕ n) n ℤ) :
    mutE k M * mutE k M = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, mutE, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · by_cases hik : i = k <;> simp [hik]
    · intro t _ hti
      by_cases hik : i = k
      · subst hik; simp [hti, hti.symm]
      · simp [hti, hti.symm, hik]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · by_cases hik : i = k
    · rw [hik] at hij ⊢
      rw [Finset.sum_eq_add k j hij]
      · simp [hij, Ne.symm hij]
      · intro t _ ⟨htk, htj⟩
        simp [htk, htk.symm, htj]
      · intro h; exact absurd (Finset.mem_univ k) h
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro t _
        by_cases hti : i = t
        · subst hti; simp [hij, hik]
        · simp [hti, hik]

private lemma extMatrixMutation_eq_mul [Fintype n] (k : n) (M : Matrix (n ⊕ n) n ℤ)
    (hdiag : M (Sum.inl k) k = 0) :
    extMatrixMutation k M = mutJ k M * M * mutE k M := by
  have hJM : ∀ r j, (mutJ k M * M) r j =
      if r = Sum.inl k then -M (Sum.inl k) j else M r j + max 0 (M r k) * M (Sum.inl k) j := by
    intro r j
    simp only [Matrix.mul_apply, mutJ, Matrix.of_apply]
    by_cases hrk : r = Sum.inl k
    · subst hrk
      rw [Finset.sum_eq_single (Sum.inl k)]
      · simp
      · intro t _ htk; simp [htk, htk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_add r (Sum.inl k) hrk]
      · simp [hrk]
      · intro t _ ⟨htr, htk⟩; simp [htr.symm, htk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  ext r j
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · rw [hjk]
    rw [Finset.sum_eq_single k]
    · simp only [mutE, Matrix.of_apply, ite_true, hJM, extMatrixMutation, or_true]
      by_cases hrk : r = Sum.inl k
      · subst hrk; simp [hdiag]
      · simp [hrk, hdiag]
    · intro t _ htk
      simp [mutE, htk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_add k j (Ne.symm hjk)]
    · simp only [mutE, Matrix.of_apply, hjk, ite_false, ite_true, Ne.symm hjk, hJM]
      by_cases hrk : r = Sum.inl k
      · subst hrk; simp [extMatrixMutation, hdiag]
      · rw [extMatrixMutation_apply_of_ne hrk hjk]
        simp only [hrk, ite_false, hdiag, mul_zero, add_zero, mul_one]
        rcases lt_trichotomy (M r k) 0 with ha | ha | ha <;>
          rcases lt_trichotomy (M (Sum.inl k) j) 0 with hb | hb | hb <;>
          simp [ha, hb, ha.le, hb.le, neg_nonpos.mpr]
        ring
    · intro t _ ⟨htk, htj⟩
      simp [mutE, htk, htj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Full column rank over `ℚ` for an extended `(n ⊕ n) × n` integer matrix. -/
private def FullColRank [Fintype n] (M : Matrix (n ⊕ n) n ℤ) : Prop :=
  ∀ v : n → ℚ, (M.map (Int.cast : ℤ → ℚ)).mulVec v = 0 → v = 0

private lemma fullColRank_extMatrixMutation [Fintype n] {M : Matrix (n ⊕ n) n ℤ}
    (hF : FullColRank M) (k : n) (hdiag : M (Sum.inl k) k = 0) :
    FullColRank (extMatrixMutation k M) := by
  intro v hv
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hmul : (extMatrixMutation k M).map f =
      (mutJ k M).map f * M.map f * (mutE k M).map f := by
    rw [extMatrixMutation_eq_mul k M hdiag]
    simp [Matrix.map_mul]
  have hJ2 : (mutJ k M).map f * (mutJ k M).map f = 1 := by
    have h := congrArg (Matrix.map · f) (mutJ_mul_mutJ k M)
    simpa [Matrix.map_mul, Matrix.map_one] using h
  have hE2 : (mutE k M).map f * (mutE k M).map f = 1 := by
    have h := congrArg (Matrix.map · f) (mutE_mul_mutE k M)
    simpa [Matrix.map_mul, Matrix.map_one] using h
  have hv' : ((mutJ k M).map f * M.map f * (mutE k M).map f).mulVec v = 0 := by
    rw [← hmul]; exact hv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv'
  have hv1 : (M.map f).mulVec (((mutE k M).map f).mulVec v) = 0 := by
    have h := congrArg (fun u => ((mutJ k M).map f).mulVec u) hv'
    rw [Matrix.mulVec_mulVec, hJ2, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  have hv2 : ((mutE k M).map f).mulVec v = 0 := hF _ hv1
  have hv3 := congrArg (fun u => ((mutE k M).map f).mulVec u) hv2
  rwa [Matrix.mulVec_mulVec, hE2, Matrix.one_mulVec, Matrix.mulVec_zero] at hv3

omit [DecidableEq n] in
private lemma fullColRank_neg [Fintype n] {M : Matrix (n ⊕ n) n ℤ} (hF : FullColRank M) :
    FullColRank (-M) := by
  intro v hv
  apply hF v
  have hmap : (-M).map (Int.cast : ℤ → ℚ) = -(M.map (Int.cast : ℤ → ℚ)) := by
    ext r j; simp
  rw [hmap, Matrix.neg_mulVec, neg_eq_zero] at hv
  exact hv

/-- Principal-coefficient lift `[B; I_n]` of an `n × n` matrix `B`. -/
private def principalLift (B : Matrix n n ℤ) : Matrix (n ⊕ n) n ℤ :=
  Matrix.of fun r j => match r with
    | Sum.inl i => B i j
    | Sum.inr i => if i = j then 1 else 0

private lemma topBlock_principalLift (B : Matrix n n ℤ) :
    topBlock (principalLift B) = B := by
  ext i j; rfl

private lemma fullColRank_principalLift [Fintype n] (B : Matrix n n ℤ) :
    FullColRank (principalLift B) := by
  intro v hv
  ext i
  have h := congrFun hv (Sum.inr i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, principalLift, Matrix.of_apply,
    Pi.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [DecidableEq n] in
private lemma exists_minor_ne_zero_of_fullColRank [Fintype n] {M : Matrix (n ⊕ n) n ℤ}
    (hF : FullColRank M) {j k : n} (hjk : j ≠ k) :
    ∃ r s : n ⊕ n, M r j * M s k - M s j * M r k ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hj_ne : ∃ r : n ⊕ n, M r j ≠ 0 := by
    by_contra hj0
    push Not at hj0
    let v : n → ℚ := fun i => if i = j then 1 else 0
    have hv : (M.map (Int.cast : ℤ → ℚ)).mulVec v = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, v, Pi.zero_apply]
      rw [Finset.sum_eq_single j]
      · simp [hj0 r]
      · intro t _ htj; simp [htj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hv0 := congrFun (hF v hv) j
    simp [v] at hv0
  obtain ⟨r, hr⟩ := hj_ne
  let v : n → ℚ := fun i =>
    if i = j then (M r k : ℚ) else if i = k then -(M r j : ℚ) else 0
  have hv : (M.map (Int.cast : ℤ → ℚ)).mulVec v = 0 := by
    ext s
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [Finset.sum_eq_add j k hjk]
    · simp only [v, ite_true, Ne.symm hjk, ite_false]
      have hdet : M r j * M s k - M s j * M r k = 0 := hall r s
      have hdetQ : (M r j : ℚ) * (M s k : ℚ) - (M s j : ℚ) * (M r k : ℚ) = 0 := by
        exact_mod_cast hdet
      linarith
    · intro t _ ⟨htj, htk⟩; simp [v, htj, htk]
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro h; exact absurd (Finset.mem_univ k) h
  have hv0 : M r j = 0 := by
    have h := congrFun (hF v hv) k
    simpa [v, Ne.symm hjk] using h
  exact hr hv0

end ExtendedMutation

/-! ### Section 2: Extended seeds, field-hom commutation, and positivity at 1 -/

section ExtSeedAndEvaluation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Extended seed mutation in mutable direction `k : n` over any field `K`. -/
private def extSeedMutation {K : Type*} [Field K] (k : n)
    (s : (n ⊕ n → K) × Matrix (n ⊕ n) n ℤ) : (n ⊕ n → K) × Matrix (n ⊕ n) n ℤ :=
  (Function.update s.1 (Sum.inl k)
      ((∏ r, (if 0 < s.2 r k then s.1 r ^ (s.2 r k).toNat else 1) +
          ∏ r, (if s.2 r k < 0 then s.1 r ^ (-s.2 r k).toNat else 1)) / s.1 (Sum.inl k)),
    extMatrixMutation k s.2)

/-- Iterated extended seed mutation along a word `w : List n`. -/
private def extMutateSeq {K : Type*} [Field K] (w : List n)
    (s : (n ⊕ n → K) × Matrix (n ⊕ n) n ℤ) : (n ⊕ n → K) × Matrix (n ⊕ n) n ℤ :=
  w.foldl (fun t k => extSeedMutation k t) s

private lemma extMutateSeq_nil {K : Type*} [Field K]
    (s : (n ⊕ n → K) × Matrix (n ⊕ n) n ℤ) :
    extMutateSeq [] s = s := rfl

private lemma extMutateSeq_cons {K : Type*} [Field K] (k : n) (w : List n)
    (s : (n ⊕ n → K) × Matrix (n ⊕ n) n ℤ) :
    extMutateSeq (k :: w) s = extMutateSeq w (extSeedMutation k s) := rfl

private lemma extSeedMutation_map {K₁ K₂ : Type*} [Field K₁] [Field K₂] (Φ : K₁ →+* K₂)
    (k : n) (s : (n ⊕ n → K₁) × Matrix (n ⊕ n) n ℤ) :
    ((fun r => Φ ((extSeedMutation k s).1 r)), (extSeedMutation k s).2) =
      extSeedMutation k (fun r => Φ (s.1 r), s.2) := by
  ext r
  · simp only [extSeedMutation]
    by_cases hr : r = Sum.inl k
    · subst hr
      simp only [Function.update_self, map_div₀, map_add, map_prod]
      congr 2 <;> refine Finset.prod_congr rfl fun t _ => ?_ <;>
        split_ifs <;> simp [map_pow]
    · simp [Function.update_of_ne hr]
  · rfl

private lemma extMutateSeq_map {K₁ K₂ : Type*} [Field K₁] [Field K₂] (Φ : K₁ →+* K₂)
    (w : List n) (s : (n ⊕ n → K₁) × Matrix (n ⊕ n) n ℤ) :
    ((fun r => Φ ((extMutateSeq w s).1 r)), (extMutateSeq w s).2) =
      extMutateSeq w (fun r => Φ (s.1 r), s.2) := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    simp only [extMutateSeq_cons]
    rw [ih (extSeedMutation k s), extSeedMutation_map]

private lemma extSeedMutation_neg {K : Type*} [Field K] (k : n)
    (x : n ⊕ n → K) (M : Matrix (n ⊕ n) n ℤ) :
    extSeedMutation k (x, -M) = ((extSeedMutation k (x, M)).1, -(extSeedMutation k (x, M)).2) := by
  ext r
  · simp only [extSeedMutation]
    by_cases hr : r = Sum.inl k
    · subst hr
      simp only [Function.update_self, Matrix.neg_apply, Left.neg_pos_iff, Left.neg_neg_iff,
        neg_neg, add_comm]
    · simp [Function.update_of_ne hr]
  · simp [extSeedMutation, extMatrixMutation_neg]

private lemma extMutateSeq_neg {K : Type*} [Field K] (w : List n)
    (x : n ⊕ n → K) (M : Matrix (n ⊕ n) n ℤ) :
    (extMutateSeq w (x, -M)).1 = (extMutateSeq w (x, M)).1 := by
  induction w generalizing x M with
  | nil => rfl
  | cons k w ih =>
    simp only [extMutateSeq_cons, extSeedMutation_neg]
    exact ih _ _

private lemma extSeedMutation_involutive {K : Type*} [Field K] (k : n)
    {x : n ⊕ n → K} {M : Matrix (n ⊕ n) n ℤ} (hdiag : M (Sum.inl k) k = 0)
    (hxk : x (Sum.inl k) ≠ 0)
    (hnum : ∏ r, (if 0 < M r k then x r ^ (M r k).toNat else 1) +
        ∏ r, (if M r k < 0 then x r ^ (-M r k).toNat else 1) ≠ 0) :
    extSeedMutation k (extSeedMutation k (x, M)) = (x, M) := by
  let s₁ := extSeedMutation k (x, M)
  have hs₁_2 : s₁.2 = extMatrixMutation k M := rfl
  have hprod_pos :
      ∏ r, (if 0 < s₁.2 r k then s₁.1 r ^ (s₁.2 r k).toNat else 1) =
        ∏ r, (if M r k < 0 then x r ^ (-M r k).toNat else 1) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hs₁_2]
    simp only [extMatrixMutation, Matrix.of_apply, or_true, ite_true, Left.neg_pos_iff]
    by_cases hr : r = Sum.inl k
    · subst hr; simp [hdiag]
    · simp [s₁, extSeedMutation, Function.update_of_ne hr]
  have hprod_neg :
      ∏ r, (if s₁.2 r k < 0 then s₁.1 r ^ (-s₁.2 r k).toNat else 1) =
        ∏ r, (if 0 < M r k then x r ^ (M r k).toNat else 1) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hs₁_2]
    simp only [extMatrixMutation, Matrix.of_apply, or_true, ite_true, Left.neg_neg_iff, neg_neg]
    by_cases hr : r = Sum.inl k
    · subst hr; simp [hdiag]
    · simp [s₁, extSeedMutation, Function.update_of_ne hr]
  change extSeedMutation k s₁ = (x, M)
  ext r
  · by_cases hr : r = Sum.inl k
    · subst hr
      simp only [extSeedMutation, Function.update_self]
      rw [hprod_pos, hprod_neg, add_comm]
      have hs₁_k : s₁.1 (Sum.inl k) =
          (∏ r, (if 0 < M r k then x r ^ (M r k).toNat else 1) +
            ∏ r, (if M r k < 0 then x r ^ (-M r k).toNat else 1)) / x (Sum.inl k) := by
        simp [s₁, extSeedMutation]
      rw [hs₁_k]
      field_simp
    · simp [extSeedMutation, s₁, Function.update_of_ne hr]
  · simp [extSeedMutation, s₁, extMatrixMutation_extMatrixMutation]

private lemma extSeedMutation_comm_of_zero {K : Type*} [Field K] {j k : n}
    {x : n ⊕ n → K} {M : Matrix (n ⊕ n) n ℤ}
    (hjk : M (Sum.inl j) k = 0) (hkj : M (Sum.inl k) j = 0) :
    extSeedMutation j (extSeedMutation k (x, M)) =
      extSeedMutation k (extSeedMutation j (x, M)) := by
  by_cases heq : j = k
  · subst heq; rfl
  have hcol_j : ∀ r, (extMatrixMutation k M) r j = M r j := fun r => by
    by_cases hrk : r = Sum.inl k
    · subst hrk; simp [extMatrixMutation, hkj]
    · rw [extMatrixMutation_apply_of_ne hrk heq, hkj]; simp
  have hcol_k : ∀ r, (extMatrixMutation j M) r k = M r k := fun r => by
    by_cases hrj : r = Sum.inl j
    · subst hrj; simp [extMatrixMutation, hjk]
    · rw [extMatrixMutation_apply_of_ne hrj (Ne.symm heq), hjk]; simp
  ext r
  · simp only [extSeedMutation]
    by_cases hrj : r = Sum.inl j
    · subst hrj
      have hne : (Sum.inl j : n ⊕ n) ≠ Sum.inl k := fun h => heq (Sum.inl.inj h)
      simp only [Function.update_self, Function.update_of_ne hne]
      congr 1
      · congr 1 <;> refine Finset.prod_congr rfl fun t _ => ?_ <;>
        · rw [hcol_j t]
          by_cases htk : t = Sum.inl k
          · subst htk; simp [hkj]
          · simp [Function.update_of_ne htk]
    · by_cases hrk : r = Sum.inl k
      · subst hrk
        have hne : (Sum.inl k : n ⊕ n) ≠ Sum.inl j := fun h => heq (Sum.inl.inj h).symm
        simp only [Function.update_self, Function.update_of_ne hne]
        congr 1
        · congr 1 <;> refine Finset.prod_congr rfl fun t _ => ?_ <;>
          · rw [hcol_k t]
            by_cases htj : t = Sum.inl j
            · subst htj; simp [hjk]
            · simp [Function.update_of_ne htj]
      · simp [Function.update_of_ne hrj, Function.update_of_ne hrk]
  · simp [extSeedMutation, extMatrixMutation_comm_of_zero hjk hkj]

/-- The ambient rational function field `ℚ(X_i, Y_i)` for principal-coefficient seeds. -/
private abbrev ExtField (n : Type*) := FractionRing (MvPolynomial (n ⊕ n) ℤ)

/-- Initial extended cluster `(X_1, …, X_n, Y_1, …, Y_n)` in `ExtField n`. -/
private noncomputable abbrev extInitialCluster (n : Type*) [DecidableEq n] :
    n ⊕ n → ExtField n :=
  initialCluster (n ⊕ n)

/-- Specialization homomorphism `Y_i ↦ 1`, `X_i ↦ X_i`. -/
private noncomputable def specHom (n : Type*) :
    MvPolynomial (n ⊕ n) ℤ →+* MvPolynomial n ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun _ => 1))

/-- Evaluation at `(1, …, 1)` in `ℚ`. -/
private noncomputable def evalAllOne (σ : Type*) : MvPolynomial σ ℤ →+* ℚ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℚ) (fun _ => 1)

omit [Fintype n] [DecidableEq n] in
private lemma evalAllOne_spec (f : MvPolynomial (n ⊕ n) ℤ) :
    evalAllOne n (specHom n f) = evalAllOne (n ⊕ n) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalAllOne, specHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p r hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases r with
    | inl i => simp [evalAllOne, specHom]
    | inr i => simp [evalAllOne, specHom]

/-- Relation witnessing that an element `z : ExtField n` specializes cleanly (with positive
numerator and denominator at all-ones) to `u : FractionRing (MvPolynomial n ℤ)`. -/
private def PosSpecRel (z : ExtField n) (u : FractionRing (MvPolynomial n ℤ)) : Prop :=
  ∃ p q : MvPolynomial (n ⊕ n) ℤ, 0 < evalAllOne (n ⊕ n) p ∧ 0 < evalAllOne (n ⊕ n) q ∧
    z = algebraMap (MvPolynomial (n ⊕ n) ℤ) _ p / algebraMap (MvPolynomial (n ⊕ n) ℤ) _ q ∧
    u = algebraMap (MvPolynomial n ℤ) _ (specHom n p) /
      algebraMap (MvPolynomial n ℤ) _ (specHom n q)

omit [Fintype n] [DecidableEq n] in
private lemma posSpecRel_one : PosSpecRel (n := n) 1 1 :=
  ⟨1, 1, by simp [evalAllOne], by simp [evalAllOne], by simp, by simp⟩

omit [Fintype n] [DecidableEq n] in
private lemma posSpecRel_mul {z₁ z₂ : ExtField n} {u₁ u₂ : FractionRing (MvPolynomial n ℤ)}
    (h₁ : PosSpecRel z₁ u₁) (h₂ : PosSpecRel z₂ u₂) : PosSpecRel (z₁ * z₂) (u₁ * u₂) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hz₁, hu₁⟩ := h₁
  obtain ⟨p₂, q₂, hp₂, hq₂, hz₂, hu₂⟩ := h₂
  refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; positivity, by rw [map_mul]; positivity, ?_, ?_⟩
  · rw [hz₁, hz₂, map_mul, map_mul, div_mul_div_comm]
  · rw [hu₁, hu₂, map_mul, map_mul, map_mul, map_mul, div_mul_div_comm]

omit [Fintype n] [DecidableEq n] in
private lemma posSpecRel_pow {z : ExtField n} {u : FractionRing (MvPolynomial n ℤ)}
    (h : PosSpecRel z u) (m : ℕ) : PosSpecRel (z ^ m) (u ^ m) := by
  induction m with
  | zero => simpa using posSpecRel_one
  | succ m ih => rw [pow_succ, pow_succ]; exact posSpecRel_mul ih h

omit [Fintype n] [DecidableEq n] in
private lemma posSpecRel_add {z₁ z₂ : ExtField n} {u₁ u₂ : FractionRing (MvPolynomial n ℤ)}
    (h₁ : PosSpecRel z₁ u₁) (h₂ : PosSpecRel z₂ u₂) : PosSpecRel (z₁ + z₂) (u₁ + u₂) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hz₁, hu₁⟩ := h₁
  obtain ⟨p₂, q₂, hp₂, hq₂, hz₂, hu₂⟩ := h₂
  have hq₁_ne : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) q₁ ≠ 0 := by
    intro h0
    have : q₁ = 0 :=
      (IsFractionRing.injective (MvPolynomial (n ⊕ n) ℤ) (ExtField n)) (by simpa using h0)
    rw [this, map_zero] at hq₁; linarith
  have hq₂_ne : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) q₂ ≠ 0 := by
    intro h0
    have : q₂ = 0 :=
      (IsFractionRing.injective (MvPolynomial (n ⊕ n) ℤ) (ExtField n)) (by simpa using h0)
    rw [this, map_zero] at hq₂; linarith
  have hsq₁_ne :
      algebraMap (MvPolynomial n ℤ) (FractionRing (MvPolynomial n ℤ)) (specHom n q₁) ≠ 0 := by
    intro h0
    have : specHom n q₁ = 0 :=
      (IsFractionRing.injective (MvPolynomial n ℤ) (FractionRing (MvPolynomial n ℤ)))
        (by simpa using h0)
    have hev := evalAllOne_spec q₁
    rw [this, map_zero] at hev; linarith
  have hsq₂_ne :
      algebraMap (MvPolynomial n ℤ) (FractionRing (MvPolynomial n ℤ)) (specHom n q₂) ≠ 0 := by
    intro h0
    have : specHom n q₂ = 0 :=
      (IsFractionRing.injective (MvPolynomial n ℤ) (FractionRing (MvPolynomial n ℤ)))
        (by simpa using h0)
    have hev := evalAllOne_spec q₂
    rw [this, map_zero] at hev; linarith
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_add, map_mul, map_mul]; positivity,
    by rw [map_mul]; positivity, ?_, ?_⟩
  · rw [hz₁, hz₂, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁_ne hq₂_ne]
    ring
  · rw [hu₁, hu₂, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ hsq₁_ne hsq₂_ne]
    ring

omit [Fintype n] [DecidableEq n] in
private lemma posSpecRel_div {z₁ z₂ : ExtField n} {u₁ u₂ : FractionRing (MvPolynomial n ℤ)}
    (h₁ : PosSpecRel z₁ u₁) (h₂ : PosSpecRel z₂ u₂) : PosSpecRel (z₁ / z₂) (u₁ / u₂) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hz₁, hu₁⟩ := h₁
  obtain ⟨p₂, q₂, hp₂, hq₂, hz₂, hu₂⟩ := h₂
  refine ⟨p₁ * q₂, q₁ * p₂, by rw [map_mul]; positivity, by rw [map_mul]; positivity, ?_, ?_⟩
  · rw [hz₁, hz₂, map_mul, map_mul, div_div_div_eq]
  · rw [hu₁, hu₂, map_mul, map_mul, map_mul, map_mul, div_div_div_eq]

omit [Fintype n] [DecidableEq n] in
private lemma posSpecRel_prod {ι : Type*} (s : Finset ι) (f : ι → ExtField n)
    (g : ι → FractionRing (MvPolynomial n ℤ)) (h : ∀ i ∈ s, PosSpecRel (f i) (g i)) :
    PosSpecRel (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using posSpecRel_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact posSpecRel_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma posSpecRel_mutateSeq (M : Matrix (n ⊕ n) n ℤ) (w : List n) :
    ∀ r : n ⊕ n, PosSpecRel ((extMutateSeq w (extInitialCluster n, M)).1 r)
      (match r with
        | Sum.inl i => (mutateSeq w (initialCluster n, topBlock M)).1 i
        | Sum.inr _ => 1) := by
  suffices H : ∀ (x : n ⊕ n → ExtField n) (y : n → FractionRing (MvPolynomial n ℤ))
      (M : Matrix (n ⊕ n) n ℤ),
      (∀ r : n ⊕ n, PosSpecRel (x r) (match r with | Sum.inl i => y i | Sum.inr _ => 1)) →
      ∀ r : n ⊕ n, PosSpecRel ((extMutateSeq w (x, M)).1 r)
        (match r with | Sum.inl i => (mutateSeq w (y, topBlock M)).1 i | Sum.inr _ => 1) by
    apply H (extInitialCluster n) (initialCluster n) M
    intro r
    cases r with
    | inl i =>
      exact ⟨MvPolynomial.X (Sum.inl i), 1, by simp [evalAllOne], by simp [evalAllOne],
        by simp [extInitialCluster, initialCluster], by simp [specHom, initialCluster]⟩
    | inr i =>
      exact ⟨MvPolynomial.X (Sum.inr i), 1, by simp [evalAllOne], by simp [evalAllOne],
        by simp [extInitialCluster, initialCluster], by simp [specHom]⟩
  induction w with
  | nil => intro x y M h; exact h
  | cons k w ih =>
    intro x y M h
    simp only [extMutateSeq_cons, mutateSeq, List.foldl_cons]
    have hM' : topBlock (extMatrixMutation k M) = matrixMutation k (topBlock M) :=
      topBlock_extMatrixMutation k M
    have hstep : ∀ r : n ⊕ n, PosSpecRel ((extSeedMutation k (x, M)).1 r)
        (match r with
          | Sum.inl i => (seedMutation k (y, topBlock M)).1 i
          | Sum.inr _ => 1) := by
      intro r
      cases r with
      | inr i =>
        have hne : (Sum.inr i : n ⊕ n) ≠ Sum.inl k := Sum.inr_ne_inl
        simpa [extSeedMutation, Function.update_of_ne hne] using h (Sum.inr i)
      | inl i =>
        by_cases hik : i = k
        · subst hik
          simp only [extSeedMutation, seedMutation, Function.update_self]
          refine posSpecRel_div (posSpecRel_add ?_ ?_) (h (Sum.inl i))
          · have hsplit := Fintype.prod_sum_type
              (fun t : n ⊕ n => if 0 < M t i then x t ^ (M t i).toNat else 1)
            rw [hsplit]
            have h1 : PosSpecRel
                (∏ t : n, if 0 < M (Sum.inl t) i then
                  x (Sum.inl t) ^ (M (Sum.inl t) i).toNat else 1)
                (∏ t : n, if 0 < topBlock M t i then y t ^ (topBlock M t i).toNat else 1) := by
              refine posSpecRel_prod Finset.univ _ _ fun t _ => ?_
              have htb : topBlock M t i = M (Sum.inl t) i := rfl
              rw [htb]
              by_cases hgt : 0 < M (Sum.inl t) i
              · simp only [hgt, ↓reduceIte]
                exact posSpecRel_pow (h (Sum.inl t)) _
              · simp only [hgt, ↓reduceIte]
                exact posSpecRel_one
            have h2 : PosSpecRel
                (∏ t : n, if 0 < M (Sum.inr t) i then
                  x (Sum.inr t) ^ (M (Sum.inr t) i).toNat else 1)
                (∏ _t : n, (1 : FractionRing (MvPolynomial n ℤ))) := by
              refine posSpecRel_prod Finset.univ _ _ fun t _ => ?_
              by_cases hgt : 0 < M (Sum.inr t) i
              · simp only [hgt, ↓reduceIte]
                simpa using posSpecRel_pow (h (Sum.inr t)) _
              · simp only [hgt, ↓reduceIte]
                exact posSpecRel_one
            simpa using posSpecRel_mul h1 h2
          · have hsplit := Fintype.prod_sum_type
              (fun t : n ⊕ n => if M t i < 0 then x t ^ (-M t i).toNat else 1)
            rw [hsplit]
            have h1 : PosSpecRel
                (∏ t : n, if M (Sum.inl t) i < 0 then
                  x (Sum.inl t) ^ (-M (Sum.inl t) i).toNat else 1)
                (∏ t : n, if topBlock M t i < 0 then y t ^ (-topBlock M t i).toNat else 1) := by
              refine posSpecRel_prod Finset.univ _ _ fun t _ => ?_
              have htb : topBlock M t i = M (Sum.inl t) i := rfl
              rw [htb]
              by_cases hlt : M (Sum.inl t) i < 0
              · simp only [hlt, ↓reduceIte]
                exact posSpecRel_pow (h (Sum.inl t)) _
              · simp only [hlt, ↓reduceIte]
                exact posSpecRel_one
            have h2 : PosSpecRel
                (∏ t : n, if M (Sum.inr t) i < 0 then
                  x (Sum.inr t) ^ (-M (Sum.inr t) i).toNat else 1)
                (∏ _t : n, (1 : FractionRing (MvPolynomial n ℤ))) := by
              refine posSpecRel_prod Finset.univ _ _ fun t _ => ?_
              by_cases hlt : M (Sum.inr t) i < 0
              · simp only [hlt, ↓reduceIte]
                simpa using posSpecRel_pow (h (Sum.inr t)) _
              · simp only [hlt, ↓reduceIte]
                exact posSpecRel_one
            simpa using posSpecRel_mul h1 h2
        · have hne : (Sum.inl i : n ⊕ n) ≠ Sum.inl k := fun h => hik (Sum.inl.inj h)
          simpa [extSeedMutation, seedMutation, Function.update_of_ne hne,
            Function.update_of_ne hik] using h (Sum.inl i)
    have hrec := ih (extSeedMutation k (x, M)).1 (seedMutation k (y, topBlock M)).1
      (extMatrixMutation k M) hstep
    simpa only [extSeedMutation, seedMutation, hM', mutateSeq] using hrec

end ExtSeedAndEvaluation

/-! ### Section 3: Exchange polynomials and UFD coprimality in `MvPolynomial (n ⊕ n) ℤ` -/

section MvPolynomialUFDHelpers

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Extract a single variable `i : σ` as the univariate polynomial indeterminate over the
remaining variables. -/
private noncomputable def extractVar (i : σ) :
    MvPolynomial σ ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {x // x ≠ i} ℤ) :=
  (MvPolynomial.renameEquiv ℤ (Equiv.optionSubtypeNe i).symm).trans
    (MvPolynomial.optionEquivLeft ℤ {x // x ≠ i})

omit [Fintype σ] in
private lemma extractVar_X_self (i : σ) :
    extractVar i (MvPolynomial.X i) = Polynomial.X := by
  simp [extractVar, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_X_none]

omit [Fintype σ] in
private lemma extractVar_X_ne {i j : σ} (hji : j ≠ i) :
    extractVar i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X ⟨j, hji⟩) := by
  have h1 : (Equiv.optionSubtypeNe i).symm j = some ⟨j, hji⟩ := by
    apply (Equiv.optionSubtypeNe i).injective
    simp [Equiv.optionSubtypeNe]
  simp [extractVar, MvPolynomial.renameEquiv_apply, h1, MvPolynomial.optionEquivLeft_X_some]

omit [Fintype σ] [DecidableEq σ] in
private lemma prime_X (i : σ) : Prime (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  classical
  have hP : Prime (extractVar i (MvPolynomial.X i)) := by
    rw [extractVar_X_self]; exact Polynomial.prime_X
  refine ⟨MvPolynomial.X_ne_zero i, ?_, ?_⟩
  · intro hu
    exact hP.not_isUnit (hu.map (extractVar i))
  · intro a b hab
    have hab' : extractVar i (MvPolynomial.X i) ∣ extractVar i a * extractVar i b := by
      rw [← map_mul]; exact map_dvd (extractVar i) hab
    rcases hP.dvd_or_dvd hab' with ha | hb
    · left
      obtain ⟨q, hq⟩ := ha
      refine ⟨(extractVar i).symm q, (extractVar i).injective ?_⟩
      simpa using hq
    · right
      obtain ⟨q, hq⟩ := hb
      refine ⟨(extractVar i).symm q, (extractVar i).injective ?_⟩
      simpa using hq

/-- Positive and negative monomials of an integer exponent vector `e : σ → ℤ`. -/
private noncomputable def posMon (e : σ → ℤ) : MvPolynomial σ ℤ :=
  ∏ r, if 0 < e r then MvPolynomial.X r ^ (e r).toNat else 1

private noncomputable def negMon (e : σ → ℤ) : MvPolynomial σ ℤ :=
  ∏ r, if e r < 0 then MvPolynomial.X r ^ (-e r).toNat else 1

omit [DecidableEq σ] in
private lemma not_var_dvd_posMon_add_negMon (e : σ → ℤ) (t : σ) :
    ¬ MvPolynomial.X t ∣ posMon e + negMon e := by
  classical
  intro hdvd
  let f : σ → ℤ := fun r => if r = t then 0 else 1
  have h0 : MvPolynomial.eval f (posMon e + negMon e) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, MvPolynomial.eval_X]
    simp [f]
  have hpos_ge : 0 ≤ MvPolynomial.eval f (posMon e) := by
    rw [posMon, map_prod]
    refine Finset.prod_nonneg fun r _ => ?_
    split_ifs
    · rw [map_pow, MvPolynomial.eval_X]
      by_cases hrt : r = t <;> simp [f, hrt]
    · simp
  have hneg_ge : 0 ≤ MvPolynomial.eval f (negMon e) := by
    rw [negMon, map_prod]
    refine Finset.prod_nonneg fun r _ => ?_
    split_ifs
    · rw [map_pow, MvPolynomial.eval_X]
      by_cases hrt : r = t <;> simp [f, hrt]
    · simp
  have hone : MvPolynomial.eval f (posMon e) = 1 ∨ MvPolynomial.eval f (negMon e) = 1 := by
    by_cases ht : 0 < e t
    · right
      rw [negMon, map_prod]
      refine Finset.prod_eq_one fun r _ => ?_
      by_cases hrt : r = t
      · subst hrt
        have hnot : ¬ e r < 0 := by omega
        simp [hnot]
      · split_ifs <;> simp [f, hrt]
    · left
      rw [posMon, map_prod]
      refine Finset.prod_eq_one fun r _ => ?_
      by_cases hrt : r = t
      · subst hrt; simp [ht]
      · split_ifs <;> simp [f, hrt]
  rw [map_add] at h0
  rcases hone with h1 | h1 <;> linarith

omit [DecidableEq σ] in
private lemma posMon_add_negMon_ne_zero (e : σ → ℤ) : posMon e + negMon e ≠ 0 := by
  intro h0
  have hev := congrArg (evalAllOne σ) h0
  have h1 : evalAllOne σ (posMon e) = 1 := by
    rw [posMon, map_prod]
    refine Finset.prod_eq_one fun r _ => ?_
    split_ifs <;> simp [evalAllOne]
  have h2 : evalAllOne σ (negMon e) = 1 := by
    rw [negMon, map_prod]
    refine Finset.prod_eq_one fun r _ => ?_
    split_ifs <;> simp [evalAllOne]
  rw [map_add, map_zero, h1, h2] at hev
  norm_num at hev

omit [DecidableEq σ] in
private lemma prime_not_dvd_var_of_dvd_exch {e : σ → ℤ} {π : MvPolynomial σ ℤ}
    (hπ : Prime π) (hdvd : π ∣ posMon e + negMon e) (t : σ) : ¬ π ∣ MvPolynomial.X t := by
  intro hX
  have hprimeX : Prime (MvPolynomial.X t : MvPolynomial σ ℤ) := prime_X t
  obtain ⟨q, hq⟩ := hX
  have hqU : IsUnit q := (hprimeX.irreducible.isUnit_or_isUnit hq).resolve_left hπ.not_isUnit
  have hXπ : MvPolynomial.X t ∣ π := ⟨↑hqU.unit⁻¹, by
    rw [hq, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  exact not_var_dvd_posMon_add_negMon e t (hXπ.trans hdvd)

omit [DecidableEq σ] in
private lemma prime_not_dvd_monomial {π : MvPolynomial σ ℤ} (hπ : Prime π)
    (hvar : ∀ t : σ, ¬ π ∣ MvPolynomial.X t) (m : σ → ℕ) :
    ¬ π ∣ ∏ t : σ, MvPolynomial.X t ^ m t := by
  classical
  suffices H : ∀ s : Finset σ, ¬ π ∣ ∏ t ∈ s, MvPolynomial.X t ^ m t from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hπ.not_isUnit ∘ isUnit_of_dvd_one
  | insert t s hts ih =>
    rw [Finset.prod_insert hts]
    intro hdvd
    rcases hπ.dvd_or_dvd hdvd with ht | hs
    · exact hvar t (hπ.dvd_of_dvd_pow ht)
    · exact ih hs

omit [Fintype σ] [DecidableEq σ] in
private lemma dvd_of_dvd_mul_of_no_common_prime {a b c : MvPolynomial σ ℤ}
    (ha : a ≠ 0) (habc : a ∣ b * c) (hcop : ∀ p : MvPolynomial σ ℤ, Prime p → p ∣ a → ¬ p ∣ b) :
    a ∣ c := by
  refine UniqueFactorizationMonoid.induction_on_prime a
    (P := fun a => a ≠ 0 → ∀ b c, a ∣ b * c →
      (∀ p : MvPolynomial σ ℤ, Prime p → p ∣ a → ¬ p ∣ b) → a ∣ c)
    (fun h => absurd rfl h)
    (fun u hu _ _ _ _ _ => hu.dvd)
    (fun x p hx hp ih _ b c habc hcop => ?_)
    ha b c habc hcop
  have hpx : p ∣ p * x := dvd_mul_right p x
  have hpbc : p ∣ b * c := hpx.trans habc
  have hpc : p ∣ c := (hp.dvd_or_dvd hpbc).resolve_left (hcop p hp hpx)
  obtain ⟨c', rfl⟩ := hpc
  have hxbc' : x ∣ b * c' := by
    obtain ⟨q, hq⟩ := habc
    refine ⟨q, mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination hq
  have hxc' : x ∣ c' := ih hx b c' hxbc' (fun q hq hqx => hcop q hq (dvd_mul_of_dvd_right hqx p))
  exact mul_dvd_mul_left p hxc'

private lemma dvd_sub_pow {R : Type*} [CommRing R] {π a b : R} (h : π ∣ a - b) (m : ℕ) :
    π ∣ a ^ m - b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_of_dvd_right h (b ^ m))

private lemma dvd_sub_mul {R : Type*} [CommRing R] {π a₁ b₁ a₂ b₂ : R}
    (h₁ : π ∣ a₁ - b₁) (h₂ : π ∣ a₂ - b₂) : π ∣ a₁ * a₂ - b₁ * b₂ := by
  have heq : a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + b₂ * (a₁ - b₁) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right h₂ a₁) (dvd_mul_of_dvd_right h₁ b₂)

omit [DecidableEq σ] in
private lemma prime_dvd_elim_monomial {e₁ e₂ : σ → ℤ} {π : MvPolynomial σ ℤ}
    (hπ : Prime π) (h₁ : π ∣ posMon e₁ + negMon e₁) (h₂ : π ∣ posMon e₂ + negMon e₂)
    (c₁ c₂ : ℤ) :
    let e : σ → ℤ := fun t => c₁ * e₁ t + c₂ * e₂ t
    let ε : MvPolynomial σ ℤ := (-1 : MvPolynomial σ ℤ) ^ (c₁.natAbs + c₂.natAbs)
    π ∣ posMon e - ε * negMon e := by
  intro e ε
  have hvar : ∀ t : σ, ¬ π ∣ MvPolynomial.X t := prime_not_dvd_var_of_dvd_exch hπ h₁
  have h1p : π ∣ posMon e₁ - (-negMon e₁) := by simpa [sub_neg_eq_add] using h₁
  have h1n : π ∣ negMon e₁ - (-posMon e₁) := by simpa [sub_neg_eq_add, add_comm] using h₁
  have h2p : π ∣ posMon e₂ - (-negMon e₂) := by simpa [sub_neg_eq_add] using h₂
  have h2n : π ∣ negMon e₂ - (-posMon e₂) := by simpa [sub_neg_eq_add, add_comm] using h₂
  have hcomb : π ∣
      posMon e₁ ^ c₁.toNat * negMon e₁ ^ (-c₁).toNat *
        posMon e₂ ^ c₂.toNat * negMon e₂ ^ (-c₂).toNat -
      (-negMon e₁) ^ c₁.toNat * (-posMon e₁) ^ (-c₁).toNat *
        (-negMon e₂) ^ c₂.toNat * (-posMon e₂) ^ (-c₂).toNat :=
    dvd_sub_mul (dvd_sub_mul (dvd_sub_mul (dvd_sub_pow h1p _) (dvd_sub_pow h1n _))
      (dvd_sub_pow h2p _)) (dvd_sub_pow h2n _)
  have hneg_sign :
      (-negMon e₁) ^ c₁.toNat * (-posMon e₁) ^ (-c₁).toNat *
        (-negMon e₂) ^ c₂.toNat * (-posMon e₂) ^ (-c₂).toNat =
      ε * (negMon e₁ ^ c₁.toNat * posMon e₁ ^ (-c₁).toNat *
        negMon e₂ ^ c₂.toNat * posMon e₂ ^ (-c₂).toNat) := by
    have hsum : c₁.toNat + (-c₁).toNat + c₂.toNat + (-c₂).toNat = c₁.natAbs + c₂.natAbs := by omega
    rw [neg_pow, neg_pow, neg_pow, neg_pow]
    dsimp only [ε]
    rw [← hsum, pow_add, pow_add, pow_add]
    ring
  rw [hneg_sign] at hcomb
  -- Express both products as `G * posMon e` and `G * negMon e`.
  let L : σ → ℕ := fun t =>
    c₁.toNat * (e₁ t).toNat + (-c₁).toNat * (-e₁ t).toNat +
      c₂.toNat * (e₂ t).toNat + (-c₂).toNat * (-e₂ t).toNat
  let R : σ → ℕ := fun t =>
    c₁.toNat * (-e₁ t).toNat + (-c₁).toNat * (e₁ t).toNat +
      c₂.toNat * (-e₂ t).toNat + (-c₂).toNat * (e₂ t).toNat
  have hLR : ∀ t : σ, (L t : ℤ) - (R t : ℤ) = e t := fun t => by
    have hsplit : ∀ a : ℤ, (a.toNat : ℤ) - ((-a).toNat : ℤ) = a := fun a => by omega
    calc (L t : ℤ) - (R t : ℤ)
        = ((c₁.toNat : ℤ) - ((-c₁).toNat : ℤ)) * (((e₁ t).toNat : ℤ) - ((-e₁ t).toNat : ℤ)) +
            ((c₂.toNat : ℤ) - ((-c₂).toNat : ℤ)) * (((e₂ t).toNat : ℤ) - ((-e₂ t).toNat : ℤ)) := by
          dsimp [L, R]; ring
      _ = e t := by rw [hsplit, hsplit, hsplit, hsplit]
  have hpos_pow : ∀ (f : σ → ℤ) (m : ℕ),
      posMon f ^ m = ∏ t : σ, MvPolynomial.X t ^ (m * (f t).toNat) := fun f m => by
    rw [posMon, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs with ht
    · rw [← pow_mul, mul_comm]
    · have h0 : (f t).toNat = 0 := Int.toNat_of_nonpos (not_lt.mp ht)
      simp [h0]
  have hneg_pow : ∀ (f : σ → ℤ) (m : ℕ),
      negMon f ^ m = ∏ t : σ, MvPolynomial.X t ^ (m * (-f t).toNat) := fun f m => by
    rw [negMon, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs with ht
    · rw [← pow_mul, mul_comm]
    · have h0 : (-f t).toNat = 0 := Int.toNat_of_nonpos (by omega)
      simp [h0]
  have hLHS :
      posMon e₁ ^ c₁.toNat * negMon e₁ ^ (-c₁).toNat *
        posMon e₂ ^ c₂.toNat * negMon e₂ ^ (-c₂).toNat =
      (∏ t : σ, MvPolynomial.X t ^ min (L t) (R t)) * posMon e := by
    rw [hpos_pow, hneg_pow, hpos_pow, hneg_pow, posMon, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [← pow_add]
    have hdiff := hLR t
    split_ifs with ht
    · rw [← pow_add]; congr 1; dsimp [L, R] at hdiff ⊢; omega
    · rw [mul_one]; congr 1; dsimp [L, R] at hdiff ⊢; omega
  have hRHS :
      negMon e₁ ^ c₁.toNat * posMon e₁ ^ (-c₁).toNat *
        negMon e₂ ^ c₂.toNat * posMon e₂ ^ (-c₂).toNat =
      (∏ t : σ, MvPolynomial.X t ^ min (L t) (R t)) * negMon e := by
    rw [hneg_pow, hpos_pow, hneg_pow, hpos_pow, negMon, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [← pow_add]
    have hdiff := hLR t
    split_ifs with ht
    · rw [← pow_add]; congr 1; dsimp [L, R] at hdiff ⊢; omega
    · rw [mul_one]; congr 1; dsimp [L, R] at hdiff ⊢; omega
  rw [hLHS, hRHS, mul_left_comm ε, ← mul_sub] at hcomb
  exact (hπ.dvd_or_dvd hcomb).resolve_left (prime_not_dvd_monomial hπ hvar _)

private lemma extractVar_monomial_zero {r : σ} {e : σ → ℕ} (hr : e r = 0) :
    ∃ m : MvPolynomial {x // x ≠ r} ℤ,
      extractVar r (∏ t : σ, MvPolynomial.X t ^ e t) = Polynomial.C m := by
  refine ⟨∏ t : {x // x ≠ r}, MvPolynomial.X t ^ e t.1, ?_⟩
  rw [map_prod]
  have hsplit : (∏ t : σ, extractVar r (MvPolynomial.X t ^ e t)) =
      extractVar r (MvPolynomial.X r ^ e r) *
        ∏ t ∈ Finset.univ.erase r, extractVar r (MvPolynomial.X t ^ e t) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)).symm
  rw [hsplit, hr, pow_zero, map_one, one_mul, map_prod]
  refine Finset.prod_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
    (fun t ht => ?_)
  rw [map_pow, extractVar_X_ne (Finset.mem_erase.mp ht).1, map_pow]

private lemma extractVar_monomial_pos {r : σ} (e : σ → ℕ) :
    extractVar r (∏ t : σ, MvPolynomial.X t ^ e t) =
      Polynomial.C (∏ t : {x // x ≠ r}, MvPolynomial.X t ^ e t.1) * Polynomial.X ^ e r := by
  rw [map_prod]
  have hsplit : (∏ t : σ, extractVar r (MvPolynomial.X t ^ e t)) =
      extractVar r (MvPolynomial.X r ^ e r) *
        ∏ t ∈ Finset.univ.erase r, extractVar r (MvPolynomial.X t ^ e t) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)).symm
  rw [hsplit, map_pow, extractVar_X_self, mul_comm, map_prod]
  congr 1
  refine Finset.prod_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
    (fun t ht => ?_)
  rw [map_pow, extractVar_X_ne (Finset.mem_erase.mp ht).1, map_pow]

omit [DecidableEq σ] in
private lemma monomial_eq_prod_pow_pos (e : σ → ℤ) :
    posMon e = ∏ t : σ, MvPolynomial.X t ^ (e t).toNat := by
  rw [posMon]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs with ht
  · rfl
  · rw [Int.toNat_of_nonpos (not_lt.mp ht), pow_zero]

omit [DecidableEq σ] in
private lemma monomial_eq_prod_pow_neg (e : σ → ℤ) :
    negMon e = ∏ t : σ, MvPolynomial.X t ^ (-e t).toNat := by
  rw [negMon]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs with ht
  · rfl
  · rw [Int.toNat_of_nonpos (by omega), pow_zero]

omit [DecidableEq σ] in
private lemma extractVar_pos_sub_eps_neg_ne_zero {e : σ → ℤ} {r : σ} (hr : e r ≠ 0)
    (ε : MvPolynomial σ ℤ) (hε : ε = 1 ∨ ε = -1) :
    posMon e - ε * negMon e ≠ 0 := by
  classical
  have hrew : ∀ A B : Polynomial (MvPolynomial {x // x ≠ r} ℤ), A - (-1) * B = A + B :=
    fun _ _ => by ring
  intro h0
  have h1 := congrArg (extractVar r) h0
  rw [map_zero, map_sub, map_mul, monomial_eq_prod_pow_pos, monomial_eq_prod_pow_neg,
    extractVar_monomial_pos, extractVar_monomial_pos] at h1
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hpos0 : (e r).toNat = 0 := Int.toNat_of_nonpos hlt.le
    have hneg_pos : 0 < (-e r).toNat := by omega
    have hprod1 : evalAllOne {x // x ≠ r}
        (∏ t : {x // x ≠ r}, MvPolynomial.X t ^ (-e t.1).toNat) = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one fun _ _ => by simp [evalAllOne]
    rcases hε with rfl | rfl
    · rw [map_one, one_mul] at h1
      have hcoeff := congrArg (fun P => P.coeff (-e r).toNat) h1
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, hpos0, hneg_pos.ne',
        ite_false, ite_true, zero_sub, neg_eq_zero, Polynomial.coeff_zero] at hcoeff
      have hev := congrArg (evalAllOne {x // x ≠ r}) hcoeff
      rw [hprod1, map_zero] at hev; norm_num at hev
    · rw [map_neg, map_one, hrew] at h1
      have hcoeff := congrArg (fun P => P.coeff (-e r).toNat) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, hpos0, hneg_pos.ne',
        ite_false, ite_true, zero_add, Polynomial.coeff_zero] at hcoeff
      have hev := congrArg (evalAllOne {x // x ≠ r}) hcoeff
      rw [hprod1, map_zero] at hev; norm_num at hev
  · have hneg0 : (-e r).toNat = 0 := Int.toNat_of_nonpos (by omega)
    have hpos_pos : 0 < (e r).toNat := by omega
    have hprod1 : evalAllOne {x // x ≠ r}
        (∏ t : {x // x ≠ r}, MvPolynomial.X t ^ (e t.1).toNat) = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one fun _ _ => by simp [evalAllOne]
    rcases hε with rfl | rfl
    · rw [map_one, one_mul] at h1
      have hcoeff := congrArg (fun P => P.coeff (e r).toNat) h1
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, hneg0, hpos_pos.ne',
        ite_false, ite_true, sub_zero, Polynomial.coeff_zero] at hcoeff
      have hev := congrArg (evalAllOne {x // x ≠ r}) hcoeff
      rw [hprod1, map_zero] at hev; norm_num at hev
    · rw [map_neg, map_one, hrew] at h1
      have hcoeff := congrArg (fun P => P.coeff (e r).toNat) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, hneg0, hpos_pos.ne',
        ite_false, ite_true, add_zero, Polynomial.coeff_zero] at hcoeff
      have hev := congrArg (evalAllOne {x // x ≠ r}) hcoeff
      rw [hprod1, map_zero] at hev; norm_num at hev

omit [Fintype σ] in
private lemma extractVar_natDegree_eq_zero_of_dvd {r : σ} {π f : MvPolynomial σ ℤ}
    (hf : f ≠ 0) (hdvd : π ∣ f) (hdeg : (extractVar r f).natDegree = 0) :
    (extractVar r π).natDegree = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq' := congrArg (extractVar r) hq
  rw [map_mul] at hq'
  have hπ0 : extractVar r π ≠ 0 := fun h => by
    have hπ : π = 0 := (extractVar r).injective (by simpa using h)
    exact hf (by rw [hq, hπ, zero_mul])
  have hq0 : extractVar r q ≠ 0 := fun h => by
    have hq_zero : q = 0 := (extractVar r).injective (by simpa using h)
    exact hf (by rw [hq, hq_zero, mul_zero])
  rw [hq', Polynomial.natDegree_mul hπ0 hq0] at hdeg
  omega

omit [DecidableEq σ] in
private lemma no_common_prime_of_minor_ne_zero {e₁ e₂ : σ → ℤ} {r s : σ}
    (hminor : e₁ r * e₂ s - e₁ s * e₂ r ≠ 0)
    (π : MvPolynomial σ ℤ) (hπ : Prime π)
    (h₁ : π ∣ posMon e₁ + negMon e₁) (h₂ : π ∣ posMon e₂ + negMon e₂) : False := by
  classical
  have hrew : ∀ A B : Polynomial (MvPolynomial {x // x ≠ r} ℤ), A - (-1) * B = A + B :=
    fun _ _ => by ring
  have hvar : ∀ t : σ, ¬ π ∣ MvPolynomial.X t := prime_not_dvd_var_of_dvd_exch hπ h₁
  let f₁ : σ → ℤ := fun t => e₂ s * e₁ t + (-e₁ s) * e₂ t
  let ε₁ : MvPolynomial σ ℤ := (-1 : MvPolynomial σ ℤ) ^ ((e₂ s).natAbs + (-e₁ s).natAbs)
  have hf₁_dvd : π ∣ posMon f₁ - ε₁ * negMon f₁ := prime_dvd_elim_monomial hπ h₁ h₂ (e₂ s) (-e₁ s)
  have hf₁_s : f₁ s = 0 := by dsimp [f₁]; ring
  have hf₁_r : f₁ r ≠ 0 := by dsimp [f₁]; intro h; apply hminor; linarith
  have hε₁ : ε₁ = 1 ∨ ε₁ = -1 := by
    dsimp [ε₁]
    rcases Nat.even_or_odd ((e₂ s).natAbs + (-e₁ s).natAbs) with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  let f₂ : σ → ℤ := fun t => (-e₂ r) * e₁ t + e₁ r * e₂ t
  let ε₂ : MvPolynomial σ ℤ := (-1 : MvPolynomial σ ℤ) ^ ((-e₂ r).natAbs + (e₁ r).natAbs)
  have hf₂_dvd : π ∣ posMon f₂ - ε₂ * negMon f₂ := prime_dvd_elim_monomial hπ h₁ h₂ (-e₂ r) (e₁ r)
  have hf₂_r : f₂ r = 0 := by dsimp [f₂]; ring
  have hf₂_s : f₂ s ≠ 0 := by dsimp [f₂]; intro h; apply hminor; linarith
  have hε₂ : ε₂ = 1 ∨ ε₂ = -1 := by
    dsimp [ε₂]
    rcases Nat.even_or_odd ((-e₂ r).natAbs + (e₁ r).natAbs) with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have hf₂_deg : (extractVar r (posMon f₂ - ε₂ * negMon f₂)).natDegree = 0 := by
    rw [map_sub, map_mul, monomial_eq_prod_pow_pos, monomial_eq_prod_pow_neg]
    obtain ⟨m₁, hm₁⟩ := extractVar_monomial_zero (r := r) (e := fun t => (f₂ t).toNat)
      (by simp [hf₂_r])
    obtain ⟨m₂, hm₂⟩ := extractVar_monomial_zero (r := r) (e := fun t => (-f₂ t).toNat)
      (by simp [hf₂_r])
    rw [hm₁, hm₂]
    rcases hε₂ with h | h <;> rw [h]
    · simp only [map_one, one_mul, ← map_sub, Polynomial.natDegree_C]
    · rw [map_neg, map_one, hrew, ← map_add]
      exact Polynomial.natDegree_C _
  have hf₂_ne : posMon f₂ - ε₂ * negMon f₂ ≠ 0 :=
    extractVar_pos_sub_eps_neg_ne_zero hf₂_s ε₂ hε₂
  have hπ_deg_r : (extractVar r π).natDegree = 0 :=
    extractVar_natDegree_eq_zero_of_dvd hf₂_ne hf₂_dvd hf₂_deg
  have hπC : extractVar r π = Polynomial.C ((extractVar r π).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hπ_deg_r
  obtain ⟨q, hq⟩ := hf₁_dvd
  have hcoeff_dvd : ∀ d : ℕ, (extractVar r π).coeff 0 ∣
      (extractVar r (posMon f₁ - ε₁ * negMon f₁)).coeff d := fun d => by
    refine ⟨(extractVar r q).coeff d, ?_⟩
    have hc := congrArg (fun P => P.coeff d) (congrArg (extractVar r) hq)
    rw [map_mul, hπC, Polynomial.coeff_C_mul] at hc
    exact hc
  have hlift_mon : ∀ (m : σ → ℕ), m r = 0 →
      (extractVar r π).coeff 0 ∣ (∏ t : {x // x ≠ r}, MvPolynomial.X t ^ m t.1) → False := by
    intro m hmr hd
    obtain ⟨u, hu⟩ := hd
    have huC : extractVar r (∏ t : σ, MvPolynomial.X t ^ m t) =
        extractVar r π * Polynomial.C u := by
      rw [extractVar_monomial_pos, hmr, pow_zero, mul_one, hπC, ← map_mul, ← hu]
    have hπ_mon : π ∣ ∏ t : σ, MvPolynomial.X t ^ m t :=
      ⟨(extractVar r).symm (Polynomial.C u),
        (extractVar r).injective (by simp [huC])⟩
    exact prime_not_dvd_monomial hπ hvar m hπ_mon
  rcases lt_or_gt_of_ne hf₁_r with hlt | hgt
  · have hpos0 : (f₁ r).toNat = 0 := Int.toNat_of_nonpos hlt.le
    have hneg_pos : 0 < (-f₁ r).toNat := by omega
    have hd := hcoeff_dvd (-f₁ r).toNat
    rw [map_sub, map_mul, monomial_eq_prod_pow_pos, monomial_eq_prod_pow_neg,
      extractVar_monomial_pos, extractVar_monomial_pos] at hd
    have hprod_eq : (∏ t : {x // x ≠ r}, MvPolynomial.X t ^ (-f₁ t.1).toNat :
          MvPolynomial {x // x ≠ r} ℤ) =
        ∏ t : {x // x ≠ r}, MvPolynomial.X t ^ (if t.1 = r then 0 else (-f₁ t.1).toNat) :=
      Finset.prod_congr rfl fun t _ => by simp [t.2]
    rcases hε₁ with h | h <;> rw [h] at hd
    · simp only [map_one, one_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        hpos0, hneg_pos.ne', ite_false, ite_true, zero_sub, dvd_neg] at hd
      rw [hprod_eq] at hd
      exact hlift_mon (fun t => if t = r then 0 else (-f₁ t).toNat) (by simp) hd
    · rw [map_neg, map_one, hrew] at hd
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        hpos0, hneg_pos.ne', ite_false, ite_true, zero_add] at hd
      rw [hprod_eq] at hd
      exact hlift_mon (fun t => if t = r then 0 else (-f₁ t).toNat) (by simp) hd
  · have hneg0 : (-f₁ r).toNat = 0 := Int.toNat_of_nonpos (by omega)
    have hpos_pos : 0 < (f₁ r).toNat := by omega
    have hd := hcoeff_dvd (f₁ r).toNat
    rw [map_sub, map_mul, monomial_eq_prod_pow_pos, monomial_eq_prod_pow_neg,
      extractVar_monomial_pos, extractVar_monomial_pos] at hd
    have hprod_eq : (∏ t : {x // x ≠ r}, MvPolynomial.X t ^ (f₁ t.1).toNat :
          MvPolynomial {x // x ≠ r} ℤ) =
        ∏ t : {x // x ≠ r}, MvPolynomial.X t ^ (if t.1 = r then 0 else (f₁ t.1).toNat) :=
      Finset.prod_congr rfl fun t _ => by simp [t.2]
    rcases hε₁ with h | h <;> rw [h] at hd
    · simp only [map_one, one_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        hneg0, hpos_pos.ne', ite_false, ite_true, sub_zero] at hd
      rw [hprod_eq] at hd
      exact hlift_mon (fun t => if t = r then 0 else (f₁ t).toNat) (by simp) hd
    · rw [map_neg, map_one, hrew] at hd
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        hneg0, hpos_pos.ne', ite_false, ite_true, add_zero] at hd
      rw [hprod_eq] at hd
      exact hlift_mon (fun t => if t = r then 0 else (f₁ t).toNat) (by simp) hd

private lemma mem_laurentSubalgebra_iff_div_monomial {z : FractionRing (MvPolynomial σ ℤ)} :
    z ∈ laurentSubalgebra σ ↔
      ∃ (f : MvPolynomial σ ℤ) (e : σ → ℕ),
        z = algebraMap (MvPolynomial σ ℤ) _ f /
          algebraMap (MvPolynomial σ ℤ) _ (∏ r : σ, MvPolynomial.X r ^ e r) := by
  constructor
  · intro hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.X i, fun _ => 0, by simp [initialCluster]⟩
      · refine ⟨1, fun r => if r = i then 1 else 0, ?_⟩
        rw [Finset.prod_eq_single i]
        · simp [initialCluster, one_div]
        · intro r _ hri; simp [hri]
        · intro h; exact absurd (Finset.mem_univ i) h
    · intro a
      exact ⟨MvPolynomial.C a, fun _ => 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
    · rintro x y _ _ ⟨f₁, e₁, rfl⟩ ⟨f₂, e₂, rfl⟩
      have hne : ∀ (e : σ → ℕ),
          algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ))
            (∏ r : σ, MvPolynomial.X r ^ e r) ≠ 0 := fun e => by
        rw [map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
        rw [map_pow]
        refine pow_ne_zero _ fun h0 => MvPolynomial.X_ne_zero (R := ℤ) r ?_
        exact (IsFractionRing.injective (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)))
          (by rw [map_zero]; exact h0)
      refine ⟨f₁ * (∏ r, MvPolynomial.X r ^ e₂ r) + f₂ * (∏ r, MvPolynomial.X r ^ e₁ r),
        fun r => e₁ r + e₂ r, ?_⟩
      have hprod : (∏ r : σ, MvPolynomial.X r ^ (e₁ r + e₂ r) : MvPolynomial σ ℤ) =
          (∏ r : σ, MvPolynomial.X r ^ e₁ r) * (∏ r : σ, MvPolynomial.X r ^ e₂ r) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ =>
          pow_add (MvPolynomial.X r : MvPolynomial σ ℤ) (e₁ r) (e₂ r)
      rw [div_add_div _ _ (hne e₁) (hne e₂), hprod, map_add, map_mul, map_mul, map_mul]
      ring
    · rintro x y _ _ ⟨f₁, e₁, rfl⟩ ⟨f₂, e₂, rfl⟩
      refine ⟨f₁ * f₂, fun r => e₁ r + e₂ r, ?_⟩
      have hprod : (∏ r : σ, MvPolynomial.X r ^ (e₁ r + e₂ r) : MvPolynomial σ ℤ) =
          (∏ r : σ, MvPolynomial.X r ^ e₁ r) * (∏ r : σ, MvPolynomial.X r ^ e₂ r) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ =>
          pow_add (MvPolynomial.X r : MvPolynomial σ ℤ) (e₁ r) (e₂ r)
      rw [hprod, map_mul, map_mul, div_mul_div_comm]
  · rintro ⟨f, e, rfl⟩
    have hf : algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)) f ∈
        laurentSubalgebra σ := by
      induction f using MvPolynomial.induction_on with
      | C a =>
        rw [show algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ))
            (MvPolynomial.C a) = algebraMap ℤ _ a from rfl]
        exact algebraMap_mem _ a
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
    have hinv : (algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ))
        (∏ r : σ, MvPolynomial.X r ^ e r))⁻¹ ∈ laurentSubalgebra σ := by
      rw [map_prod, ← Finset.prod_inv_distrib]
      refine prod_mem fun r _ => ?_
      rw [map_pow, ← inv_pow]
      exact pow_mem (Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)) _
    rw [div_eq_mul_inv]
    exact mul_mem hf hinv

end MvPolynomialUFDHelpers

/-! ### Section 4: Birational mutation homomorphisms and three-step coprimality -/

section BirationalAndThreeStep

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exchange polynomial `P_k = M_{k,+} + M_{k,-}` in `MvPolynomial (n ⊕ n) ℤ`. -/
private noncomputable def exchPoly (M : Matrix (n ⊕ n) n ℤ) (k : n) :
    MvPolynomial (n ⊕ n) ℤ :=
  posMon (fun r => M r k) + negMon (fun r => M r k)

omit [DecidableEq n] in
private lemma exchPoly_ne_zero (M : Matrix (n ⊕ n) n ℤ) (k : n) : exchPoly M k ≠ 0 :=
  posMon_add_negMon_ne_zero (fun r => M r k)

private lemma algebraMap_ne_zero_of_ne_zero {σ : Type*} {f : MvPolynomial σ ℤ} (hf : f ≠ 0) :
    algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)) f ≠ 0 := fun h0 =>
  hf ((IsFractionRing.injective (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)))
    (by simpa using h0))

private lemma algebraMap_monomial_ne_zero {σ : Type*} [Fintype σ] (e : σ → ℕ) :
    algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ))
      (∏ r : σ, MvPolynomial.X r ^ e r) ≠ 0 := by
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
  rw [map_pow]
  exact pow_ne_zero _ (algebraMap_ne_zero_of_ne_zero (MvPolynomial.X_ne_zero r))

private lemma extSeedMutation_initial_self (M : Matrix (n ⊕ n) n ℤ) (k : n) :
    (extSeedMutation k (extInitialCluster n, M)).1 (Sum.inl k) =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (exchPoly M k) /
        algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X (Sum.inl k)) := by
  simp only [extSeedMutation, Function.update_self, exchPoly, posMon, negMon, map_add, map_prod]
  congr 1
  congr 1 <;> refine Finset.prod_congr rfl fun r _ => ?_ <;> split_ifs <;>
    simp [extInitialCluster, initialCluster]

private lemma extSeedMutation_initial_ne (M : Matrix (n ⊕ n) n ℤ) (k : n) {r : n ⊕ n}
    (hr : r ≠ Sum.inl k) :
    (extSeedMutation k (extInitialCluster n, M)).1 r =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X r) := by
  simp [extSeedMutation, Function.update_of_ne hr, extInitialCluster, initialCluster]

private lemma extractVar_exchPoly_natDegree_zero {M : Matrix (n ⊕ n) n ℤ} {k : n}
    (hdiag : M (Sum.inl k) k = 0) :
    (extractVar (Sum.inl k) (exchPoly M k)).natDegree = 0 := by
  rw [exchPoly, map_add, monomial_eq_prod_pow_pos, monomial_eq_prod_pow_neg]
  obtain ⟨m₁, hm₁⟩ := extractVar_monomial_zero (r := Sum.inl k)
    (e := fun r => (M r k).toNat) (by simp [hdiag])
  obtain ⟨m₂, hm₂⟩ := extractVar_monomial_zero (r := Sum.inl k)
    (e := fun r => (-M r k).toNat) (by simp [hdiag])
  rw [hm₁, hm₂, ← map_add, Polynomial.natDegree_C]

omit [Fintype n] in
private lemma extractVar_rename_subtype (i : n ⊕ n)
    (c : MvPolynomial {x : n ⊕ n // x ≠ i} ℤ) :
    extractVar i (MvPolynomial.rename Subtype.val c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [extractVar]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p r hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, hp, extractVar_X_ne r.2, ← map_mul]

private noncomputable def mutPolyHom (M : Matrix (n ⊕ n) n ℤ) (k : n) :
    MvPolynomial (n ⊕ n) ℤ →+* ExtField n :=
  MvPolynomial.eval₂Hom (algebraMap ℤ (ExtField n))
    (extSeedMutation k (extInitialCluster n, M)).1

private lemma mutPolyHom_rename_subtype (M : Matrix (n ⊕ n) n ℤ) (k : n)
    (c : MvPolynomial {x : n ⊕ n // x ≠ Sum.inl k} ℤ) :
    mutPolyHom M k (MvPolynomial.rename Subtype.val c) =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.rename Subtype.val c) := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    simp [mutPolyHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p r hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, hp, map_mul]
    congr 1
    simp [mutPolyHom, extSeedMutation_initial_ne M k r.2]

private lemma mutPolyHom_injective {M : Matrix (n ⊕ n) n ℤ} {k : n}
    (hdiag : M (Sum.inl k) k = 0) : Function.Injective (mutPolyHom M k) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  set g := extractVar (Sum.inl k) f
  set d := g.natDegree
  have hf_sum : f = ∑ m ∈ Finset.range (d + 1),
      MvPolynomial.rename Subtype.val (g.coeff m) * MvPolynomial.X (Sum.inl k) ^ m := by
    apply (extractVar (Sum.inl k)).injective
    rw [map_sum]
    calc g = ∑ m ∈ Finset.range (d + 1), Polynomial.C (g.coeff m) * Polynomial.X ^ m :=
          Polynomial.as_sum_range_C_mul_X_pow g
      _ = ∑ m ∈ Finset.range (d + 1),
            extractVar (Sum.inl k) (MvPolynomial.rename Subtype.val (g.coeff m) *
              MvPolynomial.X (Sum.inl k) ^ m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul, extractVar_rename_subtype, map_pow, extractVar_X_self]
  have hXk_ne : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
      (MvPolynomial.X (Sum.inl k)) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (MvPolynomial.X_ne_zero _)
  have hcleared : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
      (∑ m ∈ Finset.range (d + 1),
        MvPolynomial.rename Subtype.val (g.coeff m) * exchPoly M k ^ m *
          MvPolynomial.X (Sum.inl k) ^ (d - m)) = 0 := by
    have hmul : mutPolyHom M k f *
        algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X (Sum.inl k)) ^ d = 0 := by
      rw [hf, zero_mul]
    rw [hf_sum, map_sum, Finset.sum_mul] at hmul
    rw [map_sum, ← hmul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [map_mul, map_mul, map_mul, mutPolyHom_rename_subtype, map_pow, map_pow, map_pow]
    simp only [mutPolyHom, MvPolynomial.eval₂Hom_X', extSeedMutation_initial_self]
    rw [div_pow]
    have hpow_split : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
        (MvPolynomial.X (Sum.inl k)) ^ d =
        algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X (Sum.inl k)) ^ m *
          algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
            (MvPolynomial.X (Sum.inl k)) ^ (d - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmd]
    rw [hpow_split]
    field_simp [pow_ne_zero m hXk_ne]
  have hpoly0 : ∑ m ∈ Finset.range (d + 1),
      MvPolynomial.rename Subtype.val (g.coeff m) * exchPoly M k ^ m *
        MvPolynomial.X (Sum.inl k) ^ (d - m) = 0 :=
    (IsFractionRing.injective (MvPolynomial (n ⊕ n) ℤ) (ExtField n)) (by simpa using hcleared)
  have hpC : extractVar (Sum.inl k) (exchPoly M k) =
      Polynomial.C ((extractVar (Sum.inl k) (exchPoly M k)).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (extractVar_exchPoly_natDegree_zero hdiag)
  set p₀ := (extractVar (Sum.inl k) (exchPoly M k)).coeff 0
  have hp₀_ne : p₀ ≠ 0 := by
    intro hp0
    have : extractVar (Sum.inl k) (exchPoly M k) = 0 := by rw [hpC, hp0, map_zero]
    exact exchPoly_ne_zero M k ((extractVar (Sum.inl k)).injective (by simpa using this))
  have hex0 := congrArg (extractVar (Sum.inl k)) hpoly0
  rw [map_zero, map_sum] at hex0
  have hcoeff_sum : ∀ (s : Finset ℕ)
      (F : ℕ → Polynomial (MvPolynomial {x : n ⊕ n // x ≠ Sum.inl k} ℤ))
      (r : ℕ), (∑ j ∈ s, F j).coeff r = ∑ j ∈ s, (F j).coeff r := by
    intro s F r
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Polynomial.coeff_add, ih, Finset.sum_insert has]
  have hg_coeff : ∀ m ≤ d, g.coeff m = 0 := by
    intro m hmd
    have hc := congrArg (fun P => P.coeff (d - m)) hex0
    rw [Polynomial.coeff_zero, hcoeff_sum] at hc
    have hterm : ∀ j ∈ Finset.range (d + 1),
        (extractVar (Sum.inl k)
          (MvPolynomial.rename Subtype.val (g.coeff j) * exchPoly M k ^ j *
            MvPolynomial.X (Sum.inl k) ^ (d - j))).coeff (d - m) =
        if j = m then g.coeff m * p₀ ^ m else 0 := by
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_mul, map_mul, extractVar_rename_subtype, map_pow, hpC, ← map_pow, ← map_mul,
        map_pow, extractVar_X_self, Polynomial.coeff_C_mul_X_pow]
      by_cases hjm : j = m
      · subst hjm; simp
      · have hne : d - m ≠ d - j := by omega
        simp [hjm, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (d + 1)) m] at hc
    simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hmd), ite_true] at hc
    exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero m hp₀_ne)
  have hg0 : g = 0 := by
    ext m
    by_cases hmd : m ≤ d
    · simp [hg_coeff m hmd]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hmd)]
  exact (extractVar (Sum.inl k)).injective (by simpa [g] using hg0)

/-- Birational field automorphism of `ExtField n` induced by seed mutation at `k`. -/
private noncomputable def mutHom (M : Matrix (n ⊕ n) n ℤ) (k : n)
    (hdiag : M (Sum.inl k) k = 0) : ExtField n →+* ExtField n :=
  IsFractionRing.lift (mutPolyHom_injective hdiag)

private lemma mutHom_algebraMap (M : Matrix (n ⊕ n) n ℤ) (k : n)
    (hdiag : M (Sum.inl k) k = 0) (f : MvPolynomial (n ⊕ n) ℤ) :
    mutHom M k hdiag (algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) f) =
      mutPolyHom M k f :=
  IsFractionRing.lift_algebraMap (mutPolyHom_injective hdiag) f

private lemma mutHom_extInitialCluster (M : Matrix (n ⊕ n) n ℤ) (k : n)
    (hdiag : M (Sum.inl k) k = 0) (r : n ⊕ n) :
    mutHom M k hdiag (extInitialCluster n r) =
      (extSeedMutation k (extInitialCluster n, M)).1 r := by
  simp [extInitialCluster, initialCluster, mutHom_algebraMap, mutPolyHom]

private lemma extMutateSeq_cons_eq_mutHom (M : Matrix (n ⊕ n) n ℤ) (k : n)
    (hdiag : M (Sum.inl k) k = 0) (w : List n) (r : n ⊕ n) :
    (extMutateSeq (k :: w) (extInitialCluster n, M)).1 r =
      mutHom M k hdiag ((extMutateSeq w (extInitialCluster n, extMatrixMutation k M)).1 r) := by
  rw [extMutateSeq_cons]
  have hmap := congrArg Prod.fst
    (extMutateSeq_map (mutHom M k hdiag) w (extInitialCluster n, extMatrixMutation k M))
  have hseed : (fun t => mutHom M k hdiag (extInitialCluster n t), extMatrixMutation k M) =
      extSeedMutation k (extInitialCluster n, M) := by
    refine Prod.ext ?_ rfl
    funext t
    exact mutHom_extInitialCluster M k hdiag t
  rw [hseed] at hmap
  exact (congrFun hmap r).symm

/-- General denominator-form transfer for any ring hom `Φ : ExtField n →+* ExtField n`
applied to a Laurent polynomial. -/
private lemma map_mem_laurent_denom_form (Φ : ExtField n →+* ExtField n)
    (D : MvPolynomial (n ⊕ n) ℤ) (hD : D ≠ 0)
    (hX : ∀ r : n ⊕ n, ∃ (num : MvPolynomial (n ⊕ n) ℤ) (e : n ⊕ n → ℕ),
      Φ (extInitialCluster n r) =
        algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) num /
          algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (∏ t, MvPolynomial.X t ^ e t))
    (hXinv : ∀ r : n ⊕ n, ∃ (num : MvPolynomial (n ⊕ n) ℤ) (e : n ⊕ n → ℕ) (a : ℕ),
      (Φ (extInitialCluster n r))⁻¹ =
        algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) num /
          algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
            ((∏ t, MvPolynomial.X t ^ e t) * D ^ a))
    {z : ExtField n} (hz : z ∈ laurentSubalgebra (n ⊕ n)) :
    ∃ (f : MvPolynomial (n ⊕ n) ℤ) (e : n ⊕ n → ℕ) (a : ℕ),
      Φ z = algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) f /
        algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
          ((∏ t, MvPolynomial.X t ^ e t) * D ^ a) := by
  have hden_ne : ∀ (e : n ⊕ n → ℕ) (a : ℕ),
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
        ((∏ t, MvPolynomial.X t ^ e t) * D ^ a) ≠ 0 := fun e a => by
    rw [map_mul, map_pow]
    exact mul_ne_zero (algebraMap_monomial_ne_zero e)
      (pow_ne_zero a (algebraMap_ne_zero_of_ne_zero hD))
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro x (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · obtain ⟨num, e, hnum⟩ := hX r
      exact ⟨num, e, 0, by simpa using hnum⟩
    · rw [map_inv₀]
      exact hXinv r
  · intro c
    refine ⟨MvPolynomial.C c, fun _ => 0, 0, ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  · rintro x y _ _ ⟨f₁, e₁, a₁, hx⟩ ⟨f₂, e₂, a₂, hy⟩
    refine ⟨f₁ * ((∏ t, MvPolynomial.X t ^ e₂ t) * D ^ a₂) +
        f₂ * ((∏ t, MvPolynomial.X t ^ e₁ t) * D ^ a₁),
      fun t => e₁ t + e₂ t, a₁ + a₂, ?_⟩
    have hprod : (∏ t : n ⊕ n, MvPolynomial.X t ^ (e₁ t + e₂ t)) * D ^ (a₁ + a₂) =
        ((∏ t, MvPolynomial.X t ^ e₁ t) * D ^ a₁) *
          ((∏ t, MvPolynomial.X t ^ e₂ t) * D ^ a₂) := by
      have hm : (∏ t : n ⊕ n, MvPolynomial.X t ^ (e₁ t + e₂ t) : MvPolynomial (n ⊕ n) ℤ) =
          (∏ t, MvPolynomial.X t ^ e₁ t) * (∏ t, MvPolynomial.X t ^ e₂ t) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ =>
          pow_add (MvPolynomial.X t : MvPolynomial (n ⊕ n) ℤ) (e₁ t) (e₂ t)
      rw [hm, pow_add]; ring
    rw [map_add, hx, hy, div_add_div _ _ (hden_ne e₁ a₁) (hden_ne e₂ a₂),
      ← map_mul, ← map_mul, ← map_add, ← map_mul, ← hprod]
    congr 1; congr 1; ring
  · rintro x y _ _ ⟨f₁, e₁, a₁, hx⟩ ⟨f₂, e₂, a₂, hy⟩
    refine ⟨f₁ * f₂, fun t => e₁ t + e₂ t, a₁ + a₂, ?_⟩
    have hprod : (∏ t : n ⊕ n, MvPolynomial.X t ^ (e₁ t + e₂ t)) * D ^ (a₁ + a₂) =
        ((∏ t, MvPolynomial.X t ^ e₁ t) * D ^ a₁) *
          ((∏ t, MvPolynomial.X t ^ e₂ t) * D ^ a₂) := by
      have hm : (∏ t : n ⊕ n, MvPolynomial.X t ^ (e₁ t + e₂ t) : MvPolynomial (n ⊕ n) ℤ) =
          (∏ t, MvPolynomial.X t ^ e₁ t) * (∏ t, MvPolynomial.X t ^ e₂ t) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ =>
          pow_add (MvPolynomial.X t : MvPolynomial (n ⊕ n) ℤ) (e₁ t) (e₂ t)
      rw [hm, pow_add]; ring
    rw [map_mul, hx, hy, div_mul_div_comm, ← map_mul, ← map_mul, ← hprod]

private lemma prod_single_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (r : σ) (m : ℕ) :
    (∏ t : σ, MvPolynomial.X t ^ (if t = r then m else 0) : MvPolynomial σ ℤ) =
      MvPolynomial.X r ^ m := by
  rw [Finset.prod_eq_single r]
  · simp
  · intro t _ htr; simp [htr]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma mutHom_denom_form (M : Matrix (n ⊕ n) n ℤ) (k : n)
    (hdiag : M (Sum.inl k) k = 0) {z : ExtField n} (hz : z ∈ laurentSubalgebra (n ⊕ n)) :
    ∃ (f : MvPolynomial (n ⊕ n) ℤ) (e : n ⊕ n → ℕ) (a : ℕ),
      mutHom M k hdiag z = algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) f /
        algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
          ((∏ t, MvPolynomial.X t ^ e t) * exchPoly M k ^ a) := by
  refine map_mem_laurent_denom_form (mutHom M k hdiag) (exchPoly M k)
    (exchPoly_ne_zero M k) ?_ ?_ hz
  · intro r
    rw [mutHom_extInitialCluster]
    by_cases hr : r = Sum.inl k
    · subst hr
      refine ⟨exchPoly M k, fun t => if t = Sum.inl k then 1 else 0, ?_⟩
      rw [prod_single_pow, pow_one, extSeedMutation_initial_self]
    · refine ⟨MvPolynomial.X r, fun _ => 0, ?_⟩
      rw [extSeedMutation_initial_ne M k hr]; simp
  · intro r
    rw [mutHom_extInitialCluster]
    by_cases hr : r = Sum.inl k
    · subst hr
      refine ⟨MvPolynomial.X (Sum.inl k), fun _ => 0, 1, ?_⟩
      rw [extSeedMutation_initial_self, inv_div]; simp
    · refine ⟨1, fun t => if t = r then 1 else 0, 0, ?_⟩
      rw [extSeedMutation_initial_ne M k hr, prod_single_pow]; simp [one_div]

private lemma add_pow_sub_pow_eq {R : Type*} [CommRing R] (a b : R) (c : ℕ) :
    (a + b) ^ c = a ^ c + b * ∑ m ∈ Finset.range c, (a + b) ^ m * a ^ (c - 1 - m) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift : ∑ m ∈ Finset.range c, (a + b) ^ m * a ^ (c - m) =
        a * ∑ m ∈ Finset.range c, (a + b) ^ m * a ^ (c - 1 - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmc : m < c := Finset.mem_range.mp hm
      have hexp : c - m = (c - 1 - m) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hshift]
    linear_combination a * ih

private lemma dvd_geom_sum_sub {R : Type*} [CommRing R] {P a b : R} (hP : P ∣ b) (c : ℕ) :
    P ∣ (∑ m ∈ Finset.range c, (a + b) ^ m * a ^ (c - 1 - m)) - (c : R) * a ^ (c - 1) := by
  by_cases hc : c = 0
  · subst hc; simp
  have hpow : ∀ m : ℕ, P ∣ (a + b) ^ m - a ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      have hstep : (a + b) ^ (k + 1) - a ^ (k + 1) =
          ((a + b) ^ k - a ^ k) * a + (a + b) ^ k * b := by
        rw [pow_succ, pow_succ]; ring
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_left ihk a) (dvd_mul_of_dvd_right hP _)
  have hterm : ∀ m ∈ Finset.range c, P ∣ (a + b) ^ m * a ^ (c - 1 - m) - a ^ (c - 1) := by
    intro m hm
    have hmc : m < c := Finset.mem_range.mp hm
    have hexp : m + (c - 1 - m) = c - 1 := by omega
    have hmul : (a + b) ^ m * a ^ (c - 1 - m) - a ^ (c - 1) =
        ((a + b) ^ m - a ^ m) * a ^ (c - 1 - m) := by
      rw [sub_mul, ← pow_add, hexp]
    rw [hmul]
    exact dvd_mul_of_dvd_left (hpow m) _
  have hsum : (∑ m ∈ Finset.range c, (a + b) ^ m * a ^ (c - 1 - m)) - (c : R) * a ^ (c - 1) =
      ∑ m ∈ Finset.range c, ((a + b) ^ m * a ^ (c - 1 - m) - a ^ (c - 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  exact Finset.dvd_sum hterm

private lemma prod_two_pow {σ : Type*} [Fintype σ] [DecidableEq σ] {r₁ r₂ : σ}
    (hne : r₁ ≠ r₂) (m₁ m₂ : ℕ) :
    (∏ t : σ, MvPolynomial.X t ^ (if t = r₁ then m₁ else if t = r₂ then m₂ else 0) :
        MvPolynomial σ ℤ) =
      MvPolynomial.X r₁ ^ m₁ * MvPolynomial.X r₂ ^ m₂ := by
  rw [Finset.prod_eq_mul r₁ r₂ hne]
  · simp [hne.symm]
  · intro t _ ⟨ht₁, ht₂⟩; simp [ht₁, ht₂]
  · intro h; exact absurd (Finset.mem_univ r₁) h
  · intro h; exact absurd (Finset.mem_univ r₂) h

private lemma threeStep_poly_coprime {j : n} {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    {Pj : MvPolynomial (n ⊕ n) ℤ} (hPj_ne : Pj ≠ 0)
    (hPj_deg : (extractVar (Sum.inl j) Pj).natDegree = 0)
    (hPj_noX : ∀ π, Prime π → π ∣ Pj → ∀ t, ¬ π ∣ MvPolynomial.X t)
    {a2E a1E wmE a2pE : n ⊕ n → ℕ}
    (ha2j : a2E (Sum.inl j) = 0) (ha1j : a1E (Sum.inl j) = 0)
    (hwmj : wmE (Sum.inl j) = 0) (ha2pj : a2pE (Sum.inl j) = 0) :
    let Xj : MvPolynomial (n ⊕ n) ℤ := MvPolynomial.X (Sum.inl j)
    let A₂ := ∏ r, MvPolynomial.X r ^ a2E r
    let A₁ := ∏ r, MvPolynomial.X r ^ a1E r
    let Wm := ∏ r, MvPolynomial.X r ^ wmE r
    let A₂' := ∏ r, MvPolynomial.X r ^ a2pE r
    let R₂ := A₂ * Xj ^ b + Pj ^ b * A₁
    let S := ∑ m ∈ Finset.range c, R₂ ^ m * (A₂ * Xj ^ b) ^ (c - 1 - m)
    let R₃ := A₂' * Xj ^ (b * c) + Pj ^ (b - 1) * A₁ * S * Wm
    (∀ π : MvPolynomial (n ⊕ n) ℤ, Prime π → π ∣ Pj → ¬ π ∣ R₂) ∧
    (∀ π : MvPolynomial (n ⊕ n) ℤ, Prime π → π ∣ Pj → ¬ π ∣ R₃) := by
  intro Xj A₂ A₁ Wm A₂' R₂ S R₃
  have hmkMon_add : ∀ e₁ e₂ : n ⊕ n → ℕ,
      (∏ r : n ⊕ n, MvPolynomial.X r ^ (e₁ r + e₂ r) : MvPolynomial (n ⊕ n) ℤ) =
        (∏ r, MvPolynomial.X r ^ e₁ r) * (∏ r, MvPolynomial.X r ^ e₂ r) := by
    intro e₁ e₂
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ =>
      pow_add (MvPolynomial.X r : MvPolynomial (n ⊕ n) ℤ) (e₁ r) (e₂ r)
  constructor
  · intro π hπ hπP hπR₂
    have hvar : ∀ t, ¬ π ∣ MvPolynomial.X t := hPj_noX π hπ hπP
    have hπPjb : π ∣ Pj ^ b * A₁ :=
      dvd_mul_of_dvd_left (dvd_trans hπP (dvd_pow_self Pj hb.ne')) A₁
    have hπmon : π ∣ A₂ * Xj ^ b := by
      have hsub : A₂ * Xj ^ b = R₂ - Pj ^ b * A₁ := by dsimp only [R₂]; ring
      rw [hsub]; exact dvd_sub hπR₂ hπPjb
    have hmon_eq : A₂ * Xj ^ b =
        ∏ r : n ⊕ n, MvPolynomial.X r ^ (a2E r + if r = Sum.inl j then b else 0) := by
      rw [hmkMon_add]; congr 1; exact (prod_single_pow (Sum.inl j) b).symm
    rw [hmon_eq] at hπmon
    exact prime_not_dvd_monomial hπ hvar _ hπmon
  · intro π hπ hπP hπR₃
    have hvar : ∀ t, ¬ π ∣ MvPolynomial.X t := hPj_noX π hπ hπP
    by_cases hb2 : 2 ≤ b
    · have hbm1 : b - 1 ≠ 0 := by omega
      have hπtail : π ∣ Pj ^ (b - 1) * A₁ * S * Wm :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_trans hπP (dvd_pow_self Pj hbm1)) A₁) S) Wm
      have hπmon : π ∣ A₂' * Xj ^ (b * c) := by
        have hsub : A₂' * Xj ^ (b * c) = R₃ - Pj ^ (b - 1) * A₁ * S * Wm := by
          dsimp only [R₃]; ring
        rw [hsub]; exact dvd_sub hπR₃ hπtail
      have hmon_eq : A₂' * Xj ^ (b * c) =
          ∏ r : n ⊕ n, MvPolynomial.X r ^ (a2pE r + if r = Sum.inl j then b * c else 0) := by
        rw [hmkMon_add]; congr 1; exact (prod_single_pow (Sum.inl j) (b * c)).symm
      rw [hmon_eq] at hπmon
      exact prime_not_dvd_monomial hπ hvar _ hπmon
    · have hb1 : b = 1 := by omega
      have hP_S : Pj ∣ S - (c : MvPolynomial (n ⊕ n) ℤ) * (A₂ * Xj ^ b) ^ (c - 1) := by
        dsimp only [S, R₂]
        exact dvd_geom_sum_sub (dvd_mul_of_dvd_left (dvd_pow_self Pj hb.ne') A₁) c
      let L : MvPolynomial (n ⊕ n) ℤ :=
        A₂' * Xj ^ c + (c : MvPolynomial (n ⊕ n) ℤ) * A₁ * Wm * A₂ ^ (c - 1) * Xj ^ (c - 1)
      have hπL : π ∣ L := by
        have hdiff : R₃ - L = A₁ * Wm * (S - (c : MvPolynomial (n ⊕ n) ℤ) *
            (A₂ * Xj ^ b) ^ (c - 1)) := by
          dsimp only [R₃, L]
          rw [hb1, Nat.sub_self, pow_zero, one_mul, one_mul, pow_one, mul_pow]
          ring
        have hπdiff : π ∣ R₃ - L := by
          rw [hdiff]; exact dvd_mul_of_dvd_right (dvd_trans hπP hP_S) _
        have hL_eq : L = R₃ - (R₃ - L) := by ring
        rw [hL_eq]; exact dvd_sub hπR₃ hπdiff
      have hπ_deg : (extractVar (Sum.inl j) π).natDegree = 0 :=
        extractVar_natDegree_eq_zero_of_dvd hPj_ne hπP hPj_deg
      have hπC : extractVar (Sum.inl j) π =
          Polynomial.C ((extractVar (Sum.inl j) π).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hπ_deg
      obtain ⟨q, hq⟩ := hπL
      have hcdvd : (extractVar (Sum.inl j) π).coeff 0 ∣
          (extractVar (Sum.inl j) L).coeff c := by
        refine ⟨(extractVar (Sum.inl j) q).coeff c, ?_⟩
        have hc := congrArg (fun P => P.coeff c) (congrArg (extractVar (Sum.inl j)) hq)
        rw [map_mul, hπC, Polynomial.coeff_C_mul] at hc
        exact hc
      obtain ⟨mA2p, hmA2p⟩ := extractVar_monomial_zero (r := Sum.inl j) (e := a2pE) ha2pj
      obtain ⟨mA1, hmA1⟩ := extractVar_monomial_zero (r := Sum.inl j) (e := a1E) ha1j
      obtain ⟨mWm, hmWm⟩ := extractVar_monomial_zero (r := Sum.inl j) (e := wmE) hwmj
      obtain ⟨mA2, hmA2⟩ := extractVar_monomial_zero (r := Sum.inl j) (e := a2E) ha2j
      have hexL : extractVar (Sum.inl j) L =
          Polynomial.C mA2p * Polynomial.X ^ c +
            Polynomial.C ((c : MvPolynomial {x // x ≠ Sum.inl j} ℤ) * mA1 * mWm * mA2 ^ (c - 1)) *
              Polynomial.X ^ (c - 1) := by
        dsimp only [L]
        rw [map_add, map_mul, map_pow, extractVar_X_self, hmA2p,
          map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, extractVar_X_self,
          hmA1, hmWm, hmA2, map_natCast, ← Polynomial.C_eq_natCast, ← map_pow,
          ← map_mul, ← map_mul, ← map_mul]
      rw [hexL, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X_pow] at hcdvd
      have hne_c : c ≠ c - 1 := by omega
      simp only [ite_true, hne_c, ite_false, add_zero] at hcdvd
      obtain ⟨u, hu⟩ := hcdvd
      have hπA2p : π ∣ A₂' := by
        refine ⟨(extractVar (Sum.inl j)).symm (Polynomial.C u), ?_⟩
        apply (extractVar (Sum.inl j)).injective
        rw [map_mul, AlgEquiv.apply_symm_apply, hπC, ← map_mul, ← hu, hmA2p]
      exact prime_not_dvd_monomial hπ hvar a2pE hπA2p

/-- Three-step denominator form along `j → k → j` when `M (inl j) k > 0` and `M (inl k) j < 0`:
there exists a nonzero polynomial `Q` coprime to `exchPoly M j` such that the composite
birational homomorphism `Φ₃` sends every Laurent polynomial into `(monomial * Q^a)⁻¹` form. -/
private lemma threeStep_denom_form {M : Matrix (n ⊕ n) n ℤ}
    (hB : IsSkewSymmetrizable (topBlock M)) {j k : n} (hjk : j ≠ k)
    (hpos : 0 < M (Sum.inl j) k) :
    let M' := extMatrixMutation j M
    let M'' := extMatrixMutation k M'
    have hdj : M (Sum.inl j) j = 0 := skew_diag_zero hB j
    have hB' : IsSkewSymmetrizable (topBlock M') := by
      rw [topBlock_extMatrixMutation]; exact hB.matrixMutation j
    have hdk' : M' (Sum.inl k) k = 0 := skew_diag_zero hB' k
    have hB'' : IsSkewSymmetrizable (topBlock M'') := by
      rw [topBlock_extMatrixMutation]; exact hB'.matrixMutation k
    have hdj'' : M'' (Sum.inl j) j = 0 := skew_diag_zero hB'' j
    let Φ₃ : ExtField n →+* ExtField n :=
      (mutHom M j hdj).comp ((mutHom M' k hdk').comp (mutHom M'' j hdj''))
    ∃ Q : MvPolynomial (n ⊕ n) ℤ, Q ≠ 0 ∧
      (∀ π : MvPolynomial (n ⊕ n) ℤ, Prime π → π ∣ exchPoly M j → ¬ π ∣ Q) ∧
      ∀ {z : ExtField n}, z ∈ laurentSubalgebra (n ⊕ n) →
        ∃ (f : MvPolynomial (n ⊕ n) ℤ) (e : n ⊕ n → ℕ) (a : ℕ),
          Φ₃ z = algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) f /
            algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
              ((∏ t, MvPolynomial.X t ^ e t) * Q ^ a) := by
  intro M' M'' hdj hB' hdk' hB'' hdj'' Φ₃
  have hneg : M (Sum.inl k) j < 0 := (skew_sign_iff hB j k).1.mp hpos
  have hdk : M (Sum.inl k) k = 0 := skew_diag_zero hB k
  have hjk_inl : (Sum.inl j : n ⊕ n) ≠ Sum.inl k := fun h => hjk (Sum.inl.inj h)
  set b : ℕ := (M (Sum.inl j) k).toNat
  set c : ℕ := (-M (Sum.inl k) j).toNat
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hb_cast : (b : ℤ) = M (Sum.inl j) k := Int.toNat_of_nonneg hpos.le
  have hc_cast : (c : ℤ) = -M (Sum.inl k) j := Int.toNat_of_nonneg (by omega)
  -- Key entries of `M'` and `M''`.
  have hM'_jk : M' (Sum.inl j) k = -(b : ℤ) := by
    simp [M', extMatrixMutation, hb_cast]
  have hM'_kj : M' (Sum.inl k) j = (c : ℤ) := by
    simp [M', extMatrixMutation, hc_cast]
  have hM''_kj : M'' (Sum.inl k) j = -(c : ℤ) := by
    simp [M'', extMatrixMutation, hM'_kj]
  have hM''_other : ∀ r : n ⊕ n, r ≠ Sum.inl j → r ≠ Sum.inl k →
      M'' r j = -M r j + ((M' r k).toNat : ℤ) * (c : ℤ) := by
    intro r hrj hrk
    have hM'_rj : M' r j = -M r j := by simp [M', extMatrixMutation]
    simp only [M'', extMatrixMutation, Matrix.of_apply, hrk, hjk, or_self, ite_false, hM'_rj,
      hM'_kj]
    have hcZ : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc_pos
    split_ifs with h1 h2
    · rw [Int.toNat_of_nonneg h1.1.le]
    · linarith [h2.2]
    · have hle : M' r k ≤ 0 := by
        by_contra hgt; exact h1 ⟨not_le.mp hgt, hcZ⟩
      rw [Int.toNat_of_nonpos hle]; ring
  -- Per-coordinate exponent vectors (zero at `inl j` and `inl k`).
  let uE : n ⊕ n → ℕ := fun r => if r = Sum.inl j ∨ r = Sum.inl k then 0 else (M r j).toNat
  let vE : n ⊕ n → ℕ := fun r => if r = Sum.inl j ∨ r = Sum.inl k then 0 else (-M r j).toNat
  let a2E : n ⊕ n → ℕ := fun r => if r = Sum.inl j ∨ r = Sum.inl k then 0 else (M' r k).toNat
  let a1E : n ⊕ n → ℕ := fun r => if r = Sum.inl j ∨ r = Sum.inl k then 0 else (-M' r k).toNat
  let wpE : n ⊕ n → ℕ := fun r => if r = Sum.inl j ∨ r = Sum.inl k then 0 else (M'' r j).toNat
  let wmE : n ⊕ n → ℕ := fun r => if r = Sum.inl j ∨ r = Sum.inl k then 0 else (-M'' r j).toNat
  let dE : n ⊕ n → ℕ := fun r => min (uE r) (a2E r * c)
  let a2pE : n ⊕ n → ℕ := fun r => a2E r * c - dE r
  -- Monomials in `MvPolynomial (n ⊕ n) ℤ`.
  let mkMon : (n ⊕ n → ℕ) → MvPolynomial (n ⊕ n) ℤ := fun e => ∏ r, MvPolynomial.X r ^ e r
  let U := mkMon uE
  let V := mkMon vE
  let A₂ := mkMon a2E
  let A₁ := mkMon a1E
  let Wp := mkMon wpE
  let Wm := mkMon wmE
  let Dm := mkMon dE
  let A₂' := mkMon a2pE
  let Xj : MvPolynomial (n ⊕ n) ℤ := MvPolynomial.X (Sum.inl j)
  let Xk : MvPolynomial (n ⊕ n) ℤ := MvPolynomial.X (Sum.inl k)
  let Pj : MvPolynomial (n ⊕ n) ℤ := exchPoly M j
  have hmkMon_add : ∀ e₁ e₂ : n ⊕ n → ℕ, mkMon (fun r => e₁ r + e₂ r) = mkMon e₁ * mkMon e₂ := by
    intro e₁ e₂; simp only [mkMon, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ =>
      pow_add (MvPolynomial.X r : MvPolynomial (n ⊕ n) ℤ) (e₁ r) (e₂ r)
  have hmkMon_ev : ∀ e : n ⊕ n → ℕ, evalAllOne (n ⊕ n) (mkMon e) = 1 := fun e => by
    simp only [mkMon, map_prod]
    exact Finset.prod_eq_one fun r _ => by simp [evalAllOne]
  have hXj_ev : evalAllOne (n ⊕ n) Xj = 1 := by simp [Xj, evalAllOne]
  -- Exact monomial factorizations.
  have hPj_eq : Pj = U + Xk ^ c * V := by
    rw [show Pj = posMon (fun r => M r j) + negMon (fun r => M r j) from rfl]
    congr 1
    · rw [monomial_eq_prod_pow_pos]
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [uE]
      by_cases hrj : r = Sum.inl j
      · subst hrj; simp [hdj]
      · by_cases hrk : r = Sum.inl k
        · subst hrk; simp [Int.toNat_of_nonpos hneg.le]
        · simp [hrj, hrk]
    · rw [monomial_eq_prod_pow_neg]
      have hsplit : (∏ r : n ⊕ n, (MvPolynomial.X r : MvPolynomial (n ⊕ n) ℤ) ^ (-M r j).toNat) =
          MvPolynomial.X (Sum.inl k) ^ (-M (Sum.inl k) j).toNat *
            ∏ r ∈ Finset.univ.erase (Sum.inl k),
              (MvPolynomial.X r : MvPolynomial (n ⊕ n) ℤ) ^ (-M r j).toNat :=
        (Finset.mul_prod_erase Finset.univ
          (fun r : n ⊕ n => (MvPolynomial.X r : MvPolynomial (n ⊕ n) ℤ) ^ (-M r j).toNat)
          (Finset.mem_univ (Sum.inl k))).symm
      rw [hsplit]
      congr 1
      have hV : V = MvPolynomial.X (Sum.inl k) ^ vE (Sum.inl k) *
          ∏ r ∈ Finset.univ.erase (Sum.inl k),
            (MvPolynomial.X r : MvPolynomial (n ⊕ n) ℤ) ^ vE r :=
        (Finset.mul_prod_erase Finset.univ
          (fun r : n ⊕ n => (MvPolynomial.X r : MvPolynomial (n ⊕ n) ℤ) ^ vE r)
          (Finset.mem_univ (Sum.inl k))).symm
      rw [hV, show vE (Sum.inl k) = 0 by simp [vE], pow_zero, one_mul]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrk : r ≠ Sum.inl k := (Finset.mem_erase.mp hr).1
      by_cases hrj : r = Sum.inl j
      · subst hrj; simp [vE, hdj]
      · simp [vE, hrj, hrk]
  have hWp_eq : Wp = V * A₂' := by
    rw [← hmkMon_add]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    by_cases hrj : r = Sum.inl j
    · simp [wpE, vE, a2pE, a2E, dE, uE, hrj]
    by_cases hrk : r = Sum.inl k
    · simp [wpE, vE, a2pE, a2E, dE, uE, hrk]
    have hM'' := hM''_other r hrj hrk
    simp only [wpE, vE, a2pE, a2E, dE, uE, hrj, hrk, or_self, ite_false]
    omega
  have hU_eq : U = Dm * Wm := by
    rw [← hmkMon_add]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    by_cases hrj : r = Sum.inl j
    · simp [uE, dE, wmE, hrj]
    by_cases hrk : r = Sum.inl k
    · simp [uE, dE, wmE, hrk]
    have hM'' := hM''_other r hrj hrk
    simp only [uE, dE, wmE, a2E, hrj, hrk, or_self, ite_false]
    omega
  have hA2c_eq : A₂ ^ c = Dm * A₂' := by
    rw [← hmkMon_add]
    simp only [A₂, mkMon, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← pow_mul]
    congr 1
    simp only [dE, a2pE]
    omega
  -- Define `R₂`, `S`, and `R₃`.
  let R₂ : MvPolynomial (n ⊕ n) ℤ := A₂ * Xj ^ b + Pj ^ b * A₁
  let S : MvPolynomial (n ⊕ n) ℤ :=
    ∑ m ∈ Finset.range c, R₂ ^ m * (A₂ * Xj ^ b) ^ (c - 1 - m)
  let R₃ : MvPolynomial (n ⊕ n) ℤ := A₂' * Xj ^ (b * c) + Pj ^ (b - 1) * A₁ * S * Wm
  -- Positivity at `(1, …, 1)` proves `R₂ ≠ 0` and `R₃ ≠ 0`.
  have hPj_ev : evalAllOne (n ⊕ n) Pj = 2 := by
    rw [hPj_eq, map_add, map_mul, map_pow, hmkMon_ev, hmkMon_ev]
    simp [Xk, evalAllOne]; norm_num
  have hR₂_ev : 0 < evalAllOne (n ⊕ n) R₂ := by
    dsimp only [R₂]
    rw [map_add, map_mul, map_pow, map_mul, map_pow, hmkMon_ev, hmkMon_ev, hPj_ev, hXj_ev]
    simp only [one_pow, mul_one]
    positivity
  have hS_ev : 0 ≤ evalAllOne (n ⊕ n) S := by
    dsimp only [S]
    rw [map_sum]
    refine Finset.sum_nonneg fun m _ => ?_
    rw [map_mul, map_pow, map_pow, map_mul, map_pow, hmkMon_ev, hXj_ev]
    simp only [one_pow, mul_one]
    exact pow_nonneg hR₂_ev.le m
  have hR₃_ev : 0 < evalAllOne (n ⊕ n) R₃ := by
    dsimp only [R₃]
    rw [map_add, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow,
      hmkMon_ev, hmkMon_ev, hmkMon_ev, hPj_ev, hXj_ev]
    simp only [one_pow, mul_one]
    have hterm : 0 ≤ (2 : ℚ) ^ (b - 1) * evalAllOne (n ⊕ n) S :=
      mul_nonneg (by positivity) hS_ev
    linarith
  have hR₂_ne : R₂ ≠ 0 := fun h0 => by rw [h0, map_zero] at hR₂_ev; linarith
  have hR₃_ne : R₃ ≠ 0 := fun h0 => by rw [h0, map_zero] at hR₃_ev; linarith
  -- Key polynomial cancellation identity: `Wp * Xj^(b*c) * Xk^c + R₂^c * Wm = Pj * R₃`.
  have hR₃_ident : Wp * Xj ^ (b * c) * Xk ^ c + R₂ ^ c * Wm = Pj * R₃ := by
    have hpow : R₂ ^ c = (A₂ * Xj ^ b) ^ c + (Pj ^ b * A₁) * S :=
      add_pow_sub_pow_eq (A₂ * Xj ^ b) (Pj ^ b * A₁) c
    have hPjb : Pj ^ b = Pj * Pj ^ (b - 1) := by
      conv_lhs => rw [show b = 1 + (b - 1) by omega, pow_add, pow_one]
    rw [hpow, mul_pow, ← pow_mul, hWp_eq, hA2c_eq, hPjb]
    calc V * A₂' * Xj ^ (b * c) * Xk ^ c +
          (Dm * A₂' * Xj ^ (b * c) + Pj * Pj ^ (b - 1) * A₁ * S) * Wm
        = V * A₂' * Xj ^ (b * c) * Xk ^ c +
            (Dm * Wm) * A₂' * Xj ^ (b * c) + Pj * (Pj ^ (b - 1) * A₁ * S * Wm) := by ring
      _ = (U + Xk ^ c * V) * A₂' * Xj ^ (b * c) +
            Pj * (Pj ^ (b - 1) * A₁ * S * Wm) := by rw [← hU_eq]; ring
      _ = Pj * R₃ := by rw [← hPj_eq]; dsimp only [R₃]; ring
  -- Coprimality of `Pj` with `R₂` and `R₃`.
  have ⟨hcop₂, hcop₃⟩ := threeStep_poly_coprime (j := j) (b := b) (c := c) (Pj := Pj)
    (a2E := a2E) (a1E := a1E) (wmE := wmE) (a2pE := a2pE)
    hb_pos hc_pos (exchPoly_ne_zero M j) (extractVar_exchPoly_natDegree_zero hdj)
    (fun π hπ hπP => prime_not_dvd_var_of_dvd_exch hπ hπP)
    (by simp [a2E]) (by simp [a1E]) (by simp [wmE]) (by simp [a2pE, a2E, dE, uE])
  -- Evaluate `Φ₃ (extInitialCluster n r) = (extMutateSeq [j, k, j] (extInitialCluster n, M)).1 r`.
  have hΦ₃_init : ∀ r : n ⊕ n, Φ₃ (extInitialCluster n r) =
      (extMutateSeq [j, k, j] (extInitialCluster n, M)).1 r := fun r => by
    have h1 := extMutateSeq_cons_eq_mutHom M j hdj [k, j] r
    have h2 := extMutateSeq_cons_eq_mutHom M' k hdk' [j] r
    have h3 := extMutateSeq_cons_eq_mutHom M'' j hdj'' [] r
    rw [h1, h2, h3]
    rfl
  -- Compute the 3-step cluster explicitly.
  set s₁ := extSeedMutation j (extInitialCluster n, M)
  set s₂ := extSeedMutation k s₁
  set s₃ := extSeedMutation j s₂
  have hs₃_eq : extMutateSeq [j, k, j] (extInitialCluster n, M) = s₃ := rfl
  have hXj_ne : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) Xj ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (MvPolynomial.X_ne_zero _)
  have hXk_ne : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) Xk ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (MvPolynomial.X_ne_zero _)
  have hPj_ne : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) Pj ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (exchPoly_ne_zero M j)
  have hR₂_ne_K : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) R₂ ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero hR₂_ne
  have hR₃_ne_K : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) R₃ ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero hR₃_ne
  have hs₁_j : s₁.1 (Sum.inl j) =
      algebraMap _ (ExtField n) Pj / algebraMap _ (ExtField n) Xj :=
    extSeedMutation_initial_self M j
  have hs₁_ne : ∀ r, r ≠ Sum.inl j →
      s₁.1 r = algebraMap _ (ExtField n) (MvPolynomial.X r) := fun r hr =>
    extSeedMutation_initial_ne M j hr
  have hs₂_k : s₂.1 (Sum.inl k) =
      algebraMap _ (ExtField n) R₂ /
        (algebraMap _ (ExtField n) Xj ^ b * algebraMap _ (ExtField n) Xk) := by
    have hs₂_def : s₂.1 (Sum.inl k) =
        (∏ r, (if 0 < M' r k then s₁.1 r ^ (M' r k).toNat else 1) +
          ∏ r, (if M' r k < 0 then s₁.1 r ^ (-M' r k).toNat else 1)) / s₁.1 (Sum.inl k) := by
      simp [s₂, s₁, M', extSeedMutation]
    have hpos_prod : ∏ r, (if 0 < M' r k then s₁.1 r ^ (M' r k).toNat else 1) =
        algebraMap _ (ExtField n) A₂ := by
      dsimp only [A₂, mkMon]
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hrj : r = Sum.inl j
      · subst hrj
        have hlt : ¬ (0 < M' (Sum.inl j) k) := by rw [hM'_jk]; omega
        simp [hlt, a2E]
      by_cases hrk : r = Sum.inl k
      · subst hrk; simp [hdk', a2E]
      rw [hs₁_ne r hrj, map_pow]
      dsimp only [a2E]
      simp only [hrj, hrk, or_self, ite_false]
      split_ifs with hgt
      · rfl
      · rw [Int.toNat_of_nonpos (not_lt.mp hgt), pow_zero]
    have hneg_prod : ∏ r, (if M' r k < 0 then s₁.1 r ^ (-M' r k).toNat else 1) =
        (algebraMap _ (ExtField n) Pj / algebraMap _ (ExtField n) Xj) ^ b *
          algebraMap _ (ExtField n) A₁ := by
      have hsplit := (Finset.mul_prod_erase Finset.univ
        (fun r => if M' r k < 0 then s₁.1 r ^ (-M' r k).toNat else 1)
        (Finset.mem_univ (Sum.inl j))).symm
      rw [hsplit]
      have hfj : (if M' (Sum.inl j) k < 0 then
          s₁.1 (Sum.inl j) ^ (-M' (Sum.inl j) k).toNat else 1) =
          (algebraMap _ (ExtField n) Pj / algebraMap _ (ExtField n) Xj) ^ b := by
        have hlt : M' (Sum.inl j) k < 0 := by rw [hM'_jk]; omega
        rw [ite_eq_left hlt, hs₁_j, hM'_jk, neg_neg, Int.toNat_natCast]
      rw [hfj]
      congr 1
      have hA1 : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) A₁ =
          algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
              (MvPolynomial.X (Sum.inl j)) ^ a1E (Sum.inl j) *
            ∏ r ∈ Finset.univ.erase (Sum.inl j),
              algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X r) ^ a1E r := by
        dsimp only [A₁, mkMon]
        rw [map_prod]
        simpa [map_pow] using (Finset.mul_prod_erase Finset.univ
          (fun r => algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X r) ^ a1E r)
          (Finset.mem_univ (Sum.inl j))).symm
      rw [hA1, show a1E (Sum.inl j) = 0 by simp [a1E], pow_zero, one_mul]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrj : r ≠ Sum.inl j := (Finset.mem_erase.mp hr).1
      by_cases hrk : r = Sum.inl k
      · subst hrk; simp [hdk', a1E]
      rw [hs₁_ne r hrj]
      dsimp only [a1E]
      simp only [hrj, hrk, or_self, ite_false]
      split_ifs with hlt
      · rfl
      · rw [Int.toNat_of_nonpos (by omega), pow_zero]
    rw [hs₂_def, hpos_prod, hneg_prod, hs₁_ne (Sum.inl k) hjk_inl.symm]
    dsimp only [R₂]
    rw [map_add, map_mul, map_pow, map_mul, map_pow, div_pow]
    field_simp [hXj_ne, hXk_ne]
    rfl
  have hs₂_ne : ∀ r, r ≠ Sum.inl k → s₂.1 r = s₁.1 r := fun r hr => by
    simp [s₂, extSeedMutation, Function.update_of_ne hr]
  have hs₃_j : s₃.1 (Sum.inl j) =
      algebraMap _ (ExtField n) R₃ /
        (algebraMap _ (ExtField n) Xj ^ (b * c - 1) * algebraMap _ (ExtField n) Xk ^ c) := by
    have hs₃_def : s₃.1 (Sum.inl j) =
        (∏ r, (if 0 < M'' r j then s₂.1 r ^ (M'' r j).toNat else 1) +
          ∏ r, (if M'' r j < 0 then s₂.1 r ^ (-M'' r j).toNat else 1)) / s₂.1 (Sum.inl j) := by
      simp [s₃, s₂, s₁, M'', M', extSeedMutation]
    have hpos_prod : ∏ r, (if 0 < M'' r j then s₂.1 r ^ (M'' r j).toNat else 1) =
        algebraMap _ (ExtField n) Wp := by
      dsimp only [Wp, mkMon]
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hrj : r = Sum.inl j
      · subst hrj; simp [hdj'', wpE]
      by_cases hrk : r = Sum.inl k
      · subst hrk
        have hlt : ¬ (0 < M'' (Sum.inl k) j) := by rw [hM''_kj]; omega
        simp [hlt, wpE]
      rw [hs₂_ne r hrk, hs₁_ne r hrj, map_pow]
      dsimp only [wpE]
      simp only [hrj, hrk, or_self, ite_false]
      split_ifs with hgt
      · rfl
      · rw [Int.toNat_of_nonpos (not_lt.mp hgt), pow_zero]
    have hneg_prod : ∏ r, (if M'' r j < 0 then s₂.1 r ^ (-M'' r j).toNat else 1) =
        (algebraMap _ (ExtField n) R₂ /
          (algebraMap _ (ExtField n) Xj ^ b * algebraMap _ (ExtField n) Xk)) ^ c *
          algebraMap _ (ExtField n) Wm := by
      have hsplit := (Finset.mul_prod_erase Finset.univ
        (fun r => if M'' r j < 0 then s₂.1 r ^ (-M'' r j).toNat else 1)
        (Finset.mem_univ (Sum.inl k))).symm
      rw [hsplit]
      have hfk : (if M'' (Sum.inl k) j < 0 then
          s₂.1 (Sum.inl k) ^ (-M'' (Sum.inl k) j).toNat else 1) =
          (algebraMap _ (ExtField n) R₂ /
            (algebraMap _ (ExtField n) Xj ^ b * algebraMap _ (ExtField n) Xk)) ^ c := by
        have hlt : M'' (Sum.inl k) j < 0 := by rw [hM''_kj]; omega
        rw [ite_eq_left hlt, hs₂_k, hM''_kj, neg_neg, Int.toNat_natCast]
      rw [hfk]
      congr 1
      have hWm : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) Wm =
          algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
              (MvPolynomial.X (Sum.inl k)) ^ wmE (Sum.inl k) *
            ∏ r ∈ Finset.univ.erase (Sum.inl k),
              algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X r) ^ wmE r := by
        dsimp only [Wm, mkMon]
        rw [map_prod]
        simpa [map_pow] using (Finset.mul_prod_erase Finset.univ
          (fun r => algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X r) ^ wmE r)
          (Finset.mem_univ (Sum.inl k))).symm
      rw [hWm, show wmE (Sum.inl k) = 0 by simp [wmE], pow_zero, one_mul]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrk : r ≠ Sum.inl k := (Finset.mem_erase.mp hr).1
      by_cases hrj : r = Sum.inl j
      · subst hrj; simp [hdj'', wmE]
      rw [hs₂_ne r hrk, hs₁_ne r hrj]
      dsimp only [wmE]
      simp only [hrj, hrk, or_self, ite_false]
      split_ifs with hlt
      · rfl
      · rw [Int.toNat_of_nonpos (by omega), pow_zero]
    rw [hs₃_def, hpos_prod, hneg_prod, hs₂_ne (Sum.inl j) hjk_inl, hs₁_j]
    have hidentK := congrArg (algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)) hR₃_ident
    simp only [map_add, map_mul, map_pow] at hidentK
    have hbc_pos : 1 ≤ b * c := Nat.mul_pos hb_pos hc_pos
    have hXj_split : algebraMap _ (ExtField n) Xj ^ (b * c) =
        algebraMap _ (ExtField n) Xj ^ (b * c - 1) * algebraMap _ (ExtField n) Xj := by
      conv_lhs => rw [show b * c = (b * c - 1) + 1 by omega, pow_succ]
    have hnum_eq : algebraMap _ (ExtField n) Wp +
        (algebraMap _ (ExtField n) R₂ /
          (algebraMap _ (ExtField n) Xj ^ b * algebraMap _ (ExtField n) Xk)) ^ c *
          algebraMap _ (ExtField n) Wm =
        algebraMap _ (ExtField n) Pj * algebraMap _ (ExtField n) R₃ /
          (algebraMap _ (ExtField n) Xj ^ (b * c) * algebraMap _ (ExtField n) Xk ^ c) := by
      rw [div_pow, mul_pow, ← pow_mul]
      field_simp [hXj_ne, hXk_ne]
      linear_combination hidentK
    rw [hnum_eq, hXj_split]
    field_simp [hXj_ne, hXk_ne, hPj_ne]
  -- Package `Q = R₂ * R₃` and apply `map_mem_laurent_denom_form`.
  refine ⟨R₂ * R₃, mul_ne_zero hR₂_ne hR₃_ne, ?_, ?_⟩
  · intro π hπ hπP hπQ
    rcases hπ.dvd_or_dvd hπQ with h₂ | h₃
    · exact hcop₂ π hπ hπP h₂
    · exact hcop₃ π hπ hπP h₃
  · intro z hz
    refine map_mem_laurent_denom_form Φ₃ (R₂ * R₃) (mul_ne_zero hR₂_ne hR₃_ne) ?_ ?_ hz
    · intro r
      rw [hΦ₃_init, hs₃_eq]
      by_cases hrj : r = Sum.inl j
      · subst hrj
        refine ⟨R₃, fun t => if t = Sum.inl j then b * c - 1 else
            if t = Sum.inl k then c else 0, ?_⟩
        rw [prod_two_pow hjk_inl, map_mul, map_pow, map_pow, hs₃_j]
      by_cases hrk : r = Sum.inl k
      · subst hrk
        refine ⟨R₂, fun t => if t = Sum.inl j then b else
            if t = Sum.inl k then 1 else 0, ?_⟩
        rw [prod_two_pow hjk_inl, map_mul, map_pow, pow_one,
          show s₃.1 (Sum.inl k) = s₂.1 (Sum.inl k) by
            simp [s₃, extSeedMutation, Function.update_of_ne hjk_inl.symm], hs₂_k]
      · refine ⟨MvPolynomial.X r, fun _ => 0, ?_⟩
        have hr3 : s₃.1 r =
            algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X r) := by
          simp [s₃, extSeedMutation, Function.update_of_ne hrj, hs₂_ne r hrk, hs₁_ne r hrj]
        rw [hr3]; simp
    · intro r
      rw [hΦ₃_init, hs₃_eq]
      by_cases hrj : r = Sum.inl j
      · subst hrj
        refine ⟨Xj ^ (b * c - 1) * Xk ^ c * R₂, fun _ => 0, 1, ?_⟩
        rw [hs₃_j, inv_div]
        simp only [pow_zero, Finset.prod_const_one, one_mul, pow_one, map_mul, map_pow]
        field_simp [hR₂_ne_K, hR₃_ne_K]
      by_cases hrk : r = Sum.inl k
      · subst hrk
        refine ⟨Xj ^ b * Xk * R₃, fun _ => 0, 1, ?_⟩
        rw [show s₃.1 (Sum.inl k) = s₂.1 (Sum.inl k) by
            simp [s₃, extSeedMutation, Function.update_of_ne hjk_inl.symm], hs₂_k, inv_div]
        simp only [pow_zero, Finset.prod_const_one, one_mul, pow_one, map_mul, map_pow]
        field_simp [hR₂_ne_K, hR₃_ne_K]
      · refine ⟨1, fun t => if t = r then 1 else 0, 0, ?_⟩
        have hr3 : s₃.1 r =
            algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (MvPolynomial.X r) := by
          simp [s₃, extSeedMutation, Function.update_of_ne hrj, hs₂_ne r hrk, hs₁_ne r hrj]
        rw [hr3, prod_single_pow]; simp [one_div]

end BirationalAndThreeStep

/-! ### Section 5: Extended Laurent phenomenon and specialization -/

section ExtendedLaurentPhenomenon

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma isSkewSymmetrizable_neg {B : Matrix n n ℤ} (hB : IsSkewSymmetrizable B) :
    IsSkewSymmetrizable (-B) := by
  obtain ⟨d, hd, hdB⟩ := hB
  refine ⟨d, hd, fun i j => ?_⟩
  simp [mul_neg, hdB i j]

omit [Fintype n] [DecidableEq n] in
private lemma topBlock_neg (M : Matrix (n ⊕ n) n ℤ) : topBlock (-M) = -topBlock M := by
  ext i j; rfl

private lemma mem_laurent_of_two_denom_forms {z : ExtField n}
    {f₁ f₂ P Q : MvPolynomial (n ⊕ n) ℤ} {e₁ e₂ : n ⊕ n → ℕ} {a₁ a₂ : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hnoX : ∀ π, Prime π → π ∣ P → ∀ t, ¬ π ∣ MvPolynomial.X t)
    (hcop : ∀ π, Prime π → π ∣ P → ¬ π ∣ Q)
    (hz₁ : z = algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) f₁ /
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
        ((∏ t, MvPolynomial.X t ^ e₁ t) * P ^ a₁))
    (hz₂ : z = algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) f₂ /
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
        ((∏ t, MvPolynomial.X t ^ e₂ t) * Q ^ a₂)) :
    z ∈ laurentSubalgebra (n ⊕ n) := by
  have hd₁ : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
      ((∏ t, MvPolynomial.X t ^ e₁ t) * P ^ a₁) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero (algebraMap_monomial_ne_zero e₁)
      (pow_ne_zero a₁ (algebraMap_ne_zero_of_ne_zero hP))
  have hd₂ : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
      ((∏ t, MvPolynomial.X t ^ e₂ t) * Q ^ a₂) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero (algebraMap_monomial_ne_zero e₂)
      (pow_ne_zero a₂ (algebraMap_ne_zero_of_ne_zero hQ))
  have heqK : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
      (f₁ * ((∏ t, MvPolynomial.X t ^ e₂ t) * Q ^ a₂)) =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
        (f₂ * ((∏ t, MvPolynomial.X t ^ e₁ t) * P ^ a₁)) := by
    rw [map_mul (algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)) f₁,
      map_mul (algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)) f₂]
    have h12 := hz₁.symm.trans hz₂
    exact (div_eq_div_iff hd₁ hd₂).mp h12
  have heqR : f₁ * ((∏ t, MvPolynomial.X t ^ e₂ t) * Q ^ a₂) =
      f₂ * ((∏ t, MvPolynomial.X t ^ e₁ t) * P ^ a₁) :=
    (IsFractionRing.injective (MvPolynomial (n ⊕ n) ℤ) (ExtField n)) heqK
  have hdvd_mul : P ^ a₁ ∣ f₁ * ((∏ t, MvPolynomial.X t ^ e₂ t) * Q ^ a₂) :=
    ⟨f₂ * (∏ t, MvPolynomial.X t ^ e₁ t), by rw [heqR]; ring⟩
  have hPa₁_ne : P ^ a₁ ≠ 0 := pow_ne_zero a₁ hP
  have hno_common : ∀ π, Prime π → π ∣ P ^ a₁ →
      ¬ π ∣ (∏ t, MvPolynomial.X t ^ e₂ t) * Q ^ a₂ := by
    intro π hπ hπPa hπrhs
    have hπP : π ∣ P := hπ.dvd_of_dvd_pow hπPa
    rcases hπ.dvd_or_dvd hπrhs with hmon | hQpow
    · exact prime_not_dvd_monomial hπ (hnoX π hπ hπP) e₂ hmon
    · exact hcop π hπ hπP (hπ.dvd_of_dvd_pow hQpow)
  have hdvd_f₁ : P ^ a₁ ∣ f₁ :=
    dvd_of_dvd_mul_of_no_common_prime hPa₁_ne
      (by simpa [mul_comm] using hdvd_mul) hno_common
  obtain ⟨q, hq⟩ := hdvd_f₁
  refine mem_laurentSubalgebra_iff_div_monomial.mpr ⟨q, e₁, ?_⟩
  have hPaK : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (P ^ a₁) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero hPa₁_ne
  rw [hz₁, hq, map_mul, map_mul, mul_comm (algebraMap _ _ (P ^ a₁)),
    mul_div_mul_right _ _ hPaK]

omit [Fintype n] [DecidableEq n] in
private lemma posSpecRel_ne_zero {z : ExtField n} {u : FractionRing (MvPolynomial n ℤ)}
    (h : PosSpecRel z u) : z ≠ 0 := by
  obtain ⟨p, q, hp, hq, hz, _⟩ := h
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, map_zero] at hp; linarith
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, map_zero] at hq; linarith
  rw [hz]
  exact div_ne_zero (algebraMap_ne_zero_of_ne_zero hp_ne) (algebraMap_ne_zero_of_ne_zero hq_ne)

private lemma extMutateSeq_involutive_at (M : Matrix (n ⊕ n) n ℤ)
    (hB : IsSkewSymmetrizable (topBlock M)) (u : List n) (k : n) :
    let s := extMutateSeq u (extInitialCluster n, M)
    extSeedMutation k (extSeedMutation k s) = s := by
  have hBu_all : ∀ (v : List n) (x : n ⊕ n → ExtField n) (N : Matrix (n ⊕ n) n ℤ),
      IsSkewSymmetrizable (topBlock N) →
      IsSkewSymmetrizable (topBlock (extMutateSeq v (x, N)).2) := by
    intro v
    induction v with
    | nil => intro _ _ hN; exact hN
    | cons a v ih =>
      intro x N hN
      simp only [extMutateSeq_cons, extSeedMutation]
      exact ih _ (extMatrixMutation a N)
        (by rw [topBlock_extMatrixMutation]; exact hN.matrixMutation a)
  intro s
  have hBu : IsSkewSymmetrizable (topBlock s.2) := hBu_all u (extInitialCluster n) M hB
  have hdiag : s.2 (Sum.inl k) k = 0 := skew_diag_zero hBu k
  have hpos := posSpecRel_mutateSeq M u
  have hxk : s.1 (Sum.inl k) ≠ 0 := posSpecRel_ne_zero (hpos (Sum.inl k))
  have hnum_pos : PosSpecRel
      (∏ r, (if 0 < s.2 r k then s.1 r ^ (s.2 r k).toNat else 1) +
        ∏ r, (if s.2 r k < 0 then s.1 r ^ (-s.2 r k).toNat else 1))
      (∏ r, (if 0 < s.2 r k then
          (match r with
            | Sum.inl i => (mutateSeq u (initialCluster n, topBlock M)).1 i
            | Sum.inr _ => 1) ^ (s.2 r k).toNat else 1) +
        ∏ r, (if s.2 r k < 0 then
          (match r with
            | Sum.inl i => (mutateSeq u (initialCluster n, topBlock M)).1 i
            | Sum.inr _ => 1) ^ (-s.2 r k).toNat else 1)) := by
    refine posSpecRel_add ?_ ?_
    · refine posSpecRel_prod Finset.univ _ _ fun r _ => ?_
      by_cases hcond : 0 < s.2 r k
      · simp only [hcond, ↓reduceIte]; exact posSpecRel_pow (hpos r) _
      · simp only [hcond, ↓reduceIte]; exact posSpecRel_one
    · refine posSpecRel_prod Finset.univ _ _ fun r _ => ?_
      by_cases hcond : s.2 r k < 0
      · simp only [hcond, ↓reduceIte]; exact posSpecRel_pow (hpos r) _
      · simp only [hcond, ↓reduceIte]; exact posSpecRel_one
  exact extSeedMutation_involutive k hdiag hxk (posSpecRel_ne_zero hnum_pos)

/-- **Extended Laurent phenomenon** for every extended exchange matrix with skew-symmetrizable
principal part and full column rank over `ℚ`. -/
private theorem ext_laurent_phenomenon (w : List n) :
    ∀ (M : Matrix (n ⊕ n) n ℤ), IsSkewSymmetrizable (topBlock M) → FullColRank M →
      ∀ r : n ⊕ n, (extMutateSeq w (extInitialCluster n, M)).1 r ∈ laurentSubalgebra (n ⊕ n) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ len ih =>
    intro M hB hrank r
    match w with
    | [] =>
      exact Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)
    | [j] =>
      simp only [extMutateSeq_cons, extMutateSeq_nil]
      by_cases hr : r = Sum.inl j
      · subst hr
        rw [extSeedMutation_initial_self]
        refine mem_laurentSubalgebra_iff_div_monomial.mpr
          ⟨exchPoly M j, fun t => if t = Sum.inl j then 1 else 0, ?_⟩
        rw [prod_single_pow, pow_one]
      · rw [extSeedMutation_initial_ne M j hr]
        exact Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)
    | j :: k :: w'' =>
      have hlen_w : len = w''.length + 2 := by simpa using hn.symm
      have hdj : M (Sum.inl j) j = 0 := skew_diag_zero hB j
      have hdk : M (Sum.inl k) k = 0 := skew_diag_zero hB k
      by_cases hjk : j = k
      · subst hjk
        have hinv := extMutateSeq_involutive_at M hB [] j
        simp only [extMutateSeq_nil] at hinv
        rw [extMutateSeq_cons, extMutateSeq_cons, hinv]
        exact ih w''.length (by omega) w'' rfl M hB hrank r
      · -- From `t₁ = μ_j(t₀)`, `z` has denominator form `(monomial * P_j^a₁)⁻¹`.
        have hM'_B : IsSkewSymmetrizable (topBlock (extMatrixMutation j M)) := by
          rw [topBlock_extMatrixMutation]; exact hB.matrixMutation j
        have hM'_rank : FullColRank (extMatrixMutation j M) :=
          fullColRank_extMatrixMutation hrank j hdj
        have hz_t₁_mem : (extMutateSeq (k :: w'')
            (extInitialCluster n, extMatrixMutation j M)).1 r ∈ laurentSubalgebra (n ⊕ n) :=
          ih (w''.length + 1) (by omega) (k :: w'') rfl (extMatrixMutation j M) hM'_B hM'_rank r
        obtain ⟨f₁, e₁, a₁, hz₁⟩ := mutHom_denom_form M j hdj hz_t₁_mem
        rw [← extMutateSeq_cons_eq_mutHom M j hdj (k :: w'') r] at hz₁
        -- Split on whether `M (inl j) k = 0`.
        by_cases hzero : M (Sum.inl j) k = 0
        · -- Case A: `j` and `k` commute; intersect with `t'₁ = μ_k(t₀)`.
          have hzero' : M (Sum.inl k) j = 0 := (skew_sign_iff hB j k).2.2.mp hzero
          have hM_k_B : IsSkewSymmetrizable (topBlock (extMatrixMutation k M)) := by
            rw [topBlock_extMatrixMutation]; exact hB.matrixMutation k
          have hM_k_rank : FullColRank (extMatrixMutation k M) :=
            fullColRank_extMatrixMutation hrank k hdk
          have hz_tk_mem : (extMutateSeq (j :: w'')
              (extInitialCluster n, extMatrixMutation k M)).1 r ∈ laurentSubalgebra (n ⊕ n) :=
            ih (w''.length + 1) (by omega) (j :: w'') rfl
              (extMatrixMutation k M) hM_k_B hM_k_rank r
          obtain ⟨f₂, e₂, a₂, hz₂⟩ := mutHom_denom_form M k hdk hz_tk_mem
          rw [← extMutateSeq_cons_eq_mutHom M k hdk (j :: w'') r] at hz₂
          have hcomm : extMutateSeq (k :: j :: w'') (extInitialCluster n, M) =
              extMutateSeq (j :: k :: w'') (extInitialCluster n, M) := by
            simp only [extMutateSeq_cons]
            rw [extSeedMutation_comm_of_zero hzero hzero']
          rw [hcomm] at hz₂
          obtain ⟨r₁, r₂, hminor⟩ := exists_minor_ne_zero_of_fullColRank hrank hjk
          exact mem_laurent_of_two_denom_forms (exchPoly_ne_zero M j) (exchPoly_ne_zero M k)
            (fun π hπ hπP => prime_not_dvd_var_of_dvd_exch hπ hπP)
            (fun π hπ hπP hπQ => no_common_prime_of_minor_ne_zero hminor π hπ hπP hπQ)
            hz₁ hz₂
        · -- Case B: `M (inl j) k ≠ 0`; WLOG `0 < M (inl j) k` by negating `M` if needed.
          suffices Hpos : ∀ (N : Matrix (n ⊕ n) n ℤ), IsSkewSymmetrizable (topBlock N) →
              FullColRank N → 0 < N (Sum.inl j) k →
              (extMutateSeq (j :: k :: w'') (extInitialCluster n, N)).1 r ∈
                laurentSubalgebra (n ⊕ n) by
            rcases lt_or_gt_of_ne hzero with hlt | hgt
            · rw [← extMutateSeq_neg (j :: k :: w'') (extInitialCluster n) M]
              exact Hpos (-M) (by rw [topBlock_neg]; exact isSkewSymmetrizable_neg hB)
                (fullColRank_neg hrank) (by simp [hlt])
            · exact Hpos M hB hrank hgt
          intro N hBN hrankN hposN
          have hdjN : N (Sum.inl j) j = 0 := skew_diag_zero hBN j
          let N' := extMatrixMutation j N
          have hBN' : IsSkewSymmetrizable (topBlock N') := by
            rw [topBlock_extMatrixMutation]; exact hBN.matrixMutation j
          have hrankN' : FullColRank N' := fullColRank_extMatrixMutation hrankN j hdjN
          have hdkN' : N' (Sum.inl k) k = 0 := skew_diag_zero hBN' k
          let N'' := extMatrixMutation k N'
          have hBN'' : IsSkewSymmetrizable (topBlock N'') := by
            rw [topBlock_extMatrixMutation]; exact hBN'.matrixMutation k
          have hrankN'' : FullColRank N'' := fullColRank_extMatrixMutation hrankN' k hdkN'
          have hdjN'' : N'' (Sum.inl j) j = 0 := skew_diag_zero hBN'' j
          let N''' := extMatrixMutation j N''
          have hBN''' : IsSkewSymmetrizable (topBlock N''') := by
            rw [topBlock_extMatrixMutation]; exact hBN''.matrixMutation j
          have hrankN''' : FullColRank N''' := fullColRank_extMatrixMutation hrankN'' j hdjN''
          -- Denominator form from `t₁ = μ_j(t₀)`.
          have hz_N1 : (extMutateSeq (k :: w'') (extInitialCluster n, N')).1 r ∈
              laurentSubalgebra (n ⊕ n) :=
            ih (w''.length + 1) (by omega) (k :: w'') rfl N' hBN' hrankN' r
          obtain ⟨g₁, d₁, b₁, hzN₁⟩ := mutHom_denom_form N j hdjN hz_N1
          rw [← extMutateSeq_cons_eq_mutHom N j hdjN (k :: w'') r] at hzN₁
          -- Denominator form from `t₃ = μ_j μ_k μ_j (t₀)` via IH on `j :: w''`.
          obtain ⟨Q, hQ_ne, hQ_cop, hΦ₃_form⟩ := threeStep_denom_form hBN hjk hposN
          have hz_N3 : (extMutateSeq (j :: w'') (extInitialCluster n, N''')).1 r ∈
              laurentSubalgebra (n ⊕ n) :=
            ih (w''.length + 1) (by omega) (j :: w'') rfl N''' hBN''' hrankN''' r
          obtain ⟨g₃, d₃, b₃, hzN₃⟩ := hΦ₃_form hz_N3
          have hΦ₃_eq : ((mutHom N j hdjN).comp ((mutHom N' k hdkN').comp (mutHom N'' j hdjN'')))
              ((extMutateSeq (j :: w'') (extInitialCluster n, N''')).1 r) =
              (extMutateSeq (j :: k :: w'') (extInitialCluster n, N)).1 r := by
            have h1 := extMutateSeq_cons_eq_mutHom N j hdjN (k :: j :: j :: w'') r
            have h2 := extMutateSeq_cons_eq_mutHom N' k hdkN' (j :: j :: w'') r
            have h3 := extMutateSeq_cons_eq_mutHom N'' j hdjN'' (j :: w'') r
            have hcomp : ((mutHom N j hdjN).comp
                ((mutHom N' k hdkN').comp (mutHom N'' j hdjN'')))
                ((extMutateSeq (j :: w'') (extInitialCluster n, N''')).1 r) =
                (extMutateSeq (j :: k :: j :: j :: w'') (extInitialCluster n, N)).1 r := by
              rw [h1, h2, h3]; rfl
            rw [hcomp]
            have hinv := extMutateSeq_involutive_at N hBN [j, k] j
            have hseq : extMutateSeq (j :: k :: j :: j :: w'') (extInitialCluster n, N) =
                extMutateSeq (j :: k :: w'') (extInitialCluster n, N) := by
              change extMutateSeq w'' (extSeedMutation j (extSeedMutation j
                (extMutateSeq [j, k] (extInitialCluster n, N)))) =
                extMutateSeq w'' (extMutateSeq [j, k] (extInitialCluster n, N))
              rw [hinv]
            rw [hseq]
          rw [hΦ₃_eq] at hzN₃
          exact mem_laurent_of_two_denom_forms (exchPoly_ne_zero N j) hQ_ne
            (fun π hπ hπP => prime_not_dvd_var_of_dvd_exch hπ hπP) hQ_cop hzN₁ hzN₃

end ExtendedLaurentPhenomenon

@[expose] public section

/-- **Laurent phenomenon (coefficient-free).** Let `B` be a skew-symmetrizable integer
`n × n` matrix and start from the seed `((X_i), B)` in `ℚ(X_i : i ∈ n)`. Every cluster variable
of every seed obtained by iterated mutation is a Laurent polynomial in the `X_i` with integer
coefficients (Fomin and Zelevinsky, *Cluster algebras I*, J. Amer. Math. Soc. 15 (2002),
Theorem 3.1; Fomin, Williams and Zelevinsky, *Introduction to cluster algebras, Chapters 1–3*,
arXiv:1608.05735v5, Theorem 3.3.1). -/
theorem laurent_phenomenon {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) (hB : IsSkewSymmetrizable B) (w : List n) (i : n) :
    (mutateSeq w (initialCluster n, B)).1 i ∈ laurentSubalgebra n := by
  let M := principalLift B
  have hBM : IsSkewSymmetrizable (topBlock M) := by
    rw [topBlock_principalLift]; exact hB
  have hmem := ext_laurent_phenomenon w M hBM (fullColRank_principalLift B) (Sum.inl i)
  obtain ⟨f, e, hz⟩ := mem_laurentSubalgebra_iff_div_monomial.mp hmem
  have hpos := posSpecRel_mutateSeq M w (Sum.inl i)
  simp only [M, topBlock_principalLift] at hpos
  obtain ⟨p, q, hp, hq, hzp, hup⟩ := hpos
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, map_zero] at hq; linarith
  have hqK_ne : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) q ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero hq_ne
  have hmK_ne : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
      (∏ r : n ⊕ n, MvPolynomial.X r ^ e r) ≠ 0 :=
    algebraMap_monomial_ne_zero e
  have heqK : algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n) (f * q) =
      algebraMap (MvPolynomial (n ⊕ n) ℤ) (ExtField n)
        (p * (∏ r : n ⊕ n, MvPolynomial.X r ^ e r)) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hmK_ne hqK_ne).mp (hz.symm.trans hzp)
  have heqR : f * q = p * (∏ r : n ⊕ n, MvPolynomial.X r ^ e r) :=
    (IsFractionRing.injective (MvPolynomial (n ⊕ n) ℤ) (ExtField n)) heqK
  have hspec := congrArg (specHom n) heqR
  rw [map_mul, map_mul] at hspec
  have hspec_mon : specHom n (∏ r : n ⊕ n, MvPolynomial.X r ^ e r) =
      ∏ j : n, MvPolynomial.X j ^ e (Sum.inl j) := by
    rw [map_prod, Fintype.prod_sum_type]
    have h1 : (∏ j : n, specHom n (MvPolynomial.X (Sum.inl j) ^ e (Sum.inl j))) =
        ∏ j : n, MvPolynomial.X j ^ e (Sum.inl j) :=
      Finset.prod_congr rfl fun j _ => by simp [specHom]
    have h2 : (∏ j : n, specHom n (MvPolynomial.X (Sum.inr j) ^ e (Sum.inr j))) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [specHom]
    rw [h1, h2, mul_one]
  rw [hspec_mon] at hspec
  have hsq_ne : specHom n q ≠ 0 := by
    intro h0
    have hev := evalAllOne_spec q
    rw [h0, map_zero] at hev; linarith
  have hsqK_ne : algebraMap (MvPolynomial n ℤ) (FractionRing (MvPolynomial n ℤ))
      (specHom n q) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero hsq_ne
  have hsmK_ne : algebraMap (MvPolynomial n ℤ) (FractionRing (MvPolynomial n ℤ))
      (∏ j : n, MvPolynomial.X j ^ e (Sum.inl j)) ≠ 0 :=
    algebraMap_monomial_ne_zero (fun j => e (Sum.inl j))
  refine mem_laurentSubalgebra_iff_div_monomial.mpr ⟨specHom n f, fun j => e (Sum.inl j), ?_⟩
  rw [hup]
  apply (div_eq_div_iff hsqK_ne hsmK_ne).mpr
  have hspecK := congrArg (algebraMap (MvPolynomial n ℤ) (FractionRing (MvPolynomial n ℤ))) hspec
  simpa [map_mul, mul_comm] using hspecK.symm

end

end MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonGeneral
