/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolution

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Expected characteristic polynomials and finite free additive convolution

This file proves the expected characteristic polynomial identities of Marcus, Spielman, and
Srivastava (2022, Theorem 2.10 with Lemma 2.6 and Corollary 2.7) for both uniformly random signed
permutation matrices and Haar-random unitary matrices.

## Main results

* `MathlibExt.Algebra.Polynomial.finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm`: the
  coefficientwise average of `(A + Q * B * Qᴴ).charpoly` over signed permutation matrices `Q`
  equals `finiteFreeAdditiveConvolution d A.charpoly B.charpoly`.
* `MathlibExt.Algebra.Polynomial.finiteFreeAdditiveConvolution_charpoly_coeff_haar`: the
  coefficientwise expectation of `(A + U * B * Uᴴ).charpoly` over normalized Haar measure on
  `Matrix.unitaryGroup (Fin d) ℂ` equals `finiteFreeAdditiveConvolution d A.charpoly B.charpoly`.
-/

@[expose] public section

open MeasureTheory Finset Polynomial
open scoped Matrix

namespace MathlibExt.Algebra.Polynomial

/-! ### Sign matrices and signed permutations -/

private def boolSign (b : Bool) : ℂ :=
  if b then 1 else -1

private lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

private lemma star_boolSign (b : Bool) : star (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

private def signDiag {α : Type*} [DecidableEq α] (s : α → Bool) : Matrix α α ℂ :=
  Matrix.diagonal fun i => boolSign (s i)

private lemma signDiag_conjTranspose {α : Type*} [DecidableEq α] (s : α → Bool) :
    (signDiag s)ᴴ = signDiag s := by
  ext i j
  simp only [signDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; simp [star_boolSign]
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

private lemma signDiag_mul_self {α : Type*} [Fintype α] [DecidableEq α] (s : α → Bool) :
    signDiag s * signDiag s = 1 := by
  ext i j
  simp only [signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [boolSign_mul_self]
  · simp [hij]

private lemma signDiag_conj_apply {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → Bool) (N : Matrix α α ℂ) (i j : α) :
    (signDiag s * N * (signDiag s)ᴴ) i j = boolSign (s i) * boolSign (s j) * N i j := by
  rw [signDiag_conjTranspose]
  simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private lemma perm_inv_apply_self {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma perm_apply_inv_self {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private lemma permMatrix_apply_eq {d : ℕ} (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    σ.permMatrix ℂ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_conjTranspose_eq {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (σ.permMatrix ℂ)ᴴ = σ⁻¹.permMatrix ℂ := by
  ext i j
  rw [Matrix.conjTranspose_apply, permMatrix_apply_eq, permMatrix_apply_eq]
  by_cases h : σ j = i
  · have h' : σ⁻¹ i = j := by rw [← h, perm_inv_apply_self]
    simp only [h, h', ↓reduceIte, star_one]
  · have h' : σ⁻¹ i ≠ j := fun h' => h (by rw [← h', perm_apply_inv_self])
    simp only [h, h', ↓reduceIte, star_zero]

private lemma permMatrix_conj_eq_submatrix {d : ℕ} (σ : Equiv.Perm (Fin d))
    (B : Matrix (Fin d) (Fin d) ℂ) :
    σ.permMatrix ℂ * B * (σ.permMatrix ℂ)ᴴ = B.submatrix σ σ := by
  ext i j
  rw [permMatrix_conjTranspose_eq, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, permMatrix_apply_eq]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro h; exact absurd (mem_univ _) h
  · intro l _ hlj
    have hneq : σ⁻¹ l ≠ j := fun h => hlj (by rw [← h, perm_apply_inv_self])
    simp only [hneq, ↓reduceIte, mul_zero]
  · intro h; exact absurd (mem_univ _) h

private lemma signedPerm_mem_unitaryGroup {d : ℕ}
    (s : (Fin d → Bool) × Equiv.Perm (Fin d)) :
    signDiag s.1 * s.2.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change (signDiag s.1 * s.2.permMatrix ℂ) * (signDiag s.1 * s.2.permMatrix ℂ)ᴴ = 1
  have hpm : s.2.permMatrix ℂ * (s.2.permMatrix ℂ)ᴴ = 1 := by
    have h1 := permMatrix_conj_eq_submatrix s.2 (1 : Matrix (Fin d) (Fin d) ℂ)
    rw [Matrix.mul_one] at h1
    rw [h1]
    ext i j
    simp [Matrix.one_apply]
  rw [Matrix.conjTranspose_mul, signDiag_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (s.2.permMatrix ℂ), hpm, Matrix.one_mul, signDiag_mul_self]

/-! ### Splitting a finite type along a subset and sign-averaging determinant -/

private def splitFinsetEquiv {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    α ≃ (Sᶜ : Finset α) ⊕ S where
  toFun a := if h : a ∈ S then Sum.inr ⟨a, h⟩ else Sum.inl ⟨a, Finset.mem_compl.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv a := by by_cases h : a ∈ S <;> simp [h]
  right_inv x := by
    rcases x with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hnot : a ∉ S := Finset.mem_compl.mp ha
      simp [hnot]
    · simp [ha]

private lemma sum_prod_boolSign {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (π : Equiv.Perm α) :
    (∑ s : α → Bool, ∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))) =
      if ∀ a, a ∈ S ↔ π a ∈ S then (2 ^ Fintype.card α : ℂ) else 0 := by
  split_ifs with hpres
  · have hterm : ∀ s : α → Bool,
        (∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))) = 1 := by
      intro s
      rw [Finset.prod_mul_distrib]
      have hbij : (∏ a ∈ S, boolSign (s (π a))) = ∏ a ∈ S, boolSign (s a) :=
        Finset.prod_bij (fun a _ => π a) (fun a ha => (hpres a).mp ha)
          (fun _ _ _ _ h => π.injective h)
          (fun b hb => ⟨π⁻¹ b, (hpres (π⁻¹ b)).mpr (by simpa using hb), by simp⟩)
          (fun _ _ => rfl)
      rw [hbij, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun a _ => boolSign_mul_self (s a)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · push Not at hpres
    obtain ⟨a₀, ha₀⟩ := hpres
    let b : α := π a₀
    have hxor : (b ∈ S ∧ π⁻¹ b ∉ S) ∨ (b ∉ S ∧ π⁻¹ b ∈ S) := by
      have hinv : π⁻¹ b = a₀ := perm_inv_apply_self π a₀
      rw [hinv]
      rcases ha₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    let flip : (α → Bool) ≃ (α → Bool) :=
      { toFun := fun s => Function.update s b (!s b)
        invFun := fun s => Function.update s b (!s b)
        left_inv := fun s => by
          funext x
          by_cases hx : x = b
          · subst hx; simp
          · simp [Function.update_of_ne hx]
        right_inv := fun s => by
          funext x
          by_cases hx : x = b
          · subst hx; simp
          · simp [Function.update_of_ne hx] }
    have hprod_flip : ∀ (T : Finset α) (e : Equiv.Perm α) (s : α → Bool),
        (∏ a ∈ T, boolSign (flip s (e a))) =
          (if e⁻¹ b ∈ T then (-1 : ℂ) else 1) * ∏ a ∈ T, boolSign (s (e a)) := by
      intro T e s
      by_cases hmem : e⁻¹ b ∈ T
      · simp only [hmem, ↓reduceIte]
        rw [← Finset.mul_prod_erase T _ hmem, ← Finset.mul_prod_erase T _ hmem]
        have hhead : boolSign (flip s (e (e⁻¹ b))) = -boolSign (s (e (e⁻¹ b))) := by
          simp [flip, boolSign_not]
        have htail : (∏ a ∈ T.erase (e⁻¹ b), boolSign (flip s (e a))) =
            ∏ a ∈ T.erase (e⁻¹ b), boolSign (s (e a)) := by
          refine Finset.prod_congr rfl fun a ha => ?_
          have hne : e a ≠ b := fun h =>
            (ne_of_mem_erase ha) (by rw [← h, perm_inv_apply_self])
          simp [flip, Function.update_of_ne hne]
        rw [hhead, htail]; ring
      · simp only [hmem, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun a ha => ?_
        have hne : e a ≠ b := fun h => hmem (by rw [← h, perm_inv_apply_self]; exact ha)
        simp [flip, Function.update_of_ne hne]
    have hneg : ∀ s : α → Bool,
        (∏ a ∈ S, (boolSign (flip s (π a)) * boolSign (flip s a))) =
          -(∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))) := by
      intro s
      have h1 := hprod_flip S π s
      have h2 := hprod_flip S 1 s
      simp only [inv_one, Equiv.Perm.coe_one, id_eq] at h2
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h1, h2]
      rcases hxor with ⟨hb, hpi⟩ | ⟨hb, hpi⟩
      · simp only [hpi, hb, ↓reduceIte]; ring
      · simp only [hpi, hb, ↓reduceIte]; ring
    let f : (α → Bool) → ℂ := fun s => ∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))
    have hsum_neg : (∑ s : α → Bool, f s) = -(∑ s : α → Bool, f s) := by
      calc ∑ s : α → Bool, f s = ∑ s : α → Bool, f (flip s) :=
            (Equiv.sum_comp flip f).symm
        _ = ∑ s : α → Bool, -f s := Finset.sum_congr rfl fun s _ => hneg s
        _ = -(∑ s : α → Bool, f s) := Finset.sum_neg_distrib f
    have h2 : (2 : ℂ) * (∑ s : α → Bool, f s) = 0 := by
      have := congrArg (· + ∑ s : α → Bool, f s) hsum_neg
      ring_nf at this ⊢
      simpa using this
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Equivalence between pairs of permutations on `Sᶜ` and `S` and permutations preserving `S`. -/
private noncomputable def permPreserveEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    (Equiv.Perm (Sᶜ : Finset α) × Equiv.Perm S) ≃
      {π : Equiv.Perm α // ∀ a, a ∈ S ↔ π a ∈ S} :=
  let e := splitFinsetEquiv S
  { toFun := fun p =>
      ⟨e.trans ((Equiv.sumCongr p.1 p.2).trans e.symm), fun a => by
        by_cases h : a ∈ S
        · simp [e, splitFinsetEquiv, h, (p.2 ⟨a, h⟩).2]
        · have hc : a ∈ (Sᶜ : Finset α) := Finset.mem_compl.mpr h
          have hnot : (p.1 ⟨a, hc⟩ : α) ∉ S := Finset.mem_compl.mp (p.1 ⟨a, hc⟩).2
          simp [e, splitFinsetEquiv, h, hnot]⟩
    invFun := fun π =>
      (Equiv.ofBijective
        (fun x : (Sᶜ : Finset α) =>
          ⟨π.1 x.1, Finset.mem_compl.mpr fun hmem =>
            Finset.mem_compl.mp x.2 ((π.2 x.1).mpr hmem)⟩)
        ⟨fun x y h => Subtype.ext (π.1.injective (congrArg Subtype.val h)),
         fun y =>
          ⟨⟨π.1.symm y.1, Finset.mem_compl.mpr fun hmem =>
            Finset.mem_compl.mp y.2 (by simpa using (π.2 _).mp hmem)⟩,
            Subtype.ext (π.1.apply_symm_apply y.1)⟩⟩,
       Equiv.ofBijective
        (fun x : S => ⟨π.1 x.1, (π.2 x.1).mp x.2⟩)
        ⟨fun x y h => Subtype.ext (π.1.injective (congrArg Subtype.val h)),
         fun y =>
          ⟨⟨π.1.symm y.1, (π.2 _).mpr (by simp [y.2])⟩,
            Subtype.ext (π.1.apply_symm_apply y.1)⟩⟩)
    left_inv := fun ⟨σ₁, σ₂⟩ => by
      ext x
      · have hnot : x.1 ∉ S := Finset.mem_compl.mp x.2
        simp [e, splitFinsetEquiv, hnot]
      · simp [e, splitFinsetEquiv]
    right_inv := fun ⟨π, hπ⟩ => by
      ext a
      by_cases h : a ∈ S <;> simp [e, splitFinsetEquiv, h] <;> rfl }

private lemma permPreserveEquiv_sign {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (σ₁ : Equiv.Perm (Sᶜ : Finset α)) (σ₂ : Equiv.Perm S) :
    Equiv.Perm.sign (permPreserveEquiv S (σ₁, σ₂)).1 =
      Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  let e := splitFinsetEquiv S
  have h1 : (permPreserveEquiv S (σ₁, σ₂)).1 =
      Equiv.permCongr e.symm (Equiv.Perm.sumCongr σ₁ σ₂) := by
    ext a
    by_cases h : a ∈ S <;> simp [permPreserveEquiv, e, splitFinsetEquiv, h, Equiv.permCongr_apply]
  rw [h1, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma sum_det_add_signDiag {α : Type*} [Fintype α] [DecidableEq α]
    (M N : Matrix α α ℂ) :
    (∑ s : α → Bool, (M + signDiag s * N * (signDiag s)ᴴ).det) =
      (2 ^ Fintype.card α : ℂ) * ∑ S : Finset α,
        (M.submatrix (Subtype.val : (Sᶜ : Finset α) → α) Subtype.val).det *
          (N.submatrix (Subtype.val : S → α) Subtype.val).det := by
  have hexp : ∀ s : α → Bool, (M + signDiag s * N * (signDiag s)ᴴ).det =
      ∑ π : Equiv.Perm α, ∑ S : Finset α,
        ((Equiv.Perm.sign π : ℤ) : ℂ) *
          (∏ a ∈ Sᶜ, M (π a) a) * (∏ a ∈ S, N (π a) a) *
          (∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))) := by
    intro s
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun π _ => ?_
    have hprod : (∏ a : α, (M + signDiag s * N * (signDiag s)ᴴ) (π a) a) =
        ∑ S : Finset α, (∏ a ∈ Sᶜ, M (π a) a) * (∏ a ∈ S, N (π a) a) *
          (∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))) := by
      have hcomm : (∏ a : α, (M + signDiag s * N * (signDiag s)ᴴ) (π a) a) =
          ∏ a : α, (boolSign (s (π a)) * boolSign (s a) * N (π a) a + M (π a) a) :=
        Finset.prod_congr rfl fun a _ => by
          rw [Matrix.add_apply, signDiag_conj_apply, add_comm]
      rw [hcomm, Finset.prod_add]
      have hpow : (Finset.univ : Finset α).powerset = Finset.univ := Finset.powerset_univ
      rw [hpow]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, show (univ : Finset α) \ S = Sᶜ by ext x; simp]
      ring
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap2 :
      (∑ π : Equiv.Perm α, ∑ s : α → Bool, ∑ S : Finset α,
        ((Equiv.Perm.sign π : ℤ) : ℂ) *
          (∏ a ∈ Sᶜ, M (π a) a) * (∏ a ∈ S, N (π a) a) *
          (∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a)))) =
      ∑ S : Finset α, ∑ π : Equiv.Perm α,
        ((Equiv.Perm.sign π : ℤ) : ℂ) *
          (∏ a ∈ Sᶜ, M (π a) a) * (∏ a ∈ S, N (π a) a) *
          (∑ s : α → Bool, ∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))) := by
    calc _ = ∑ π : Equiv.Perm α, ∑ S : Finset α, ∑ s : α → Bool,
              ((Equiv.Perm.sign π : ℤ) : ℂ) *
                (∏ a ∈ Sᶜ, M (π a) a) * (∏ a ∈ S, N (π a) a) *
                (∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))) :=
            Finset.sum_congr rfl fun π _ => Finset.sum_comm
      _ = ∑ S : Finset α, ∑ π : Equiv.Perm α, ∑ s : α → Bool,
            ((Equiv.Perm.sign π : ℤ) : ℂ) *
              (∏ a ∈ Sᶜ, M (π a) a) * (∏ a ∈ S, N (π a) a) *
              (∏ a ∈ S, (boolSign (s (π a)) * boolSign (s a))) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun S _ =>
            Finset.sum_congr rfl fun π _ => (Finset.mul_sum _ _ _).symm
  rw [hswap2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [sum_prod_boolSign S]
  let g : Equiv.Perm α → ℂ := fun π =>
    ((Equiv.Perm.sign π : ℤ) : ℂ) * (∏ a ∈ Sᶜ, M (π a) a) * (∏ a ∈ S, N (π a) a)
  have hfilt :
      (∑ π : Equiv.Perm α,
        g π * (if ∀ a, a ∈ S ↔ π a ∈ S then (2 ^ Fintype.card α : ℂ) else 0)) =
      (2 ^ Fintype.card α : ℂ) *
        ∑ π : {π : Equiv.Perm α // ∀ a, a ∈ S ↔ π a ∈ S}, g π.1 := by
    calc (∑ π : Equiv.Perm α,
            g π * (if ∀ a, a ∈ S ↔ π a ∈ S then (2 ^ Fintype.card α : ℂ) else 0))
        = ∑ π : Equiv.Perm α,
            if ∀ a, a ∈ S ↔ π a ∈ S then (2 ^ Fintype.card α : ℂ) * g π else 0 :=
          Finset.sum_congr rfl fun π _ => by split_ifs <;> ring
      _ = ∑ π ∈ (univ : Finset (Equiv.Perm α)).filter (fun π => ∀ a, a ∈ S ↔ π a ∈ S),
            (2 ^ Fintype.card α : ℂ) * g π := (Finset.sum_filter _ _).symm
      _ = (2 ^ Fintype.card α : ℂ) *
            ∑ π ∈ (univ : Finset (Equiv.Perm α)).filter (fun π => ∀ a, a ∈ S ↔ π a ∈ S), g π :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 ^ Fintype.card α : ℂ) *
            ∑ π : {π : Equiv.Perm α // ∀ a, a ∈ S ↔ π a ∈ S}, g π.1 := by
          congr 1
          exact Finset.sum_subtype (p := fun π : Equiv.Perm α => ∀ a, a ∈ S ↔ π a ∈ S)
            (univ.filter fun π : Equiv.Perm α => ∀ a, a ∈ S ↔ π a ∈ S)
            (fun π => by simp) g
  change (∑ π : Equiv.Perm α,
      g π * (if ∀ a, a ∈ S ↔ π a ∈ S then (2 ^ Fintype.card α : ℂ) else 0)) = _
  rw [hfilt]
  congr 1
  rw [← Equiv.sum_comp (permPreserveEquiv S)]
  rw [Fintype.sum_prod_type, Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₂ _ => ?_
  dsimp only [g]
  rw [permPreserveEquiv_sign]
  have h1 : (∏ a ∈ Sᶜ, M ((permPreserveEquiv S (σ₁, σ₂)).1 a) a) =
      ∏ a : (Sᶜ : Finset α), M (σ₁ a).1 a.1 := by
    rw [← Finset.prod_coe_sort (Sᶜ : Finset α)]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hnot : a.1 ∉ S := Finset.mem_compl.mp a.2
    simp [permPreserveEquiv, splitFinsetEquiv, hnot]
  have h2 : (∏ a ∈ S, N ((permPreserveEquiv S (σ₁, σ₂)).1 a) a) =
      ∏ a : S, N (σ₂ a).1 a.1 := by
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [permPreserveEquiv, splitFinsetEquiv, a.2]
  rw [h1, h2]
  simp only [Matrix.submatrix_apply, Units.val_mul, Int.cast_mul]
  ring

/-! ### Permutation-averaging principal minors -/

private lemma card_perm_map_eq {d j : ℕ} (S T : Finset (Fin d))
    (hS : S.card = j) (hT : T.card = j) :
    ((univ : Finset (Equiv.Perm (Fin d))).filter
      fun σ => S.map σ.toEmbedding = T).card = j.factorial * (d - j).factorial := by
  have hSc : (Sᶜ : Finset (Fin d)).card = d - j := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  have hTc : (Tᶜ : Finset (Fin d)).card = d - j := by
    rw [Finset.card_compl, Fintype.card_fin, hT]
  let eS : S ≃ T := (S.equivFinOfCardEq hS).trans (T.equivFinOfCardEq hT).symm
  let eSc : (Sᶜ : Finset (Fin d)) ≃ (Tᶜ : Finset (Fin d)) :=
    ((Sᶜ : Finset (Fin d)).equivFinOfCardEq hSc).trans
      ((Tᶜ : Finset (Fin d)).equivFinOfCardEq hTc).symm
  let e₀ : Equiv.Perm (Fin d) :=
    (splitFinsetEquiv S).trans ((Equiv.sumCongr eSc eS).trans (splitFinsetEquiv T).symm)
  have he₀ : ∀ a, a ∈ S ↔ e₀ a ∈ T := fun a => by
    by_cases h : a ∈ S
    · simp [e₀, splitFinsetEquiv, h, (eS ⟨a, h⟩).2]
    · have hc : a ∈ (Sᶜ : Finset (Fin d)) := Finset.mem_compl.mpr h
      have hnot : (eSc ⟨a, hc⟩ : Fin d) ∉ T := Finset.mem_compl.mp (eSc ⟨a, hc⟩).2
      simp [e₀, splitFinsetEquiv, h, hnot]
  have hbij : ((univ : Finset (Equiv.Perm (Fin d))).filter
        fun σ => S.map σ.toEmbedding = T).card =
      Fintype.card {τ : Equiv.Perm (Fin d) // ∀ a, a ∈ S ↔ τ a ∈ S} := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun σ _ => e₀⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      have hmap : S.map σ.toEmbedding = T := (mem_filter.mp hσ).2
      rw [mem_filter]
      refine ⟨mem_univ _, fun a => ?_⟩
      change a ∈ S ↔ e₀⁻¹ (σ a) ∈ S
      rw [he₀ (e₀⁻¹ (σ a)), perm_apply_inv_self]
      constructor
      · intro ha; rw [← hmap]; exact mem_map.mpr ⟨a, ha, rfl⟩
      · intro hσa
        rw [← hmap, mem_map] at hσa
        obtain ⟨a', ha', heq⟩ := hσa
        exact σ.injective heq ▸ ha'
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      have hpres : ∀ a, a ∈ S ↔ τ a ∈ S := (mem_filter.mp hτ).2
      refine ⟨e₀ * τ, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      ext b
      simp only [mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (he₀ (τ a)).mp ((hpres a).mp ha)
      · intro hb
        refine ⟨τ⁻¹ (e₀⁻¹ b), ?_, by simp⟩
        exact (hpres _).mpr (by simpa using (he₀ (e₀⁻¹ b)).mpr (by simpa using hb))
  rw [hbij, ← Fintype.card_congr (permPreserveEquiv S), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hS, hSc, mul_comm]

private lemma sum_perm_det_submatrix {d j : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (S : Finset (Fin d)) (hS : S.card = j) :
    (∑ σ : Equiv.Perm (Fin d),
        ((B.submatrix σ σ).submatrix (Subtype.val : S → Fin d) Subtype.val).det) =
      ((j.factorial * (d - j).factorial : ℕ) : ℂ) *
        ∑ T ∈ (univ : Finset (Fin d)).powersetCard j,
          (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det := by
  have hdet_map : ∀ σ : Equiv.Perm (Fin d),
      let T : Finset (Fin d) := S.map σ.toEmbedding
      ((B.submatrix σ σ).submatrix (Subtype.val : S → Fin d) Subtype.val).det =
        (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det := by
    intro σ T
    let e : S ≃ T :=
      { toFun := fun x => ⟨σ x.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨σ⁻¹ y.1, by
          obtain ⟨a, ha, hya⟩ := mem_map.mp y.2
          have : σ⁻¹ y.1 = a := by rw [← hya, Equiv.coe_toEmbedding, perm_inv_apply_self]
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (perm_inv_apply_self σ x.1)
        right_inv := fun y => Subtype.ext (perm_apply_inv_self σ y.1) }
    have hsub : (B.submatrix σ σ).submatrix (Subtype.val : S → Fin d) Subtype.val =
        (B.submatrix (Subtype.val : T → Fin d) Subtype.val).submatrix e e := by
      ext x y; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun σ : Equiv.Perm (Fin d) => S.map σ.toEmbedding)
    (t := (univ : Finset (Fin d)).powersetCard j)
    (fun σ _ => mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, hS]⟩)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTcard : T.card = j := (mem_powersetCard.mp hT).2
  have hcongr : (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin d) => S.map σ.toEmbedding = T),
      ((B.submatrix σ σ).submatrix (Subtype.val : S → Fin d) Subtype.val).det) =
      ∑ _σ ∈ univ.filter (fun σ : Equiv.Perm (Fin d) => S.map σ.toEmbedding = T),
        (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hmap : S.map σ.toEmbedding = T := (mem_filter.mp hσ).2
    rw [hdet_map σ]
    cases hmap
    rfl
  rw [hcongr, Finset.sum_const, card_perm_map_eq S T hS hTcard, nsmul_eq_mul]

/-! ### Signed-permutation expected characteristic polynomial -/

private lemma sum_signDiag_submatrix_det {d : ℕ} (A C : Matrix (Fin d) (Fin d) ℂ)
    (U : Finset (Fin d)) :
    (∑ s : Fin d → Bool,
        ((A + signDiag s * C * (signDiag s)ᴴ).submatrix
          (Subtype.val : U → Fin d) Subtype.val).det) =
      (2 ^ d : ℂ) * ∑ S ∈ U.powerset,
        (A.submatrix (Subtype.val : (U \ S : Finset (Fin d)) → Fin d) Subtype.val).det *
          (C.submatrix (Subtype.val : S → Fin d) Subtype.val).det := by
  let splitU := splitFinsetEquiv U
  let eBool : (Fin d → Bool) ≃ ((Uᶜ : Finset (Fin d)) → Bool) × (U → Bool) :=
    (Equiv.arrowCongr splitU (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hsub : ∀ s : Fin d → Bool,
      (A + signDiag s * C * (signDiag s)ᴴ).submatrix (Subtype.val : U → Fin d) Subtype.val =
        A.submatrix Subtype.val Subtype.val +
          signDiag (fun u : U => s u.1) * (C.submatrix Subtype.val Subtype.val) *
            (signDiag (fun u : U => s u.1))ᴴ := by
    intro s
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.add_apply, signDiag_conj_apply]
  simp_rw [hsub]
  have hcomp : (∑ s : Fin d → Bool,
        (A.submatrix (Subtype.val : U → Fin d) Subtype.val +
          signDiag (fun u : U => s u.1) *
            (C.submatrix (Subtype.val : U → Fin d) Subtype.val) *
            (signDiag (fun u : U => s u.1))ᴴ).det) =
      ∑ p : ((Uᶜ : Finset (Fin d)) → Bool) × (U → Bool),
        (A.submatrix (Subtype.val : U → Fin d) Subtype.val +
          signDiag p.2 * (C.submatrix (Subtype.val : U → Fin d) Subtype.val) *
            (signDiag p.2)ᴴ).det := by
    rw [← Equiv.sum_comp eBool.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hfun : (fun u : U => eBool.symm p u.1) = p.2 := by
      funext u
      change (Sum.elim p.1 p.2) (splitU u.1) = p.2 u
      simp [splitU, splitFinsetEquiv, u.2]
    rw [hfun]
  rw [hcomp, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin, nsmul_eq_mul, sum_det_add_signDiag, Fintype.card_coe,
    ← mul_assoc]
  have hpow2 : ((2 ^ (d - U.card) : ℕ) : ℂ) * (2 ^ U.card : ℂ) = (2 ^ d : ℂ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
      Nat.sub_add_cancel (by simpa using Finset.card_le_univ U)]
  rw [hpow2]
  congr 1
  refine Finset.sum_bij (fun S' _ => S'.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
  · intro S' _
    rw [mem_powerset]
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact u.2
  · intro S₁ _ S₂ _ h
    ext u
    have := Finset.ext_iff.mp h u.1
    simpa [mem_map] using this
  · intro S hS
    have hSU : S ⊆ U := mem_powerset.mp hS
    refine ⟨univ.filter fun u : U => u.1 ∈ S, mem_univ _, ?_⟩
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ hu, fun hx => ⟨⟨x, hSU hx⟩, hx, rfl⟩⟩
  · intro S' _
    let S : Finset (Fin d) := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    let he1 : (S'ᶜ : Finset U) ≃ (U \ S : Finset (Fin d)) :=
      { toFun := fun x => ⟨x.1.1, mem_sdiff.mpr ⟨x.1.2, by
          have hnot : x.1 ∉ S' := Finset.mem_compl.mp x.2
          simpa [S, mem_map] using hnot⟩⟩
        invFun := fun y => ⟨⟨y.1, (mem_sdiff.mp y.2).1⟩, Finset.mem_compl.mpr fun hy =>
          (mem_sdiff.mp y.2).2 (mem_map.mpr ⟨⟨y.1, (mem_sdiff.mp y.2).1⟩, hy, rfl⟩)⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl }
    let he2 : S' ≃ S :=
      { toFun := fun x => ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          let hyU : y.1 ∈ U := by obtain ⟨u, _, hu⟩ := mem_map.mp y.2; exact hu ▸ u.2
          ⟨⟨y.1, hyU⟩, by
            obtain ⟨u, hu, huy⟩ := mem_map.mp y.2
            have heq : (⟨y.1, hyU⟩ : U) = u := Subtype.ext huy.symm
            exact heq ▸ hu⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl }
    have hM1 : (A.submatrix (Subtype.val : U → Fin d) Subtype.val).submatrix
        (Subtype.val : (S'ᶜ : Finset U) → U) Subtype.val =
        (A.submatrix (Subtype.val : (U \ S : Finset (Fin d)) → Fin d) Subtype.val).submatrix
          he1 he1 := by
      ext x y; rfl
    have hM2 : (C.submatrix (Subtype.val : U → Fin d) Subtype.val).submatrix
        (Subtype.val : S' → U) Subtype.val =
        (C.submatrix (Subtype.val : S → Fin d) Subtype.val).submatrix he2 he2 := by
      ext x y; rfl
    rw [hM1, hM2, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]

private lemma coeff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℂ k) f s

/-- **Finite free additive convolution as a signed-permutation average** (Marcus, Spielman, and
Srivastava 2022, Theorem 2.10 and Lemma 2.6). -/
public theorem finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k =
      (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d),
        let Q : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ
        (A + Q * B * Qᴴ).charpoly.coeff k) /
        (Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℂ) := by
  by_cases hkd : d < k
  · have hlhs : (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k = 0 := by
      unfold finiteFreeAdditiveConvolution
      rw [coeff_finsetSum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne : k ≠ d - r := by omega
      simp [hne]
    have hrhs : ∀ s : (Fin d → Bool) × Equiv.Perm (Fin d),
        let Q : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ
        (A + Q * B * Qᴴ).charpoly.coeff k = 0 := by
      intro s
      dsimp only
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact hkd
    rw [hlhs]
    have hsum0 : (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d),
        let Q : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ
        (A + Q * B * Qᴴ).charpoly.coeff k) = 0 :=
      Finset.sum_eq_zero fun s _ => hrhs s
    rw [hsum0, zero_div]
  · push Not at hkd
    let m : ℕ := d - k
    have hm : m ≤ d := Nat.sub_le d k
    have hkm : k = d - m := (Nat.sub_sub_self hkd).symm
    rw [hkm]
    have hlhs : (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff (d - m) =
        ∑ ij ∈ Finset.antidiagonal m,
          ((Nat.factorial (d - ij.1) : ℂ) * (Nat.factorial (d - ij.2) : ℂ) /
            ((Nat.factorial d : ℂ) * (Nat.factorial (d - m) : ℂ))) *
            A.charpoly.coeff (d - ij.1) * B.charpoly.coeff (d - ij.2) := by
      unfold finiteFreeAdditiveConvolution
      rw [coeff_finsetSum, Finset.sum_eq_single m]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro r hr hrm
        have hrd : r ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hr)
        have hne : d - m ≠ d - r := by omega
        rw [Polynomial.coeff_C_mul_X_pow]; simp [hne]
      · intro hm_not
        exact absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) hm_not
    rw [hlhs]
    have hcard : (Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℂ) =
        (2 ^ d : ℂ) * (d.factorial : ℂ) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_perm,
        Fintype.card_fin]
      push_cast; rfl
    have hnum_eq :
        (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d),
          let Q : Matrix (Fin d) (Fin d) ℂ :=
            Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ
          (A + Q * B * Qᴴ).charpoly.coeff (d - m)) =
        (-1 : ℂ) ^ m * (2 ^ d : ℂ) *
          ∑ U ∈ (univ : Finset (Fin d)).powersetCard m, ∑ S ∈ U.powerset,
            (A.submatrix (Subtype.val : (U \ S : Finset (Fin d)) → Fin d) Subtype.val).det *
              (((S.card.factorial * (d - S.card).factorial : ℕ) : ℂ) *
                ∑ T ∈ (univ : Finset (Fin d)).powersetCard S.card,
                  (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det) := by
      rw [Fintype.sum_prod_type_right]
      have hinner : ∀ σ : Equiv.Perm (Fin d),
          (∑ s : Fin d → Bool,
            (A + (Matrix.diagonal (fun i ↦ if s i then 1 else -1) * σ.permMatrix ℂ) * B *
              (Matrix.diagonal (fun i ↦ if s i then 1 else -1) * σ.permMatrix ℂ)ᴴ).charpoly.coeff
                (d - m)) =
          (-1 : ℂ) ^ m * (2 ^ d : ℂ) *
            ∑ U ∈ (univ : Finset (Fin d)).powersetCard m, ∑ S ∈ U.powerset,
              (A.submatrix (Subtype.val : (U \ S : Finset (Fin d)) → Fin d) Subtype.val).det *
                ((B.submatrix σ σ).submatrix (Subtype.val : S → Fin d) Subtype.val).det := by
        intro σ
        have hstep1 : ∀ s : Fin d → Bool,
            (A + (Matrix.diagonal (fun i ↦ if s i then 1 else -1) * σ.permMatrix ℂ) * B *
              (Matrix.diagonal (fun i ↦ if s i then 1 else -1) * σ.permMatrix ℂ)ᴴ).charpoly.coeff
                (d - m) =
            (-1 : ℂ) ^ m * ∑ U ∈ (univ : Finset (Fin d)).powersetCard m,
              ((A + signDiag s * (B.submatrix σ σ) * (signDiag s)ᴴ).submatrix
                (Subtype.val : U → Fin d) Subtype.val).det := by
          intro s
          have hconj :
              (Matrix.diagonal (fun i ↦ if s i then 1 else -1) * σ.permMatrix ℂ) * B *
                (Matrix.diagonal (fun i ↦ if s i then 1 else -1) * σ.permMatrix ℂ)ᴴ =
              signDiag s * (B.submatrix σ σ) * (signDiag s)ᴴ := by
            rw [Matrix.conjTranspose_mul, ← permMatrix_conj_eq_submatrix σ B]
            change (signDiag s * σ.permMatrix ℂ) * B * ((σ.permMatrix ℂ)ᴴ * (signDiag s)ᴴ) = _
            simp only [Matrix.mul_assoc]
          rw [hconj]
          have hcm := Matrix.charpoly_coeff_eq_sum_minors
            (A + signDiag s * (B.submatrix σ σ) * (signDiag s)ᴴ) m
            (by rw [Fintype.card_fin]; exact hm)
          simpa using hcm
        simp_rw [hstep1, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [sum_signDiag_submatrix_det A (B.submatrix σ σ), ← Finset.mul_sum, ← mul_assoc]
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum, sum_perm_det_submatrix B S rfl]
    have hregroup :
        (∑ U ∈ (univ : Finset (Fin d)).powersetCard m, ∑ S ∈ U.powerset,
          (A.submatrix (Subtype.val : (U \ S : Finset (Fin d)) → Fin d) Subtype.val).det *
            (((S.card.factorial * (d - S.card).factorial : ℕ) : ℂ) *
              ∑ T ∈ (univ : Finset (Fin d)).powersetCard S.card,
                (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det)) =
        ∑ ij ∈ Finset.antidiagonal m,
          ((((d - ij.1).choose ij.2 * ij.2.factorial * (d - ij.2).factorial : ℕ) : ℂ)) *
            (∑ R ∈ (univ : Finset (Fin d)).powersetCard ij.1,
              (A.submatrix (Subtype.val : R → Fin d) Subtype.val).det) *
            (∑ T ∈ (univ : Finset (Fin d)).powersetCard ij.2,
              (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det) := by
      let body : Finset (Fin d) → Finset (Fin d) → ℂ := fun R S =>
        (A.submatrix (Subtype.val : R → Fin d) Subtype.val).det *
          (((S.card.factorial * (d - S.card).factorial : ℕ) : ℂ) *
            ∑ T ∈ (univ : Finset (Fin d)).powersetCard S.card,
              (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det)
      change (∑ U ∈ (univ : Finset (Fin d)).powersetCard m, ∑ S ∈ U.powerset, body (U \ S) S) = _
      have hL :
          (∑ U ∈ (univ : Finset (Fin d)).powersetCard m, ∑ S ∈ U.powerset, body (U \ S) S) =
          ∑ p ∈ ((univ : Finset (Fin d)).powersetCard m).sigma (fun U => U.powerset),
            body (p.1 \ p.2) p.2 :=
        (Finset.sum_sigma ((univ : Finset (Fin d)).powersetCard m) (fun U => U.powerset)
          (fun p => body (p.1 \ p.2) p.2)).symm
      rw [hL]
      have hR :
          (∑ ij ∈ Finset.antidiagonal m,
            ((((d - ij.1).choose ij.2 * ij.2.factorial * (d - ij.2).factorial : ℕ) : ℂ)) *
              (∑ R ∈ (univ : Finset (Fin d)).powersetCard ij.1,
                (A.submatrix (Subtype.val : R → Fin d) Subtype.val).det) *
              (∑ T ∈ (univ : Finset (Fin d)).powersetCard ij.2,
                (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det)) =
          ∑ q ∈ (Finset.antidiagonal m).sigma
              (fun ij => ((univ : Finset (Fin d)).powersetCard ij.1).sigma
                (fun R => (Rᶜ : Finset (Fin d)).powersetCard ij.2)),
            body q.2.1 q.2.2 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [Finset.sum_sigma]
        rw [Finset.mul_sum ((univ : Finset (Fin d)).powersetCard ij.1), Finset.sum_mul]
        refine Finset.sum_congr rfl fun R hR => ?_
        have hRcard : R.card = ij.1 := (mem_powersetCard.mp hR).2
        have hsumS :
            (∑ S ∈ (Rᶜ : Finset (Fin d)).powersetCard ij.2, body R S) =
            ∑ _S ∈ (Rᶜ : Finset (Fin d)).powersetCard ij.2,
              (A.submatrix (Subtype.val : R → Fin d) Subtype.val).det *
                (((ij.2.factorial * (d - ij.2).factorial : ℕ) : ℂ) *
                  ∑ T ∈ (univ : Finset (Fin d)).powersetCard ij.2,
                    (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det) :=
          Finset.sum_congr rfl fun S hS => by
            dsimp only [body]; rw [(mem_powersetCard.mp hS).2]
        rw [hsumS, Finset.sum_const, Finset.card_powersetCard, Finset.card_compl,
          Fintype.card_fin, hRcard, nsmul_eq_mul]
        push_cast; ring
      rw [hR]
      refine Finset.sum_bij (fun p _ => ⟨⟨(p.1 \ p.2).card, p.2.card⟩, ⟨p.1 \ p.2, p.2⟩⟩)
        ?_ ?_ ?_ ?_
      · intro p hp
        rcases mem_sigma.mp hp with ⟨hU, hS⟩
        have hUcard : p.1.card = m := (mem_powersetCard.mp hU).2
        have hSU : p.2 ⊆ p.1 := mem_powerset.mp hS
        rw [mem_sigma]
        refine ⟨mem_antidiagonal.mpr ?_, mem_sigma.mpr ⟨?_, ?_⟩⟩
        · rw [Finset.card_sdiff_add_card_eq_card hSU, hUcard]
        · exact mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
        · refine mem_powersetCard.mpr ⟨fun x hx => ?_, rfl⟩
          simp [hx]
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases mem_sigma.mp hp₁ with ⟨_, hS₁⟩
        rcases mem_sigma.mp hp₂ with ⟨_, hS₂⟩
        have hSU₁ : p₁.2 ⊆ p₁.1 := mem_powerset.mp hS₁
        have hSU₂ : p₂.2 ⊆ p₂.1 := mem_powerset.mp hS₂
        have h2 : p₁.2 = p₂.2 := congrArg (fun x => x.2.2) heq
        have hdiff : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg (fun x => x.2.1) heq
        have h1 : p₁.1 = p₂.1 := by
          rw [← Finset.sdiff_union_of_subset hSU₁, ← Finset.sdiff_union_of_subset hSU₂, hdiff, h2]
        cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
      · intro q hq
        rcases mem_sigma.mp hq with ⟨hij, hRS⟩
        rcases mem_sigma.mp hRS with ⟨hR, hS⟩
        have hij_sum : q.1.1 + q.1.2 = m := mem_antidiagonal.mp hij
        have hRcard : q.2.1.card = q.1.1 := (mem_powersetCard.mp hR).2
        have hSsub : q.2.2 ⊆ q.2.1ᶜ := (mem_powersetCard.mp hS).1
        have hScard : q.2.2.card = q.1.2 := (mem_powersetCard.mp hS).2
        have hdisj : Disjoint q.2.1 q.2.2 :=
          Finset.disjoint_left.mpr fun x hxR hxS => Finset.mem_compl.mp (hSsub hxS) hxR
        have hsdiff : (q.2.1 ∪ q.2.2) \ q.2.2 = q.2.1 :=
          Finset.union_sdiff_cancel_right hdisj
        refine ⟨⟨q.2.1 ∪ q.2.2, q.2.2⟩, mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_powersetCard.mpr
            ⟨subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hRcard, hScard, hij_sum]⟩
        · exact mem_powerset.mpr Finset.subset_union_right
        · rcases q with ⟨⟨i, j⟩, ⟨R, S⟩⟩
          simp only [hsdiff, hRcard, hScard]
      · intro p _; rfl
    rw [hnum_eq, hregroup, hcard, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij_sum : ij.1 + ij.2 = m := mem_antidiagonal.mp hij
    have hi_le : ij.1 ≤ d := by omega
    have hj_le : ij.2 ≤ d := by omega
    have hj_le_di : ij.2 ≤ d - ij.1 := by omega
    have hAcoeff : A.charpoly.coeff (d - ij.1) = (-1 : ℂ) ^ ij.1 *
        ∑ R ∈ (univ : Finset (Fin d)).powersetCard ij.1,
          (A.submatrix (Subtype.val : R → Fin d) Subtype.val).det := by
      simpa using Matrix.charpoly_coeff_eq_sum_minors A ij.1 (by rw [Fintype.card_fin]; exact hi_le)
    have hBcoeff : B.charpoly.coeff (d - ij.2) = (-1 : ℂ) ^ ij.2 *
        ∑ T ∈ (univ : Finset (Fin d)).powersetCard ij.2,
          (B.submatrix (Subtype.val : T → Fin d) Subtype.val).det := by
      simpa using Matrix.charpoly_coeff_eq_sum_minors B ij.2 (by rw [Fintype.card_fin]; exact hj_le)
    rw [hAcoeff, hBcoeff]
    have hchoose : (d - ij.1).choose ij.2 * ij.2.factorial * (d - m).factorial =
        (d - ij.1).factorial := by
      have hsub : d - ij.1 - ij.2 = d - m := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial hj_le_di
    have hchooseC : ((d - ij.1).choose ij.2 : ℂ) * (ij.2.factorial : ℂ) *
        ((d - m).factorial : ℂ) = ((d - ij.1).factorial : ℂ) := by
      exact_mod_cast hchoose
    have hpow2 : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
    have hfacd : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hfacdm : ((d - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : (-1 : ℂ) ^ m = (-1 : ℂ) ^ ij.1 * (-1 : ℂ) ^ ij.2 := by
      rw [← pow_add, hij_sum]
    push_cast
    rw [← hchooseC, hsign]
    field_simp [hpow2, hfacd, hfacdm]

/-! ### Haar-unitary expected characteristic polynomial -/

private lemma unitary_star_mul_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma norm_unitary_entry_le_one {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ‖(U : Matrix (Fin d) (Fin d) ℂ) i j‖ ≤ 1 := by
  let M : Matrix (Fin d) (Fin d) ℂ := U
  have h1 : (Mᴴ * M) j j = 1 := by
    change ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) j j = 1
    rw [unitary_star_mul_self U, Matrix.one_apply_eq]
  have hre : ∑ k : Fin d, ‖M k j‖ ^ 2 = 1 := by
    have hsum := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : (star (M k j) * M k j).re = ‖M k j‖ ^ 2 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hterm.symm
  have hsq : ‖M i j‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (f := fun k => ‖M k j‖ ^ 2) (fun k _ => sq_nonneg _) (mem_univ i)
  change ‖M i j‖ ≤ 1
  nlinarith [norm_nonneg (M i j)]

private lemma continuous_det_matrix {α : Type*} [Fintype α] [DecidableEq α] :
    Continuous fun M : Matrix α α ℂ => M.det := by
  have hfun : (fun M : Matrix α α ℂ => M.det) =
      fun M => ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : α, M (σ j) j := by
    funext M
    rw [Matrix.det_apply']
  rw [hfun]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun j _ =>
    (continuous_apply j).comp (continuous_apply (σ j))

private lemma continuous_charpoly_coeff {d : ℕ} (k : ℕ) :
    Continuous fun M : Matrix (Fin d) (Fin d) ℂ => M.charpoly.coeff k := by
  by_cases hkd : d < k
  · have hzero : (fun M : Matrix (Fin d) (Fin d) ℂ => M.charpoly.coeff k) = fun _ => 0 := by
      funext M
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact hkd
    rw [hzero]
    exact continuous_const
  · push Not at hkd
    let m := d - k
    have hm_le : m ≤ d := Nat.sub_le d k
    have hkm : k = d - m := (Nat.sub_sub_self hkd).symm
    have hfun : (fun M : Matrix (Fin d) (Fin d) ℂ => M.charpoly.coeff k) =
        fun M => (-1 : ℂ) ^ m * ∑ U ∈ (univ : Finset (Fin d)).powersetCard m,
          (M.submatrix (Subtype.val : U → Fin d) Subtype.val).det := by
      funext M
      rw [hkm]
      simpa using Matrix.charpoly_coeff_eq_sum_minors M m (by rw [Fintype.card_fin]; exact hm_le)
    rw [hfun]
    refine continuous_const.mul (continuous_finsetSum _ fun U _ => ?_)
    refine continuous_det_matrix.comp ?_
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.1).comp (continuous_apply i.1)

private lemma prod_norm_le_pow {α : Type*} (s : Finset α) (f : α → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ∏ i ∈ s, ‖f i‖ ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))
      (Finset.prod_nonneg fun i _ => norm_nonneg _) hC

private lemma norm_det_le_of_entry_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, ‖M i j‖ ≤ C) :
    ‖M.det‖ ≤ (Fintype.card α).factorial * C ^ Fintype.card α := by
  rw [Matrix.det_apply']
  calc ‖∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, M (σ i) i‖
      ≤ ∑ σ : Equiv.Perm α, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, M (σ i) i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm α, C ^ Fintype.card α := Finset.sum_le_sum fun σ _ => by
        have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [norm_mul, hsign, one_mul, norm_prod]
        simpa [Finset.card_univ] using prod_norm_le_pow univ (fun i => M (σ i) i) hC
          fun i _ => hM (σ i) i
    _ = (Fintype.card α).factorial * C ^ Fintype.card α := by
        simp [Fintype.card_perm]

private lemma integrable_charpoly_coeff_unitary {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ] (k : ℕ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (A + (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).charpoly.coeff k)
      μ := by
  have hmap_cont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      A + (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
    have hcoe : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Matrix (Fin d) (Fin d) ℂ)) := continuous_subtype_val
    have hconj : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) := continuous_star.comp hcoe
    exact continuous_const.add ((hcoe.mul continuous_const).mul hconj)
  have hf_cont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (A + (U : Matrix (Fin d) (Fin d) ℂ) * B *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).charpoly.coeff k) :=
    (continuous_charpoly_coeff k).comp hmap_cont
  let M : ℝ := (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖) + (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖)
  have hM_nn : 0 ≤ M :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hentry : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d),
      ‖(A + (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j‖ ≤ M := by
    intro U i j
    rw [Matrix.add_apply]
    have hA : ‖A i j‖ ≤ ∑ r : Fin d, ∑ c : Fin d, ‖A r c‖ :=
      (Finset.single_le_sum (fun c _ => norm_nonneg (A i c)) (mem_univ j)).trans
        (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg (A r c))
          (mem_univ i))
    have hB : ‖((U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j‖ ≤
        ∑ r : Fin d, ∑ c : Fin d, ‖B r c‖ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc ‖∑ c : Fin d, (∑ r : Fin d, (U : Matrix (Fin d) (Fin d) ℂ) i r * B r c) *
              star ((U : Matrix (Fin d) (Fin d) ℂ) j c)‖
          ≤ ∑ c : Fin d, ‖(∑ r : Fin d, (U : Matrix (Fin d) (Fin d) ℂ) i r * B r c) *
              star ((U : Matrix (Fin d) (Fin d) ℂ) j c)‖ := norm_sum_le _ _
        _ ≤ ∑ c : Fin d, ∑ r : Fin d, ‖B r c‖ := Finset.sum_le_sum fun c _ => by
            rw [norm_mul, norm_star]
            have hU2 : ‖(U : Matrix (Fin d) (Fin d) ℂ) j c‖ ≤ 1 :=
              norm_unitary_entry_le_one U j c
            have h1 : ‖∑ r : Fin d, (U : Matrix (Fin d) (Fin d) ℂ) i r * B r c‖ ≤
                ∑ r : Fin d, ‖B r c‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => by
                rw [norm_mul]
                exact (mul_le_mul_of_nonneg_right (norm_unitary_entry_le_one U i r)
                  (norm_nonneg _)).trans (by rw [one_mul]))
            exact (mul_le_mul_of_nonneg_left hU2 (norm_nonneg _)).trans (by rw [mul_one]; exact h1)
        _ = ∑ r : Fin d, ∑ c : Fin d, ‖B r c‖ := Finset.sum_comm
    exact (norm_add_le _ _).trans (add_le_add hA hB)
  by_cases hkd : d < k
  · refine Integrable.of_bound hf_cont.aestronglyMeasurable 0
      (Filter.Eventually.of_forall fun U => ?_)
    have h0 : (A + (U : Matrix (Fin d) (Fin d) ℂ) * B *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).charpoly.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact hkd
    simp [h0]
  · push Not at hkd
    let m := d - k
    have hm_le : m ≤ d := Nat.sub_le d k
    have hkm : k = d - m := (Nat.sub_sub_self hkd).symm
    let C : ℝ := ((d.choose m : ℝ) * (m.factorial : ℝ) * M ^ m)
    refine Integrable.of_bound hf_cont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun U => ?_)
    rw [hkm]
    have hcm := Matrix.charpoly_coeff_eq_sum_minors
      (A + (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) m
      (by rw [Fintype.card_fin]; exact hm_le)
    simp only [Fintype.card_fin] at hcm
    rw [hcm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖∑ S ∈ (univ : Finset (Fin d)).powersetCard m,
            ((A + (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).submatrix
              (Subtype.val : S → Fin d) Subtype.val).det‖
        ≤ ∑ S ∈ (univ : Finset (Fin d)).powersetCard m,
            ‖((A + (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).submatrix
              (Subtype.val : S → Fin d) Subtype.val).det‖ := norm_sum_le _ _
      _ ≤ ∑ _S ∈ (univ : Finset (Fin d)).powersetCard m, ((m.factorial : ℝ) * M ^ m) :=
          Finset.sum_le_sum fun S hS => by
            have hScard : Fintype.card S = m := by
              rw [Fintype.card_coe]; exact (mem_powersetCard.mp hS).2
            have hbound := norm_det_le_of_entry_le
              (M := (A + (U : Matrix (Fin d) (Fin d) ℂ) * B *
                (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).submatrix (Subtype.val : S → Fin d) Subtype.val)
              hM_nn fun i j => hentry U i.1 j.1
            rwa [hScard] at hbound
      _ = C := by
          simp [C, Finset.card_powersetCard, Fintype.card_fin, mul_assoc]

/-- **Finite free additive convolution as a Haar expectation** (Marcus, Spielman, and
Srivastava 2022, Theorem 2.10 and Corollary 2.7). -/
public theorem finiteFreeAdditiveConvolution_charpoly_coeff_haar {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (k : ℕ) :
    (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        let Q : Matrix (Fin d) (Fin d) ℂ := U
        (A + Q * B * Qᴴ).charpoly.coeff k ∂μ := by
  let f : Matrix.unitaryGroup (Fin d) ℂ → ℂ := fun U =>
    (A + (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).charpoly.coeff k
  let Q_u : (Fin d → Bool) × Equiv.Perm (Fin d) → Matrix.unitaryGroup (Fin d) ℂ := fun s =>
    ⟨signDiag s.1 * s.2.permMatrix ℂ, signedPerm_mem_unitaryGroup s⟩
  have hf_int : Integrable f μ := integrable_charpoly_coeff_unitary A B μ k
  have hshift : ∀ s : (Fin d → Bool) × Equiv.Perm (Fin d),
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ, f U ∂μ) =
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ, f (Q_u s * U) ∂μ := fun s =>
    (MeasureTheory.integral_mul_left_eq_self f (Q_u s)).symm
  have hint : ∀ s : (Fin d → Bool) × Equiv.Perm (Fin d),
      Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ => f (Q_u s * U)) μ := fun s =>
    hf_int.comp_mul_left (Q_u s)
  have hN_ne : (Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : (∫ U : Matrix.unitaryGroup (Fin d) ℂ, f U ∂μ) =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((∑ s : (Fin d → Bool) × Equiv.Perm (Fin d), f (Q_u s * U)) /
          (Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℂ)) ∂μ := by
    rw [MeasureTheory.integral_div,
      MeasureTheory.integral_finsetSum _ (fun s _ => hint s)]
    have hsum : (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d),
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ, f (Q_u s * U) ∂μ) =
        (Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℂ) *
          ∫ U : Matrix.unitaryGroup (Fin d) ℂ, f U ∂μ := by
      simp_rw [← hshift]
      simp
    rw [hsum, mul_div_cancel_left₀ _ hN_ne]
  have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d), f (Q_u s * U)) /
          (Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℂ) =
        (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k := by
    intro U
    let B' : Matrix (Fin d) (Fin d) ℂ :=
      (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ
    have hcharB : B'.charpoly = B.charpoly := by
      dsimp only [B']
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_star_mul_self U, Matrix.one_mul]
    have hsum_eq : (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d), f (Q_u s * U)) =
        ∑ s : (Fin d → Bool) × Equiv.Perm (Fin d),
          let Q : Matrix (Fin d) (Fin d) ℂ :=
            Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ
          (A + Q * B' * Qᴴ).charpoly.coeff k := by
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [f, Q_u, B', signDiag, boolSign]
      have hcoe : ((⟨Matrix.diagonal (fun i => if s.1 i then (1 : ℂ) else -1) *
          s.2.permMatrix ℂ, signedPerm_mem_unitaryGroup s⟩ * U : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) =
          (Matrix.diagonal (fun i => if s.1 i then (1 : ℂ) else -1) * s.2.permMatrix ℂ) *
            (U : Matrix (Fin d) (Fin d) ℂ) := rfl
      rw [hcoe, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsum_eq, ← finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm A B' k, hcharB]
  change (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k =
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ, f U ∂μ
  rw [havg]
  simp_rw [hpt]
  simp

end MathlibExt.Algebra.Polynomial
