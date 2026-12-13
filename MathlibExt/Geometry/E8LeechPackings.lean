/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.CohnElkiesBound
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# Explicit `E₈` and Leech (`Λ₂₄`) lattice sphere packings

This module constructs explicit integer generator matrices for the `E₈` lattice in `ℝ⁸` and
the Leech lattice `Λ₂₄` in `ℝ²⁴` (via Conway–Sloane Construction B from the extended binary
Golay code `𝒢₂₄`), proves their covolumes and minimal nonzero vector norms, and applies
`MathlibExt.Geometry.CohnElkiesBound.optimalPackingDensity_ge_of_lattice_even` to obtain:

1. `optimalPackingDensity_eight_ge`: `π⁴ / 384 ≤ optimalPackingDensity 8` (`E₈` lattice packing).
2. `optimalPackingDensity_twentyFour_ge`: `π¹² / 12! ≤ optimalPackingDensity 24` (`Λ₂₄` packing).

The extended binary Golay code `𝒢₂₄ ⊆ (ZMod 2)²⁴` is verified algebraically to be doubly even
and to have minimum Hamming weight `8` via the self-duality identity `B · Bᵀ = I₁₂` and pairwise
row checks on `Fin 12` (requiring no `2¹²` enumeration).
-/

@[expose] public section

open Real MeasureTheory Matrix
open MathlibExt.Geometry.CohnElkiesBound

namespace MathlibExt.Geometry.E8LeechPackings

/-! ### Section 1: Scaled integer row-matrix lattice lower bound -/

section IntRowMatrix

/-- Real Euclidean basis whose `i`-th vector is row `i` of an invertible matrix `M`. -/
noncomputable def basisOfRowMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hdet : M.det ≠ 0) :
    Module.Basis (Fin d) ℝ (E d) :=
  let b₀ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  b₀.map ((Matrix.toLin b₀ b₀ Mᵀ).equivOfDetNeZero (by
    rw [LinearMap.det_toLin, Matrix.det_transpose]
    exact hdet))

lemma basisOfRowMatrix_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hdet : M.det ≠ 0)
    (i j : Fin d) : (basisOfRowMatrix M hdet i).ofLp j = M i j := by
  let b₀ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have h1 : basisOfRowMatrix M hdet i = Matrix.toLin b₀ b₀ Mᵀ (b₀ i) := by
    simp [basisOfRowMatrix, b₀, Module.Basis.map_apply]
  rw [h1, Matrix.toLin_self]
  change (∑ k : Fin d, Mᵀ k i • b₀ k).ofLp j = M i j
  simp [b₀, EuclideanSpace.basisFun_apply, Pi.single_apply]

lemma det_basisOfRowMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hdet : M.det ≠ 0) :
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (basisOfRowMatrix M hdet) = M.det := by
  let b₀ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [Module.Basis.det_apply]
  have hmat : b₀.toMatrix (basisOfRowMatrix M hdet) = Mᵀ := by
    ext j i
    rw [Module.Basis.toMatrix_apply]
    change (basisOfRowMatrix M hdet i).ofLp j = Mᵀ j i
    exact basisOfRowMatrix_apply M hdet i j
  rw [hmat, Matrix.det_transpose]

/-- General integer row-matrix lower bound for even dimensions `2k`:
if `A : Matrix (Fin (2*k)) (Fin (2*k)) ℤ` has `A.det ≠ 0`, every row of `A` lies in a
`ℤ`-submodule `P ⊆ ℤ^(2k)` whose nonzero elements have squared norm at least `K`, and
`s > 0` satisfies `4 ≤ s² · K`, then
`(πᵏ / k!) / (s^(2k) · |A.det|) ≤ optimalPackingDensity (2k)`. -/
theorem optimalPackingDensity_ge_of_intRowMatrix_even {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ) (hdetA : A.det ≠ 0)
    (P : Submodule ℤ (Fin (2 * k) → ℤ)) (hrows : ∀ i, A i ∈ P)
    {K : ℤ} (hminP : ∀ x ∈ P, x ≠ 0 → K ≤ ∑ j : Fin (2 * k), (x j) ^ 2)
    {s : ℝ} (hs : 0 < s) (hsK : (4 : ℝ) ≤ s ^ 2 * (K : ℝ)) :
    (Real.pi ^ k / (k.factorial : ℝ)) / (s ^ (2 * k) * |(A.det : ℝ)|) ≤
      optimalPackingDensity (2 * k) := by
  let M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := s • A.map (Int.cast : ℤ → ℝ)
  have hdetM_eq : M.det = s ^ (2 * k) * (A.det : ℝ) := by
    simp only [M, Matrix.det_smul, Fintype.card_fin]
    have hmap : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) A).symm
    exact congrArg (s ^ (2 * k) * ·) hmap
  have hdetA_R : (A.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdetA
  have hdetM : M.det ≠ 0 := by rw [hdetM_eq]; exact mul_ne_zero (pow_ne_zero _ hs.ne') hdetA_R
  let b := basisOfRowMatrix M hdetM
  have hmin : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → (2 : ℝ) ≤ ‖v‖ := by
    intro v hv hv0
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    let x : Fin (2 * k) → ℤ := fun j => ∑ i : Fin (2 * k), c i * A i j
    have hxP : x ∈ P := by
      have hx_eq : x = ∑ i : Fin (2 * k), c i • A i := by
        ext j; simp [x, Finset.sum_apply]
      rw [hx_eq]
      exact Submodule.sum_mem P fun i _ => Submodule.smul_mem P (c i) (hrows i)
    have hcoord : ∀ j : Fin (2 * k), (∑ i : Fin (2 * k), c i • b i).ofLp j = s * (x j : ℝ) := by
      intro j
      have h1 : (∑ i : Fin (2 * k), c i • b i).ofLp j =
          ∑ i : Fin (2 * k), (c i : ℝ) * (b i).ofLp j := by
        simp [Finset.sum_apply, zsmul_eq_mul]
      rw [h1]
      simp_rw [b, basisOfRowMatrix_apply M hdetM, M, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      simp only [x, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hx0 : x ≠ 0 := by
      intro h0
      apply hv0
      ext j
      rw [hcoord j, h0, Pi.zero_apply, Int.cast_zero, mul_zero]
      rfl
    have hK_le : (K : ℝ) ≤ ∑ j : Fin (2 * k), ((x j : ℝ)) ^ 2 := by
      exact_mod_cast hminP x hxP hx0
    have hnorm_sq : ‖∑ i : Fin (2 * k), c i • b i‖ ^ 2 =
        s ^ 2 * ∑ j : Fin (2 * k), ((x j : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hcoord, mul_pow, ← Finset.mul_sum]
    have h4 : (4 : ℝ) ≤ ‖∑ i : Fin (2 * k), c i • b i‖ ^ 2 := by
      rw [hnorm_sq]
      exact hsK.trans (mul_le_mul_of_nonneg_left hK_le (sq_nonneg s))
    nlinarith [norm_nonneg (∑ i : Fin (2 * k), c i • b i)]
  have hge := optimalPackingDensity_ge_of_lattice_even hk b hmin
  have hdet_abs : |(EuclideanSpace.basisFun (Fin (2 * k)) ℝ).toBasis.det b| =
      s ^ (2 * k) * |(A.det : ℝ)| := by
    rw [det_basisOfRowMatrix M hdetM, hdetM_eq, abs_mul, abs_of_pos (pow_pos hs _)]
  rwa [hdet_abs] at hge

end IntRowMatrix

/-! ### Section 2: The `E₈` lattice packing in `ℝ⁸` (`Δ₈ ≥ π⁴ / 384`) -/

section E8Lattice

/-- Lower-triangular `8 × 8` integer generator matrix for `2 · E₈`:
* row `0`: `(4, 0, …, 0)`,
* rows `1 ≤ i ≤ 6`: `-2 e_{i-1} + 2 e_i`,
* row `7`: `(1, 1, 1, 1, 1, 1, 1, 1)`.
Diagonal product is `4 · 2⁶ · 1 = 256`, and scaling by `1 / √2` gives minimal norm `2` and
covolume `256 / (√2)⁸ = 16`. -/
def e8DoubleMat : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if i.val = 0 then (if j.val = 0 then 4 else 0)
  else if i.val < 7 then (if j.val = i.val then 2 else if j.val + 1 = i.val then -2 else 0)
  else 1

lemma e8DoubleMat_lowerTriangular : e8DoubleMat.BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hlt : i.val < j.val := hij
  simp only [e8DoubleMat]
  split_ifs <;> omega

lemma e8DoubleMat_det : e8DoubleMat.det = 256 := by
  rw [Matrix.det_of_isLowerTriangular e8DoubleMat e8DoubleMat_lowerTriangular]
  decide

/-- The `2 · E₈` sublattice of `ℤ⁸`: vectors whose entries all share the same parity `m ∈ {0, 1}`
and whose coordinate sum is divisible by `4`. -/
def e8DoubleSubmodule : Submodule ℤ (Fin 8 → ℤ) where
  carrier := {x : Fin 8 → ℤ | (∀ i : Fin 8, (x i - x 0) % 2 = 0) ∧ (∑ i : Fin 8, x i) % 4 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hx1 i; have h2 := hy1 i
      change ((x i + y i) - (x 0 + y 0)) % 2 = 0
      omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      omega
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hx1 i
      change (c * x i - c * x 0) % 2 = 0
      rw [← mul_sub, Int.mul_emod, h1, mul_zero, Int.zero_emod]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Int.mul_emod, hx2, mul_zero, Int.zero_emod]

lemma e8DoubleMat_row_mem (i : Fin 8) : e8DoubleMat i ∈ e8DoubleSubmodule := by
  change (∀ j : Fin 8, (e8DoubleMat i j - e8DoubleMat i 0) % 2 = 0) ∧
    (∑ j : Fin 8, e8DoubleMat i j) % 4 = 0
  fin_cases i <;> decide

/-- Every nonzero vector in `2 · E₈` has squared Euclidean norm at least `8`. -/
theorem e8DoubleSubmodule_min_norm_sq {x : Fin 8 → ℤ} (hx : x ∈ e8DoubleSubmodule) (hx0 : x ≠ 0) :
    (8 : ℤ) ≤ ∑ j : Fin 8, (x j) ^ 2 := by
  obtain ⟨hpar, hsum⟩ := hx
  by_cases h0 : x 0 % 2 = 0
  · -- All entries even: write x j = 2 * w j with ∑ w j even
    have heven : ∀ j : Fin 8, x j % 2 = 0 := fun j => by have := hpar j; omega
    let w : Fin 8 → ℤ := fun j => x j / 2
    have hxw : ∀ j : Fin 8, x j = 2 * w j := fun j => by
      dsimp only [w]; have := heven j; omega
    have hw_sum_even : (∑ j : Fin 8, w j) % 2 = 0 := by
      have hs : (∑ j : Fin 8, x j) = 2 * ∑ j : Fin 8, w j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hxw j
      omega
    have hw_sq_even : (∑ j : Fin 8, (w j) ^ 2) % 2 = 0 := by
      have hmod : ∀ j : Fin 8, ((w j) ^ 2 - w j) % 2 = 0 := fun j => by
        have h := Int.even_mul_pred_self (w j)
        obtain ⟨k, hk⟩ := h
        have : (w j) ^ 2 - w j = 2 * k := by linarith
        omega
      have hdiff : (∑ j : Fin 8, ((w j) ^ 2 - w j)) % 2 = 0 := by
        have : ∀ s : Finset (Fin 8), (∑ j ∈ s, ((w j) ^ 2 - w j)) % 2 = 0 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons]
            have := hmod a
            omega
        exact this Finset.univ
      rw [Finset.sum_sub_distrib] at hdiff
      omega
    have hw_ne : ∃ j : Fin 8, w j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx0
      ext j
      rw [hxw j, hall j, mul_zero]
      rfl
    obtain ⟨j₀, hj₀⟩ := hw_ne
    have hsq_pos : 1 ≤ ∑ j : Fin 8, (w j) ^ 2 := by
      have h1 : (1 : ℤ) ≤ (w j₀) ^ 2 := by
        have hcase : w j₀ ≤ -1 ∨ 1 ≤ w j₀ := by omega
        rcases hcase with h | h <;> nlinarith
      have hle : (w j₀) ^ 2 ≤ ∑ j : Fin 8, (w j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ j₀)
      linarith
    have hsq_ge2 : (2 : ℤ) ≤ ∑ j : Fin 8, (w j) ^ 2 := by omega
    have h4x : (∑ j : Fin 8, (x j) ^ 2) = 4 * ∑ j : Fin 8, (w j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxw j]; ring
    linarith
  · -- All entries odd: each (x j)^2 ≥ 1, so sum ≥ 8
    have hge1 : ∀ j : Fin 8, (1 : ℤ) ≤ (x j) ^ 2 := fun j => by
      have hp := hpar j
      have hcase : x j ≤ -1 ∨ 1 ≤ x j := by omega
      rcases hcase with h | h <;> nlinarith
    calc (8 : ℤ) = ∑ _ : Fin 8, (1 : ℤ) := by decide
      _ ≤ ∑ j : Fin 8, (x j) ^ 2 := Finset.sum_le_sum fun j _ => hge1 j

/-- **Dimension-8 sphere-packing density lower bound (`E₈` lattice):**
`π⁴ / 384 ≤ optimalPackingDensity 8`. -/
theorem optimalPackingDensity_eight_ge :
    Real.pi ^ 4 / 384 ≤ optimalPackingDensity 8 := by
  have hs : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hsK : (4 : ℝ) ≤ ((Real.sqrt 2)⁻¹) ^ 2 * ((8 : ℤ) : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hge := optimalPackingDensity_ge_of_intRowMatrix_even (k := 4) (by norm_num)
    e8DoubleMat (by rw [e8DoubleMat_det]; decide)
    e8DoubleSubmodule e8DoubleMat_row_mem (fun _ hx hx0 => e8DoubleSubmodule_min_norm_sq hx hx0)
    hs hsK
  have hden : ((Real.sqrt 2)⁻¹) ^ 8 * |((e8DoubleMat.det : ℤ) : ℝ)| = 16 := by
    rw [e8DoubleMat_det, inv_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  change (Real.pi ^ 4 / (Nat.factorial 4 : ℝ)) /
    (((Real.sqrt 2)⁻¹) ^ 8 * |((e8DoubleMat.det : ℤ) : ℝ)|) ≤ optimalPackingDensity 8 at hge
  rw [hden, hfac] at hge
  linarith

end E8Lattice

/-! ### Section 3: Extended binary Golay code `𝒢₂₄` -/

section GolayCode

/-- Bordered `12 × 12` Paley matrix `B` over `ZMod 2` for the extended binary Golay code `𝒢₂₄`.
Row `0` is `(0, 1, …, 1)`, column `0` is `(0, 1, …, 1)`, and for `1 ≤ i, j ≤ 11`,
`B i j = 1` iff `(j - i) mod 11 ∈ {0, 2, 6, 7, 8, 10}` (the non-quadratic-residues mod `11`
together with `0`). -/
def golayB : Matrix (Fin 12) (Fin 12) (ZMod 2) := fun i j =>
  if i.val = 0 then (if j.val = 0 then 0 else 1)
  else if j.val = 0 then 1
  else
    let d := (j.val + 11 - i.val) % 11
    if d = 0 ∨ d = 2 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 10 then 1 else 0

/-- Standard `12 × 24` generator matrix `G = [I₁₂ | B]` of the extended binary Golay code `𝒢₂₄`. -/
def golayG : Matrix (Fin 12) (Fin 24) (ZMod 2) := fun i j =>
  if hj : j.val < 12 then (if i.val = j.val then 1 else 0)
  else golayB i ⟨j.val - 12, by omega⟩

/-- The extended binary Golay code `𝒢₂₄ ⊆ (ZMod 2)²⁴`: row space of `golayG`. -/
def golayCode : Submodule (ZMod 2) (Fin 24 → ZMod 2) :=
  LinearMap.range (Matrix.vecMulLinear golayG)

/-- Hamming weight of a binary vector over `ZMod 2`. -/
def hammingWeight {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => v i ≠ 0).card

/-- Number of coordinate positions where two binary vectors are both `1`. -/
def commonOnes {n : ℕ} (u v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => u i ≠ 0 ∧ v i ≠ 0).card

/-- Orthogonal property `B · Bᵀ = I₁₂` over `ZMod 2`. -/
lemma golayB_mul_transpose : golayB * golayBᵀ = 1 := by decide

/-- Self-orthogonality `G · Gᵀ = 0` over `ZMod 2`. -/
lemma golayG_mul_transpose : golayG * golayGᵀ = 0 := by decide

/-- Every row of `golayG` has Hamming weight divisible by `4`. -/
lemma golayG_row_weight_dvd_four : ∀ i : Fin 12, 4 ∣ hammingWeight (golayG i) := by decide

/-- The all-ones vector lies in `𝒢₂₄` (sum of all 12 rows of `G`). -/
lemma allOnes_mem_golayCode : (fun _ : Fin 24 => (1 : ZMod 2)) ∈ golayCode := by
  refine ⟨fun _ => 1, ?_⟩
  change Matrix.vecMul (fun _ => 1) golayG = fun _ => 1
  decide

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Elementary binary Hamming-weight inclusion-exclusion identity:
`wt(u + v) + 2 · commonOnes(u, v) = wt(u) + wt(v)`. -/
lemma hammingWeight_add_add_two_mul {n : ℕ} (u v : Fin n → ZMod 2) :
    hammingWeight (u + v) + 2 * commonOnes u v = hammingWeight u + hammingWeight v := by
  have hcoord : ∀ i : Fin n,
      (if u i + v i ≠ 0 then 1 else 0) + 2 * (if u i ≠ 0 ∧ v i ≠ 0 then 1 else 0) =
        (if u i ≠ 0 then 1 else 0) + (if v i ≠ 0 then 1 else 0) := by
    intro i
    rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (v i) with h2 | h2 <;>
      (rw [h1, h2]; decide)
  have hsum :
      (∑ i : Fin n, ((if u i + v i ≠ 0 then 1 else 0) +
        2 * (if u i ≠ 0 ∧ v i ≠ 0 then 1 else 0))) =
      ∑ i : Fin n, ((if u i ≠ 0 then 1 else 0) + (if v i ≠ 0 then 1 else 0)) :=
    Finset.sum_congr rfl fun i _ => hcoord i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  exact hsum

/-- Parity of `commonOnes u v` equals the dot product `u ⬝ᵥ v` in `ZMod 2`. -/
lemma commonOnes_mod_two {n : ℕ} (u v : Fin n → ZMod 2) :
    ((commonOnes u v : ℕ) : ZMod 2) = dotProduct u v := by
  unfold commonOnes dotProduct
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (v i) with h2 | h2 <;>
    simp [h1, h2]

/-- Any two codewords in `𝒢₂₄` are orthogonal over `ZMod 2`. -/
lemma golayCode_orthogonal {c₁ c₂ : Fin 24 → ZMod 2}
    (h₁ : c₁ ∈ golayCode) (h₂ : c₂ ∈ golayCode) : dotProduct c₁ c₂ = 0 := by
  obtain ⟨u₁, rfl⟩ := h₁
  obtain ⟨u₂, rfl⟩ := h₂
  change dotProduct (Matrix.vecMul u₁ golayG) (Matrix.vecMul u₂ golayG) = 0
  have h1 : dotProduct (Matrix.vecMul u₁ golayG) (Matrix.vecMul u₂ golayG) =
      dotProduct (Matrix.vecMul u₁ (golayG * golayGᵀ)) u₂ := by
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, golayG_mul_transpose, Matrix.vecMul_zero, zero_dotProduct]

/-- Every codeword in `𝒢₂₄` is doubly even (`4 ∣ hammingWeight c`). -/
theorem golayCode_doublyEven {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    4 ∣ hammingWeight c := by
  obtain ⟨u, rfl⟩ := hc
  change 4 ∣ hammingWeight (Matrix.vecMul u golayG)
  have hexpand : Matrix.vecMul u golayG = ∑ i : Fin 12, u i • golayG i := by
    ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [hexpand]
  have hind : ∀ s : Finset (Fin 12),
      (∑ i ∈ s, u i • golayG i) ∈ golayCode ∧ 4 ∣ hammingWeight (∑ i ∈ s, u i • golayG i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨Submodule.zero_mem _, ?_⟩
      simp [hammingWeight]
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have ha_mem : u a • golayG a ∈ golayCode := by
        refine ⟨Pi.single a (u a), ?_⟩
        ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      refine ⟨Submodule.add_mem _ ha_mem ih.1, ?_⟩
      have horth := golayCode_orthogonal ha_mem ih.1
      have hcom_even : 2 ∣ commonOnes (u a • golayG a) (∑ i ∈ s, u i • golayG i) := by
        rw [← ZMod.natCast_eq_zero_iff, commonOnes_mod_two, horth]
      have hwa : 4 ∣ hammingWeight (u a • golayG a) := by
        rcases zmod2_cases (u a) with hua | hua
        · simp [hua, hammingWeight]
        · simpa [hua] using golayG_row_weight_dvd_four a
      have hadd := hammingWeight_add_add_two_mul (u a • golayG a) (∑ i ∈ s, u i • golayG i)
      obtain ⟨k₁, hk₁⟩ := hwa
      obtain ⟨k₂, hk₂⟩ := ih.2
      obtain ⟨k₃, hk₃⟩ := hcom_even
      omega
  exact (hind Finset.univ).2

/-- Left half `Fin 12` projection of a `Fin 24` vector. -/
def leftHalf (c : Fin 24 → ZMod 2) : Fin 12 → ZMod 2 := fun i => c ⟨i.val, by omega⟩

/-- Right half `Fin 12` projection of a `Fin 24` vector. -/
def rightHalf (c : Fin 24 → ZMod 2) : Fin 12 → ZMod 2 := fun i => c ⟨i.val + 12, by omega⟩

lemma hammingWeight_split (c : Fin 24 → ZMod 2) :
    hammingWeight c = hammingWeight (leftHalf c) + hammingWeight (rightHalf c) := by
  unfold hammingWeight leftHalf rightHalf
  let fL : Fin 12 ↪ Fin 24 :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin 24 → ℕ) h)⟩
  let fR : Fin 12 ↪ Fin 24 :=
    ⟨fun i => ⟨i.val + 12, by omega⟩, fun a b h => Fin.ext (by
      have hv := congrArg (Fin.val : Fin 24 → ℕ) h; dsimp at hv; omega)⟩
  have h24 : (Finset.univ : Finset (Fin 24)) =
      Finset.univ.map fL ∪ Finset.univ.map fR := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_iff]
    by_cases hx : x.val < 12
    · left; exact ⟨⟨x.val, hx⟩, trivial, Fin.ext rfl⟩
    · right
      refine ⟨⟨x.val - 12, by omega⟩, trivial, Fin.ext ?_⟩
      change (x.val - 12) + 12 = x.val
      omega
  have hdisj : Disjoint (Finset.univ.map fL) (Finset.univ.map fR) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx1 hx2
    obtain ⟨a, ha⟩ := hx1
    obtain ⟨b, hb⟩ := hx2
    have hval := congrArg (Fin.val : Fin 24 → ℕ) (ha.trans hb.symm)
    change a.val = b.val + 12 at hval
    omega
  rw [h24, Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  rfl

lemma golayCode_halves {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    rightHalf c = Matrix.vecMul (leftHalf c) golayB ∧
      leftHalf c = Matrix.vecMul (rightHalf c) golayBᵀ := by
  obtain ⟨u, rfl⟩ := hc
  change rightHalf (Matrix.vecMul u golayG) =
      Matrix.vecMul (leftHalf (Matrix.vecMul u golayG)) golayB ∧
    leftHalf (Matrix.vecMul u golayG) =
      Matrix.vecMul (rightHalf (Matrix.vecMul u golayG)) golayBᵀ
  have hL : leftHalf (Matrix.vecMul u golayG) = u := by
    ext j
    simp only [leftHalf, Matrix.vecMul, dotProduct, golayG, j.isLt, dite_true]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hne : b.val ≠ j.val := fun h => hb (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hR : rightHalf (Matrix.vecMul u golayG) = Matrix.vecMul u golayB := by
    ext j
    simp only [rightHalf, Matrix.vecMul, dotProduct, golayG]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge : ¬ (j.val + 12 < 12) := by omega
    simp [hge]
  refine ⟨by rw [hL, hR], ?_⟩
  rw [hL, hR, Matrix.vecMul_vecMul, golayB_mul_transpose, Matrix.vecMul_one]

/-- Single-row and two-row Hamming weights of `golayB` and `golayBᵀ` are at least `7` and `6`. -/
lemma golayB_single_weight : ∀ i : Fin 12, 7 ≤ hammingWeight (golayB i) := by decide

lemma golayB_pair_weight :
    ∀ i j : Fin 12, i ≠ j → 6 ≤ hammingWeight (golayB i + golayB j) := by decide

lemma golayBT_single_weight : ∀ i : Fin 12, 7 ≤ hammingWeight (golayBᵀ i) := by decide

lemma golayBT_pair_weight :
    ∀ i j : Fin 12, i ≠ j → 6 ≤ hammingWeight (golayBᵀ i + golayBᵀ j) := by decide

/-- Helper: if `w : Fin 12 → ZMod 2` has Hamming weight `1` or `2` and `M` has single-row weight
`≥ 7` and pair-sum weight `≥ 6`, then `hammingWeight w + hammingWeight (vecMul w M) ≥ 8`. -/
private lemma weight_add_vecMul_ge_eight {M : Matrix (Fin 12) (Fin 12) (ZMod 2)}
    (h1 : ∀ i, 7 ≤ hammingWeight (M i))
    (h2 : ∀ i j, i ≠ j → 6 ≤ hammingWeight (M i + M j))
    {w : Fin 12 → ZMod 2} (hw_pos : 0 < hammingWeight w) (hw_le : hammingWeight w ≤ 2) :
    8 ≤ hammingWeight w + hammingWeight (Matrix.vecMul w M) := by
  let S := Finset.univ.filter fun i : Fin 12 => w i ≠ 0
  have hScard : S.card = hammingWeight w := rfl
  have h12 : S.card = 1 ∨ S.card = 2 := by omega
  rcases h12 with hc1 | hc2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    have hwi : w i = 1 := by
      have hm : i ∈ S := hi ▸ Finset.mem_singleton_self i
      have hne : w i ≠ 0 := (Finset.mem_filter.mp hm).2
      rcases zmod2_cases (w i) with h | h
      · exact absurd h hne
      · exact h
    have hvec : Matrix.vecMul w M = M i := by
      ext j
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp [hwi]
      · intro k _ hki
        have hnot : k ∉ S := by rw [hi]; simp [hki]
        have hk0 : w k = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        simp [hk0]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hvec, ← hScard, hc1]
    have := h1 i; omega
  · obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp hc2
    have hval : ∀ k ∈ S, w k = 1 := fun k hk => by
      have hne : w k ≠ 0 := (Finset.mem_filter.mp hk).2
      rcases zmod2_cases (w k) with h | h
      · exact absurd h hne
      · exact h
    have hwi : w i = 1 := hval i (hSij ▸ Finset.mem_insert_self i {j})
    have hwj : w j = 1 := hval j (hSij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have hvec : Matrix.vecMul w M = M i + M j := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Pi.add_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [hSij, Finset.sum_pair hij, hwi, hwj, one_mul, one_mul]
      · intro m _ hm
        have hm0 : w m = 0 := by
          by_contra hne
          exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)
        simp [hm0]
    rw [hvec, ← hScard, hc2]
    have := h2 i j hij; omega

/-- **Minimum Hamming weight of the extended binary Golay code `𝒢₂₄` is at least `8`.** -/
theorem golayCode_minWeight {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) (hc0 : c ≠ 0) :
    8 ≤ hammingWeight c := by
  have hdvd := golayCode_doublyEven hc
  have hpos : 0 < hammingWeight c := by
    by_contra hle
    have h0 : hammingWeight c = 0 := by omega
    rw [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    apply hc0
    ext i
    have := h0 (Finset.mem_univ i)
    push Not at this
    exact this
  by_contra hlt
  have hw4 : hammingWeight c = 4 := by omega
  have hsplit := hammingWeight_split c
  have ⟨hRL, hLR⟩ := golayCode_halves hc
  by_cases hL : hammingWeight (leftHalf c) ≤ 2
  · have hLpos : 0 < hammingWeight (leftHalf c) := by
      by_contra hle0
      have hL0 : hammingWeight (leftHalf c) = 0 := by omega
      rw [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hL0
      have hLu : leftHalf c = 0 := by
        ext i; have := hL0 (Finset.mem_univ i); push Not at this; exact this
      rw [hLu, Matrix.zero_vecMul] at hRL
      have hR0 : hammingWeight (rightHalf c) = 0 := by rw [hRL]; simp [hammingWeight]
      omega
    have h8 := weight_add_vecMul_ge_eight golayB_single_weight golayB_pair_weight hLpos hL
    rw [← hRL, ← hsplit] at h8
    omega
  · have hR : hammingWeight (rightHalf c) ≤ 2 := by omega
    have hRpos : 0 < hammingWeight (rightHalf c) := by
      by_contra hle0
      have hR0 : hammingWeight (rightHalf c) = 0 := by omega
      rw [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hR0
      have hRu : rightHalf c = 0 := by
        ext i; have := hR0 (Finset.mem_univ i); push Not at this; exact this
      rw [hRu, Matrix.zero_vecMul] at hLR
      have hL0 : hammingWeight (leftHalf c) = 0 := by rw [hLR]; simp [hammingWeight]
      omega
    have h8 := weight_add_vecMul_ge_eight golayBT_single_weight golayBT_pair_weight hRpos hR
    rw [← hLR] at h8
    omega

end GolayCode

/-! ### Section 4: The Leech lattice `Λ₂₄` in `ℝ²⁴` (`Δ₂₄ ≥ π¹² / 12!`) -/

section LeechLattice

/-- Integer Leech lattice `√8 · Λ₂₄ ⊆ ℤ²⁴` (Conway–Sloane Construction B):
`x ∈ leechIntSubmodule` iff there exists `m ∈ {0, 1}` (equivalently `m = x 0 % 2`) with:
1. `x i % 2 = m` for all `i`,
2. `(fun i => ((x i - m) / 2 : ZMod 2)) ∈ golayCode`,
3. `(∑ i, x i) % 8 = 4 * m`. -/
def leechIntSubmodule : Submodule ℤ (Fin 24 → ℤ) where
  carrier := {x : Fin 24 → ℤ |
    ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ (∀ i : Fin 24, x i % 2 = m) ∧
      ((fun i : Fin 24 => (((x i - m) / 2 : ℤ) : ZMod 2)) ∈ golayCode) ∧
      (∑ i : Fin 24, x i) % 8 = 4 * m}
  zero_mem' := by
    refine ⟨0, Or.inl rfl, fun _ => by simp, ?_, by simp⟩
    have hz : (fun _ : Fin 24 => ((((0 : ℤ) - 0) / 2 : ℤ) : ZMod 2)) = 0 := by ext; simp
    change (fun _ : Fin 24 => ((((0 : ℤ) - 0) / 2 : ℤ) : ZMod 2)) ∈ golayCode
    rw [hz]
    exact Submodule.zero_mem golayCode
  add_mem' := by
    rintro x y ⟨mx, hmx, hpx, hcx, hsx⟩ ⟨my, hmy, hpy, hcy, hsy⟩
    refine ⟨(mx + my) % 2, by omega, fun i => ?_, ?_, ?_⟩
    · have h1 := hpx i; have h2 := hpy i
      change (x i + y i) % 2 = (mx + my) % 2
      omega
    · have hvec : (fun i : Fin 24 => ((((x i + y i) - (mx + my) % 2) / 2 : ℤ) : ZMod 2)) =
          (fun i => (((x i - mx) / 2 : ℤ) : ZMod 2)) +
          (fun i => (((y i - my) / 2 : ℤ) : ZMod 2)) +
          (if mx = 1 ∧ my = 1 then (fun _ : Fin 24 => (1 : ZMod 2)) else 0) := by
        ext i
        have h1 := hpx i; have h2 := hpy i
        simp only [Pi.add_apply]
        rcases hmx with rfl | rfl <;> rcases hmy with rfl | rfl
        · have heq : (x i + y i - (0 + 0) % 2) / 2 = (x i - 0) / 2 + (y i - 0) / 2 := by omega
          rw [heq]; push_cast; simp
        · have heq : (x i + y i - (0 + 1) % 2) / 2 = (x i - 0) / 2 + (y i - 1) / 2 := by omega
          rw [heq]; push_cast; simp
        · have heq : (x i + y i - (1 + 0) % 2) / 2 = (x i - 1) / 2 + (y i - 0) / 2 := by omega
          rw [heq]; push_cast; simp
        · have heq : (x i + y i - (1 + 1) % 2) / 2 = (x i - 1) / 2 + (y i - 1) / 2 + 1 := by
            omega
          rw [heq]; push_cast; simp
      change (fun i : Fin 24 => ((((x i + y i) - (mx + my) % 2) / 2 : ℤ) : ZMod 2)) ∈ golayCode
      rw [hvec]
      refine Submodule.add_mem _ (Submodule.add_mem _ hcx hcy) ?_
      split_ifs
      · exact allOnes_mem_golayCode
      · exact Submodule.zero_mem _
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      rcases hmx with rfl | rfl <;> rcases hmy with rfl | rfl <;> omega
  smul_mem' := by
    rintro c x ⟨m, hm, hp, hc, hs⟩
    rcases hm with rfl | rfl
    · refine ⟨0, Or.inl rfl, fun i => ?_, ?_, ?_⟩
      · have hi := hp i
        change (c * x i) % 2 = 0
        rw [Int.mul_emod, hi, mul_zero, Int.zero_emod]
      · have hvec : (fun i : Fin 24 => (((c * x i - 0) / 2 : ℤ) : ZMod 2)) =
            (c : ZMod 2) • (fun i : Fin 24 => (((x i - 0) / 2 : ℤ) : ZMod 2)) := by
          ext i
          have hi := hp i
          have heq : (c * x i - 0) / 2 = c * ((x i - 0) / 2) := by
            let q : ℤ := x i / 2
            have hx2 : x i = 2 * q := by dsimp [q]; omega
            have hnum : c * x i - 0 = 2 * (c * q) := by rw [sub_zero, hx2]; ring
            rw [hnum, Int.mul_ediv_cancel_left _ (by decide), sub_zero]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [heq, Int.cast_mul]
        change (fun i : Fin 24 => (((c * x i - 0) / 2 : ℤ) : ZMod 2)) ∈ golayCode
        rw [hvec]
        exact Submodule.smul_mem golayCode (c : ZMod 2) hc
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [Int.mul_emod, hs]; simp
    · rcases Int.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- c = r + r (even) => m' = 0
        refine ⟨0, Or.inl rfl, fun i => ?_, ?_, ?_⟩
        · change (c * x i) % 2 = 0
          have h2 : c * x i = 2 * (r * x i) := by rw [hr]; ring
          rw [h2]; omega
        · have hvec : (fun i : Fin 24 => (((c * x i - 0) / 2 : ℤ) : ZMod 2)) =
              (r : ZMod 2) • (fun _ : Fin 24 => (1 : ZMod 2)) := by
            ext i
            have hi := hp i
            have hx2 : x i = 2 * ((x i - 1) / 2) + 1 := by omega
            have heq : (c * x i - 0) / 2 = r * x i := by
              have hc2 : c * x i - 0 = 2 * (r * x i) := by rw [hr]; ring
              rw [hc2, Int.mul_ediv_cancel_left _ (by decide)]
            rw [heq]
            have hmod : ((r * x i : ℤ) : ZMod 2) = (r : ZMod 2) * (1 : ZMod 2) := by
              rw [hx2]; push_cast
              have h2 : (2 : ZMod 2) = 0 := by decide
              simp [h2]
            simpa using hmod
          change (fun i : Fin 24 => (((c * x i - 0) / 2 : ℤ) : ZMod 2)) ∈ golayCode
          rw [hvec]
          exact Submodule.smul_mem golayCode (r : ZMod 2) allOnes_mem_golayCode
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          let Q : ℤ := (∑ i : Fin 24, x i) / 8
          have hS : ∑ i : Fin 24, x i = 8 * Q + 4 := by dsimp [Q]; omega
          have hsum_eq : c * ∑ i : Fin 24, x i = 8 * (2 * r * Q + r) := by
            rw [hr, hS]; ring
          rw [hsum_eq]
          omega
      · -- c = 2 * r + 1 (odd) => m' = 1
        refine ⟨1, Or.inr rfl, fun i => ?_, ?_, ?_⟩
        · have hi := hp i
          change (c * x i) % 2 = 1
          have : c * x i = (2 * r + 1) * x i := by rw [hr]
          rw [this, Int.mul_emod, hi]; omega
        · have hvec : (fun i : Fin 24 => (((c * x i - 1) / 2 : ℤ) : ZMod 2)) =
              (r : ZMod 2) • (fun _ : Fin 24 => (1 : ZMod 2)) +
                (fun i : Fin 24 => (((x i - 1) / 2 : ℤ) : ZMod 2)) := by
            ext i
            have hi := hp i
            have hx2 : x i = 2 * ((x i - 1) / 2) + 1 := by omega
            have heq : (c * x i - 1) / 2 = r * x i + (x i - 1) / 2 := by
              have hc2 : c * x i - 1 = 2 * (r * x i + (x i - 1) / 2) := by
                rw [hr]; linarith
              rw [hc2, Int.mul_ediv_cancel_left _ (by decide)]
            rw [heq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
            congr 1
            rw [hx2]; push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            simp [h2]
          change (fun i : Fin 24 => (((c * x i - 1) / 2 : ℤ) : ZMod 2)) ∈ golayCode
          rw [hvec]
          exact Submodule.add_mem _
            (Submodule.smul_mem golayCode (r : ZMod 2) allOnes_mem_golayCode) hc
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          let Q : ℤ := (∑ i : Fin 24, x i) / 8
          have hS : ∑ i : Fin 24, x i = 8 * Q + 4 := by dsimp [Q]; omega
          have hsum_eq : c * ∑ i : Fin 24, x i = 8 * ((2 * r + 1) * Q + r) + 4 := by
            rw [hr, hS]; ring
          rw [hsum_eq]
          omega

/-- **Minimal nonzero squared Euclidean norm of `√8 · Λ₂₄` is at least `32`.** -/
theorem leechIntSubmodule_min_norm_sq {x : Fin 24 → ℤ} (hx : x ∈ leechIntSubmodule) (hx0 : x ≠ 0) :
    (32 : ℤ) ≤ ∑ i : Fin 24, (x i) ^ 2 := by
  obtain ⟨m, hm, hpar, hcode, hsum⟩ := hx
  rcases hm with rfl | rfl
  · -- Case 1: m = 0 (all coordinates even: x i = 2 * y i, y mod 2 = c ∈ golayCode, 4 ∣ ∑ y i)
    let y : Fin 24 → ℤ := fun i => x i / 2
    have hxy : ∀ i : Fin 24, x i = 2 * y i := fun i => by
      dsimp only [y]; have := hpar i; omega
    let c : Fin 24 → ZMod 2 := fun i => (y i : ZMod 2)
    have hc : c ∈ golayCode := by simpa [c, y] using hcode
    by_cases hc0 : c = 0
    · -- Subcase 1a: all y i even => x i = 4 * z i with ∑ z i even
      have hy_even : ∀ i : Fin 24, y i % 2 = 0 := fun i => by
        have hci : (y i : ZMod 2) = 0 := congrFun hc0 i
        have h2 : (2 : ℤ) ∣ y i := (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) 2).mp hci
        omega
      let z : Fin 24 → ℤ := fun i => y i / 2
      have hxz : ∀ i : Fin 24, x i = 4 * z i := fun i => by
        dsimp only [z]; have := hxy i; have := hy_even i; omega
      have hz_sum_even : (∑ i : Fin 24, z i) % 2 = 0 := by
        have hs : (∑ i : Fin 24, x i) = 4 * ∑ i : Fin 24, z i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hxz i
        omega
      have hz_sq_even : (∑ i : Fin 24, (z i) ^ 2) % 2 = 0 := by
        have hmod : ∀ i : Fin 24, ((z i) ^ 2 - z i) % 2 = 0 := fun i => by
          obtain ⟨k, hk⟩ := Int.even_mul_pred_self (z i)
          have : (z i) ^ 2 - z i = 2 * k := by linarith
          omega
        have hdiff : ∀ s : Finset (Fin 24), (∑ i ∈ s, ((z i) ^ 2 - z i)) % 2 = 0 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons]; have := hmod a; omega
        have hd := hdiff Finset.univ
        rw [Finset.sum_sub_distrib] at hd
        omega
      have hz_ne : ∃ i : Fin 24, z i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx0
        ext i; rw [hxz i, hall i, mul_zero]; rfl
      obtain ⟨i₀, hi₀⟩ := hz_ne
      have hsq_ge2 : (2 : ℤ) ≤ ∑ i : Fin 24, (z i) ^ 2 := by
        have h1 : (1 : ℤ) ≤ (z i₀) ^ 2 := by
          have hcase : z i₀ ≤ -1 ∨ 1 ≤ z i₀ := by omega
          rcases hcase with h | h <;> nlinarith
        have hle : (z i₀) ^ 2 ≤ ∑ i : Fin 24, (z i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i₀)
        omega
      have h16 : (∑ i : Fin 24, (x i) ^ 2) = 16 * ∑ i : Fin 24, (z i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hxz i]; ring
      linarith
    · -- Subcase 1b: c ≠ 0 => hammingWeight c ≥ 8 => at least 8 coordinates have |x i| ≥ 2
      have hwt8 : 8 ≤ hammingWeight c := golayCode_minWeight hc hc0
      let S := Finset.univ.filter fun i : Fin 24 => c i ≠ 0
      have hge4 : ∀ i ∈ S, (4 : ℤ) ≤ (x i) ^ 2 := fun i hi => by
        have hci : (y i : ZMod 2) ≠ 0 := (Finset.mem_filter.mp hi).2
        have hy_ne : y i ≠ 0 := fun h => hci (by simp [h])
        have hx2 := hxy i
        have hcase : y i ≤ -1 ∨ 1 ≤ y i := by omega
        rcases hcase with h | h <;> nlinarith
      calc (32 : ℤ) ≤ (S.card : ℤ) * 4 := by
            have : (8 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hwt8
            linarith
        _ = ∑ _ ∈ S, (4 : ℤ) := by simp
        _ ≤ ∑ i ∈ S, (x i) ^ 2 := Finset.sum_le_sum hge4
        _ ≤ ∑ i : Fin 24, (x i) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (x i)
  · -- Case 2: m = 1 (all coordinates odd, ∑ x i ≡ 4 mod 8)
    have hodd : ∀ i : Fin 24, (1 : ℤ) ≤ (x i) ^ 2 := fun i => by
      have hp := hpar i
      have hcase : x i ≤ -1 ∨ 1 ≤ x i := by omega
      rcases hcase with h | h <;> nlinarith
    -- Cannot have |x i| = 1 for all i, otherwise ∑ x i = 24 - 2 * wt(c) ≡ 0 (mod 8)
    have hex_ge3 : ∃ i : Fin 24, (9 : ℤ) ≤ (x i) ^ 2 := by
      by_contra hall
      push Not at hall
      have hpm1 : ∀ i : Fin 24, x i = 1 ∨ x i = -1 := fun i => by
        have hlt := hall i
        have hp := hpar i
        have hbd : -3 < x i ∧ x i < 3 := ⟨by nlinarith, by nlinarith⟩
        omega
      let c : Fin 24 → ZMod 2 := fun i => (((x i - 1) / 2 : ℤ) : ZMod 2)
      have hc : c ∈ golayCode := hcode
      have hdvd4 : 4 ∣ hammingWeight c := golayCode_doublyEven hc
      have hxi_eq : ∀ i : Fin 24, x i = 1 - 2 * (if c i ≠ 0 then (1 : ℤ) else 0) := fun i => by
        rcases hpm1 i with h1 | hm1
        · have hc0 : c i = 0 := by simp [c, h1]
          simp [h1, hc0]
        · have hc1 : c i ≠ 0 := by
            simp only [c, hm1]
            decide
          simp [hm1, hc1]
      have hsum_eq : (∑ i : Fin 24, x i) = 24 - 2 * (hammingWeight c : ℤ) := by
        calc (∑ i : Fin 24, x i)
            = ∑ i : Fin 24, (1 - 2 * (if c i ≠ 0 then (1 : ℤ) else 0)) :=
              Finset.sum_congr rfl fun i _ => hxi_eq i
          _ = 24 - 2 * ∑ i : Fin 24, (if c i ≠ 0 then (1 : ℤ) else 0) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; norm_num
          _ = 24 - 2 * (hammingWeight c : ℤ) := by
              congr 2
              rw [hammingWeight, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      obtain ⟨q, hq⟩ := hdvd4
      have hqZ : (hammingWeight c : ℤ) = 4 * (q : ℤ) := by exact_mod_cast hq
      omega
    obtain ⟨i₀, hi₀⟩ := hex_ge3
    have hsplit_sum : (∑ i : Fin 24, (x i) ^ 2) =
        (x i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (x i) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hrest : (23 : ℤ) ≤ ∑ i ∈ Finset.univ.erase i₀, (x i) ^ 2 := by
      have hcard : (Finset.univ.erase i₀ : Finset (Fin 24)).card = 23 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀)]; decide
      calc (23 : ℤ) = ∑ _ ∈ Finset.univ.erase i₀, (1 : ℤ) := by simp [hcard]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, (x i) ^ 2 := Finset.sum_le_sum fun i _ => hodd i
    linarith

/-- Upper-triangular `24 × 24` integer basis matrix for `√8 · Λ₂₄`:
* row `0`: `(1, 1, …, 1, 5)` (diagonal `1`),
* rows `1 ≤ i ≤ 11`: `2 · golayG i` (diagonal `2`),
* rows `12 ≤ i ≤ 22`: `4 e_i + 4 e_{23}` (diagonal `4`),
* row `23`: `8 e_{23}` (diagonal `8`).
Diagonal product is `1 · 2¹¹ · 4¹¹ · 8 = 2³⁶`. -/
def leechIntMat : Matrix (Fin 24) (Fin 24) ℤ := fun i j =>
  if i.val = 0 then (if j.val = 23 then 5 else 1)
  else if hi : i.val < 12 then 2 * (golayG ⟨i.val, hi⟩ j).val
  else if i.val < 23 then (if j.val = i.val ∨ j.val = 23 then 4 else 0)
  else (if j.val = 23 then 8 else 0)

lemma leechIntMat_upperTriangular : leechIntMat.BlockTriangular id := by
  intro i j hij
  have hlt : j.val < i.val := hij
  simp only [leechIntMat]
  by_cases h0 : i.val = 0
  · omega
  · simp only [h0, ite_false]
    by_cases hi : i.val < 12
    · simp only [hi, dite_true]
      have hgj : golayG ⟨i.val, hi⟩ j = 0 := by
        have hj12 : j.val < 12 := by omega
        have hne : i.val ≠ j.val := by omega
        simp [golayG, hj12, hne]
      simp [hgj]
    · simp only [hi, dite_false]
      by_cases h23 : i.val < 23
      · simp only [h23, ite_true]
        simp [show ¬(j.val = i.val ∨ j.val = 23) by omega]
      · simp only [h23, ite_false]
        simp [show j.val ≠ 23 by omega]

lemma leechIntMat_det : leechIntMat.det = 2 ^ 36 := by
  rw [Matrix.det_of_isUpperTriangular leechIntMat_upperTriangular]
  decide

lemma leechIntMat_row_mem (i : Fin 24) : leechIntMat i ∈ leechIntSubmodule := by
  change ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ (∀ j : Fin 24, leechIntMat i j % 2 = m) ∧
    ((fun j : Fin 24 => (((leechIntMat i j - m) / 2 : ℤ) : ZMod 2)) ∈ golayCode) ∧
    (∑ j : Fin 24, leechIntMat i j) % 8 = 4 * m
  by_cases h0 : i.val = 0
  · refine ⟨1, Or.inr rfl, ?_, ?_, ?_⟩
    · intro j; simp only [leechIntMat, h0, ite_true]; split_ifs <;> decide
    · have hzero : (fun j : Fin 24 => (((leechIntMat i j - 1) / 2 : ℤ) : ZMod 2)) = 0 := by
        ext j; simp only [leechIntMat, h0, ite_true, Pi.zero_apply]; split_ifs <;> decide
      rw [hzero]
      exact Submodule.zero_mem golayCode
    · have hi0 : i = 0 := Fin.ext h0
      subst hi0
      decide
  · by_cases hi : i.val < 12
    · refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
      · intro j
        simp only [leechIntMat, h0, ite_false, hi, dite_true]
        omega
      · have hcode : (fun j : Fin 24 => (((leechIntMat i j - 0) / 2 : ℤ) : ZMod 2)) =
            golayG ⟨i.val, hi⟩ := by
          ext j
          simp only [leechIntMat, h0, ite_false, hi, dite_true, sub_zero]
          rw [Int.mul_ediv_cancel_left _ (by decide)]
          rcases zmod2_cases (golayG ⟨i.val, hi⟩ j) with h | h <;> simp [h]
        rw [hcode]
        refine ⟨Pi.single ⟨i.val, hi⟩ 1, ?_⟩
        ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      · have hsum_eq : (∑ j : Fin 24, leechIntMat i j) =
            2 * (hammingWeight (golayG ⟨i.val, hi⟩) : ℤ) := by
          rw [hammingWeight, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [leechIntMat, h0, ite_false, hi, dite_true]
          rcases zmod2_cases (golayG ⟨i.val, hi⟩ j) with h | h
          · simp [h]
          · rw [h]; decide
        rw [hsum_eq]
        obtain ⟨q, hq⟩ := golayG_row_weight_dvd_four ⟨i.val, hi⟩
        have hqZ : (hammingWeight (golayG ⟨i.val, hi⟩) : ℤ) = 4 * (q : ℤ) := by exact_mod_cast hq
        omega
    · refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
      · intro j
        simp only [leechIntMat, h0, ite_false, hi, dite_false]
        split_ifs <;> decide
      · have hzero : (fun j : Fin 24 => (((leechIntMat i j - 0) / 2 : ℤ) : ZMod 2)) = 0 := by
          ext j
          simp only [leechIntMat, h0, ite_false, hi, dite_false, Pi.zero_apply]
          split_ifs <;> decide
        rw [hzero]
        exact Submodule.zero_mem golayCode
      · by_cases h23 : i.val < 23
        · have hne23 : i ≠ (23 : Fin 24) := fun h => by
            have hv : i.val = 23 := congrArg Fin.val h
            omega
          have hsum_eq : (∑ j : Fin 24, leechIntMat i j) = 8 := by
            have hpt : ∀ j : Fin 24,
                leechIntMat i j = if j = i ∨ j = (23 : Fin 24) then (4 : ℤ) else 0 := by
              intro j
              simp only [leechIntMat, h0, ite_false, hi, dite_false, h23, ite_true, Fin.ext_iff]
              rfl
            simp_rw [hpt]
            rw [← Finset.sum_subset (Finset.subset_univ {i, (23 : Fin 24)})]
            · rw [Finset.sum_pair hne23]; simp
            · intro j _ hj
              have h1 : j ≠ i ∧ j ≠ (23 : Fin 24) := by simpa using hj
              simp [h1.1, h1.2]
          rw [hsum_eq]; decide
        · have hi23 : i = (23 : Fin 24) := Fin.ext (by
            change i.val = 23
            omega)
          subst hi23
          decide

/-- **Dimension-24 sphere-packing density lower bound (Leech lattice `Λ₂₄`):**
`π¹² / 12! ≤ optimalPackingDensity 24`. -/
theorem optimalPackingDensity_twentyFour_ge :
    Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ≤ optimalPackingDensity 24 := by
  have hs : (0 : ℝ) < (Real.sqrt 8)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hsK : (4 : ℝ) ≤ ((Real.sqrt 8)⁻¹) ^ 2 * ((32 : ℤ) : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hge := optimalPackingDensity_ge_of_intRowMatrix_even (k := 12) (by norm_num)
    leechIntMat (by rw [leechIntMat_det]; decide)
    leechIntSubmodule leechIntMat_row_mem (fun _ hx hx0 => leechIntSubmodule_min_norm_sq hx hx0)
    hs hsK
  have hden : ((Real.sqrt 8)⁻¹) ^ 24 * |((leechIntMat.det : ℤ) : ℝ)| = 1 := by
    rw [leechIntMat_det, inv_pow, show (24 : ℕ) = 2 * 12 by rfl, pow_mul,
      Real.sq_sqrt (by norm_num)]
    norm_num
  change (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) /
    (((Real.sqrt 8)⁻¹) ^ 24 * |((leechIntMat.det : ℤ) : ℝ)|) ≤ optimalPackingDensity 24 at hge
  rw [hden, div_one] at hge
  exact hge

end LeechLattice

end MathlibExt.Geometry.E8LeechPackings
