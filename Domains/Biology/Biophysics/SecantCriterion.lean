/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The secant criterion for diagonal stability of cyclic matrices

This file proves Theorem 1 of Arcak and Sontag (2006): for `m = n + 1 ≥ 3` and positive
`α, β : Fin m → ℝ`, the negative-feedback cyclic matrix `cyclicMatrix α β` is diagonally stable
if and only if `(∏ i, β i) / (∏ i, α i) < (1 / Real.cos (Real.pi / m)) ^ m`.

## Proof outline

1. **Quadratic form and diagonal rescaling.** Let `γ = ((∏ β_i) / (∏ α_i)) ^ (1 / m)` and define
   the positive scaling vector `p_i = ∏_{k < i} β_k / (γ α_{next k})`, which satisfies the
   uniform cyclic relation `β_j p_j = γ α_{next j} p_{next j}` for every `j : Fin m`. Setting
   `x_i = p_i y_i` and `e_i = d_i α_i p_i² > 0` reduces the Lyapunov quadratic form to
   `2 ∑_j (e_j y_j² - γ nextSign(j) e_{next j} y_{next j} y_j)`.
2. **Necessity (`→`).** Evaluating on `y₁(j) = cos(j π / m)` and `y₂(j) = sin(j π / m)` gives
   `0 < Q(x₁) + Q(x₂) = 2 (1 - γ cos(π / m)) ∑_j e_j`, forcing `γ cos(π / m) < 1`.
3. **Sufficiency (`←`).** Choosing `d_i = 1 / (α_i p_i²)` makes `e_i = 1`. Expanding `y` in the
   antiperiodic discrete Fourier basis `ω_k = exp(i (2k + 1) π / m)` (`ω_k^m = -1`) gives
   `m ∑_j nextSign(j) y_{next j} y_j = ∑_k cos((2k + 1) π / m) |Y_k|² ≤ cos(π / m) m ∑_j y_j²`,
   so `Q(x) ≥ 2 (1 - γ cos(π / m)) ∑_j y_j² > 0` for all `x ≠ 0`.

## References

* M. Arcak and E. D. Sontag, *Diagonal stability of a class of cyclic systems and its connection
  with the secant criterion*, Automatica 42 (2006), 1531–1537, Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SecantCriterionWanted

open Matrix

/-- The cyclic matrix of a negative feedback loop of length `n + 1`: diagonal entries `-α i`,
subdiagonal entries `β i` in position `(i + 1, i)` for `i < n`, the corner entry `-β n` in
position `(0, n)`, and zeros elsewhere. When `n = 0` (size `1 × 1`), the diagonal and corner
positions coincide and the diagonal entry `-α 0` takes precedence; the secant criterion requires
`n + 1 ≥ 3`. -/
noncomputable def cyclicMatrix {n : ℕ} (α β : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    if i = j then -α i
    else if (i : ℕ) = j + 1 then β j
    else if (i : ℕ) = 0 ∧ (j : ℕ) = n then -β j
    else 0

/-- `A` is diagonally stable: there is `d` with all entries positive such that
`diag(d) A + Aᵀ diag(d)` is negative definite. -/
def IsDiagonallyStable {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) : Prop :=
  ∃ d : m → ℝ, (∀ i, 0 < d i) ∧ (-(diagonal d * A + Aᵀ * diagonal d)).PosDef

section Proofs

private def nextFin {n : ℕ} (j : Fin (n + 1)) : Fin (n + 1) :=
  if h : (j : ℕ) + 1 < n + 1 then ⟨(j : ℕ) + 1, h⟩ else ⟨0, Nat.succ_pos n⟩

private def prevFin {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : 0 < (i : ℕ) then ⟨(i : ℕ) - 1, by omega⟩ else ⟨n, Nat.lt_succ_self n⟩

private def nextSign {n : ℕ} (j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) + 1 < n + 1 then 1 else -1

private def nextEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := nextFin
  invFun := prevFin
  left_inv j := by
    apply Fin.ext
    by_cases h : (j : ℕ) + 1 < n + 1
    · simp only [nextFin, h, ↓reduceDIte, prevFin]
      have hpos : 0 < (j : ℕ) + 1 := by omega
      simp only [hpos, ↓reduceDIte]
      omega
    · simp only [nextFin, h, ↓reduceDIte, prevFin]
      simp only [lt_self_iff_false, ↓reduceDIte]
      omega
  right_inv i := by
    apply Fin.ext
    by_cases h : 0 < (i : ℕ)
    · simp only [prevFin, h, ↓reduceDIte, nextFin]
      have hlt : (i : ℕ) - 1 + 1 < n + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      omega
    · simp only [prevFin, h, ↓reduceDIte, nextFin]
      have hnot : ¬ (n + 1 < n + 1) := by omega
      simp only [hnot, ↓reduceDIte]
      omega

private lemma sum_nextFin {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (n + 1) → M) :
    ∑ j : Fin (n + 1), f (nextFin j) = ∑ i : Fin (n + 1), f i :=
  Equiv.sum_comp (nextEquiv n) f

private lemma prod_nextFin {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin (n + 1) → M) :
    ∏ j : Fin (n + 1), f (nextFin j) = ∏ i : Fin (n + 1), f i :=
  Equiv.prod_comp (nextEquiv n) f

private lemma nextFin_ne_self {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) : nextFin j ≠ j := by
  intro heq
  have hval := congrArg Fin.val heq
  by_cases h : (j : ℕ) + 1 < n + 1
  · simp only [nextFin, h, ↓reduceDIte] at hval
    omega
  · simp only [nextFin, h, ↓reduceDIte] at hval
    omega

private lemma cyclicMatrix_apply_self {n : ℕ} (α β : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    cyclicMatrix α β j j = -α j := by
  simp [cyclicMatrix]

private lemma cyclicMatrix_apply_next {n : ℕ} (hn : 1 ≤ n) (α β : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    cyclicMatrix α β (nextFin j) j = nextSign j * β j := by
  have hne : nextFin j ≠ j := nextFin_ne_self hn j
  by_cases h : (j : ℕ) + 1 < n + 1
  · have hval : (nextFin j : ℕ) = (j : ℕ) + 1 := by simp [nextFin, h]
    simp [cyclicMatrix, nextSign, h, hne, hval]
  · have hjn : (j : ℕ) = n := by omega
    have hval : (nextFin j : ℕ) = 0 := by simp [nextFin, h]
    simp [cyclicMatrix, nextSign, hne, hval, hjn]

private lemma cyclicMatrix_apply_other {n : ℕ} (α β : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hij : i ≠ j) (hin : i ≠ nextFin j) :
    cyclicMatrix α β i j = 0 := by
  unfold cyclicMatrix
  simp only [hij, ↓reduceIte]
  split_ifs with h1 h2
  · exfalso
    apply hin
    have hlt : (j : ℕ) + 1 < n + 1 := by omega
    apply Fin.ext
    simp [nextFin, hlt, h1]
  · exfalso
    apply hin
    have hnot : ¬ ((j : ℕ) + 1 < n + 1) := by omega
    apply Fin.ext
    simp [nextFin, hnot, h2.1]
  · rfl

private lemma isHermitian_lyapunov {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (d : m → ℝ) :
    (-(diagonal d * A + Aᵀ * diagonal d)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.diagonal_transpose, add_comm]

private lemma quadForm_lyapunov {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (d x : m → ℝ) :
    x ⬝ᵥ (-(diagonal d * A + Aᵀ * diagonal d)) *ᵥ x =
      -2 * ∑ j : m, ∑ i : m, d i * A i j * x i * x j := by
  have h1 : x ⬝ᵥ (diagonal d * A) *ᵥ x = ∑ i : m, ∑ j : m, d i * A i j * x i * x j := by
    simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : x ⬝ᵥ (Aᵀ * diagonal d) *ᵥ x = ∑ i : m, ∑ j : m, d i * A i j * x i * x j := by
    simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add, h1, h2]
  rw [Finset.sum_comm]
  ring

private lemma quadForm_cyclicMatrix {n : ℕ} (hn : 1 ≤ n) (α β d x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (-(diagonal d * cyclicMatrix α β + (cyclicMatrix α β)ᵀ * diagonal d)) *ᵥ x =
      2 * ∑ j : Fin (n + 1),
        (d j * α j * x j ^ 2 - nextSign j * d (nextFin j) * β j * x (nextFin j) * x j) := by
  rw [quadForm_lyapunov]
  have hinner : ∀ j : Fin (n + 1),
      ∑ i : Fin (n + 1), d i * cyclicMatrix α β i j * x i * x j =
        d j * (-α j) * x j * x j +
          d (nextFin j) * (nextSign j * β j) * x (nextFin j) * x j := by
    intro j
    have hne : nextFin j ≠ j := nextFin_ne_self hn j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have hzero :
        ∑ i ∈ (Finset.univ.erase j).erase (nextFin j),
          d i * cyclicMatrix α β i j * x i * x j = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : i ≠ nextFin j := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [cyclicMatrix_apply_other α β hi2 hi1]
      ring
    rw [hzero, add_zero, cyclicMatrix_apply_self, cyclicMatrix_apply_next hn]
  simp_rw [hinner]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma omega_theta_bounds {n : ℕ} (k : Fin (n + 1)) :
    Real.cos (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) ≤
      Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : 0 < m := by positivity
  have hm_eq : m = (n : ℝ) + 1 := by simp [m]
  have hpi : 0 < Real.pi := Real.pi_pos
  let θ : ℝ := ((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / m
  have hθ_ge : Real.pi / m ≤ θ := by
    dsimp [θ]
    apply div_le_div_of_nonneg_right _ hm.le
    have h1 : (1 : ℝ) ≤ ((2 * (k : ℕ) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (k : ℕ) + 1)
    nlinarith
  have hθ_le : θ ≤ 2 * Real.pi - Real.pi / m := by
    dsimp [θ]
    have hk : 2 * (k : ℕ) + 1 + 1 ≤ 2 * (n + 1) := by omega
    have hkR : ((2 * (k : ℕ) + 1 + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast hk
    have h1 : ((2 * (k : ℕ) + 1 : ℕ) : ℝ) ≤ 2 * m - 1 := by
      push_cast at hkR ⊢
      linarith [hm_eq]
    have hdiv : ((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / m ≤ (2 * m - 1) * Real.pi / m :=
      div_le_div_of_nonneg_right (by nlinarith) hm.le
    have heq : (2 * m - 1) * Real.pi / m = 2 * Real.pi - Real.pi / m := by
      field_simp [hm.ne']
    linarith
  have hpm_nonneg : 0 ≤ Real.pi / m := by positivity
  have hpm_le_pi : Real.pi / m ≤ Real.pi := by
    have hm1 : (1 : ℝ) ≤ m := by
      rw [hm_eq]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact div_le_self hpi.le hm1
  change Real.cos θ ≤ Real.cos (Real.pi / m)
  by_cases hle : θ ≤ Real.pi
  · exact Real.antitoneOn_cos ⟨hpm_nonneg, hpm_le_pi⟩ ⟨by linarith, hle⟩ hθ_ge
  · push Not at hle
    rw [← Real.cos_two_pi_sub θ]
    exact Real.antitoneOn_cos ⟨hpm_nonneg, hpm_le_pi⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma antiperiodic_orthogonality {n : ℕ} (j l : Fin (n + 1)) :
    ∑ k : Fin (n + 1),
      Complex.exp (((((j : ℤ) - (l : ℤ)) : ℝ) *
        (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I) =
      if j = l then ((n + 1 : ℕ) : ℂ) else 0 := by
  have hm_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  by_cases hjl : j = l
  · subst hjl
    simp
  · simp only [hjl, ↓reduceIte]
    let r : ℤ := (j : ℤ) - (l : ℤ)
    have hr_ne : r ≠ 0 := by
      intro h0
      apply hjl
      apply Fin.ext
      dsimp [r] at h0
      omega
    have hr_lt : |r| < ((n + 1 : ℕ) : ℤ) := by
      rw [abs_lt]
      dsimp [r]
      omega
    let a : ℂ := Complex.exp ((((r : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I)
    let z : ℂ := Complex.exp ((((2 * (r : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ)) * Complex.I)
    have hterm : ∀ k : Fin (n + 1),
        Complex.exp (((((j : ℤ) - (l : ℤ)) : ℝ) *
          (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I) =
          a * z ^ (k : ℕ) := by
      intro k
      dsimp [a, z, r]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => z ^ k)]
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨t, ht⟩ := hz1
      have him := congrArg Complex.im ht
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hrat : (r : ℝ) / ((n + 1 : ℕ) : ℝ) = (t : ℝ) := by
        apply mul_right_cancel₀ h2pi
        calc
          (r : ℝ) / ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
              = 2 * (r : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ) := by ring
          _ = (t : ℝ) * (2 * Real.pi) := him
      have hmul : (r : ℝ) = (t : ℝ) * ((n + 1 : ℕ) : ℝ) := (div_eq_iff hm_pos.ne').mp hrat
      have hint : r = t * ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hmul
      have ht0 : t = 0 := by
        by_contra htne
        have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs htne
        have h2 : ((n + 1 : ℕ) : ℤ) ≤ |t| * ((n + 1 : ℕ) : ℤ) := by nlinarith
        have h3 : |r| = |t| * ((n + 1 : ℕ) : ℤ) := by
          rw [hint, abs_mul, abs_of_pos (by omega : (0 : ℤ) < ((n + 1 : ℕ) : ℤ))]
        linarith
      rw [ht0, zero_mul] at hint
      exact hr_ne hint
    have hzm : z ^ (n + 1) = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have harg : ((n + 1 : ℕ) : ℂ) *
          (↑(2 * (r : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) * Complex.I) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmC : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hmC]
      rw [harg]
      exact Complex.exp_eq_one_iff.mpr ⟨r, rfl⟩
    rw [geom_sum_eq hz_ne (n + 1), hzm, sub_self, zero_div, mul_zero]

private lemma antiperiodic_parseval {n : ℕ} (u v : Fin (n + 1) → ℝ) :
    let ω (k : Fin (n + 1)) : ℂ :=
      Complex.exp (((((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) *
        Complex.I)
    let hat (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℂ :=
      ∑ j : Fin (n + 1), (f j : ℂ) * ω k ^ (j : ℕ)
    ∑ k : Fin (n + 1), hat u k * starRingEnd ℂ (hat v k) =
      ((n + 1 : ℕ) : ℂ) * ∑ j : Fin (n + 1), (u j : ℂ) * (v j : ℂ) := by
  intro ω hat
  have hconj_ω : ∀ (k : Fin (n + 1)) (l : ℕ),
      starRingEnd ℂ (ω k ^ l) =
        Complex.exp (-((l : ℝ) *
          (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I) := by
    intro k l
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have h1 : (l : ℂ) *
        (↑(((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) * Complex.I) =
        (((l : ℝ) * (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast; ring
    rw [h1]
    apply Complex.ext
    · simp only [Complex.conj_re, Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_neg,
        Real.cos_neg]
    · simp only [Complex.conj_im, Complex.exp_ofReal_mul_I_im, ← Complex.ofReal_neg,
        Real.sin_neg]
  have hexpand : ∀ k : Fin (n + 1),
      hat u k * starRingEnd ℂ (hat v k) =
        ∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
          (u j : ℂ) * (v l : ℂ) *
            Complex.exp (((((j : ℤ) - (l : ℤ)) : ℝ) *
              (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I) := by
    intro k
    dsimp [hat]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal, hconj_ω k l]
    have hpow : ω k ^ (j : ℕ) =
        Complex.exp ((((j : ℝ) *
          (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ)) * Complex.I) := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hprod :
        Complex.exp ((((j : ℝ) *
          (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ)) * Complex.I) *
        Complex.exp (-((l : ℝ) *
          (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I) =
        Complex.exp (((((j : ℤ) - (l : ℤ)) : ℝ) *
          (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hpow]
    calc
      (u j : ℂ) *
          Complex.exp ((((j : ℝ) *
            (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ)) * Complex.I) *
          ((v l : ℂ) * Complex.exp (-((l : ℝ) *
            (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I))
          = (u j : ℂ) * (v l : ℂ) *
              (Complex.exp ((((j : ℝ) *
                (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ)) * Complex.I) *
              Complex.exp (-((l : ℝ) *
                (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) *
                  Complex.I)) := by ring
      _ = (u j : ℂ) * (v l : ℂ) *
            Complex.exp (((((j : ℤ) - (l : ℤ)) : ℝ) *
              (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I) := by
          rw [hprod]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap :
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        (u j : ℂ) * (v l : ℂ) *
          Complex.exp (((((j : ℤ) - (l : ℤ)) : ℝ) *
            (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I)) =
      ∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
        (u j : ℂ) * (v l : ℂ) *
          ∑ k : Fin (n + 1), Complex.exp (((((j : ℤ) - (l : ℤ)) : ℝ) *
            (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) * Complex.I) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  simp_rw [antiperiodic_orthogonality]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro l _ hlj
    have hne : j ≠ l := hlj.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma antiperiodic_shift_bound {n : ℕ} (y : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), nextSign j * y (nextFin j) * y j ≤
      Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1), y j ^ 2 := by
  have hm_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  let θ (k : Fin (n + 1)) : ℝ := ((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)
  let ω (k : Fin (n + 1)) : ℂ := Complex.exp ((θ k : ℝ) * Complex.I)
  let hat (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℂ :=
    ∑ j : Fin (n + 1), (f j : ℂ) * ω k ^ (j : ℕ)
  let Sy : Fin (n + 1) → ℝ := fun j => nextSign j * y (nextFin j)
  have hω_pow_m : ∀ k : Fin (n + 1), ω k ^ (n + 1) = -1 := by
    intro k
    dsimp [ω, θ]
    rw [← Complex.exp_nat_mul]
    have harg : ((n + 1 : ℕ) : ℂ) *
        (↑(((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) * Complex.I) =
        (((k : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      have hmC : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hmC]
    rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨(k : ℤ), rfl⟩, one_mul,
      Complex.exp_pi_mul_I]
  have hhat_Sy : ∀ k : Fin (n + 1), hat Sy k = starRingEnd ℂ (ω k) * hat y k := by
    intro k
    have hmul : ω k * hat Sy k = hat y k := by
      dsimp [hat, Sy]
      rw [Finset.mul_sum]
      calc
        ∑ j : Fin (n + 1), ω k * (((nextSign j * y (nextFin j) : ℝ) : ℂ) * ω k ^ (j : ℕ))
            = ∑ j : Fin (n + 1), (y (nextFin j) : ℂ) * ω k ^ (nextFin j : ℕ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases h : (j : ℕ) + 1 < n + 1
              · simp only [nextSign, nextFin, h, ↓reduceIte, ↓reduceDIte, one_mul]
                rw [pow_succ]
                ring
              · have hjn : (j : ℕ) = n := by omega
                simp only [nextSign, nextFin, h, ↓reduceIte, ↓reduceDIte]
                push_cast
                have hpow : ω k * ω k ^ (j : ℕ) = -1 := by
                  rw [hjn, ← pow_succ']
                  exact hω_pow_m k
                calc
                  ω k * (-1 * (y ⟨0, Nat.succ_pos n⟩ : ℂ) * ω k ^ (j : ℕ))
                      = -(y ⟨0, Nat.succ_pos n⟩ : ℂ) * (ω k * ω k ^ (j : ℕ)) := by ring
                  _ = -(y ⟨0, Nat.succ_pos n⟩ : ℂ) * (-1) := by rw [hpow]
                  _ = (y ⟨0, Nat.succ_pos n⟩ : ℂ) * ω k ^ 0 := by simp
        _ = ∑ i : Fin (n + 1), (y i : ℂ) * ω k ^ (i : ℕ) :=
            Equiv.sum_comp (nextEquiv n) (fun i => (y i : ℂ) * ω k ^ (i : ℕ))
    have hunit : starRingEnd ℂ (ω k) * ω k = 1 := by
      dsimp [ω]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.one_re]
        have := Real.cos_sq_add_sin_sq (θ k)
        linarith
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.one_im]
        ring
    calc
      hat Sy k = (starRingEnd ℂ (ω k) * ω k) * hat Sy k := by rw [hunit, one_mul]
      _ = starRingEnd ℂ (ω k) * (ω k * hat Sy k) := by ring
      _ = starRingEnd ℂ (ω k) * hat y k := by rw [hmul]
  have hP1 := congrArg Complex.re (antiperiodic_parseval y y)
  have hP2 := congrArg Complex.re (antiperiodic_parseval Sy y)
  let w (k : Fin (n + 1)) : ℝ := (hat y k).re ^ 2 + (hat y k).im ^ 2
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k => by dsimp [w]; positivity
  have hnorm_sq : ∀ k, hat y k * starRingEnd ℂ (hat y k) = (w k : ℂ) := fun k => by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, w]
      ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hsum_w : ∑ k : Fin (n + 1), w k = ((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), y j ^ 2 := by
    have h1 : (∑ k : Fin (n + 1), hat y k * starRingEnd ℂ (hat y k)).re =
        ∑ k : Fin (n + 1), w k := by
      simp_rw [hnorm_sq]
      simp
    have h2 : (((n + 1 : ℕ) : ℂ) * ∑ j : Fin (n + 1), (y j : ℂ) * (y j : ℂ)).re =
        ((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), y j ^ 2 := by
      have hr : ((n + 1 : ℕ) : ℂ) * ∑ j : Fin (n + 1), (y j : ℂ) * (y j : ℂ) =
          ((((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), y j ^ 2 : ℝ) : ℂ) := by
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hr, Complex.ofReal_re]
    linarith
  have hsum_shift :
      ((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), nextSign j * y (nextFin j) * y j =
        ∑ k : Fin (n + 1), Real.cos (θ k) * w k := by
    have h1 : (∑ k : Fin (n + 1), hat Sy k * starRingEnd ℂ (hat y k)).re =
        ∑ k : Fin (n + 1), Real.cos (θ k) * w k := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hhat_Sy k, mul_assoc, hnorm_sq k]
      simp [ω, Complex.exp_ofReal_mul_I_re]
    have h2 : (((n + 1 : ℕ) : ℂ) * ∑ j : Fin (n + 1), (Sy j : ℂ) * (y j : ℂ)).re =
        ((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), nextSign j * y (nextFin j) * y j := by
      have hr : ((n + 1 : ℕ) : ℂ) * ∑ j : Fin (n + 1), (Sy j : ℂ) * (y j : ℂ) =
          ((((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), nextSign j * y (nextFin j) * y j : ℝ) : ℂ) := by
        dsimp [Sy]
        push_cast
        rfl
      rw [hr, Complex.ofReal_re]
    linarith
  have hineq : ((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), nextSign j * y (nextFin j) * y j ≤
      ((n + 1 : ℕ) : ℝ) *
        (Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1), y j ^ 2) := by
    rw [hsum_shift]
    calc
      ∑ k : Fin (n + 1), Real.cos (θ k) * w k
          ≤ ∑ k : Fin (n + 1), Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * w k :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (omega_theta_bounds k) (hw_nonneg k)
      _ = Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), w k :=
            (Finset.mul_sum _ _ _).symm
      _ = Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) *
            (((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), y j ^ 2) := by rw [hsum_w]
      _ = ((n + 1 : ℕ) : ℝ) *
            (Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1), y j ^ 2) := by ring
  exact le_of_mul_le_mul_left hineq hm_pos

end Proofs

/-- **Secant criterion** (Arcak–Sontag 2006, Theorem 1). Let `m = n + 1 ≥ 3` and let `α`, `β`
(indexed by `Fin m`) have all entries positive. The cyclic matrix with diagonal entries `-α_i`,
subdiagonal entries `β_i` and corner entry `-β_{m-1}` is diagonally stable if and only if
`(∏_i β_i)/(∏_i α_i) < sec(π/m)^m`, written as `(∏_i β_i)/(∏_i α_i) < (1/cos(π/m))^m`.

Source: M. Arcak and E. D. Sontag, "Diagonal stability of a class of cyclic systems and its
connection with the secant criterion", Automatica 42 (2006) 1531–1537, Theorem 1,
doi:10.1016/j.automatica.2006.04.009. -/
theorem isDiagonallyStable_cyclicMatrix_iff {n : ℕ} (hn : 2 ≤ n)
    {α β : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    IsDiagonallyStable (cyclicMatrix α β) ↔
      (∏ i, β i) / (∏ i, α i) < (1 / Real.cos (Real.pi / (n + 1))) ^ (n + 1) := by
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcos_pos : 0 < Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hpi : 0 < Real.pi := Real.pi_pos
    have hm3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
    constructor
    · linarith [div_pos hpi hm_pos]
    · have h1 : Real.pi / ((n + 1 : ℕ) : ℝ) < Real.pi / 2 :=
        div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
      linarith
  have hprod_α : 0 < ∏ i : Fin (n + 1), α i := Finset.prod_pos fun i _ => hα i
  have hprod_β : 0 < ∏ i : Fin (n + 1), β i := Finset.prod_pos fun i _ => hβ i
  let P : ℝ := (∏ i : Fin (n + 1), β i) / (∏ i : Fin (n + 1), α i)
  have hP_pos : 0 < P := div_pos hprod_β hprod_α
  let γ : ℝ := P ^ (1 / ((n + 1 : ℕ) : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hP_pos _
  have hγ_pow : γ ^ (n + 1) = P := by
    rw [← Real.rpow_natCast γ (n + 1)]
    dsimp [γ]
    rw [← Real.rpow_mul hP_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  -- Positive diagonal rescaling `p` satisfying `β j * p j = γ * α (nextFin j) * p (nextFin j)`.
  let p (i : Fin (n + 1)) : ℝ :=
    ∏ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) < (i : ℕ)),
      (β k / (γ * α (nextFin k)))
  have hp_pos : ∀ i : Fin (n + 1), 0 < p i := fun i =>
    Finset.prod_pos fun k _ => div_pos (hβ k) (mul_pos hγ_pos (hα (nextFin k)))
  have hp_step : ∀ j : Fin (n + 1), β j * p j = γ * α (nextFin j) * p (nextFin j) := by
    intro j
    have hrec : p (nextFin j) = (β j / (γ * α (nextFin j))) * p j := by
      by_cases hlt : (j : ℕ) + 1 < n + 1
      · have hval : (nextFin j : ℕ) = (j : ℕ) + 1 := by simp [nextFin, hlt]
        have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) < (nextFin j : ℕ)) =
            insert j (Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) < (j : ℕ))) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
          constructor
          · intro hk
            by_cases hkj : (k : ℕ) = (j : ℕ)
            · exact Or.inl (Fin.ext hkj)
            · exact Or.inr (by omega)
          · rintro (rfl | hk) <;> omega
        have hj_not : j ∉ Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) < (j : ℕ)) := by simp
        dsimp [p]
        rw [hfilt, Finset.prod_insert hj_not]
      · have hjn : (j : ℕ) = n := by omega
        have hval : (nextFin j : ℕ) = 0 := by simp [nextFin, hlt]
        have hp_next : p (nextFin j) = 1 := by
          dsimp [p]
          have hempty :
              Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) < (nextFin j : ℕ)) = ∅ := by
            ext k
            simp [hval]
          rw [hempty, Finset.prod_empty]
        have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) < (j : ℕ)) =
            Finset.univ.erase j := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro hk hkj; subst hkj; omega
          · intro hne
            have hne' : (k : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
            omega
        rw [hp_next]
        have hprod_all :
            (β j / (γ * α (nextFin j))) * p j =
              ∏ k : Fin (n + 1), (β k / (γ * α (nextFin k))) := by
          dsimp [p]
          rw [hfilt]
          exact Finset.mul_prod_erase Finset.univ (fun k => β k / (γ * α (nextFin k)))
            (Finset.mem_univ j)
        rw [hprod_all, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, prod_nextFin α, hγ_pow]
        dsimp [P]
        field_simp [hprod_α.ne', hprod_β.ne']
    rw [hrec]
    field_simp [hγ_pos.ne', (hα (nextFin j)).ne']
  -- Reduce the secant inequality to `γ * cos(π / (n + 1)) < 1`.
  have hsec_iff :
      P < (1 / Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) ↔
        γ * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) < 1 := by
    rw [← hγ_pow, pow_lt_pow_iff_left₀ hγ_pos.le (by positivity) (by omega),
      lt_div_iff₀ hcos_pos]
  have hm_cast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  change IsDiagonallyStable (cyclicMatrix α β) ↔
    P < (1 / Real.cos (Real.pi / ((n : ℝ) + 1))) ^ (n + 1)
  rw [hm_cast, hsec_iff]
  -- Unified rescaled quadratic form identity.
  have hQ_rescale : ∀ (d y : Fin (n + 1) → ℝ),
      let x (i : Fin (n + 1)) : ℝ := p i * y i
      let e (i : Fin (n + 1)) : ℝ := d i * α i * p i ^ 2
      x ⬝ᵥ (-(diagonal d * cyclicMatrix α β + (cyclicMatrix α β)ᵀ * diagonal d)) *ᵥ x =
        2 * ∑ j : Fin (n + 1),
          (e j * y j ^ 2 - γ * nextSign j * e (nextFin j) * y (nextFin j) * y j) := by
    intro d y x e
    rw [quadForm_cyclicMatrix (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstep := hp_step j
    dsimp [x, e]
    calc
      d j * α j * (p j * y j) ^ 2 -
          nextSign j * d (nextFin j) * β j * (p (nextFin j) * y (nextFin j)) * (p j * y j)
          = d j * α j * p j ^ 2 * y j ^ 2 -
              nextSign j * d (nextFin j) * p (nextFin j) * (β j * p j) *
                y (nextFin j) * y j := by ring
      _ = d j * α j * p j ^ 2 * y j ^ 2 -
            nextSign j * d (nextFin j) * p (nextFin j) *
              (γ * α (nextFin j) * p (nextFin j)) * y (nextFin j) * y j := by rw [hstep]
      _ = d j * α j * p j ^ 2 * y j ^ 2 -
            γ * nextSign j * (d (nextFin j) * α (nextFin j) * p (nextFin j) ^ 2) *
              y (nextFin j) * y j := by ring
  constructor
  · rintro ⟨d, hd, hpd⟩
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2
    let y₁ (i : Fin (n + 1)) : ℝ := Real.cos ((i : ℕ) * Real.pi / ((n + 1 : ℕ) : ℝ))
    let y₂ (i : Fin (n + 1)) : ℝ := Real.sin ((i : ℕ) * Real.pi / ((n + 1 : ℕ) : ℝ))
    let x₁ (i : Fin (n + 1)) : ℝ := p i * y₁ i
    let x₂ (i : Fin (n + 1)) : ℝ := p i * y₂ i
    let e (i : Fin (n + 1)) : ℝ := d i * α i * p i ^ 2
    have hx₁_ne : x₁ ≠ 0 := by
      intro h0
      have hval := congrFun h0 ⟨0, Nat.succ_pos n⟩
      have h0' : p ⟨0, Nat.succ_pos n⟩ = 0 := by simpa [x₁, y₁] using hval
      exact (hp_pos ⟨0, Nat.succ_pos n⟩).ne' h0'
    have hQ₁ : 0 < x₁ ⬝ᵥ (-(diagonal d * cyclicMatrix α β +
        (cyclicMatrix α β)ᵀ * diagonal d)) *ᵥ x₁ := by
      have h := hpos hx₁_ne
      rwa [star_trivial] at h
    have hQ₂ : 0 ≤ x₂ ⬝ᵥ (-(diagonal d * cyclicMatrix α β +
        (cyclicMatrix α β)ᵀ * diagonal d)) *ᵥ x₂ := by
      by_cases hx₂ : x₂ = 0
      · simp [hx₂]
      · have h := hpos hx₂
        rw [star_trivial] at h
        exact h.le
    have hsum_pos : 0 <
        x₁ ⬝ᵥ (-(diagonal d * cyclicMatrix α β + (cyclicMatrix α β)ᵀ * diagonal d)) *ᵥ x₁ +
        x₂ ⬝ᵥ (-(diagonal d * cyclicMatrix α β + (cyclicMatrix α β)ᵀ * diagonal d)) *ᵥ x₂ :=
      add_pos_of_pos_of_nonneg hQ₁ hQ₂
    rw [hQ_rescale d y₁, hQ_rescale d y₂] at hsum_pos
    have htrig : ∀ j : Fin (n + 1),
        nextSign j * (y₁ (nextFin j) * y₁ j + y₂ (nextFin j) * y₂ j) =
          Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
      intro j
      dsimp [y₁, y₂, nextSign, nextFin]
      split_ifs with hlt
      · rw [one_mul, ← Real.cos_sub]
        congr 1
        push_cast
        field_simp [hm_pos.ne']
        ring
      · have hjn : (j : ℕ) = n := by omega
        have hcos0 : Real.cos (((0 : Fin (n + 1)) : ℕ) * Real.pi /
            ((n + 1 : ℕ) : ℝ)) = 1 := by simp
        have hsin0 : Real.sin (((0 : Fin (n + 1)) : ℕ) * Real.pi /
            ((n + 1 : ℕ) : ℝ)) = 0 := by simp
        rw [hcos0, hsin0, one_mul, zero_mul, add_zero]
        have hang : ((j : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ) =
            Real.pi - Real.pi / ((n + 1 : ℕ) : ℝ) := by
          rw [hjn]
          push_cast
          field_simp [hm_pos.ne']
          ring
        rw [hang, Real.cos_pi_sub]
        ring
    have hcomb :
        2 * ∑ j : Fin (n + 1),
          (e j * y₁ j ^ 2 - γ * nextSign j * e (nextFin j) * y₁ (nextFin j) * y₁ j) +
        2 * ∑ j : Fin (n + 1),
          (e j * y₂ j ^ 2 - γ * nextSign j * e (nextFin j) * y₂ (nextFin j) * y₂ j) =
          2 * (1 - γ * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ))) * ∑ j : Fin (n + 1), e j := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin (n + 1),
          (e j * y₁ j ^ 2 - γ * nextSign j * e (nextFin j) * y₁ (nextFin j) * y₁ j) +
          (e j * y₂ j ^ 2 - γ * nextSign j * e (nextFin j) * y₂ (nextFin j) * y₂ j) =
            e j - γ * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * e (nextFin j) := by
        intro j
        have hsq : y₁ j ^ 2 + y₂ j ^ 2 = 1 := Real.cos_sq_add_sin_sq _
        have hcross := htrig j
        calc
          (e j * y₁ j ^ 2 - γ * nextSign j * e (nextFin j) * y₁ (nextFin j) * y₁ j) +
              (e j * y₂ j ^ 2 - γ * nextSign j * e (nextFin j) * y₂ (nextFin j) * y₂ j)
              = e j * (y₁ j ^ 2 + y₂ j ^ 2) -
                  γ * (nextSign j * (y₁ (nextFin j) * y₁ j + y₂ (nextFin j) * y₂ j)) *
                    e (nextFin j) := by ring
          _ = e j * 1 - γ * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * e (nextFin j) := by
              rw [hsq, hcross]
          _ = e j - γ * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * e (nextFin j) := by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_nextFin e]
      ring
    rw [hcomb] at hsum_pos
    have he_sum_pos : 0 < ∑ j : Fin (n + 1), e j :=
      Finset.sum_pos (fun j _ => by
        dsimp [e]
        exact mul_pos (mul_pos (hd j) (hα j)) (sq_pos_of_pos (hp_pos j))) Finset.univ_nonempty
    nlinarith
  · intro hlt
    let d (i : Fin (n + 1)) : ℝ := 1 / (α i * p i ^ 2)
    have hd_pos : ∀ i : Fin (n + 1), 0 < d i := fun i =>
      div_pos one_pos (mul_pos (hα i) (sq_pos_of_pos (hp_pos i)))
    refine ⟨d, hd_pos, Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_lyapunov (cyclicMatrix α β) d, fun x hx => ?_⟩⟩
    let y (i : Fin (n + 1)) : ℝ := x i / p i
    have hx_eq : x = fun i => p i * y i := by
      funext i
      dsimp [y]
      field_simp [(hp_pos i).ne']
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      rw [hx_eq, hy0]
      ext i
      simp
    have hy_sq_pos : 0 < ∑ j : Fin (n + 1), y j ^ 2 := by
      have ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hy_ne (funext hall)
      exact Finset.sum_pos' (fun j _ => sq_nonneg (y j))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have he_one : ∀ i : Fin (n + 1), d i * α i * p i ^ 2 = 1 := fun i => by
      dsimp [d]
      field_simp [(hα i).ne', (hp_pos i).ne']
    rw [star_trivial]
    conv_rhs => rw [hx_eq]
    rw [hQ_rescale d y]
    simp_rw [he_one, one_mul, mul_one]
    rw [Finset.sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    have hbound := antiperiodic_shift_bound y
    simp_rw [← mul_assoc]
    nlinarith

end WantedExt.Biology.Biophysics.SecantCriterionWanted
