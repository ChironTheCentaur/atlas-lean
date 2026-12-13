/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic form of the almost Mathieu operator

For the bilateral forward shift `S` and backward shift `B` on `ℓ²(ℤ, ℂ)`, this file proves that
`B` and `S` are mutually adjoint, factors the discrete Dirichlet operator as
`2 - B - S = (B - 1)† (B - 1)` (and its signless twin `2 + B + S = (B + 1)† (B + 1)`), and
derives the quadratic-form identity

`Re ⟪H_{α, λ, θ} u, u⟫ = 2 ‖u‖² - ‖(B - 1) u‖² + ∑ₙ V_{α, λ, θ}(n) |u(n)|²`

for the almost Mathieu operator `H_{α, λ, θ} = B + S + V_{α, λ, θ}`.

## Main results

* `inner_bilateralBackwardCLM_eq_bilateralShiftCLM`, `adjoint_bilateralBackwardCLM`,
  `adjoint_bilateralShiftCLM` : `B† = S` and `S† = B` on `ℓ²(ℤ, ℂ)`.
* `discreteDirichlet_factorization`, `discreteAntiDirichlet_factorization` :
  `(S ∓ 1) (B ∓ 1) = 2 ∓ B ∓ S`.
* `inner_discreteNegLaplacian_eq_norm_sq`, `inner_discreteSignlessLaplacian_eq_norm_sq` :
  `⟪(2 ∓ B ∓ S) u, u⟫ = ‖(B ∓ 1) u‖²`.
* `re_inner_freeLaplacian_bounds` : `-2 ‖u‖² ≤ Re ⟪(B + S) u, u⟫ ≤ 2 ‖u‖²`.
* `inner_diagMulCLM_eq_tsum` : the diagonal quadratic form `⟪V u, u⟫ = ∑ₙ v(n) |u(n)|²`.
* `re_inner_almostMathieuCLM_eq` : the energy identity for `H_{α, λ, θ}`.
* `re_inner_almostMathieuCLM_bounds` : if `a ≤ V ≤ b` pointwise, then
  `(a - 2) ‖u‖² ≤ Re ⟪H u, u⟫ ≤ (b + 2) ‖u‖²`.
* `eigenvalue_bounds_of_potential_bounds` : every `ℓ²` eigenvalue `E` of `H_{α, λ, θ}` lies in
  `[a - 2, b + 2]`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

section ShiftAdjoints

/-- The backward shift `B` is the formal adjoint of the forward shift `S`:
`⟪B u, v⟫ = ⟪u, S v⟫`. -/
theorem inner_bilateralBackwardCLM_eq_bilateralShiftCLM (u v : EllTwo) :
    ⟪(bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) u, v⟫_ℂ =
      ⟪u, (bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun n => ⟪(u : ℤ → ℂ) n, ((bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) v : ℤ → ℂ) n⟫_ℂ)]
  refine tsum_congr fun n => ?_
  simp only [bilateralBackwardCLM_apply, bilateralBackwardFun_apply, bilateralShiftCLM_apply,
    bilateralShiftFun_apply, Equiv.coe_addRight, add_sub_cancel_right]

/-- `B† = S` on `ℓ²(ℤ, ℂ)`. -/
theorem adjoint_bilateralBackwardCLM :
    ContinuousLinearMap.adjoint (bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) =
      bilateralShiftCLM := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  rw [← inner_conj_symm, ← inner_bilateralBackwardCLM_eq_bilateralShiftCLM, inner_conj_symm]

/-- `S† = B` on `ℓ²(ℤ, ℂ)`. -/
theorem adjoint_bilateralShiftCLM :
    ContinuousLinearMap.adjoint (bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) =
      bilateralBackwardCLM := by
  rw [← adjoint_bilateralBackwardCLM, ContinuousLinearMap.adjoint_adjoint]

end ShiftAdjoints

section DiscreteDirichlet

private theorem two_smul_one : (2 : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) = 1 + 1 :=
  two_smul ℂ (1 : EllTwo →L[ℂ] EllTwo)

private theorem re_inner_self_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : Complex.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- **Discrete Dirichlet factorization.** `(S - 1) (B - 1) = 2 - B - S`. -/
theorem discreteDirichlet_factorization :
    ((bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) - 1) * (bilateralBackwardCLM - 1) =
      (2 : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) - bilateralBackwardCLM - bilateralShiftCLM := by
  have h : (bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) * bilateralBackwardCLM = 1 :=
    bilateralShift_comp_bilateralBackward
  rw [sub_mul, mul_sub, mul_sub, h, mul_one, one_mul, mul_one, two_smul_one]
  abel

/-- **Signless discrete Dirichlet factorization.** `(S + 1) (B + 1) = 2 + B + S`. -/
theorem discreteAntiDirichlet_factorization :
    ((bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) + 1) * (bilateralBackwardCLM + 1) =
      (2 : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) + bilateralBackwardCLM + bilateralShiftCLM := by
  have h : (bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) * bilateralBackwardCLM = 1 :=
    bilateralShift_comp_bilateralBackward
  rw [add_mul, mul_add, mul_add, h, mul_one, one_mul, mul_one, two_smul_one]
  abel

/-- **Discrete Dirichlet energy.** `⟪(2 - B - S) u, u⟫ = ‖(B - 1) u‖²`. -/
theorem inner_discreteNegLaplacian_eq_norm_sq (u : EllTwo) :
    ⟪((2 : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) - bilateralBackwardCLM - bilateralShiftCLM :
        EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ =
      (‖((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) - 1) u‖ ^ 2 : ℂ) := by
  have hadj : ContinuousLinearMap.adjoint ((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) - 1) =
      bilateralShiftCLM - 1 := by
    rw [map_sub, adjoint_bilateralBackwardCLM, ContinuousLinearMap.adjoint_one]
  rw [← discreteDirichlet_factorization, ← hadj]
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (inner_self_eq_norm_sq_to_K _)

/-- **Signless discrete Dirichlet energy.** `⟪(2 + B + S) u, u⟫ = ‖(B + 1) u‖²`. -/
theorem inner_discreteSignlessLaplacian_eq_norm_sq (u : EllTwo) :
    ⟪((2 : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) + bilateralBackwardCLM + bilateralShiftCLM :
        EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ =
      (‖((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) + 1) u‖ ^ 2 : ℂ) := by
  have hadj : ContinuousLinearMap.adjoint ((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) + 1) =
      bilateralShiftCLM + 1 := by
    rw [map_add, adjoint_bilateralBackwardCLM, ContinuousLinearMap.adjoint_one]
  rw [← discreteAntiDirichlet_factorization, ← hadj]
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (inner_self_eq_norm_sq_to_K _)

private theorem re_inner_two_smul_one_apply (u : EllTwo) :
    Complex.re ⟪((2 : ℂ) • (1 : EllTwo →L[ℂ] EllTwo)) u, u⟫_ℂ = 2 * ‖u‖ ^ 2 := by
  have h1 : (1 : EllTwo →L[ℂ] EllTwo) u = u := rfl
  rw [two_smul_one, add_apply, h1, inner_add_left, Complex.add_re, re_inner_self_eq]
  ring

private theorem re_inner_two_sub_shifts_apply (u : EllTwo) :
    Complex.re ⟪((2 : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) - bilateralBackwardCLM -
        bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ =
      2 * ‖u‖ ^ 2 -
        Complex.re ⟪(bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ := by
  simp only [sub_apply, add_apply, inner_sub_left, inner_add_left, Complex.sub_re,
    Complex.add_re, re_inner_two_smul_one_apply]
  ring

private theorem re_inner_two_add_shifts_apply (u : EllTwo) :
    Complex.re ⟪((2 : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) + bilateralBackwardCLM +
        bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ =
      2 * ‖u‖ ^ 2 +
        Complex.re ⟪(bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ := by
  simp only [add_apply, inner_add_left, Complex.add_re, re_inner_two_smul_one_apply]
  ring

/-- The real part of the energy of the free part `B + S` of `H_{α, λ, θ}` equals
`2 ‖u‖² - ‖(B - 1) u‖²`. -/
theorem re_inner_freeLaplacian_eq (u : EllTwo) :
    Complex.re ⟪(bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ =
      2 * ‖u‖ ^ 2 - ‖((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) - 1) u‖ ^ 2 := by
  have h := re_inner_two_sub_shifts_apply u
  rw [inner_discreteNegLaplacian_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  linarith

/-- **Free Laplacian bounds.** `-2 ‖u‖² ≤ Re ⟪(B + S) u, u⟫ ≤ 2 ‖u‖²`. -/
theorem re_inner_freeLaplacian_bounds (u : EllTwo) :
    -2 * ‖u‖ ^ 2 ≤
        Complex.re ⟪(bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ ∧
      Complex.re ⟪(bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ ≤
        2 * ‖u‖ ^ 2 := by
  have h₁ := re_inner_freeLaplacian_eq u
  have h₂ := re_inner_two_add_shifts_apply u
  rw [inner_discreteSignlessLaplacian_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re] at h₂
  constructor
  · linarith [sq_nonneg ‖((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) + 1) u‖]
  · linarith [sq_nonneg ‖((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) - 1) u‖]

end DiscreteDirichlet

section QuadraticForm

private theorem inner_ofReal_mul_self (r : ℝ) (z : ℂ) :
    ⟪(r : ℂ) * z, z⟫_ℂ = (r : ℂ) * (‖z‖ ^ 2 : ℂ) := by
  rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj']

/-- **Diagonal quadratic form.** `⟪V u, u⟫ = ∑ₙ v(n) |u(n)|²`. -/
theorem inner_diagMulCLM_eq_tsum (v : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M)
    (u : EllTwo) :
    ⟪diagMulCLM v M hM hv u, u⟫_ℂ = ∑' n : ℤ, (v n : ℂ) * (‖u n‖ ^ 2 : ℂ) := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun n => inner_ofReal_mul_self (v n) (u n)

/-- The real diagonal quadratic form is an unconditionally summable series:
`∑ₙ v(n) |u(n)|²` has sum `Re ⟪V u, u⟫`. -/
theorem hasSum_re_inner_diagMulCLM (v : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M)
    (u : EllTwo) :
    HasSum (fun n : ℤ => v n * ‖u n‖ ^ 2) (Complex.re ⟪diagMulCLM v M hM hv u, u⟫_ℂ) := by
  convert Complex.hasSum_re (lp.hasSum_inner (diagMulCLM v M hM hv u) u) using 1
  funext n
  rw [diagMulCLM_apply, inner_ofReal_mul_self, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Parseval for `ℓ²(ℤ, ℂ)`: `∑ₙ |u(n)|²` has sum `‖u‖²`. -/
theorem hasSum_norm_sq_ellTwo (u : EllTwo) : HasSum (fun n : ℤ => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  convert Complex.hasSum_re (lp.hasSum_inner u u) using 1
  · funext n
    exact (re_inner_self_eq _).symm
  · exact (re_inner_self_eq _).symm

/-- **Energy identity for the almost Mathieu operator.**
`Re ⟪H u, u⟫ = 2 ‖u‖² - ‖(B - 1) u‖² + ∑ₙ V(n) |u(n)|²`. -/
theorem re_inner_almostMathieuCLM_eq (α coupling θ : ℝ) (u : EllTwo) :
    Complex.re ⟪almostMathieuCLM α coupling θ u, u⟫_ℂ =
      2 * ‖u‖ ^ 2 - ‖((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) - 1) u‖ ^ 2 +
        ∑' n : ℤ, almostMathieuPotential α coupling θ n * ‖u n‖ ^ 2 := by
  rw [almostMathieuCLM, add_apply, inner_add_left, Complex.add_re, re_inner_freeLaplacian_eq,
    almostMathieuPotentialCLM, (hasSum_re_inner_diagMulCLM _ _ _ _ u).tsum_eq]

/-- **Rayleigh-quotient bounds.** If the potential satisfies `a ≤ V ≤ b` pointwise, then
`(a - 2) ‖u‖² ≤ Re ⟪H u, u⟫ ≤ (b + 2) ‖u‖²`. -/
theorem re_inner_almostMathieuCLM_bounds (α coupling θ a b : ℝ)
    (ha : ∀ n, a ≤ almostMathieuPotential α coupling θ n)
    (hb : ∀ n, almostMathieuPotential α coupling θ n ≤ b) (u : EllTwo) :
    (a - 2) * ‖u‖ ^ 2 ≤ Complex.re ⟪almostMathieuCLM α coupling θ u, u⟫_ℂ ∧
      Complex.re ⟪almostMathieuCLM α coupling θ u, u⟫_ℂ ≤ (b + 2) * ‖u‖ ^ 2 := by
  have hV := hasSum_re_inner_diagMulCLM (almostMathieuPotential α coupling θ) (2 * |coupling|)
    (by positivity) (abs_almostMathieuPotential_le α coupling θ) u
  have hN := hasSum_norm_sq_ellTwo u
  have hlo : a * ‖u‖ ^ 2 ≤
      Complex.re ⟪almostMathieuPotentialCLM α coupling θ u, u⟫_ℂ :=
    hasSum_le (fun n => mul_le_mul_of_nonneg_right (ha n) (sq_nonneg _)) (hN.mul_left a) hV
  have hhi : Complex.re ⟪almostMathieuPotentialCLM α coupling θ u, u⟫_ℂ ≤ b * ‖u‖ ^ 2 :=
    hasSum_le (fun n => mul_le_mul_of_nonneg_right (hb n) (sq_nonneg _)) hV (hN.mul_left b)
  obtain ⟨hL₁, hL₂⟩ := re_inner_freeLaplacian_bounds u
  have hsplit : Complex.re ⟪almostMathieuCLM α coupling θ u, u⟫_ℂ =
      Complex.re ⟪(bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) u, u⟫_ℂ +
        Complex.re ⟪almostMathieuPotentialCLM α coupling θ u, u⟫_ℂ := by
    rw [almostMathieuCLM, add_apply, inner_add_left, Complex.add_re]
  constructor <;> linarith

/-- **Eigenvalue window.** If the almost Mathieu potential satisfies `a ≤ V ≤ b` pointwise, then
every `ℓ²` eigenvalue `E` of `H_{α, λ, θ}` satisfies `a - 2 ≤ E ≤ b + 2`. -/
theorem eigenvalue_bounds_of_potential_bounds {α coupling θ a b E : ℝ} {u : EllTwo} (hu : u ≠ 0)
    (ha : ∀ n, a ≤ almostMathieuPotential α coupling θ n)
    (hb : ∀ n, almostMathieuPotential α coupling θ n ≤ b)
    (heig : almostMathieuCLM α coupling θ u = (E : ℂ) • u) :
    a - 2 ≤ E ∧ E ≤ b + 2 := by
  have hE : Complex.re ⟪almostMathieuCLM α coupling θ u, u⟫_ℂ = E * ‖u‖ ^ 2 := by
    rw [heig, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, re_inner_self_eq]
  have hpos : 0 < ‖u‖ ^ 2 := by positivity
  obtain ⟨h₁, h₂⟩ := re_inner_almostMathieuCLM_bounds α coupling θ a b ha hb u
  rw [hE] at h₁ h₂
  exact ⟨le_of_mul_le_mul_right h₁ hpos, le_of_mul_le_mul_right h₂ hpos⟩

end QuadraticForm

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
