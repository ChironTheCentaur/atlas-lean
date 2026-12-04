/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRWardCasimir
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# The scalar Casimir Ward identity at every level (P39-C3b-2)

The named Prop `HRWardCompleteness0` of #106 is proved: at every `Δ > 1/2` the pinned
Hogervorst–Rychkov series (level-`n` Legendre rows = squared norms of the spin-`j` components of
the Ward ket `ψ_n(e₃)`) is a formal solution of the `d = 3` scalar Casimir equation, with
`levelSum 0 = 1`. No non-resonance or other hypothesis is used. This turns #109's four-level
recursion `wardCasimir_recursion` into `casEqn` on the rows.

## Main results

* `casEqn_eq_om_ekPoly` (the Dolan–Osborn factor, for any rows `a n m = om (W n) m`): the
  Casimir row `casEqn Δ 0 a (k + 1) m` equals `2 (ê_{m-1} - ê_{m+1})` where `ê` are the
  `e^{imθ}` coefficients of the polynomial `ekPoly Δ W k` in `t = cos θ`, i.e.
  `∑_m casEqn(k+1, m) u^m = 2 (u - u⁻¹) E_k(cos θ)`.
* `wardKet_eq_sum`: on the unit sphere `ψ_n(x) = ∑_j γ_{n,j} y^{n-j} Z_j(x, y)` with zonal
  harmonics `Z_j` (`zon`) and coefficients `wardGam` that do not depend on `x`.
* `wW_eq_sum`, `wL_eq_sum`, `wM_eq_sum`: the level function `W_n(x) = ⟨ψ_n(e₃)|ψ_n(x)⟩`, its
  angular Laplacian and its angular momentum are `∑_j B_{n,j}` times `P_j(x₃)`,
  `(n(n+1) - j(j+1)) P_j(x₃)` and `(e₃_α x_β - e₃_β x_α) P_j'(x₃)` (addition theorem via the
  Fischer reproducing property `ff_zon`), with `B_{n,j} = wardB Δ n j` the sector norms.
* `ekPoly_eval_eq_zero`, `ekPoly_eq_zero`: #109's recursion at `x = (sin θ, 0, cos θ)` is
  `E_k(cos θ) = 0`, hence `E_k = 0` as a polynomial.
* `hrWardBlock`, `hrWardCompleteness0`: the Prop itself. Corollaries
  `hrVermaCompleteness_zero`, `radialGegenbauerPositivity_zero`, and the `Λ = 7` headline
  `bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spinning_inputs` with the scalar input
  discharged (inputs left: spins `ℓ ≥ 2`).

## Method

`om f m` is the coefficient of `e^{imθ}` in `f(cos θ)` (a Laurent polynomial in `u = e^{iθ}`);
`om_legP` identifies the Legendre rows `legCoeff`. Sector components come from closure of
"zonal of level `n`" (`IsZonal`) under `s·`, `y²·` and sums; distinct sectors are
`qf`-orthogonal (#102) and the diagonal is `qf_diag` times the Fischer pairing.
-/

@[expose] public section

open Set Filter Topology BigOperators Matrix

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. The Fourier functional on `ℝ[t]` and the Legendre rows -/

section Fourier

open Polynomial LaurentPolynomial

def cosL : LaurentPolynomial ℝ := LaurentPolynomial.C (1 / 2) * (T 1 + T (-1))
def phiL : ℝ[X] →ₐ[ℝ] LaurentPolynomial ℝ := Polynomial.aeval cosL
def om (f : ℝ[X]) (m : ℤ) : ℝ := (phiL f).coeff m

theorem coeff_T_mul (n m : ℤ) (f : LaurentPolynomial ℝ) :
    (T n * f).coeff m = f.coeff (m - n) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1; ring

theorem coeff_C_mul' (a : ℝ) (m : ℤ) (f : LaurentPolynomial ℝ) :
    (LaurentPolynomial.C a * f).coeff m = a * f.coeff m := by
  have : (LaurentPolynomial.C a : LaurentPolynomial ℝ) = AddMonoidAlgebra.single 0 a := rfl
  rw [this, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

theorem om_X_mul (f : ℝ[X]) (m : ℤ) : om (X * f) m = (om f (m - 1) + om f (m + 1)) / 2 := by
  have hX : phiL X = cosL := aeval_X _
  unfold om
  rw [map_mul, hX, cosL, mul_assoc, coeff_C_mul', add_mul]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_T_mul, coeff_T_mul, show m - -1 = m + 1 by ring]
  ring

theorem om_add (f g : ℝ[X]) (m : ℤ) : om (f + g) m = om f m + om g m := by
  simp [om, AddMonoidAlgebra.coeff_add]

theorem om_C_mul (a : ℝ) (f : ℝ[X]) (m : ℤ) : om (Polynomial.C a * f) m = a * om f m := by
  simp only [om, map_mul, phiL, aeval_C]
  exact coeff_C_mul' a m _

theorem om_C (a : ℝ) (m : ℤ) : om (Polynomial.C a) m = if m = 0 then a else 0 := by
  have := om_C_mul a 1 m
  rw [mul_one] at this
  rw [this]
  have h1 : phiL 1 = 1 := map_one _
  simp only [om, h1]
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, Ne.symm hm]

theorem om_zero (m : ℤ) : om 0 m = 0 := by simp [om]

theorem om_sub (f g : ℝ[X]) (m : ℤ) : om (f - g) m = om f m - om g m := by
  have := om_add (f - g) g m
  rw [sub_add_cancel] at this
  linarith

/-- **Derivative rule** `(u - u⁻¹) Φ(f') = 2 u∂_u Φ(f)`, coefficientwise. -/
theorem om_derivative (f : ℝ[X]) (m : ℤ) :
    om (derivative f) (m - 1) - om (derivative f) (m + 1) = 2 * m * om f m := by
  induction f using Polynomial.induction_on generalizing m with
  | C a =>
    simp only [derivative_C, om_zero, om_C]
    split_ifs with h <;> simp [h]
  | add p q hp hq =>
    simp only [derivative_add, om_add]
    linarith [hp m, hq m]
  | monomial n a ih =>
    have e : (Polynomial.C a * X ^ (n + 1) : ℝ[X]) = X * (Polynomial.C a * X ^ n) := by ring
    rw [e, derivative_mul, derivative_X, one_mul, om_add, om_add, om_X_mul, om_X_mul, om_X_mul]
    have h1 := ih (m - 1)
    have h2 := ih (m + 1)
    rw [show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring] at h1
    rw [show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring] at h2
    rw [show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring,
      show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring]
    push_cast at h1 h2 ⊢
    linear_combination h1 / 2 + h2 / 2

/-- Legendre polynomials by the three-term recurrence. -/
def legP : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | (j + 2) => Polynomial.C (1 / ((j : ℝ) + 2)) *
      (Polynomial.C (2 * (j : ℝ) + 3) * X * legP (j + 1) - Polynomial.C ((j : ℝ) + 1) * legP j)

theorem legP_rec (j : ℕ) : Polynomial.C ((j : ℝ) + 2) * legP (j + 2) =
    Polynomial.C (2 * (j : ℝ) + 3) * X * legP (j + 1) - Polynomial.C ((j : ℝ) + 1) * legP j := by
  rw [legP, ← mul_assoc, ← Polynomial.C_mul, mul_one_div_cancel (by positivity), Polynomial.C_1,
    one_mul]

theorem legAlpha_succ (k : ℕ) : legAlpha (k + 1) * (2 * k + 2) = legAlpha k * (2 * k + 1) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  unfold legAlpha
  have h' : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * k + 1) * ((2 * k).choose k : ℝ) := by exact_mod_cast h
  rw [pow_succ]
  field_simp
  linear_combination 2 * h'

theorem legAlpha_zero : legAlpha 0 = 1 := by simp [legAlpha]

/-- `α_p α_q` for integer `p, q` (zero if either is negative). -/
def lq (p q : ℤ) : ℝ := if 0 ≤ p ∧ 0 ≤ q then legAlpha p.toNat * legAlpha q.toNat else 0

theorem legCoeff_eq_lq (j : ℕ) (m : ℤ) : legCoeff j m =
    if Even ((j : ℤ) + m) then lq (((j : ℤ) + m) / 2) (((j : ℤ) - m) / 2) else 0 := by
  unfold legCoeff lq
  split_ifs with h1 h2 h3 h3 h2 <;> first | rfl | (simp only [abs_le, Int.even_iff] at *; omega)

/-- The recurrence on `α_p α_q`, with `p + q = j + 2`. -/
theorem lq_rec (p q : ℤ) (hpq : 2 ≤ p + q) :
    ((p + q : ℤ) : ℝ) * lq p q = (2 * ((p + q : ℤ) : ℝ) - 1) / 2 * (lq (p - 1) q + lq p (q - 1)) -
      (((p + q : ℤ) : ℝ) - 1) * lq (p - 1) (q - 1) := by
  unfold lq
  rcases lt_or_ge p 0 with hp | hp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; ring
  rcases lt_or_ge q 0 with hq | hq
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; ring
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = P := ⟨p.toNat, by omega⟩
  obtain ⟨Q, rfl⟩ : ∃ Q : ℕ, q = Q := ⟨q.toNat, by omega⟩
  rcases Nat.eq_zero_or_pos P with h0 | hP
  · subst h0
    obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
    simp only [Int.toNat_natCast, show ((Q' + 1 : ℕ) : ℤ) - 1 = (Q' : ℤ) by push_cast; ring,
      Nat.cast_zero, Int.toNat_zero, legAlpha_zero]
    have := legAlpha_succ Q'
    push_cast
    linear_combination this / 2
  rcases Nat.eq_zero_or_pos Q with h0 | hQ
  · subst h0
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp only [Int.toNat_natCast, show ((P' + 1 : ℕ) : ℤ) - 1 = (P' : ℤ) by push_cast; ring,
      Nat.cast_zero, Int.toNat_zero, legAlpha_zero]
    have := legAlpha_succ P'
    push_cast
    linear_combination this / 2
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]
  simp only [Int.toNat_natCast, show ((P' + 1 : ℕ) : ℤ) - 1 = (P' : ℤ) by push_cast; ring,
    show ((Q' + 1 : ℕ) : ℤ) - 1 = (Q' : ℤ) by push_cast; ring]
  have hp : legAlpha (P' + 1) = legAlpha P' * (2 * P' + 1) / (2 * P' + 2) := by
    rw [eq_div_iff (by positivity)]; exact legAlpha_succ P'
  have hq : legAlpha (Q' + 1) = legAlpha Q' * (2 * Q' + 1) / (2 * Q' + 2) := by
    rw [eq_div_iff (by positivity)]; exact legAlpha_succ Q'
  rw [hp, hq]
  push_cast
  field_simp
  ring

/-- **Three-term recurrence of the Legendre rows.** -/
theorem legCoeff_rec (j : ℕ) (m : ℤ) :
    ((j : ℝ) + 2) * legCoeff (j + 2) m =
      (2 * (j : ℝ) + 3) / 2 * (legCoeff (j + 1) (m - 1) + legCoeff (j + 1) (m + 1)) -
        ((j : ℝ) + 1) * legCoeff j m := by
  simp only [legCoeff_eq_lq]
  by_cases he : Even ((j : ℤ) + m)
  · obtain ⟨r, hr⟩ := he
    rw [ite_eq_left ⟨r + 1, by push_cast; omega⟩, ite_eq_left ⟨r, by push_cast; omega⟩,
      ite_eq_left ⟨r + 1, by push_cast; omega⟩, ite_eq_left ⟨r, by omega⟩]
    have := lq_rec (r + 1) ((j : ℤ) + 1 - r) (by omega)
    push_cast at this ⊢
    rw [show ((j : ℤ) + 2 + m) / 2 = r + 1 by omega, show ((j : ℤ) + 2 - m) / 2 = j + 1
        - r by omega,
      show ((j : ℤ) + 1 + (m - 1)) / 2 = r by omega,
      show ((j : ℤ) + 1 - (m - 1)) / 2 = j + 1 - r by omega,
      show ((j : ℤ) + 1 + (m + 1)) / 2 = r + 1 by omega,
      show ((j : ℤ) + 1 - (m + 1)) / 2 = j - r by omega,
      show ((j : ℤ) + m) / 2 = r by omega, show ((j : ℤ) - m) / 2 = j - r by omega]
    rw [show r + 1 - 1 = r by ring, show (j : ℤ) + 1 - r - 1 = j - r by ring] at this
    linear_combination this
  · have o : ∀ c : ℤ, ¬ Even ((j : ℤ) + m + 2 * c) := fun c h => he (by
      obtain ⟨r, hr⟩ := h; exact ⟨r - c, by omega⟩)
    rw [ite_eq_right (by simpa [add_comm, add_left_comm, add_assoc] using o 1),
      ite_eq_right (by simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using o 0),
      ite_eq_right (by simpa [add_comm, add_left_comm, add_assoc] using o 1), ite_eq_right he]
    ring


theorem legCoeff_zero (m : ℤ) : legCoeff 0 m = if m = 0 then 1 else 0 := by
  rw [legCoeff_eq_lq]
  by_cases hm : m = 0
  · subst hm; simp [lq, legAlpha_zero]
  · rw [ite_eq_right hm]
    split_ifs with h
    · unfold lq
      rw [Int.even_iff] at h
      split_ifs with h3
      · exfalso; push_cast at h h3; omega
      · rfl
    · rfl

theorem legAlpha_one : legAlpha 1 = 1 / 2 := by norm_num [legAlpha]

theorem legCoeff_one (m : ℤ) :
    legCoeff 1 m = ((if m - 1 = 0 then 1 else 0) + (if m + 1 = 0 then 1 else 0)) / 2 := by
  rw [legCoeff_eq_lq]
  by_cases h1 : m = 1
  · subst h1; norm_num [lq, legAlpha_zero, legAlpha_one]
  by_cases h2 : m = -1
  · subst h2; norm_num [lq, legAlpha_zero, legAlpha_one]
  simp only [show m - 1 ≠ 0 by omega, show m + 1 ≠ 0 by omega, ite_false, add_zero, zero_div]
  split_ifs with h
  · unfold lq
    rw [Int.even_iff] at h
    split_ifs with h3
    · exfalso; push_cast at h h3; omega
    · ring
  · ring

theorem om_one (m : ℤ) : om 1 m = if m = 0 then 1 else 0 := by
  rw [← Polynomial.C_1, om_C]

/-- **Fourier coefficients of the Legendre polynomials**: `P_j(cos θ)
    = ∑_m legCoeff j m e^{imθ}`. -/
theorem om_legP : ∀ (j : ℕ) (m : ℤ), om (legP j) m = legCoeff j m
  | 0, m => by rw [legP, legCoeff_zero, om_one]
  | 1, m => by
    rw [legP, show (X : ℝ[X]) = X * 1 by ring, om_X_mul, legCoeff_one, om_one, om_one]
  | (j + 2), m => by
    have h := congrArg (fun f => om f m) (legP_rec j)
    simp only [om_C_mul, om_sub, mul_assoc, om_X_mul, om_legP (j + 1), om_legP j] at h
    have hr := legCoeff_rec j m
    have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hj
    rw [h, hr]; ring


theorem legP_zero : legP 0 = 1 := rfl
theorem legP_one : legP 1 = X := rfl

/-- `P'_{j+1} - t P'_j = (j+1) P_j` and `t P'_{j+1} - P'_j = (j+1) P_{j+1}`. -/
theorem legP_deriv_pair : ∀ j : ℕ,
    derivative (legP (j + 1)) - X * derivative (legP j) = Polynomial.C ((j : ℝ) + 1) * legP j ∧
    X * derivative (legP (j + 1)) - derivative (legP j) =
      Polynomial.C ((j : ℝ) + 1) * legP (j + 1)
  | 0 => by simp [legP_zero, legP_one]
  | (j + 1) => by
    obtain ⟨hB, hC⟩ := legP_deriv_pair j
    have hr := congrArg derivative (legP_rec j)
    simp only [derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one,
      derivative_sub] at hr
    have hj : (Polynomial.C ((j : ℝ) + 2) : ℝ[X]) ≠ 0 := by
      rw [Ne, Polynomial.C_eq_zero]; positivity
    have hB' : derivative (legP (j + 2)) - X * derivative (legP (j + 1)) =
        Polynomial.C (((j + 1 : ℕ) : ℝ) + 1) * legP (j + 1) := by
      apply mul_left_cancel₀ hj
      have e : Polynomial.C ((j : ℝ) + 2) * (Polynomial.C (((j + 1 : ℕ) : ℝ) + 1) * legP (j + 1)) =
          Polynomial.C (2 * (j : ℝ) + 3) * legP (j + 1) +
            Polynomial.C ((j : ℝ) + 1) * (Polynomial.C ((j : ℝ) + 1) * legP (j + 1)) := by
        simp only [← mul_assoc, ← Polynomial.C_mul, ← add_mul, ← Polynomial.C_add]
        congr 2; push_cast; ring
      rw [e, ← hC]
      simp only [map_add, map_mul, map_natCast, map_ofNat, map_one] at hr ⊢
      linear_combination hr
    refine ⟨hB', ?_⟩
    have hA : (1 - X ^ 2) * derivative (legP (j + 1)) =
        Polynomial.C ((j : ℝ) + 1) * (legP j - X * legP (j + 1)) := by
      linear_combination hB - X * hC
    have hrec := legP_rec j
    apply mul_left_cancel₀ hj
    have e2 : Polynomial.C ((j : ℝ) + 2) * (Polynomial.C (((j + 1 : ℕ) : ℝ) + 1) * legP (j + 2)) =
        Polynomial.C (((j + 1 : ℕ) : ℝ) + 1) * (Polynomial.C ((j : ℝ) + 2) * legP (j + 2))
            := by ring
    rw [e2, hrec]
    have e3 : Polynomial.C (((j + 1 : ℕ) : ℝ) + 1) = Polynomial.C ((j : ℝ) + 2) := by
      congr 1; push_cast; ring
    rw [e3]
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
      at hB' hA ⊢
    linear_combination (↑j + 2) * X * hB' - (↑j + 2) * hA

theorem legP_A (j : ℕ) : (1 - X ^ 2) * derivative (legP (j + 1)) =
    Polynomial.C ((j : ℝ) + 1) * (legP j - X * legP (j + 1)) := by
  obtain ⟨hB, hC⟩ := legP_deriv_pair j
  linear_combination hB - X * hC

/-- **Legendre's equation** `((1 - t²) P_j')' = -j(j+1) P_j`. -/
theorem legP_ode (j : ℕ) : derivative ((1 - X ^ 2) * derivative (legP j)) =
    -Polynomial.C ((j : ℝ) * (j + 1)) * legP j := by
  cases j with
  | zero => simp [legP_zero]
  | succ j =>
    rw [legP_A]
    obtain ⟨-, hC⟩ := legP_deriv_pair j
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_X,
      one_mul]
    simp only [map_add, map_mul, map_natCast, map_one, Nat.cast_add, Nat.cast_one] at hC ⊢
    linear_combination (-(↑j + 1 : ℝ[X])) * hC

theorem legP_eval_one : ∀ j : ℕ, (legP j).eval 1 = 1
  | 0 => by simp [legP_zero]
  | 1 => by simp [legP_one]
  | (j + 2) => by
    have h := congrArg (Polynomial.eval 1) (legP_rec j)
    simp only [eval_mul, eval_C, eval_sub, eval_X, legP_eval_one (j + 1), legP_eval_one j] at h
    have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hj
    rw [h]; ring


/-! ### The Dolan–Osborn factor: `casEqn` from the `t`-recursion -/

/-- `(1 - t²) W_n'`. -/
def PP (Wz : ℤ → ℝ[X]) (n : ℤ) : ℝ[X] := (1 - X ^ 2) * derivative (Wz n)

/-- `((1 - t²) W_n')'` (`= -L² W_n` on `cos θ`). -/
def QQ (Wz : ℤ → ℝ[X]) (n : ℤ) : ℝ[X] := derivative (PP Wz n)

/-- The radial Casimir Ward recursion on the plane, as a polynomial in `t = cos θ`. -/
def ekPoly (Δ : ℝ) (Wz : ℤ → ℝ[X]) (k : ℤ) : ℝ[X] :=
  (Polynomial.C ((k : ℝ) * (2 * Δ + k - 3)) * Wz k - QQ Wz k) -
  (Polynomial.C 4 * (X * (X * (Polynomial.C (2 * Δ * (k - 1) + (k - 2) * (k - 3)) * Wz (k - 2) -
      QQ Wz (k - 2)))) -
    (Polynomial.C (2 * Δ * (k - 1) + (k - 2) * (k - 3)) * Wz (k - 2) - QQ Wz (k - 2))) +
  Polynomial.C 8 * (X * PP Wz (k - 2)) +
  (Polynomial.C 4 * (X * (X * (Polynomial.C (2 * Δ * (k - 2) + (k - 3) * (k - 4)) * Wz (k - 4) -
      QQ Wz (k - 4)))) -
    (Polynomial.C (2 * Δ * (k - 2) + (k - 3) * (k - 4)) * Wz (k - 4) - QQ Wz (k - 4))) -
  Polynomial.C 8 * (X * PP Wz (k - 4)) -
  (Polynomial.C (((k : ℝ) - 3) * (2 * Δ + k - 6)) * Wz (k - 6) - QQ Wz (k - 6))

theorem om_PP (Wz : ℤ → ℝ[X]) (n m : ℤ) :
    om (PP Wz n) m = (((m : ℝ) + 1) * om (Wz n) (m + 1) - ((m : ℝ) - 1) * om (Wz n) (m - 1)) / 2
        := by
  have h1 := om_derivative (Wz n) (m + 1)
  have h2 := om_derivative (Wz n) (m - 1)
  have e : PP Wz n = derivative (Wz n) - X * (X * derivative (Wz n)) := by unfold PP; ring
  rw [e, om_sub, om_X_mul, om_X_mul, om_X_mul]
  rw [show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring] at h1
  rw [show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring] at h2
  rw [show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring, show m + 1 - 1 = m by ring,
    show m + 1 + 1 = m + 2 by ring]
  push_cast at h1 h2
  linear_combination (h1 - h2) / 4

theorem om_QQ (Wz : ℤ → ℝ[X]) (n m : ℤ) :
    om (QQ Wz n) (m - 1) - om (QQ Wz n) (m + 1) =
      (m : ℝ) * (((m : ℝ) + 1) * om (Wz n) (m + 1) - ((m : ℝ) - 1) * om (Wz n) (m - 1)) := by
  rw [QQ, om_derivative, om_PP]; ring

/-- **The Dolan–Osborn factor, machine-checked.** For any sequence of polynomials `W_n(t)` with
Fourier rows `a n m = om (W_n) m`, the `d = 3` Casimir equation `casEqn (k + 1) m` of the rows is
`2 (u - u⁻¹)` times the plane recursion `ekPoly k`, coefficientwise:
`casEqn (k+1) m = 2 (om E_k (m - 1) - om E_k (m + 1))`. -/
theorem casEqn_eq_om_ekPoly (Δ : ℝ) (Wz : ℤ → ℝ[X]) (k m : ℤ) :
    casEqn Δ 0 (fun n m => om (Wz n) m) (k + 1) m =
      2 * (om (ekPoly Δ Wz k) (m - 1) - om (ekPoly Δ Wz k) (m + 1)) := by
  simp only [ekPoly, om_add, om_sub, om_C_mul, om_X_mul, om_PP]
  unfold casEqn casTerm casimir3d
  have hq := om_QQ Wz
  push_cast
  linear_combination (norm := (push_cast; ring_nf)) 2 * hq k m - 2 * hq (k - 2) (m - 2) - 2
      * hq (k - 2) m -
    2 * hq (k - 2) (m + 2) + 2 * hq (k - 4) (m - 2) + 2 * hq (k - 4) m + 2 * hq (k - 4) (m + 2) -
    2 * hq (k - 6) m

end Fourier

/-! ## B. Zonal harmonics in the polynomial model -/

namespace VermaPoly

open MvPolynomial

variable (x : Fin 3 → ℝ)

/-- The zonal harmonic `Z_j(x, y) = |x|^j |y|^j P_j(x·y / (|x||y|))` as a polynomial in `y`,
by the Legendre recurrence. -/
def zon : ℕ → V
  | 0 => 1
  | 1 => sx x
  | (j + 2) => C (1 / ((j : ℝ) + 2)) *
      (C (2 * (j : ℝ) + 3) * sx x * zon (j + 1) - C (((j : ℝ) + 1) * xx x) * x2 * zon j)

theorem zon_zero : zon x 0 = 1 := rfl
theorem zon_one : zon x 1 = sx x := rfl

theorem zon_rec (j : ℕ) : C ((j : ℝ) + 2) * zon x (j + 2) =
    C (2 * (j : ℝ) + 3) * sx x * zon x (j + 1) - C (((j : ℝ) + 1) * xx x) * x2 * zon x j := by
  rw [zon, ← mul_assoc, ← C_mul, mul_one_div_cancel (by positivity), C_1, one_mul]

/-- The recurrence in the form `(j+1) Z_{j+1} = (2j+1) s Z_j - j |x|² y² Z_{j-1}` (all `j`). -/
theorem zon_rec' (j : ℕ) : C ((j : ℝ) + 1) * zon x (j + 1) =
    C (2 * (j : ℝ) + 1) * sx x * zon x j - C ((j : ℝ) * xx x) * x2 * zon x (j - 1) := by
  cases j with
  | zero => simp [zon_zero, zon_one]
  | succ j =>
    have h := zon_rec x j
    simp only [Nat.add_sub_cancel]
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
      at h ⊢
    linear_combination h

theorem isHomogeneous_zon : ∀ j, (zon x j).IsHomogeneous j
  | 0 => isHomogeneous_one _ _
  | 1 => isHomogeneous_sx x
  | (j + 2) => by
    rw [zon, mul_assoc (C _) (sx x), mul_assoc (C _) x2]
    have h1 := ((isHomogeneous_sx x).mul (isHomogeneous_zon (j + 1))).C_mul (2 * (j : ℝ) + 3)
    have h2 := (isHomogeneous_x2.mul (isHomogeneous_zon j)).C_mul (((j : ℝ) + 1) * xx x)
    rw [show 1 + (j + 1) = j + 2 by ring] at h1
    rw [show 2 + j = j + 2 by ring] at h2
    exact (h1.sub h2).C_mul _

/-- The directional derivative `x·∂_y`. -/
def dirx (f : V) : V := ∑ μ : Fin 3, C (x μ) * pderiv μ f

theorem dirx_add (f g : V) : dirx x (f + g) = dirx x f + dirx x g := by
  simp [dirx, mul_add, Finset.sum_add_distrib]

theorem dirx_mul (f g : V) : dirx x (f * g) = dirx x f * g + f * dirx x g := by
  simp only [dirx, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dirx_sub (f g : V) : dirx x (f - g) = dirx x f - dirx x g := by
  simp [dirx, mul_sub, Finset.sum_sub_distrib]

theorem dirx_C (c : ℝ) : dirx x (C c) = 0 := by simp [dirx]

theorem dirx_sx : dirx x (sx x) = C (xx x) := by
  simp only [dirx, pderiv_sx, ← C_mul, ← map_sum, xx, sq]

theorem dirx_x2 : dirx x x2 = C 2 * sx x := by
  simp only [dirx, pderiv_x2, sx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lap_sx_mul (f : V) : lap (sx x * f) = sx x * lap f + C 2 * dirx x f := by
  simp only [lap_apply, dirx, Derivation.leibniz, smul_eq_mul, pderiv_sx, map_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [pderiv_C, mul_zero, zero_add]
  rw [show (C 2 : V) = 2 from map_ofNat C 2]; ring

/-- `Z_j` is harmonic and `x·∂ Z_{j+1} = (j+1)|x|² Z_j`. -/
theorem zon_harm : ∀ j : ℕ, lap (zon x j) = 0 ∧ lap (zon x (j + 1)) = 0 ∧
    dirx x (zon x j) = C ((j : ℝ) * xx x) * zon x (j - 1) ∧
    dirx x (zon x (j + 1)) = C (((j : ℝ) + 1) * xx x) * zon x j
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [zon_zero, lap_apply]
    · simp [zon_one, lap_apply, pderiv_sx]
    · simp [zon_zero, dirx]
    · simp [zon_zero, zon_one, dirx_sx]
  | (j + 1) => by
    obtain ⟨h0, h1, d0, d1⟩ := zon_harm j
    have hj : (C ((j : ℝ) + 2) : V) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
    have he : eul (zon x j) = C (j : ℝ) * zon x j := eul_of_isHomogeneous (isHomogeneous_zon x j)
    have hr' := zon_rec' x j
    refine ⟨h1, ?_, by simpa using d1, ?_⟩
    · apply mul_left_cancel₀ hj
      rw [mul_zero, show j + 1 + 1 = j + 2 by ring, ← lap_C_mul, zon_rec, map_sub,
        mul_assoc, mul_assoc, lap_C_mul, lap_C_mul, lap_sx_mul, lap_x2_mul, h0, h1, he, d1]
      simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
      ring
    · apply mul_left_cancel₀ hj
      rw [show j + 1 + 1 = j + 2 by ring]
      have e : dirx x (C ((j : ℝ) + 2) * zon x (j + 2)) = C ((j : ℝ) + 2) * dirx x (zon x (j + 2))
          := by
        rw [dirx_mul, dirx_C, zero_mul, zero_add]
      rw [← e, zon_rec]
      simp only [dirx_sub, dirx_mul, dirx_C, dirx_sx, dirx_x2, d0, d1, zero_mul, zero_add]
      simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
        at hr' ⊢
      linear_combination (-(C (xx x)) * ((j : V) + 1)) * hr'

/-- Leading coefficient of `Z_j` in `s = x·y`. -/
def lc : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | (j + 2) => (2 * (j : ℝ) + 3) / ((j : ℝ) + 2) * lc (j + 1)

/-- `Z_j = lc_j s^j + y² R`. -/
theorem zon_lead : ∀ j : ℕ, ∃ R : V, zon x j = C (lc j) * sx x ^ j + x2 * R
  | 0 => ⟨0, by simp [zon_zero, lc]⟩
  | 1 => ⟨0, by simp [zon_one, lc]⟩
  | (j + 2) => by
    obtain ⟨R1, h1⟩ := zon_lead (j + 1)
    obtain ⟨R0, h0⟩ := zon_lead j
    refine ⟨C (1 / ((j : ℝ) + 2)) * (C (2 * (j : ℝ) + 3) * sx x * R1 -
      C (((j : ℝ) + 1) * xx x) * zon x j), ?_⟩
    have e : (C ((2 * (j : ℝ) + 3) / ((j : ℝ) + 2) * lc (j + 1)) : V) =
        C (1 / ((j : ℝ) + 2)) * (C (2 * (j : ℝ) + 3) * C (lc (j + 1))) := by
      rw [← C_mul, ← C_mul]; congr 1; ring
    rw [zon, h1, lc, e]
    ring

theorem ff_sx_mul (p q : V) : ff (sx x * p) q = ff p (dirx x q) := by
  simp only [sx, Finset.sum_mul, map_sum, LinearMap.sum_apply, dirx, mul_assoc, ff_C_mul_left,
    ff_X_mul, ff_C_mul_right]

theorem isHomogeneous_dirx {g : V} {n : ℕ} (hg : g.IsHomogeneous n) :
    (dirx x g).IsHomogeneous (n - 1) :=
  IsHomogeneous.sum _ _ _ fun μ _ => (hg.pderiv (i := μ)).C_mul _

theorem eval_dirx {g : V} {n : ℕ} (hg : g.IsHomogeneous n) :
    eval x (dirx x g) = n * eval x g := by
  have h := congrArg (eval x) (eul_of_isHomogeneous hg)
  rw [eul_apply] at h
  simp only [map_sum, map_mul, eval_X, eval_C] at h
  simp only [dirx, map_sum, map_mul, eval_C]
  exact h

/-- `⟨(x·y)^n, g⟩_F = n! g(x)` for `g` homogeneous of degree `n`. -/
theorem ff_sx_pow : ∀ (n : ℕ) {g : V}, g.IsHomogeneous n →
    ff (sx x ^ n) g = (n.factorial : ℝ) * eval x g
  | 0, g, hg => by
    rw [pow_zero, ← C_1, ff_C, eq_C_of_isHomogeneous_zero hg]
    simp
  | (n + 1), g, hg => by
    rw [pow_succ', ff_sx_mul, ff_sx_pow n (by simpa using isHomogeneous_dirx x hg),
      eval_dirx x hg, Nat.factorial_succ]
    push_cast; ring

/-- **Reproducing property of the zonal harmonic** for the Fischer pairing:
`⟨Z_j(x', ·), g⟩_F = lc_j j! g(x')` for harmonic `g` of degree `j`. -/
theorem ff_zon {j : ℕ} {g : V} (hg : g.IsHomogeneous j) (hL : lap g = 0) :
    ff (zon x j) g = lc j * (j.factorial : ℝ) * eval x g := by
  obtain ⟨R, hR⟩ := zon_lead x j
  rw [hR, map_add, LinearMap.add_apply, ff_C_mul_left, ff_sx_pow x j hg, ff_symm (x2 * R),
    ff_x2_mul_right, hL, map_zero, LinearMap.zero_apply, add_zero]
  ring

theorem eval_e3_sx : eval e3 (sx x) = x 2 := by
  simp [sx, e3, Fin.sum_univ_three]

theorem eval_e3_x2 : eval e3 (x2 : V) = 1 := by
  simp [x2, e3, Fin.sum_univ_three]

theorem eval_e3_X {μ : Fin 3} (hμ : μ ≠ 2) : eval e3 (X μ : V) = 0 := by
  fin_cases μ <;> simp_all [e3]

/-- On the unit sphere, `Z_j(x, e₃) = P_j(x₃)`. -/
theorem zon_eval_e3 (hx : xx x = 1) : ∀ j : ℕ, eval e3 (zon x j) = (legP j).eval (x 2)
  | 0 => by simp [zon_zero, legP_zero]
  | 1 => by simp [zon_one, legP_one, eval_e3_sx]
  | (j + 2) => by
    have h := congrArg (eval e3) (zon_rec x j)
    have hp := congrArg (Polynomial.eval (x 2)) (legP_rec j)
    simp only [map_mul, map_sub, eval_C, eval_e3_sx, eval_e3_x2, hx, zon_eval_e3 hx (j + 1),
      zon_eval_e3 hx j] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X] at hp
    have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hj
    rw [h, hp]; ring

/-- On the unit sphere, `∂_μ Z_j(x, ·)` at `e₃` is `x_μ P_j'(x₃)` (`μ ≠ 3`). -/
theorem zon_pderiv_e3 (hx : xx x = 1) {μ : Fin 3} (hμ : μ ≠ 2) : ∀ j : ℕ,
    eval e3 (pderiv μ (zon x j)) = x μ * (Polynomial.derivative (legP j)).eval (x 2)
  | 0 => by simp [zon_zero, legP_zero]
  | 1 => by simp [zon_one, legP_one, pderiv_sx]
  | (j + 2) => by
    have h := congrArg (fun f => eval e3 (pderiv μ f)) (zon_rec x j)
    have hp := congrArg (fun f => Polynomial.eval (x 2) (Polynomial.derivative f)) (legP_rec j)
    simp only [Derivation.leibniz, map_sub, map_add, smul_eq_mul, pderiv_C, pderiv_sx,
      pderiv_x2, map_mul, eval_C, eval_e3_sx, eval_e3_x2, eval_e3_X hμ, hx, mul_zero,
      add_zero, zon_eval_e3 x hx, zon_pderiv_e3 hx hμ (j + 1),
      zon_pderiv_e3 hx hμ j] at h
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_sub, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, zero_mul,
      zero_add, mul_one] at hp
    have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hj
    linear_combination h - x μ * hp

/-! ## C. The Ward ket in zonal sectors -/

/-- `f` is, on the unit sphere, a fixed combination of the zonal sectors of level `n`:
`f x = ∑_j c_j y^{n-j} Z_j(x, y)` with coefficients `c_j` that do not depend on `x`. -/
def IsZonal (n : ℕ) (f : (Fin 3 → ℝ) → V) : Prop :=
  ∃ c : ℕ → ℝ, (∀ j, c j ≠ 0 → j ≤ n ∧ Even (n - j)) ∧
    ∀ x, xx x = 1 → f x = ∑ j ∈ Finset.range (n + 1), C (c j) * (x2 ^ ((n - j) / 2) * zon x j)

theorem IsZonal.congr {n : ℕ} {f g : (Fin 3 → ℝ) → V} (hf : IsZonal n f)
    (h : ∀ x, xx x = 1 → f x = g x) : IsZonal n g := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨c, hc, fun x hx => (h x hx).symm.trans (he x hx)⟩

theorem isZonal_one : IsZonal 0 (fun _ => 1) :=
  ⟨fun j => if j = 0 then 1 else 0, fun j h => by
    by_cases hj : j = 0
    · subst hj; exact ⟨le_rfl, ⟨0, rfl⟩⟩
    · simp [hj] at h, fun x _ => by simp [zon_zero]⟩

theorem isZonal_zero (n : ℕ) : IsZonal n (fun _ => 0) :=
  ⟨fun _ => 0, fun _ h => absurd rfl h, fun _ _ => by simp⟩

theorem IsZonal.add {n : ℕ} {f g : (Fin 3 → ℝ) → V} (hf : IsZonal n f) (hg : IsZonal n g) :
    IsZonal n (fun x => f x + g x) := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, hde⟩ := hg
  refine ⟨fun j => c j + d j, fun j h => ?_, fun x hx => ?_⟩
  · by_cases h1 : c j = 0
    · exact hd j (by simpa [h1] using h)
    · exact hc j h1
  · dsimp only
    rw [he x hx, hde x hx, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add]; ring

theorem IsZonal.C_mul {n : ℕ} {f : (Fin 3 → ℝ) → V} (hf : IsZonal n f) (a : ℝ) :
    IsZonal n (fun x => C a * f x) := by
  obtain ⟨c, hc, he⟩ := hf
  refine ⟨fun j => a * c j, fun j h => hc j (right_ne_zero_of_mul h), fun x hx => ?_⟩
  dsimp only
  rw [he x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem isZonal_sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → (Fin 3 → ℝ) → V)
    (hf : ∀ i ∈ s, IsZonal n (f i)) : IsZonal n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isZonal_zero n
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsZonal.x2_mul {n : ℕ} {f : (Fin 3 → ℝ) → V} (hf : IsZonal n f) :
    IsZonal (n + 2) (fun x => x2 * f x) := by
  obtain ⟨c, hc, he⟩ := hf
  refine ⟨c, fun j h => ⟨by have := (hc j h).1; omega, by
    obtain ⟨-, r, hr⟩ := hc j h; exact ⟨r + 1, by have := (hc j h).1; omega⟩⟩, fun x hx => ?_⟩
  have h1 : c (n + 1) = 0 := by by_contra h; have := (hc _ h).1; omega
  have h2 : c (n + 2) = 0 := by by_contra h; have := (hc _ h).1; omega
  dsimp only
  rw [he x hx, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ, h1, h2]
  simp only [map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show (n + 2 - j) / 2 = (n - j) / 2 + 1 by omega, pow_succ']
  ring

/-- `s Z_j = ((j+1) Z_{j+1} + j y² Z_{j-1}) / (2j + 1)` on the unit sphere. -/
theorem sx_mul_zon {x : Fin 3 → ℝ} (hx : xx x = 1) (j : ℕ) :
    sx x * zon x j = C (((j : ℝ) + 1) / (2 * j + 1)) * zon x (j + 1) +
      C ((j : ℝ) / (2 * j + 1)) * (x2 * zon x (j - 1)) := by
  have h := zon_rec' x j
  rw [hx, mul_one] at h
  have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have e1 : (C (((j : ℝ) + 1) / (2 * j + 1)) : V) = C ((j : ℝ) + 1) * C (1 / (2 * (j : ℝ) + 1))
      := by
    rw [← C_mul]; congr 1; ring
  have e2 : (C ((j : ℝ) / (2 * j + 1)) : V) = C (j : ℝ) * C (1 / (2 * (j : ℝ) + 1)) := by
    rw [← C_mul]; congr 1; ring
  have e3' : (C (1 / (2 * (j : ℝ) + 1)) : V) * (C (2 * (j : ℝ) + 1) : V) = (1 : V) := by
    rw [← C_mul, one_div_mul_cancel hj, C_1]
  rw [e1, e2]
  linear_combination (-(C (1 / (2 * (j : ℝ) + 1)) : V)) * h - sx x * zon x j * e3'

theorem IsZonal.sx_mul {n : ℕ} {f : (Fin 3 → ℝ) → V} (hf : IsZonal n f) :
    IsZonal (n + 1) (fun x => sx x * f x) := by
  obtain ⟨c, hc, he⟩ := hf
  set c1 : ℕ → ℝ := fun j => if 1 ≤ j then c (j - 1) * (j / (2 * j - 1)) else 0 with hc1
  set c2 : ℕ → ℝ := fun j => c (j + 1) * (((j : ℝ) + 1) / (2 * j + 3)) with hc2
  refine ⟨fun j => c1 j + c2 j, fun j h => ?_, fun x hx => ?_⟩
  · by_cases h1 : c1 j = 0
    · have h2 : c (j + 1) ≠ 0 := by
        intro h0; apply h; simp [h1, hc2, h0]
      obtain ⟨hl, r, hr⟩ := hc _ h2
      exact ⟨by omega, ⟨r + 1, by omega⟩⟩
    · have hj : 1 ≤ j := by by_contra hj; exact h1 (by simp [hc1, hj])
      have h2 : c (j - 1) ≠ 0 := by
        intro h0; apply h1; simp [hc1, hj, h0]
      obtain ⟨hl, r, hr⟩ := hc _ h2
      exact ⟨by omega, ⟨r, by omega⟩⟩
  · have hn1 : c (n + 1) = 0 := by by_contra h; have := (hc _ h).1; omega
    dsimp only
    rw [he x hx, Finset.mul_sum]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    have lhs : ∀ j, sx x * (C (c j) * (x2 ^ ((n - j) / 2) * zon x j)) =
        C (c j * (((j : ℝ) + 1) / (2 * j + 1))) * (x2 ^ ((n - j) / 2) * zon x (j + 1)) +
        C (c j * ((j : ℝ) / (2 * j + 1))) * (x2 ^ ((n - j) / 2 + 1) * zon x (j - 1)) := by
      intro j
      rw [show sx x * (C (c j) * (x2 ^ ((n - j) / 2) * zon x j)) =
        C (c j) * x2 ^ ((n - j) / 2) * (sx x * zon x j) by ring, sx_mul_zon hx, map_mul, map_mul,
        pow_succ]
      ring
    simp only [lhs, Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [Finset.sum_range_succ']
      simp only [hc1, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
        show ¬ (1 ≤ 0) by omega, ite_false, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show n + 1 - (j + 1) = n - j by omega]
      congr 2; push_cast; ring
    · conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hn2 : c (n + 1 + 1) = 0 := by by_contra h; have := (hc _ h).1; omega
      simp only [hc2, hn1, hn2, Nat.cast_zero, zero_div, mul_zero, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      by_cases h0 : c (j + 1) = 0
      · simp [h0]
      obtain ⟨-, r, hr⟩ := hc _ h0
      rw [show (n - (j + 1)) / 2 + 1 = (n + 1 - j) / 2 by omega, Nat.add_sub_cancel]
      congr 2; push_cast; ring


theorem isZonal_sx_pow : ∀ i : ℕ, IsZonal i (fun x => sx x ^ i)
  | 0 => isZonal_one.congr fun x _ => by simp
  | (i + 1) => (isZonal_sx_pow i).sx_mul.congr fun x _ => by rw [pow_succ']

theorem isZonal_tm (i : ℕ) : ∀ k : ℕ, IsZonal (i + 2 * k) (fun x => sx x ^ i * x2 ^ k)
  | 0 => (isZonal_sx_pow i).congr fun x _ => by simp
  | (k + 1) => by
    have h := (isZonal_tm i k).x2_mul
    rw [show i + 2 * k + 2 = i + 2 * (k + 1) by ring] at h
    exact h.congr fun x _ => by rw [pow_succ]; ring

theorem wardKet_isZonal (Δ : ℝ) (n : ℕ) : IsZonal n (fun x => wardKet x Δ n) := by
  by_cases hn : Even n
  · have h : IsZonal n (fun x => ∑ p ∈ Finset.antidiagonal (n / 2),
        C (wc Δ p.1 p.2) * (sx x ^ (2 * p.1) * x2 ^ p.2)) := by
      refine isZonal_sum _ _ fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      have := (isZonal_tm (2 * p.1) p.2).C_mul (wc Δ p.1 p.2)
      rwa [show 2 * p.1 + 2 * p.2 = n by obtain ⟨r, hr⟩ := hn; omega] at this
    refine h.congr fun x hx => ?_
    simp [wardKet, hn, wk2, tm, hx]
  · exact (isZonal_zero n).congr fun x _ => by simp [wardKet, hn]

/-- The sector coefficients `γ_{n,j}` of the Ward ket: `ψ_n(x) = ∑_j γ_{n,j} y^{n-j} Z_j(x, y)`
on the unit sphere. -/
def wardGam (Δ : ℝ) (n : ℕ) : ℕ → ℝ := Classical.choose (wardKet_isZonal Δ n)

theorem wardGam_support (Δ : ℝ) (n j : ℕ) (h : wardGam Δ n j ≠ 0) : j ≤ n ∧ Even (n - j) :=
  (Classical.choose_spec (wardKet_isZonal Δ n)).1 j h

theorem wardKet_eq_sum (Δ : ℝ) (n : ℕ) {x : Fin 3 → ℝ} (hx : xx x = 1) :
    wardKet x Δ n = ∑ j ∈ Finset.range (n + 1), C (wardGam Δ n j) * (x2 ^ ((n - j) / 2)
        * zon x j) :=
  (Classical.choose_spec (wardKet_isZonal Δ n)).2 x hx

/-- `B_{n,j}`: the squared norm of the spin-`j` component of `ψ_n(e₃)`. -/
def wardB (Δ : ℝ) (n j : ℕ) : ℝ :=
  wardGam Δ n j ^ 2 * ((∏ i ∈ Finset.range ((n - j) / 2), mu Δ i j) * cn Δ j *
    (lc j * (j.factorial : ℝ)))

theorem wardB_support {Δ : ℝ} {n j : ℕ} (h : wardB Δ n j ≠ 0) : j ≤ n ∧ Even (n - j) := by
  refine wardGam_support Δ n j fun h0 => h ?_
  simp [wardB, h0]

theorem isSector_sec {n j : ℕ} {g : V} (hg : g.IsHomogeneous j) (hL : lap g = 0) (b : ℝ)
    (hb : b ≠ 0 → j ≤ n ∧ Even (n - j)) :
    IsSector n j (C b * (x2 ^ ((n - j) / 2) * g)) := by
  by_cases h0 : b = 0
  · left; simp [h0]
  · obtain ⟨hj, he⟩ := hb h0
    exact Or.inr ⟨hj, he, C b * g, hg.C_mul b, by rw [lap_C_mul, hL, mul_zero], by ring⟩

/-- **Pairing with the Ward bra.** For harmonic `g_j` of degree `j`,
`⟨ψ_n(e₃) | ∑_j γ_{n,j} y^{n-j} g_j⟩ = ∑_j B_{n,j} g_j(e₃)`. -/
theorem qf_ward_sec (Δ : ℝ) (n : ℕ) (g : ℕ → V) (hg : ∀ j, (g j).IsHomogeneous j)
    (hL : ∀ j, lap (g j) = 0) :
    qf Δ (wardKet e3 Δ n)
        (∑ j ∈ Finset.range (n + 1), C (wardGam Δ n j) * (x2 ^ ((n - j) / 2) * g j)) =
      ∑ j ∈ Finset.range (n + 1), wardB Δ n j * eval e3 (g j) := by
  rw [wardKet_eq_sum Δ n xx_e3]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single j]
  · rw [qf_C_mul_left, qf_C_mul_right, qf_diag Δ (isHomogeneous_zon e3 j) (zon_harm e3 j).1
      (hg j) (hL j), ff_zon e3 (hg j) (hL j), wardB]
    ring
  · intro j' _ hne
    exact qf_sector_ortho Δ
      (isSector_sec (isHomogeneous_zon e3 j') (zon_harm e3 j').1 _ (wardGam_support Δ n j'))
      (isSector_sec (hg j) (hL j) _ (wardGam_support Δ n j)) hne
  · intro h; exact absurd hj h

/-! ### The angular momentum `M_{αβ}` on the sectors -/

/-- `M_{αβ} = y_α ∂_β - y_β ∂_α`. -/
def angM (α β : Fin 3) : V →ₗ[ℝ] V :=
  LinearMap.mulLeft ℝ (X α) ∘ₗ (pderiv β).toLinearMap -
    LinearMap.mulLeft ℝ (X β) ∘ₗ (pderiv α).toLinearMap

theorem angM_apply (α β : Fin 3) (f : V) : angM α β f = X α * pderiv β f - X β * pderiv α f := by
  simp [angM]

theorem angM_C_mul (α β : Fin 3) (c : ℝ) (f : V) : angM α β (C c * f) = C c * angM α β f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem angM_x2pow_mul (α β : Fin 3) (k : ℕ) (h : V) :
    angM α β (x2 ^ k * h) = x2 ^ k * angM α β h := by
  simp only [angM_apply, Derivation.leibniz, Derivation.leibniz_pow, pderiv_x2, smul_eq_mul,
    nsmul_eq_mul]
  ring

theorem lap_angM (α β : Fin 3) (h : V) : lap (angM α β h) = angM α β (lap h) := by
  have hc : ∀ μ : Fin 3, lap (pderiv μ h) = pderiv μ (lap h) := fun μ => by
    simp only [lap_apply, map_sum, pderiv_comm μ]
  rw [angM_apply, angM_apply, map_sub, lap_X_mul, lap_X_mul, hc, hc, pderiv_comm α β]
  ring

theorem isHomogeneous_angM (α β : Fin 3) {h : V} {j : ℕ} (hh : h.IsHomogeneous j) :
    (angM α β h).IsHomogeneous j := by
  cases j with
  | zero =>
    rw [eq_C_of_isHomogeneous_zero hh, angM_apply]
    simp only [pderiv_C, mul_zero, sub_zero]
    exact isHomogeneous_zero _ _ _
  | succ j =>
    have h1 := (isHomogeneous_X ℝ α).mul (hh.pderiv (i := β))
    have h2 := (isHomogeneous_X ℝ β).mul (hh.pderiv (i := α))
    rw [show 1 + (j + 1 - 1) = j + 1 by omega] at h1 h2
    rw [angM_apply]
    exact h1.sub h2

theorem eval_e3_angM_zon {x : Fin 3 → ℝ} (hx : xx x = 1) (α β : Fin 3) (j : ℕ) :
    eval e3 (angM α β (zon x j)) =
      (e3 α * x β - e3 β * x α) * (Polynomial.derivative (legP j)).eval (x 2) := by
  have h0 := zon_pderiv_e3 x hx (μ := 0) (by decide) j
  have h1 := zon_pderiv_e3 x hx (μ := 1) (by decide) j
  rw [angM_apply]
  simp only [e3] at h0 h1
  fin_cases α <;> fin_cases β <;> simp [e3, h0, h1]

/-! ### The level functions `W`, `L²`, `M` as Legendre sums -/

theorem wW_eq_sum (Δ : ℝ) {x : Fin 3 → ℝ} (hx : xx x = 1) (n : ℕ) :
    wW Δ x n = ∑ j ∈ Finset.range (n + 1), wardB Δ n j * (legP j).eval (x 2) := by
  unfold wW
  rw [wardKet_eq_sum Δ n hx, qf_ward_sec Δ n (zon x) (isHomogeneous_zon x)
    (fun j => (zon_harm x j).1)]
  simp only [zon_eval_e3 x hx]

theorem wL_eq_sum (Δ : ℝ) {x : Fin 3 → ℝ} (hx : xx x = 1) (n : ℕ) :
    wL Δ x n = ∑ j ∈ Finset.range (n + 1),
      wardB Δ n j * (((n : ℝ) * (n + 1) - j * (j + 1)) * (legP j).eval (x 2)) := by
  unfold wL
  have e : ∀ j, x2 * lap (C (wardGam Δ n j) * (x2 ^ ((n - j) / 2) * zon x j)) =
      C (wardGam Δ n j) * (x2 ^ ((n - j) / 2) * (C (ee ((n - j) / 2) j) * zon x j)) := fun j => by
    rw [lap_C_mul, mul_left_comm, x2_mul_lap_x2pow (isHomogeneous_zon x j) (zon_harm x j).1]
    ring
  rw [wardKet_eq_sum Δ n hx, map_sum, Finset.mul_sum]
  simp only [e]
  rw [qf_ward_sec Δ n _ (fun j => (isHomogeneous_zon x j).C_mul _)
    (fun j => by rw [lap_C_mul, (zon_harm x j).1, mul_zero])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, eval_C, zon_eval_e3 x hx]
  by_cases h0 : wardB Δ n j = 0
  · simp [h0]
  obtain ⟨hjn, r, hr⟩ := wardB_support h0
  have hk : (n - j) / 2 = r := by omega
  have hn : (n : ℝ) = j + 2 * r := by exact_mod_cast (show n = j + 2 * r by omega)
  rw [hk, ee, hn]
  ring

theorem wM_eq_sum (Δ : ℝ) {x : Fin 3 → ℝ} (hx : xx x = 1) (n : ℕ) (α β : Fin 3) :
    wM Δ x n α β = ∑ j ∈ Finset.range (n + 1),
      wardB Δ n j * ((e3 α * x β - e3 β * x α) * (Polynomial.derivative (legP j)).eval (x 2)) := by
  unfold wM
  rw [← angM_apply, wardKet_eq_sum Δ n hx, map_sum]
  simp only [angM_C_mul, angM_x2pow_mul]
  rw [qf_ward_sec Δ n _ (fun j => isHomogeneous_angM α β (isHomogeneous_zon x j))
    (fun j => by rw [lap_angM, (zon_harm x j).1, map_zero])]
  simp only [eval_e3_angM_zon hx]

/-! ### The level polynomials `W_n(t) = ∑_j B_{n,j} P_j(t)` -/

/-- The level-`n` radial block as a polynomial in `t = cos θ` (zero below level `0`). -/
def wardW (Δ : ℝ) (n : ℤ) : Polynomial ℝ :=
  if 0 ≤ n then ∑ j ∈ Finset.range (n.toNat + 1), Polynomial.C (wardB Δ n.toNat j) * legP j else 0

theorem wardW_nat (Δ : ℝ) (n : ℕ) :
    wardW Δ n = ∑ j ∈ Finset.range (n + 1), Polynomial.C (wardB Δ n j) * legP j := by
  simp [wardW]

theorem wardW_neg (Δ : ℝ) {n : ℤ} (hn : n < 0) : wardW Δ n = 0 := by
  simp [wardW, not_le.mpr hn]

theorem wardW_eval (Δ : ℝ) (n : ℕ) (t : ℝ) :
    (wardW Δ n).eval t = ∑ j ∈ Finset.range (n + 1), wardB Δ n j * (legP j).eval t := by
  simp [wardW_nat, Polynomial.eval_finsetSum]

theorem wardW_deriv_eval (Δ : ℝ) (n : ℕ) (t : ℝ) :
    (Polynomial.derivative (wardW Δ n)).eval t =
      ∑ j ∈ Finset.range (n + 1), wardB Δ n j * (Polynomial.derivative (legP j)).eval t := by
  simp [wardW_nat, Polynomial.eval_finsetSum]

theorem QQ_eval (Δ : ℝ) (n : ℕ) (t : ℝ) :
    (QQ (wardW Δ) n).eval t =
      -∑ j ∈ Finset.range (n + 1), wardB Δ n j * (((j : ℝ) * (j + 1)) * (legP j).eval t) := by
  have e : ∀ j, (1 - Polynomial.X ^ 2) * (Polynomial.C (wardB Δ n j)
      * Polynomial.derivative (legP j)) =
      Polynomial.C (wardB Δ n j) * ((1 - Polynomial.X ^ 2) * Polynomial.derivative (legP j)) :=
    fun j => by ring
  simp only [QQ, PP, wardW_nat, map_sum, Finset.mul_sum, e, Polynomial.derivative_C_mul, legP_ode,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cQ_eq (Δ : ℝ) {x : Fin 3 → ℝ} (hx : xx x = 1) (k : ℤ) :
    cQ Δ x k = (Polynomial.C ((k : ℝ) * (2 * Δ + k - 3)) * wardW Δ k - QQ (wardW Δ) k).eval (x 2)
        := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simp only [cQ, Nat.cast_nonneg, ite_true, Int.toNat_natCast, Int.cast_natCast,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, wardW_eval, QQ_eval,
      wW_eq_sum Δ hx, wL_eq_sum Δ hx, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_neg_eq_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have hk' : k < 0 := not_le.mp hk
    simp [cQ, hk, QQ, PP, wardW_neg Δ hk']

theorem padZ_sM (Δ : ℝ) {x : Fin 3 → ℝ} (hx : xx x = 1) (k : ℤ) :
    padZ (sM Δ x) k = Matrix.of fun μ α => ∑ β : Fin 3, tW e3 μ β *
      ((if α = β then 2 * (Δ + k) * (wardW Δ k).eval (x 2) else 0) +
        2 * ((e3 α * x β - e3 β * x α) * (Polynomial.derivative (wardW Δ k)).eval (x 2))) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    ext μ α
    simp only [padZ, Nat.cast_nonneg, ite_true, Int.toNat_natCast, Int.cast_natCast, sM,
      Matrix.of_apply, wardW_eval, wardW_deriv_eval, wW_eq_sum Δ hx, wM_eq_sum Δ hx]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum _ _ (e3 α * x β - e3 β * x α)]
    congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have hk' : k < 0 := not_le.mp hk
    ext μ α
    simp [padZ, hk, wardW_neg Δ hk']

/-! ### The recursion on the plane `x = (sin θ, 0, cos θ)` -/

set_option maxRecDepth 20000 in
theorem ekPoly_eval_eq_zero {Δ : ℝ} (hΔ : 1 / 2 < Δ) (k : ℤ) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    (ekPoly Δ (wardW Δ) k).eval t = 0 := by
  set s := Real.sqrt (1 - t ^ 2) with hsdef
  have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  set x : Fin 3 → ℝ := ![s, 0, t] with hxdef
  have hx : xx x = 1 := by
    simp only [xx, Fin.sum_univ_three, hxdef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hx0 : x 0 = s := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = t := rfl
  have hxe : xx ![(0 : ℝ), 0, 1] = 1 := xx_e3
  have h := wardCasimir_recursion hΔ x k
  rw [cQ_eq Δ hx, cQ_eq Δ hx, cQ_eq Δ hx, cQ_eq Δ hx, padZ_sM Δ hx, padZ_sM Δ hx,
    padZ_sM Δ hx] at h
  simp only [cE1, cE2, cE3, hx, cf, aM, tM, tW, sq, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three,
    smul_eq_mul, e3, hxe, hx0, hx1, hx2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at h
  simp (config := { decide := true }) only [ite_true, ite_false] at h
  simp only [ekPoly, PP, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] at h ⊢
  push_cast at h ⊢
  set w1 := (wardW Δ (k - 2)).eval t
  set w2 := (wardW Δ (k - 4)).eval t
  set w3 := (wardW Δ (k - 6)).eval t
  set d1 := (Polynomial.derivative (wardW Δ (k - 2))).eval t
  set d2 := (Polynomial.derivative (wardW Δ (k - 4))).eval t
  set d3 := (Polynomial.derivative (wardW Δ (k - 6))).eval t
  linear_combination h - 4*(4*Δ*s^4*w3 - 8*Δ*s^2*t^2*w3 - 2*Δ*s^2*w2 - 4*Δ*s^2*w3 + 4*Δ*t^4*w3 +
    2*Δ*t^2*w2 - 4*Δ*t^2*w3 + Δ*w1 + Δ*w2 + 2*d1*t - 4*d2*s^2*t - 2*d2*t + 8*d3*s^4*t -
    8*d3*s^2*t^3 + 4*k*s^4*w3 - 8*k*s^2*t^2*w3 - 2*k*s^2*w2 - 4*k*s^2*w3 + 4*k*t^4*w3 +
    2*k*t^2*w2 - 4*k*t^2*w3 + k*w1 + k*w2 - 24*s^4*w3 + 48*s^2*t^2*w3 + 8*s^2*w2 + 24*s^2*w3 -
    24*t^4*w3 - 8*t^2*w2 + 24*t^2*w3 - 2*w1 - 4*w2) * hs

theorem ekPoly_eq_zero {Δ : ℝ} (hΔ : 1 / 2 < Δ) (k : ℤ) : ekPoly Δ (wardW Δ) k = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht => ?_)
  obtain ⟨h1, h2⟩ := ht
  exact ekPoly_eval_eq_zero hΔ k (by nlinarith)

/-! ### Assembly: the pinned Hogervorst–Rychkov series solves the Casimir equation -/

theorem om_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℤ) :
    om (∑ i ∈ s, f i) m = ∑ i ∈ s, om (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [om_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, om_add, ih]

theorem om_wardW_nat (Δ : ℝ) (n : ℕ) (m : ℤ) :
    om (wardW Δ n) m = ∑ j ∈ Finset.range (n + 1), wardB Δ n j * legCoeff j m := by
  simp only [wardW_nat, om_sum, om_C_mul, om_legP]

/-- The rows `a n m = ∑_j B_{n,j} legCoeff j m` solve every Casimir equation. -/
theorem casEqn_ward {Δ : ℝ} (hΔ : 1 / 2 < Δ) (N m : ℤ) :
    casEqn Δ 0 (fun n m => om (wardW Δ n) m) N m = 0 := by
  have h := casEqn_eq_om_ekPoly Δ (wardW Δ) (N - 1) m
  rw [sub_add_cancel, ekPoly_eq_zero hΔ, om_zero, om_zero, sub_zero, mul_zero] at h
  exact h

theorem wardRows_support (Δ : ℝ) (n m : ℤ) (h : om (wardW Δ n) m ≠ 0) :
    0 ≤ n ∧ -(((0 : ℕ) : ℤ) + n) ≤ m ∧ m ≤ ((0 : ℕ) : ℤ) + n ∧ (n + m) % 2 = 0 := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [om_wardW_nat] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hjn, r, hr⟩ := wardB_support (left_ne_zero_of_mul hj)
    have hl : -(j : ℤ) ≤ m ∧ m ≤ j ∧ (j + m) % 2 = 0 := by
      by_contra hc
      exact right_ne_zero_of_mul hj (legCoeff_eq_zero_of hc)
    omega
  · exact absurd (by rw [wardW_neg Δ (not_le.mp hn), om_zero]) h

/-- The pinned Hogervorst–Rychkov series as a formal Casimir solution. -/
def wardBlock {Δ : ℝ} (hΔ : 1 / 2 < Δ) : CasimirFormalBlock Δ 0 where
  a n m := om (wardW Δ n) m
  support := wardRows_support Δ
  eqn := casEqn_ward hΔ

theorem wardGam_zero_zero (Δ : ℝ) : wardGam Δ 0 0 = 1 := by
  have h := wardKet_eq_sum Δ 0 xx_e3
  rw [wardKet_zero] at h
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.zero_div,
    pow_zero, zon_zero, mul_one] at h
  exact (C_injective (Fin 3) ℝ (h.symm.trans C_1.symm))

theorem qf_sec_self (Δ : ℝ) (n j : ℕ) :
    qf Δ (C (wardGam Δ n j) * (x2 ^ ((n - j) / 2) * zon e3 j))
      (C (wardGam Δ n j) * (x2 ^ ((n - j) / 2) * zon e3 j)) = wardB Δ n j := by
  rw [qf_C_mul_left, qf_C_mul_right, qf_diag Δ (isHomogeneous_zon e3 j) (zon_harm e3 j).1
    (isHomogeneous_zon e3 j) (zon_harm e3 j).1, ff_zon e3 (isHomogeneous_zon e3 j)
    (zon_harm e3 j).1, zon_eval_e3 e3 xx_e3, show e3 2 = 1 by simp [e3], legP_eval_one, wardB]
  ring

/-- `levelSum 0 = B_{0,0} = 1`. -/
theorem wardBlock_levelSum_zero {Δ : ℝ} (hΔ : 1 / 2 < Δ) : (wardBlock hΔ).levelSum 0 = 1 := by
  rw [CasimirFormalBlock.levelSum_spin0_0]
  change om (wardW Δ ((0 : ℕ) : ℤ)) 0 = 1
  rw [om_wardW_nat]
  simp [wardB, wardGam_zero_zero, cn, lc, legCoeff_zero_zero]

/-- **P39-C3b: the conformal Casimir Ward identity for the scalar exchange.** At every
`Δ > 1/2` the pinned Hogervorst–Rychkov series (level-`n` Legendre rows = squared norms of the
spin-`j` components of the Ward ket `ψ_n(e₃)`) is a formal solution of the `d = 3` Casimir
equation, with `levelSum 0 = 1`. -/
theorem hrWardBlock {Δ : ℝ} (hΔ : 1 / 2 < Δ) : HRWardBlock Δ := by
  refine ⟨wardBlock hΔ, ?_, fun n => ⟨fun j => C (wardGam Δ n j) * (x2 ^ ((n - j) / 2) * zon e3 j),
    fun j => isSector_sec (isHomogeneous_zon e3 j) (zon_harm e3 j).1 _ (wardGam_support Δ n j),
    wardKet_eq_sum Δ n xx_e3, fun m => ?_⟩⟩
  · rw [wardBlock_levelSum_zero]
    exact one_pos
  · change om (wardW Δ (n : ℤ)) m = _
    rw [om_wardW_nat]
    simp only [qf_sec_self]

/-- **`HRWardCompleteness0` holds** (no non-resonance needed). -/
theorem hrWardCompleteness0 : HRWardCompleteness0 := fun _ hΔ _ => hrWardBlock hΔ

/-- The scalar Verma completeness input of #101, now unconditional. -/
theorem hrVermaCompleteness_zero : HRVermaCompleteness 0 :=
  hrVermaCompleteness_zero_of_ward hrWardCompleteness0

/-- `RadialGegenbauerPositivity 0` (P39), now unconditional. -/
theorem radialGegenbauerPositivity_zero : RadialGegenbauerPositivity 0 :=
  radialGegenbauerPositivity_zero_of_ward hrWardCompleteness0

/-- **Headline (`Δ_ε < 73/50`, `ν < 50/77`)** with the scalar Ward input discharged: the
remaining inputs are spins `ℓ ≥ 2`. -/
theorem bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spinning_inputs
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hC : ∀ ℓ : ℕ, 2 ≤ ℓ → HRVermaCompleteness ℓ)
    (hU : ∀ (ℓ : ℕ) (Δ : ℝ), 2 ≤ ℓ → Even ℓ → (ℓ : ℝ) + 1 ≤ Δ →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_ward_gap_and_nu_bound hP hrWardCompleteness0 hC hU S

end VermaPoly

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
