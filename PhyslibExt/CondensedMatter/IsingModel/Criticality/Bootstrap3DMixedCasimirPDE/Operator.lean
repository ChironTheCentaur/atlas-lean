/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursionLambda5

/-!
# The unequal-external `d = 3` Casimir operator on formal `(ρ, ρ̄)` series

Definitions for `Bootstrap3DMixedCasimirPDE`: the Dolan–Osborn quadratic Casimir operator for
`g^{a, b}` with `a = b = δ/2` (the `σ × ε` blocks of the mixed correlator, `δ = Δ_ε - Δ_σ`),
written on monomials `ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}`.

* `mixed_casimir_monomial_symbol`: on `ρ^μ ρ̄^ν` the operator, cleared by
  `(r - 1)(r + 1)⁴(s - 1)(s + 1)⁴`, is `ρ^μ ρ̄^ν` times a 32-term polynomial in `(ρ, ρ̄)`.
* `mixCasEqn`: the resulting coefficient equations; `MixedCasimirFormalBlock Δ ℓ δ`: coefficients
  of spin-`ℓ` shape satisfying every one of them. No ratio between levels is assumed.
* `levelSum n`: the diagonal (`ρ = ρ̄`) coefficient of `ρ^{Δ + n}`; `rpCoeff k`: the diagonal
  coefficient `c_k` of `G^{RP} = ((1 - ρ)/(1 + ρ))^{2δ} g`, with the prefactor's Taylor
  coefficients `rpPref` fixed by its ODE (`rpPref_ode`).
* `rpB1_mul` … `rpB5Scalar_mul`: the closed-form ratios of `Bootstrap3DMixedRadialRecursion` and
  `Bootstrap3DMixedRadialRecursionLambda5` with their denominators cleared.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## The Casimir operator for `g^{δ/2, δ/2}` on `(ρ, ρ̄)` monomials -/

section MixedCasimirFormal

/-- One coefficient of the cleared-denominator Casimir symbol (see `mixed_casimir_monomial_symbol`):
`e (C - 2μ² - 2ν²) + α δ² + δ (β μ + γ ν) + p μ + q ν`. -/
def mixCoef (C δ μ ν e α β γ p q : ℝ) : ℝ :=
  e * (C - 2 * μ ^ 2 - 2 * ν ^ 2) + α * δ ^ 2 + δ * (β * μ + γ * ν) + p * μ + q * ν

/-- The exponent of `ρ` of the monomial with level `n` and angular index `m`. -/
def mixMu (Δ : ℝ) (n m : ℤ) : ℝ := (Δ + n + m) / 2

/-- The exponent of `ρ̄` of the monomial with level `n` and angular index `m`. -/
def mixNu (Δ : ℝ) (n m : ℤ) : ℝ := (Δ + n - m) / 2

/-- The term of shift `(i, j)` in `mixCasEqn`: the symbol coefficient at the source monomial
`(n, m)` times `a n m`. -/
def mixTerm (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (a : ℤ → ℤ → ℝ) (n m : ℤ) (e α β γ p q : ℝ) : ℝ :=
  mixCoef (casimir3d Δ ℓ) δ (mixMu Δ n m) (mixNu Δ n m) e α β γ p q * a n m

/-- Coefficient of `ρ^{(Δ + N + M)/2} ρ̄^{(Δ + N - M)/2}` in the cleared-denominator Casimir
operator for `g^{δ/2, δ/2}` applied to `∑ a n m ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}`: the 32
shifts `(i, j)` of `mixed_casimir_monomial_symbol`, source `(N - i - j, M - i + j)`. -/
def mixCasEqn (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (a : ℤ → ℤ → ℝ) (N M : ℤ) : ℝ :=
  mixTerm Δ ℓ δ a (N - 1) (M + 1) 2 0 0 0 8 4 +
  mixTerm Δ ℓ δ a (N - 2) (M + 2) 2 4 0 16 8 4 +
  mixTerm Δ ℓ δ a (N - 3) (M + 3) (-2) (-4) 0 16 (-8) 4 +
  mixTerm Δ ℓ δ a (N - 4) (M + 4) (-2) 0 0 0 (-8) 4 +
  mixTerm Δ ℓ δ a (N - 1) (M - 1) (-2) 0 0 0 (-4) (-8) +
  mixTerm Δ ℓ δ a (N - 2) (M) 0 0 16 (-16) 4 (-4) +
  mixTerm Δ ℓ δ a (N - 3) (M + 1) 2 12 16 0 8 4 +
  mixTerm Δ ℓ δ a (N - 4) (M + 2) (-2) (-12) (-16) 0 (-8) 4 +
  mixTerm Δ ℓ δ a (N - 5) (M + 3) 0 0 (-16) (-16) (-4) (-4) +
  mixTerm Δ ℓ δ a (N - 6) (M + 4) 2 0 0 0 4 (-8) +
  mixTerm Δ ℓ δ a (N - 2) (M - 2) (-2) (-4) (-16) 0 (-4) (-8) +
  mixTerm Δ ℓ δ a (N - 3) (M - 1) (-2) (-12) 0 (-16) (-4) (-8) +
  mixTerm Δ ℓ δ a (N - 4) (M) 0 0 16 (-16) 0 0 +
  mixTerm Δ ℓ δ a (N - 5) (M + 1) 0 0 (-16) (-16) 0 0 +
  mixTerm Δ ℓ δ a (N - 6) (M + 2) 2 12 0 (-16) 4 (-8) +
  mixTerm Δ ℓ δ a (N - 7) (M + 3) 2 4 16 0 4 (-8) +
  mixTerm Δ ℓ δ a (N - 3) (M - 3) 2 4 (-16) 0 (-4) 8 +
  mixTerm Δ ℓ δ a (N - 4) (M - 2) 2 12 0 16 (-4) 8 +
  mixTerm Δ ℓ δ a (N - 5) (M - 1) 0 0 16 16 0 0 +
  mixTerm Δ ℓ δ a (N - 6) (M) 0 0 (-16) 16 0 0 +
  mixTerm Δ ℓ δ a (N - 7) (M + 1) (-2) (-12) 0 16 4 8 +
  mixTerm Δ ℓ δ a (N - 8) (M + 2) (-2) (-4) 16 0 4 8 +
  mixTerm Δ ℓ δ a (N - 4) (M - 4) 2 0 0 0 (-4) 8 +
  mixTerm Δ ℓ δ a (N - 5) (M - 3) 0 0 16 16 4 4 +
  mixTerm Δ ℓ δ a (N - 6) (M - 2) (-2) (-12) 16 0 8 (-4) +
  mixTerm Δ ℓ δ a (N - 7) (M - 1) 2 12 (-16) 0 (-8) (-4) +
  mixTerm Δ ℓ δ a (N - 8) (M) 0 0 (-16) 16 (-4) 4 +
  mixTerm Δ ℓ δ a (N - 9) (M + 1) (-2) 0 0 0 4 8 +
  mixTerm Δ ℓ δ a (N - 6) (M - 4) (-2) 0 0 0 8 (-4) +
  mixTerm Δ ℓ δ a (N - 7) (M - 3) (-2) (-4) 0 (-16) 8 (-4) +
  mixTerm Δ ℓ δ a (N - 8) (M - 2) 2 4 0 (-16) (-8) (-4) +
  mixTerm Δ ℓ δ a (N - 9) (M - 1) 2 0 0 0 (-8) (-4)

/-- **The Casimir operator for `g^{δ/2, δ/2}` on a `(ρ, ρ̄)` monomial.** With `z = Z(r)`,
`z̄ = Z(s)`, `Z(x) = 4x/(1 + x)²`, and `F = r^μ s^ν`, the chain-rule ratios are
`F_z / F = (μ / r) / Z'(r)` and `F_zz / F = (μ(μ - 1)/r² - Z''(r) F_z/F) / Z'(r)²`. The Dolan–Osborn
operator `(z - z̄)(D_z + D_z̄ - C/2) + z z̄ ((1 - z) ∂_z - (1 - z̄) ∂_z̄)` with
`D_z = z²(1 - z)∂_z² - (a + b + 1) z² ∂_z - a b z` at `a = b = δ/2` (so `a + b = δ`, `a b = δ²/4`),
divided by `F` and multiplied by `(r - 1)(r + 1)⁴(s - 1)(s + 1)⁴`, is the 32-term polynomial in
`(r, s)` whose coefficients are the `mixCoef` terms of `mixCasEqn`. -/
theorem mixed_casimir_monomial_symbol (μ ν C δ r s : ℝ) (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s)
    (hs1 : s < 1) :
    let Z : ℝ → ℝ := fun x => 4 * x / (1 + x) ^ 2
    let Z1 : ℝ → ℝ := fun x => 4 * (1 - x) / (1 + x) ^ 3
    let Z2 : ℝ → ℝ := fun x => (8 * x - 16) / (1 + x) ^ 4
    let fz := (μ / r) / Z1 r
    let fzz := (μ * (μ - 1) / r ^ 2 - Z2 r * fz) / Z1 r ^ 2
    let gz := (ν / s) / Z1 s
    let gzz := (ν * (ν - 1) / s ^ 2 - Z2 s * gz) / Z1 s ^ 2
    let z := Z r
    let zb := Z s
    ((z - zb) * (z ^ 2 * (1 - z) * fzz - (δ + 1) * z ^ 2 * fz - δ ^ 2 / 4 * z +
        (zb ^ 2 * (1 - zb) * gzz - (δ + 1) * zb ^ 2 * gz - δ ^ 2 / 4 * zb) - C / 2) +
      z * zb * ((1 - z) * fz - (1 - zb) * gz)) *
      ((r - 1) * (r + 1) ^ 4 * (s - 1) * (s + 1) ^ 4) =
    mixCoef C δ μ ν 2 0 0 0 8 4 * s +
    mixCoef C δ μ ν 2 4 0 16 8 4 * s ^ 2 +
    mixCoef C δ μ ν (-2) (-4) 0 16 (-8) 4 * s ^ 3 +
    mixCoef C δ μ ν (-2) 0 0 0 (-8) 4 * s ^ 4 +
    mixCoef C δ μ ν (-2) 0 0 0 (-4) (-8) * r +
    mixCoef C δ μ ν 0 0 16 (-16) 4 (-4) * r * s +
    mixCoef C δ μ ν 2 12 16 0 8 4 * r * s ^ 2 +
    mixCoef C δ μ ν (-2) (-12) (-16) 0 (-8) 4 * r * s ^ 3 +
    mixCoef C δ μ ν 0 0 (-16) (-16) (-4) (-4) * r * s ^ 4 +
    mixCoef C δ μ ν 2 0 0 0 4 (-8) * r * s ^ 5 +
    mixCoef C δ μ ν (-2) (-4) (-16) 0 (-4) (-8) * r ^ 2 +
    mixCoef C δ μ ν (-2) (-12) 0 (-16) (-4) (-8) * r ^ 2 * s +
    mixCoef C δ μ ν 0 0 16 (-16) 0 0 * r ^ 2 * s ^ 2 +
    mixCoef C δ μ ν 0 0 (-16) (-16) 0 0 * r ^ 2 * s ^ 3 +
    mixCoef C δ μ ν 2 12 0 (-16) 4 (-8) * r ^ 2 * s ^ 4 +
    mixCoef C δ μ ν 2 4 16 0 4 (-8) * r ^ 2 * s ^ 5 +
    mixCoef C δ μ ν 2 4 (-16) 0 (-4) 8 * r ^ 3 +
    mixCoef C δ μ ν 2 12 0 16 (-4) 8 * r ^ 3 * s +
    mixCoef C δ μ ν 0 0 16 16 0 0 * r ^ 3 * s ^ 2 +
    mixCoef C δ μ ν 0 0 (-16) 16 0 0 * r ^ 3 * s ^ 3 +
    mixCoef C δ μ ν (-2) (-12) 0 16 4 8 * r ^ 3 * s ^ 4 +
    mixCoef C δ μ ν (-2) (-4) 16 0 4 8 * r ^ 3 * s ^ 5 +
    mixCoef C δ μ ν 2 0 0 0 (-4) 8 * r ^ 4 +
    mixCoef C δ μ ν 0 0 16 16 4 4 * r ^ 4 * s +
    mixCoef C δ μ ν (-2) (-12) 16 0 8 (-4) * r ^ 4 * s ^ 2 +
    mixCoef C δ μ ν 2 12 (-16) 0 (-8) (-4) * r ^ 4 * s ^ 3 +
    mixCoef C δ μ ν 0 0 (-16) 16 (-4) 4 * r ^ 4 * s ^ 4 +
    mixCoef C δ μ ν (-2) 0 0 0 4 8 * r ^ 4 * s ^ 5 +
    mixCoef C δ μ ν (-2) 0 0 0 8 (-4) * r ^ 5 * s +
    mixCoef C δ μ ν (-2) (-4) 0 (-16) 8 (-4) * r ^ 5 * s ^ 2 +
    mixCoef C δ μ ν 2 4 0 (-16) (-8) (-4) * r ^ 5 * s ^ 3 +
    mixCoef C δ μ ν 2 0 0 0 (-8) (-4) * r ^ 5 * s ^ 4 := by
  intro Z Z1 Z2 fz fzz gz gzz z zb
  have hr0 : r ≠ 0 := hr.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hr1' : 1 - r ≠ 0 := by linarith
  have hs1' : 1 - s ≠ 0 := by linarith
  have hrp : 1 + r ≠ 0 := by linarith
  have hsp : 1 + s ≠ 0 := by linarith
  simp only [z, zb, Z, Z1, Z2, fz, fzz, gz, gzz, mixCoef]
  field_simp
  ring

/-- Taylor coefficients of `((1 - ρ)/(1 + ρ))^{2δ}` (the diagonal value of `v^{δ/2}`), defined by
the recursion that the ODE `(1 - ρ²) f' = -4δ f`, `f(0) = 1` imposes on them:
`(k + 1) p_{k+1} = (k - 1) p_{k-1} - 4δ p_k`. -/
def rpPref (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -4 * δ
  | k + 2 => ((k : ℝ) * rpPref δ k - 4 * δ * rpPref δ (k + 1)) / ((k : ℝ) + 2)

/-- The defining recursion of `rpPref` in ODE form:
`(k + 1) p_{k+1} - (k - 1) p_{k-1} = -4δ p_k`. -/
theorem rpPref_ode (δ : ℝ) (k : ℕ) :
    ((k : ℝ) + 2) * rpPref δ (k + 2) - (k : ℝ) * rpPref δ k = -4 * δ * rpPref δ (k + 1) := by
  rw [rpPref]
  have : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- `p_0` of `((1 - ρ)/(1 + ρ))^{2δ}`. -/
theorem rpPref_zero (δ : ℝ) : rpPref δ 0 = 1 := by
  simp [rpPref]

/-- `p_1` of `((1 - ρ)/(1 + ρ))^{2δ}`. -/
theorem rpPref_one (δ : ℝ) : rpPref δ 1 = -4*δ := by
  simp [rpPref]

/-- `p_2` of `((1 - ρ)/(1 + ρ))^{2δ}`. -/
theorem rpPref_two (δ : ℝ) : rpPref δ 2 = 8*δ^2 := by
  simp [rpPref]
  ring

/-- `p_3` of `((1 - ρ)/(1 + ρ))^{2δ}`. -/
theorem rpPref_three (δ : ℝ) : rpPref δ 3 = -32*δ^3/3 - 4*δ/3 := by
  simp [rpPref]
  ring

/-- `p_4` of `((1 - ρ)/(1 + ρ))^{2δ}`. -/
theorem rpPref_four (δ : ℝ) : rpPref δ 4 = 32*δ^4/3 + 16*δ^2/3 := by
  simp [rpPref]
  ring

/-- `p_5` of `((1 - ρ)/(1 + ρ))^{2δ}`. -/
theorem rpPref_five (δ : ℝ) : rpPref δ 5 = -128*δ^5/15 - 32*δ^3/3 - 4*δ/5 := by
  simp [rpPref]
  ring

/-- A formal `(ρ, ρ̄)` solution of the `d = 3` Casimir equation for `g^{δ/2, δ/2}` with eigenvalue
`casimir3d Δ ℓ`, of spin-`ℓ` shape: `g = ∑ a n m ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}` with
`a n m = 0` unless `n ≥ 0`, `|m| ≤ ℓ + n` and `n + m + ℓ` even. No ratio between levels is
assumed. -/
structure MixedCasimirFormalBlock (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) where
  /-- Coefficient of `ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}`. -/
  a : ℤ → ℤ → ℝ
  /-- Spin-`ℓ` support. -/
  support : ∀ n m : ℤ, a n m ≠ 0 →
    0 ≤ n ∧ -((ℓ : ℤ) + n) ≤ m ∧ m ≤ (ℓ : ℤ) + n ∧ (n + m + ℓ) % 2 = 0
  /-- Every coefficient of the Casimir equation vanishes. -/
  eqn : ∀ N M : ℤ, mixCasEqn Δ ℓ δ a N M = 0

namespace MixedCasimirFormalBlock

variable {Δ δ : ℝ} {ℓ : ℕ}

/-- Coefficients outside the spin-`ℓ` support vanish. -/
theorem a_eq_zero (F : MixedCasimirFormalBlock Δ ℓ δ) {n m : ℤ}
    (h : ¬ (0 ≤ n ∧ -((ℓ : ℤ) + n) ≤ m ∧ m ≤ (ℓ : ℤ) + n ∧ (n + m + ℓ) % 2 = 0)) :
    F.a n m = 0 := by
  by_contra hne
  exact h (F.support n m hne)

/-- Diagonal (`ρ = ρ̄`) sum of level `n`: the coefficient of `ρ^{Δ + n}` of `g` on `z = z̄`. -/
def levelSum (F : MixedCasimirFormalBlock Δ ℓ δ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + n + 1), F.a n (2 * (k : ℤ) - ((ℓ : ℤ) + n))

/-- Diagonal radial coefficient `c_k` of `G^{RP} = ((1 - ρ)/(1 + ρ))^{2δ} g` on `z = z̄`. -/
def rpCoeff (F : MixedCasimirFormalBlock Δ ℓ δ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), rpPref δ (k - i) * F.levelSum i

end MixedCasimirFormalBlock

namespace MixedCasimirFormalBlock

variable {Δ δ : ℝ} {ℓ : ℕ}

theorem rpCoeff_zero (F : MixedCasimirFormalBlock Δ ℓ δ) : F.rpCoeff 0 = F.levelSum 0 := by
  simp [rpCoeff, rpPref]

theorem rpCoeff_one (F : MixedCasimirFormalBlock Δ ℓ δ) :
    F.rpCoeff 1 = rpPref δ 1 * F.levelSum 0 + F.levelSum 1 := by
  simp [rpCoeff, Finset.sum_range_succ, rpPref]

theorem rpCoeff_two (F : MixedCasimirFormalBlock Δ ℓ δ) :
    F.rpCoeff 2 = rpPref δ 2 * F.levelSum 0 + rpPref δ 1 * F.levelSum 1 + F.levelSum 2 := by
  simp [rpCoeff, Finset.sum_range_succ, rpPref]

theorem rpCoeff_three (F : MixedCasimirFormalBlock Δ ℓ δ) :
    F.rpCoeff 3 = rpPref δ 3 * F.levelSum 0 + rpPref δ 2 * F.levelSum 1 +
      rpPref δ 1 * F.levelSum 2 + F.levelSum 3 := by
  simp [rpCoeff, Finset.sum_range_succ, rpPref]

theorem rpCoeff_four (F : MixedCasimirFormalBlock Δ ℓ δ) :
    F.rpCoeff 4 = rpPref δ 4 * F.levelSum 0 + rpPref δ 3 * F.levelSum 1 +
      rpPref δ 2 * F.levelSum 2 + rpPref δ 1 * F.levelSum 3 + F.levelSum 4 := by
  simp [rpCoeff, Finset.sum_range_succ, rpPref]

theorem rpCoeff_five (F : MixedCasimirFormalBlock Δ ℓ δ) :
    F.rpCoeff 5 = rpPref δ 5 * F.levelSum 0 + rpPref δ 4 * F.levelSum 1 +
      rpPref δ 3 * F.levelSum 2 + rpPref δ 2 * F.levelSum 3 + rpPref δ 1 * F.levelSum 4 +
      F.levelSum 5 := by
  simp [rpCoeff, Finset.sum_range_succ, rpPref]

end MixedCasimirFormalBlock

end MixedCasimirFormal

/-! ### Cleared forms of the closed-form ratios -/

section ClearedRatios

/-- `rpD6 > 0` above unitarity. -/
theorem rpD6_pos {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) : 0 < rpD6 Δ ℓ := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  unfold rpD6
  have h1 : 0 < Δ - ℓ - 1 := by linarith
  have h2 : 0 < Δ - ℓ := by linarith
  have h3 : 0 < Δ - ℓ + 1 := by linarith
  have h4 : 0 < Δ + ℓ := by linarith
  have h5 : 0 < Δ + ℓ + 1 := by linarith
  have h6 : 0 < Δ + ℓ + 2 := by linarith
  have h7 : 0 < 2 * Δ - 1 := by linarith
  positivity

/-- `b₁^{RP}` times its denominator. -/
theorem rpB1_mul {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB1 Δ ℓ δ * ((2 * (ℓ : ℝ) + 1) * (Δ + ℓ) * (Δ - ℓ - 1)) =
      2 * δ ^ 2 * (((ℓ : ℝ) + 1) * (Δ - ℓ - 1) + (ℓ : ℝ) * (Δ + ℓ)) := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have h1 : Δ + ℓ ≠ 0 := by linarith
  have h2 : Δ - ℓ - 1 ≠ 0 := by linarith
  have h3 : 2 * (ℓ : ℝ) + 1 ≠ 0 := by linarith
  unfold rpB1
  rw [div_add_div _ _ h1 h2, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero h3 (mul_ne_zero h1 h2))]
  ring

/-- `b₁^{RP}` at spin `0` times `Δ`. -/
theorem rpB1_zero_mul {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) : rpB1 Δ 0 δ * Δ = 2 * δ ^ 2 := by
  rw [rpB1_scalar, div_mul_cancel₀ _ (by linarith : Δ ≠ 0)]

/-- `b₂^{RP}` times its denominator. -/
theorem rpB2_mul {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB2 Δ ℓ δ * ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) =
      (Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1) +
        (Δ - ℓ - 1) ^ 2 * (Δ - 1) * (Δ + ℓ) ^ 2 + 4 * δ ^ 2 * Δ * (Δ - 1) * (Δ - ℓ - 1) * (Δ + ℓ) +
        4 * δ ^ 4 * Δ ^ 2 * (Δ - 1) := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have h1 : Δ - ℓ - 1 ≠ 0 := by linarith
  have h2 : Δ - ℓ ≠ 0 := by linarith
  have h3 : Δ + ℓ ≠ 0 := by linarith
  have h4 : Δ + ℓ + 1 ≠ 0 := by linarith
  have h5 : 2 * Δ - 1 ≠ 0 := by linarith
  unfold rpB2
  rw [casimir3d_b2_closed_form Δ ℓ h5 h4 h2]
  have e1 : (Δ - ℓ - 1) * (Δ - 1) * (Δ + ℓ) / ((Δ + ℓ + 1) * (2 * Δ - 1) * (Δ - ℓ)) *
      ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) =
      (Δ - ℓ - 1) ^ 2 * (Δ - 1) * (Δ + ℓ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero h4 h5) h2)]
    ring
  have e2 : 4 * δ ^ 2 * Δ * (Δ - 1) / ((Δ - ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) *
      ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) =
      4 * δ ^ 2 * Δ * (Δ - 1) * (Δ - ℓ - 1) * (Δ + ℓ) := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero h2 h4) h5)]
    ring
  have e3 : 4 * δ ^ 4 * Δ ^ 2 * (Δ - 1) /
      ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) *
      ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) =
      4 * δ ^ 4 * Δ ^ 2 * (Δ - 1) :=
    div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5)
  rw [add_mul, add_mul, add_mul, one_mul, e1, e2, e3]

/-- Scalar `b₂^{RP}` times its denominator. -/
theorem rpB2Scalar_mul {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB2Scalar Δ δ * ((Δ + 1) * (2 * Δ - 1)) =
      (Δ + 1) * (2 * Δ - 1) + (Δ - 1 + 2 * δ ^ 2) ^ 2 := by
  have h1 : Δ + 1 ≠ 0 := by linarith
  have h2 : 2 * Δ - 1 ≠ 0 := by linarith
  unfold rpB2Scalar
  rw [add_mul, one_mul, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]

/-- `b₃^{RP}` times its denominator. -/
theorem rpB3_mul {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB3 Δ ℓ δ * (3 * rpD6 Δ ℓ) = δ ^ 2 * rpB3Num Δ ℓ δ := by
  unfold rpB3
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (rpD6_pos hΔ).ne')]

/-- Scalar `b₃^{RP}` times its denominator. -/
theorem rpB3Scalar_mul {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB3Scalar Δ δ * (3 * Δ * (Δ + 2) * (2 * Δ - 1)) =
      δ ^ 2 * (2 * (15 * Δ ^ 2 - 3 * Δ - 2) + 8 * (3 * Δ - 2) * δ ^ 2 + 8 * δ ^ 4) := by
  have h1 : Δ ≠ 0 := by linarith
  have h2 : Δ + 2 ≠ 0 := by linarith
  have h3 : 2 * Δ - 1 ≠ 0 := by linarith
  unfold rpB3Scalar
  rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3)]

/-- `b₄^{RP}` times its denominator. -/
theorem rpB4_mul {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB4 Δ ℓ δ * (6 * rpD8 Δ ℓ) = rpN4 Δ ((ℓ : ℝ) * (ℓ + 1)) (δ ^ 2) := by
  unfold rpB4
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (rpD8_pos hΔ).ne')]

/-- Scalar `b₄^{RP}` times its denominator. -/
theorem rpB4Scalar_mul {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB4Scalar Δ δ * (6 * Δ * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1)) =
      rpN4Scalar Δ (δ ^ 2) := by
  have : 6 * Δ * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1) ≠ 0 := by
    have h1 : 0 < Δ := by linarith
    have h2 : 0 < 2 * Δ - 1 := by linarith
    positivity
  unfold rpB4Scalar
  rw [div_mul_cancel₀ _ this]

/-- `b₅^{RP}` times its denominator. -/
theorem rpB5_mul {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB5 Δ ℓ δ * (15 * rpD10 Δ ℓ) = rpN5 Δ ((ℓ : ℝ) * (ℓ + 1)) (δ ^ 2) := by
  unfold rpB5
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (rpD10_pos hΔ).ne')]

/-- Scalar `b₅^{RP}` times its denominator. -/
theorem rpB5Scalar_mul {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB5Scalar Δ δ * (15 * Δ * (Δ + 1) * (Δ + 2) * (Δ + 4) * (2 * Δ - 1) * (2 * Δ + 1)) =
      rpN5Scalar Δ (δ ^ 2) := by
  have : 15 * Δ * (Δ + 1) * (Δ + 2) * (Δ + 4) * (2 * Δ - 1) * (2 * Δ + 1) ≠ 0 := by
    have h1 : 0 < Δ := by linarith
    have h2 : 0 < 2 * Δ - 1 := by linarith
    positivity
  unfold rpB5Scalar
  rw [div_mul_cancel₀ _ this]

end ClearedRatios

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
