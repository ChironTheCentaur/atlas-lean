/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4

/-!
# The `d = 3` Casimir equation on `(ρ, ρ̄)` series: `b_1`, `b_2`, `b_4` without ratio fields

`Bootstrap3DHighOrder` and `Bootstrap3DHighOrderB4` take the radial ratios of a 3D block as
structure fields: `hc1_eq : c_1 = b_2(Δ, ℓ) c_0` and `hc2_eq : c_2 = b_4(Δ, ℓ) c_0`, with `b_4`
found outside Lean. This module derives them from the `d = 3` Dolan–Osborn quadratic Casimir
equation, written on formal `(ρ, ρ̄)` series.

* `casimir_monomial_symbol`: on `ρ^μ ρ̄^ν` the cleared-denominator Casimir operator is
  `ρ^μ ρ̄^ν` times an eight-term polynomial in `(ρ, ρ̄)` (the chain-rule ratios `F_z / F`,
  `F_zz / F` of a monomial are written out explicitly).
* `CasimirFormalBlock Δ ℓ`: coefficients `a n m` of `ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}` with
  spin-`ℓ` support and every coefficient equation `casEqn = 0`. Nothing about ratios is assumed.
  `levelSum n` is the diagonal (`ρ = ρ̄`) coefficient of `ρ^{Δ + n}`.
* Spins `0, 2, 4`, for every `Δ` in the unitary range (with the exceptions below):
  `levelSum 1 = 0` (`b_1 = 0`), `levelSum 2 = b_2 · levelSum 0`,
  `levelSum 4 = b_4 · levelSum 0`, with `b_2 = casimir3d_b2` and `b_4 = casimir3d_b4` exactly as
  defined in the earlier modules.
* `bootstrap3d_ising_lambda7_pde_gap_and_nu_bound`: the `Δ_ε < 73/50`, `ν < 50/77` bound of
  `Bootstrap3DHighOrderB4` for crossing solutions whose blocks carry a formal Casimir series.

## Method

Each ratio theorem is a linear-algebra certificate: polynomial multipliers `λ_r(Δ)` with
`∑ λ_r · (equation r) = Q(Δ) · (den · levelSum k - num · levelSum 0)`, checked by
`linear_combination`; then `Q(Δ) ≠ 0` on the stated range. The multipliers were computed by an
exact rational-function row reduction outside Lean; the proof only checks the identity. Each
equation row is its own lemma (`row_spin*`), obtained from `eqn` by unfolding `casEqn`.

## Exceptions, and why they are needed

The quadratic Casimir alone does not determine a block. At a *level-2 resonance*
(`casimirB2Resonant`: `casimir3d (Δ + 2) j = casimir3d Δ ℓ` for an even `j ≤ ℓ - 4`) a second
formal solution exists and `c_1 / c_0` is not fixed. For spin `4` this happens at `Δ = 11/2`
(`casimirB2Resonant_spin4`), inside the unitarity range, so `levelSum_two_eq_spin4` and
`levelSum_four_eq_spin4` assume `Δ ≠ 11/2`. Likewise `b_1 = 0` fails at the conserved-current
point `Δ = ℓ + 1` (`ℓ = 2, 4`) and at `Δ = 10` for `ℓ = 4`, so those are excluded. No other
point of the unitarity range is excluded. (The rank of the truncated system was checked at these
points outside Lean: the target is undetermined there and determined at the spurious roots of
other certificates.)

## What is left as hypotheses

| module | radial-ratio hypotheses | bound |
|---|---|---|
| `Bootstrap3DHighOrder` | `hc1_eq` (all blocks) | `Δ_ε < 38/25` |
| `Bootstrap3DHighOrderB4` | `hc1_eq`, `hc2_eq` (all blocks) | `Δ_ε < 73/50` |
| this module | `hc1_resonant`; `CasimirFormalB2Exact ℓ` for even `ℓ ≥ 6` | `Δ_ε < 73/50` |

Both give `Δ_ε < 73/50`. Here `hc2_eq` is gone entirely (it is only used for scalars, where it is
proved) and `hc1_eq` is proved for spins `0, 2, 4` off resonances. `CasimirFormalB2Exact ℓ` is
the named gap: the same `b_2` statement for general `ℓ`, proved here for `ℓ = 2, 4`. In exchange
the blocks carry `formal` and `hc_diag : c_k = levelSum (2k)`, i.e. the radial coefficients are
the diagonal sums of a formal Casimir solution. That the actual conformal block has such an
expansion (convergence, termwise differentiation) is not formalised, nor is the quartic Casimir,
which would remove the resonances. The transverse slices `G_2, G_4, G_6` already solved from the
`y`-expansion in `Bootstrap3DHighOrder` are not touched.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. The Casimir operator on `(ρ, ρ̄)` monomials and the formal equations -/

section CasimirFormal

/-- One term of the Dolan–Osborn Casimir operator on a `(ρ, ρ̄)` monomial. The monomial
`ρ^μ ρ̄^ν` with `μ = (Δ + n + m) / 2`, `ν = (Δ + n - m) / 2` (level `n`, angular index `m`) is
sent by the cleared-denominator operator to `ρ^μ ρ̄^ν · ∑ s (C - 2μ² + pμ - 2ν² + qν) ρ^i ρ̄^j`
over eight shifts `(i, j)`; `casTerm` is the `(s, p, q)` term times the coefficient `a n m`. -/
def casTerm (Δ : ℝ) (ℓ : ℕ) (s p q : ℝ) (a : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  s * (casimir3d Δ ℓ - 2 * ((Δ + n + m) / 2) ^ 2 + p * ((Δ + n + m) / 2) -
    2 * ((Δ + n - m) / 2) ^ 2 + q * ((Δ + n - m) / 2)) * a n m

/-- Coefficient of `ρ^{(Δ + N + m)/2} ρ̄^{(Δ + N - m)/2}` in the cleared-denominator Casimir
operator `(z - z̄)(D_z + D_z̄ - C/2) + z z̄ ((1 - z) ∂_z - (1 - z̄) ∂_z̄)` applied to the formal
series `∑ a n m ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}` (eigenvalue `C = casimir3d Δ ℓ`). The eight
terms are
the shifts `(i, j) = (0,1), (1,0), (0,3), (3,0), (1,4), (4,1), (3,4), (4,3)`; see
`casimir_monomial_symbol`. -/
def casEqn (Δ : ℝ) (ℓ : ℕ) (a : ℤ → ℤ → ℝ) (N m : ℤ) : ℝ :=
  casTerm Δ ℓ 2 4 2 a (N - 1) (m + 1) + casTerm Δ ℓ (-2) 2 4 a (N - 1) (m - 1) +
  casTerm Δ ℓ (-2) 4 (-2) a (N - 3) (m + 3) + casTerm Δ ℓ 2 (-2) 4 a (N - 3) (m - 3) +
  casTerm Δ ℓ 2 2 (-4) a (N - 5) (m + 3) + casTerm Δ ℓ (-2) (-4) 2 a (N - 5) (m - 3) +
  casTerm Δ ℓ (-2) (-2) (-4) a (N - 7) (m + 1) + casTerm Δ ℓ 2 (-4) (-2) a (N - 7) (m - 1)

/-- A formal `(ρ, ρ̄)` solution of the `d = 3` Casimir equation with eigenvalue
`casimir3d Δ ℓ`, of spin-`ℓ` shape: `g = ∑ a n m ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}` with
`a n m = 0` unless `n ≥ 0`, `|m| ≤ ℓ + n` and `n + m` even (level `n` contains the Gegenbauer
degrees `≤ ℓ + n` only). No ratio between levels is assumed. -/
structure CasimirFormalBlock (Δ : ℝ) (ℓ : ℕ) where
  /-- Coefficient of `ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}`. -/
  a : ℤ → ℤ → ℝ
  /-- Spin-`ℓ` support. -/
  support : ∀ n m : ℤ, a n m ≠ 0 →
    0 ≤ n ∧ -((ℓ : ℤ) + n) ≤ m ∧ m ≤ (ℓ : ℤ) + n ∧ (n + m) % 2 = 0
  /-- Every coefficient of the Casimir equation vanishes. -/
  eqn : ∀ N m : ℤ, casEqn Δ ℓ a N m = 0

/-- Diagonal (`ρ = ρ̄`) sum of level `n`: the coefficient of `ρ^{Δ + n}` on `z = z̄`. -/
def CasimirFormalBlock.levelSum {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + n + 1), F.a n (2 * (k : ℤ) - ((ℓ : ℤ) + n))

/-- Coefficients outside the spin-`ℓ` support vanish. -/
theorem CasimirFormalBlock.a_eq_zero {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ) {n m : ℤ}
    (h : ¬ (0 ≤ n ∧ -((ℓ : ℤ) + n) ≤ m ∧ m ≤ (ℓ : ℤ) + n ∧ (n + m) % 2 = 0)) :
    F.a n m = 0 := by
  by_contra hne
  exact h (F.support n m hne)

/-- **The Casimir operator on a `(ρ, ρ̄)` monomial.** Write `z = Z(r)`, `z̄ = Z(s)` with
`Z(x) = 4x / (1 + x)²` (so `r = ρ(z)`, `s = ρ(z̄)`), `Z' = 4(1 - x)/(1 + x)³`,
`Z'' = (8x - 16)/(1 + x)⁴`. For `F(z, z̄) = r^μ s^ν` the chain rule gives
`F_z / F = (μ / r) / Z'(r)` and `F_zz / F = (μ(μ - 1)/r² - Z''(r) F_z/F) / Z'(r)²` (and the same in
`s, ν`). With these, the Dolan–Osborn operator
`(z - z̄)(D_z + D_z̄ - C/2) + z z̄ ((1 - z) ∂_z - (1 - z̄) ∂_z̄)`, `D_z = z²(1 - z)∂_z² - z²∂_z`,
divided by `F`, equals the eight-term symbol of `casEqn` over `(r - 1)(r + 1)³(s - 1)(s + 1)³`. -/
theorem casimir_monomial_symbol (μ ν C r s : ℝ) (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s)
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
    ((z - zb) * (z ^ 2 * (1 - z) * fzz - z ^ 2 * fz + zb ^ 2 * (1 - zb) * gzz - zb ^ 2 * gz -
        C / 2) + z * zb * ((1 - z) * fz - (1 - zb) * gz)) *
      ((r - 1) * (r + 1) ^ 3 * (s - 1) * (s + 1) ^ 3) =
    2 * (C - 2 * μ ^ 2 + 4 * μ - 2 * ν ^ 2 + 2 * ν) * s -
      2 * (C - 2 * μ ^ 2 + 2 * μ - 2 * ν ^ 2 + 4 * ν) * r -
      2 * (C - 2 * μ ^ 2 + 4 * μ - 2 * ν ^ 2 - 2 * ν) * s ^ 3 +
      2 * (C - 2 * μ ^ 2 - 2 * μ - 2 * ν ^ 2 + 4 * ν) * r ^ 3 +
      2 * (C - 2 * μ ^ 2 + 2 * μ - 2 * ν ^ 2 - 4 * ν) * r * s ^ 4 -
      2 * (C - 2 * μ ^ 2 - 4 * μ - 2 * ν ^ 2 + 2 * ν) * r ^ 4 * s -
      2 * (C - 2 * μ ^ 2 - 2 * μ - 2 * ν ^ 2 - 4 * ν) * r ^ 3 * s ^ 4 +
      2 * (C - 2 * μ ^ 2 - 4 * μ - 2 * ν ^ 2 - 2 * ν) * r ^ 4 * s ^ 3 := by
  intro Z Z1 Z2 fz fzz gz gzz z zb
  have hr0 : r ≠ 0 := hr.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hr1' : 1 - r ≠ 0 := by linarith
  have hs1' : 1 - s ≠ 0 := by linarith
  have hrp : 1 + r ≠ 0 := by linarith
  have hsp : 1 + s ≠ 0 := by linarith
  simp only [z, zb, Z, Z1, Z2, fz, fzz, gz, gzz]
  field_simp
  ring

/-- `(1 + X / Y) d = d + X` when `Y = d ≠ 0`. -/
theorem one_add_div_mul_eq {X Y d : ℝ} (hY : Y ≠ 0) (h : Y = d) : (1 + X / Y) * d = d + X := by
  subst h
  field_simp

end CasimirFormal

/-! ## B. Spins `0`, `2`, `4`: `b_1 = 0`, `b_2`, `b_4` from the formal equations -/

section CasimirFormalSpins

theorem CasimirFormalBlock.levelSum_spin0_0 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    F.levelSum 0 = F.a 0 0 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin0_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    F.levelSum 1 = F.a 1 (-1) + F.a 1 1 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin0_2 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    F.levelSum 2 = F.a 2 (-2) + F.a 2 0 + F.a 2 2 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin0_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    F.levelSum 3 = F.a 3 (-3) + F.a 3 (-1) + F.a 3 1 + F.a 3 3 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin0_4 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    F.levelSum 4 = F.a 4 (-4) + F.a 4 (-2) + F.a 4 0 + F.a 4 2 + F.a 4 4 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.row_spin0_2_2 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (4*Δ) * F.a 1 1 = 0 := by
  have z0 : F.a (-5) 1 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) 3 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-1) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 5 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) 5 = 0 := F.a_eq_zero (by omega)
  have z6 : F.a 1 3 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 2
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 24) * z0 - (32 - 8*Δ) * z1 - (8 - 4*Δ) * z2 - (4*Δ - 32) * z3 - (24)
      * z5 - (-4*Δ - 8) * z6

theorem CasimirFormalBlock.row_spin0_2_m2 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (-4*Δ) * F.a 1 (-1) = 0 := by
  have z0 : F.a (-5) (-3) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) (-1) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-5) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 1 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) (-5) = 0 := F.a_eq_zero (by omega)
  have z6 : F.a 1 (-3) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 (-2)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 32) * z0 - (24 - 8*Δ) * z1 - (32 - 4*Δ) * z2 - (4*Δ - 8) * z3 -
      (-24) * z4 - (4*Δ + 8) * z6

/-- Spin `0`: the formal Casimir equations force level-1 sum vanishes (`b_1 = 0`). Generated
    certificate:
2 equation rows, multiplier `4*Delta`. -/
theorem CasimirFormalBlock.levelSum_one_eq_zero_spin0 {Δ : ℝ} (F : CasimirFormalBlock Δ 0)
    (hΔ : 1 / 2 < Δ) :
    F.levelSum 1 = 0 := by
  have hQ : (4 * (Δ) : ℝ) ≠ 0 :=
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (by linarith : (0 : ℝ) < Δ).ne')
  have e0 := F.row_spin0_2_2
  have e1 := F.row_spin0_2_m2
  have key : 4 * (Δ) * (F.a 1 (-1) + F.a 1 1) = 0 := by
    linear_combination (1) * e0 + (-1) * e1
  rw [F.levelSum_spin0_1]
  exact (mul_eq_zero.mp key).resolve_left hQ

theorem CasimirFormalBlock.row_spin0_3_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (-4*Δ) * F.a 0 0 + (8*Δ + 8) * F.a 2 2 = 0 := by
  have z0 : F.a (-4) 2 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 4 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 6 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 6 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 2 4 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 3
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 20) * z0 - (32 - 4*Δ) * z1 - (4) * z2 - (-40) * z3 - (4*Δ + 36) * z4
      - (-8*Δ - 20) * z5

theorem CasimirFormalBlock.row_spin0_3_m3 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (4*Δ) * F.a 0 0 + (-8*Δ - 8) * F.a 2 (-2) = 0 := by
  have z0 : F.a (-4) (-4) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) (-2) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) (-6) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 (-6) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 2 (-4) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 (-3)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 32) * z0 - (20 - 4*Δ) * z1 - (40) * z2 - (-4) * z3 - (-4*Δ - 36) *
      z4 - (8*Δ + 20) * z5

theorem CasimirFormalBlock.row_spin0_3_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (8*Δ - 4) * F.a 2 0 + (-8*Δ) * F.a 2 2 = 0 := by
  have z0 : F.a (-4) 0 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 2 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 (-2) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 0 4 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 1
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 8) * z0 - (12 - 4*Δ) * z1 - (-12) * z3 - (4 - 4*Δ) * z4 - (4*Δ + 8)
      * z5

/-- Spin `0`: the formal Casimir equations force `b_2`. Generated certificate:
3 equation rows, multiplier `8`. -/
theorem CasimirFormalBlock.levelSum_two_eq_spin0 {Δ : ℝ} (F : CasimirFormalBlock Δ 0)
    (hΔ : 1 / 2 < Δ) :
    F.levelSum 2 = casimir3d_b2 Δ 0 * F.levelSum 0 := by
  have hQ : (8 : ℝ) ≠ 0 :=
    (by norm_num : (8 : ℝ) ≠ 0)
  have e0 := F.row_spin0_3_3
  have e1 := F.row_spin0_3_m3
  have e2 := F.row_spin0_3_1
  have key : 8 * ((2*Δ^3 + Δ^2 - Δ) * (F.a 2 (-2) + F.a 2 0 + F.a 2 2)) = 8 * ((3*Δ^3 - Δ^2) * (F.a
      0 0)) := by
    linear_combination (4*Δ^2 - Δ) * e0 + (-2*Δ^2 + Δ) * e1 + (2*Δ^2 + 2*Δ) * e2
  rw [F.levelSum_spin0_2]
  rw [F.levelSum_spin0_0]
  have hd0 : (Δ + 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 1).ne'
  have hd1 : (2*Δ - 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ - 1).ne'
  have hd2 : (Δ : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ).ne'
  have hden : ((Δ + 1) * (2*Δ - 1) * (Δ) : ℝ) ≠ 0 := (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)
  have hb : casimir3d_b2 Δ 0 * ((Δ + 1) * (2*Δ - 1) * (Δ)) = 3*Δ^3 - Δ^2 := by
    rw [casimir3d_b2_closed_form Δ 0 (by intro h; apply hd1; linear_combination h)
      (by intro h; apply hd0; linear_combination h) (by intro h; apply hd2; linear_combination h)]
    rw [one_add_div_mul_eq (by intro h; apply hden; push_cast at h; linear_combination h)
      (by push_cast; ring)]
    push_cast
    ring
  have key2 := mul_left_cancel₀ hQ key
  apply mul_left_cancel₀ hden
  linear_combination key2 - (F.a 0 0) * hb

theorem CasimirFormalBlock.row_spin0_5_m1 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (12*Δ) * F.a 2 2 + (16*Δ + 12) * F.a 4 (-2) + (-16*Δ - 8) * F.a 4 0 = 0 := by
  have z0 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-4) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 0 2 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 2 (-4) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-1)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ) * z0 - (4*Δ - 4) * z1 - (8*Δ + 8) * z2 - (4 - 8*Δ) * z3 - (-12*Δ -
      12) * z4

theorem CasimirFormalBlock.row_spin0_5_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (8*Δ) * F.a 0 0 + (-12*Δ - 4) * F.a 2 0 + (16*Δ + 20) * F.a 4 2 + (-16*Δ - 32) * F.a 4 4 = 0 :=
        by
  have z0 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 6 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 6 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 3
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 8) * z0 - (4*Δ + 20) * z1 - (-8*Δ - 36) * z2 - (12*Δ + 40) * z3

theorem CasimirFormalBlock.row_spin0_5_5 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (-12*Δ - 24) * F.a 2 2 + (16*Δ + 48) * F.a 4 4 = 0 := by
  have z0 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 6 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 2 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 0 8 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 2 8 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 4 6 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 5
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 36) * z0 - (4*Δ + 56) * z1 - (8*Δ + 20) * z2 - (-8*Δ - 80) * z3 -
      (12*Δ + 84) * z4 - (-16*Δ - 68) * z5

theorem CasimirFormalBlock.row_spin0_5_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (-12*Δ) * F.a 2 (-2) + (16*Δ + 8) * F.a 4 0 + (-16*Δ - 12) * F.a 4 2 = 0 := by
  have z0 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-2) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 0 4 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 2 4 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 1
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4 - 4*Δ) * z0 - (4*Δ) * z1 - (8*Δ - 4) * z2 - (-8*Δ - 8) * z3 - (12*Δ +
      12) * z4

theorem CasimirFormalBlock.row_spin0_5_m3 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (-8*Δ) * F.a 0 0 + (12*Δ + 4) * F.a 2 0 + (16*Δ + 32) * F.a 4 (-4) + (-16*Δ - 20) * F.a 4 (-2) =
        0 := by
  have z0 : F.a (-2) (-4) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-6) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 (-6) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-3)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 20) * z0 - (4*Δ + 8) * z1 - (8*Δ + 36) * z2 - (-12*Δ - 40) * z3

theorem CasimirFormalBlock.row_spin0_3_m1 {Δ : ℝ} (F : CasimirFormalBlock Δ 0) :
    (8*Δ) * F.a 2 (-2) + (4 - 8*Δ) * F.a 2 0 = 0 := by
  have z0 : F.a (-4) (-2) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 0 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) (-4) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 (-4) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 0 2 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 (-1)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 12) * z0 - (8 - 4*Δ) * z1 - (12) * z2 - (-4*Δ - 8) * z4 - (4*Δ - 4)
      * z5

/-- Spin `0`: the formal Casimir equations force `b_4`. Generated certificate:
8 equation rows, multiplier `16*(4*Delta + 3)*(4*Delta + 5)`. -/
theorem CasimirFormalBlock.levelSum_four_eq_spin0 {Δ : ℝ} (F : CasimirFormalBlock Δ 0)
    (hΔ : 1 / 2 < Δ) :
    F.levelSum 4 = casimir3d_b4 Δ 0 * F.levelSum 0 := by
  have hQ : (16 * (4*Δ + 3) * (4*Δ + 5) : ℝ) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) (by linarith : (0 : ℝ) < 4*Δ + 3).ne')
        (by linarith : (0 : ℝ) < 4*Δ + 5).ne')
  have e0 := F.row_spin0_5_m1
  have e1 := F.row_spin0_5_3
  have e2 := F.row_spin0_5_5
  have e3 := F.row_spin0_5_1
  have e4 := F.row_spin0_5_m3
  have e5 := F.row_spin0_3_3
  have e6 := F.row_spin0_3_m3
  have e7 := F.row_spin0_3_m1
  have key : 16 * (4*Δ + 3) * (4*Δ + 5) * ((8*Δ^6 + 48*Δ^5 + 86*Δ^4 + 36*Δ^3 - 22*Δ^2 - 12*Δ) * (F.a
      4 (-4) + F.a 4 (-2) + F.a 4 0 + F.a 4 2 + F.a 4 4)) = 16 * (4*Δ + 3) * (4*Δ + 5) * ((15*Δ^6 +
      65*Δ^5 + 71*Δ^4 - Δ^3 - 6*Δ^2) * (F.a 0 0)) := by
    linear_combination (256*Δ^7 + 1760*Δ^6 + 4168*Δ^5 + 3848*Δ^4 + 502*Δ^3 - 1072*Δ^2 - 390*Δ) * e0
        + (512*Δ^7 + 3392*Δ^6 + 7552*Δ^5 + 6268*Δ^4 + 426*Δ^3 - 1764*Δ^2 - 594*Δ) * e1 + (640*Δ^7 +
        3520*Δ^6 + 6808*Δ^5 + 4996*Δ^4 + 64*Δ^3 - 1460*Δ^2 - 456*Δ) * e2 + (384*Δ^7 + 2720*Δ^6 +
        6720*Δ^5 + 6620*Δ^4 + 1206*Δ^3 - 1780*Δ^2 - 750*Δ) * e3 + (128*Δ^7 + 768*Δ^6 + 1496*Δ^5 +
        1056*Δ^4 - 22*Δ^3 - 312*Δ^2 - 90*Δ) * e4 + (576*Δ^7 + 3984*Δ^6 + 10536*Δ^5 + 11610*Δ^4 +
        2721*Δ^3 - 3111*Δ^2 - 1368*Δ) * e5 + (-1152*Δ^7 - 7344*Δ^6 - 15340*Δ^5 - 11738*Δ^4 -
        1923*Δ^3 + 621*Δ^2) * e6 + (-576*Δ^7 - 4416*Δ^6 - 12604*Δ^5 - 17148*Δ^4 - 11852*Δ^3 -
        3972*Δ^2 - 504*Δ) * e7
  rw [F.levelSum_spin0_4]
  rw [F.levelSum_spin0_0]
  have hd0 : (Δ + 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 1).ne'
  have hd1 : (Δ + 3 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 3).ne'
  have hd2 : (2*Δ - 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ - 1).ne'
  have hd3 : (2*Δ + 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ + 1).ne'
  have hd4 : (Δ : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ).ne'
  have hd5 : (Δ + 2 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 2).ne'
  have hden : (2 * (Δ + 1) * (Δ + 3) * (2*Δ - 1) * (2*Δ + 1) * (Δ) * (Δ + 2) : ℝ) ≠ 0 :=
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num :
      (2 : ℝ) ≠ 0) hd0) hd1) hd2) hd3) hd4) hd5)
  have hb : casimir3d_b4 Δ 0 * (2 * (Δ + 1) * (Δ + 3) * (2*Δ - 1) * (2*Δ + 1) * (Δ) * (Δ + 2)) =
      15*Δ^6 + 65*Δ^5 + 71*Δ^4 - Δ^3 - 6*Δ^2 := by
    unfold casimir3d_b4
    rw [one_add_div_mul_eq (by intro h; apply hden; push_cast at h; linear_combination h)
      (by push_cast; ring)]
    push_cast
    ring
  have key2 := mul_left_cancel₀ hQ key
  apply mul_left_cancel₀ hden
  linear_combination key2 - (F.a 0 0) * hb

theorem CasimirFormalBlock.levelSum_spin2_0 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    F.levelSum 0 = F.a 0 (-2) + F.a 0 0 + F.a 0 2 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin2_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    F.levelSum 1 = F.a 1 (-3) + F.a 1 (-1) + F.a 1 1 + F.a 1 3 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin2_2 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    F.levelSum 2 = F.a 2 (-4) + F.a 2 (-2) + F.a 2 0 + F.a 2 2 + F.a 2 4 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin2_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    F.levelSum 3 = F.a 3 (-5) + F.a 3 (-3) + F.a 3 (-1) + F.a 3 1 + F.a 3 3 + F.a 3 5 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin2_4 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    F.levelSum 4 = F.a 4 (-6) + F.a 4 (-4) + F.a 4 (-2) + F.a 4 0 + F.a 4 2 + F.a 4 4 + F.a 4 6 :=
        by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.row_spin2_2_4 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (4*Δ + 8) * F.a 1 3 = 0 := by
  have z0 : F.a (-5) 3 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) 5 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) 1 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 7 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) 7 = 0 := F.a_eq_zero (by omega)
  have z6 : F.a 1 5 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 4
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 32) * z0 - (48 - 8*Δ) * z1 - (8 - 4*Δ) * z2 - (4*Δ - 56) * z3 - (48)
      * z5 - (-4*Δ - 24) * z6

theorem CasimirFormalBlock.row_spin2_2_m4 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (-4*Δ - 8) * F.a 1 (-3) = 0 := by
  have z0 : F.a (-5) (-5) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) (-3) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-7) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) (-1) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) (-7) = 0 := F.a_eq_zero (by omega)
  have z6 : F.a 1 (-5) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 (-4)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 48) * z0 - (32 - 8*Δ) * z1 - (56 - 4*Δ) * z2 - (4*Δ - 8) * z3 -
      (-48) * z4 - (4*Δ + 24) * z6

theorem CasimirFormalBlock.row_spin2_2_2 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (4*Δ - 12) * F.a 1 1 + (4 - 4*Δ) * F.a 1 3 = 0 := by
  have z0 : F.a (-5) 1 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) 3 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-1) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 5 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) (-1) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) 5 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 2
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 12) * z0 - (20 - 8*Δ) * z1 - (-4*Δ - 4) * z2 - (4*Δ - 20) * z3 -
      (12) * z4 - (12) * z5

theorem CasimirFormalBlock.row_spin2_2_m2 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (4*Δ - 4) * F.a 1 (-3) + (12 - 4*Δ) * F.a 1 (-1) = 0 := by
  have z0 : F.a (-5) (-3) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) (-1) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-5) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 1 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) (-5) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) 1 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 (-2)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 20) * z0 - (12 - 8*Δ) * z1 - (20 - 4*Δ) * z2 - (4*Δ + 4) * z3 -
      (-12) * z4 - (-12) * z5

/-- Spin `2`: the formal Casimir equations force level-1 sum vanishes (`b_1 = 0`). Generated
    certificate:
4 equation rows, multiplier `4*(Delta - 3)*(Delta + 2)`. -/
theorem CasimirFormalBlock.levelSum_one_eq_zero_spin2 {Δ : ℝ} (F : CasimirFormalBlock Δ 2)
    (hΔ : (3 : ℝ) < Δ) (hne0 : Δ ≠ 3) :
    F.levelSum 1 = 0 := by
  have hQ : (4 * (Δ - 3) * (Δ + 2) : ℝ) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (fun h => hne0 (by linarith) : (Δ - 3 : ℝ)
        ≠ 0)) (by linarith : (0 : ℝ) < Δ + 2).ne')
  have e0 := F.row_spin2_2_4
  have e1 := F.row_spin2_2_m4
  have e2 := F.row_spin2_2_2
  have e3 := F.row_spin2_2_m2
  have key : 4 * (Δ - 3) * (Δ + 2) * (F.a 1 (-3) + F.a 1 (-1) + F.a 1 1 + F.a 1 3) = 0 := by
    linear_combination (2*Δ - 4) * e0 + (4 - 2*Δ) * e1 + (Δ + 2) * e2 + (-Δ - 2) * e3
  rw [F.levelSum_spin2_1]
  exact (mul_eq_zero.mp key).resolve_left hQ

theorem CasimirFormalBlock.row_spin2_3_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (12 - 4*Δ) * F.a 0 0 + (8*Δ - 4) * F.a 2 2 + (-8*Δ - 8) * F.a 2 4 = 0 := by
  have z0 : F.a (-4) 2 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 4 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 6 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 6 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 3
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 8) * z0 - (20 - 4*Δ) * z1 - (-8) * z2 - (-28) * z3 - (4*Δ + 24) * z4

theorem CasimirFormalBlock.row_spin2_3_m3 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (4*Δ - 12) * F.a 0 0 + (8*Δ + 8) * F.a 2 (-4) + (4 - 8*Δ) * F.a 2 (-2) = 0 := by
  have z0 : F.a (-4) (-4) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) (-2) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) (-6) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 (-6) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 (-3)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 20) * z0 - (8 - 4*Δ) * z1 - (28) * z2 - (8) * z3 - (-4*Δ - 24) * z4

theorem CasimirFormalBlock.row_spin2_1_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (-12) * F.a 0 0 + (8) * F.a 0 2 = 0 := by
  have z0 : F.a (-6) 0 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-6) 2 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-4) (-2) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-4) 4 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 1 1
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (12*Δ - 24) * z0 - (28 - 12*Δ) * z1 - (8 - 8*Δ) * z2 - (8*Δ - 20) * z3 -
      (4*Δ + 4) * z4 - (8 - 4*Δ) * z5

theorem CasimirFormalBlock.row_spin2_1_m1 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (-8) * F.a 0 (-2) + (12) * F.a 0 0 = 0 := by
  have z0 : F.a (-6) (-2) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-6) 0 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-4) (-4) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-4) 2 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-2) (-4) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 1 (-1)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (12*Δ - 28) * z0 - (24 - 12*Δ) * z1 - (20 - 8*Δ) * z2 - (8*Δ - 8) * z3 -
      (4*Δ - 8) * z4 - (-4*Δ - 4) * z5

theorem CasimirFormalBlock.row_spin2_3_5 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (-4*Δ - 8) * F.a 0 2 + (8*Δ + 24) * F.a 2 4 = 0 := by
  have z0 : F.a (-4) 4 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 6 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 8 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 8 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 2 6 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 5
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 36) * z0 - (56 - 4*Δ) * z1 - (12) * z2 - (-72) * z3 - (4*Δ + 68) *
      z4 - (-8*Δ - 44) * z5

theorem CasimirFormalBlock.row_spin2_3_m5 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (4*Δ + 8) * F.a 0 (-2) + (-8*Δ - 24) * F.a 2 (-4) = 0 := by
  have z0 : F.a (-4) (-6) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) (-4) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) (-8) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 (-8) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 2 (-6) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 (-5)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 56) * z0 - (36 - 4*Δ) * z1 - (72) * z2 - (-12) * z3 - (-4*Δ - 68) *
      z4 - (8*Δ + 44) * z5

theorem CasimirFormalBlock.row_spin2_3_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (16 - 4*Δ) * F.a 0 (-2) + (8*Δ - 16) * F.a 2 0 + (12 - 8*Δ) * F.a 2 2 = 0 := by
  have z0 : F.a (-4) 0 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 2 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 4 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 1
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ + 4) * z0 - (-4*Δ) * z1 - (-12) * z2 - (4*Δ - 4) * z4

/-- Spin `2`: the formal Casimir equations force `b_2`. Generated certificate:
7 equation rows, multiplier `16`. -/
theorem CasimirFormalBlock.levelSum_two_eq_spin2 {Δ : ℝ} (F : CasimirFormalBlock Δ 2)
    (hΔ : (3 : ℝ) ≤ Δ) :
    F.levelSum 2 = casimir3d_b2 Δ 2 * F.levelSum 0 := by
  have hQ : (16 : ℝ) ≠ 0 :=
    (by norm_num : (16 : ℝ) ≠ 0)
  have e0 := F.row_spin2_3_3
  have e1 := F.row_spin2_3_m3
  have e2 := F.row_spin2_1_1
  have e3 := F.row_spin2_1_m1
  have e4 := F.row_spin2_3_5
  have e5 := F.row_spin2_3_m5
  have e6 := F.row_spin2_3_1
  have key : 16 * ((2*Δ^3 + Δ^2 - 13*Δ + 6) * (F.a 2 (-4) + F.a 2 (-2) + F.a 2 0 + F.a 2 2 + F.a 2
      4)) = 16 * ((3*Δ^3 - Δ^2 - 18*Δ + 12) * (F.a 0 (-2) + F.a 0 0 + F.a 0 2)) := by
    linear_combination (8*Δ^2 + 10*Δ - 42) * e0 + (-4*Δ^2 - 4*Δ + 24) * e1 + (6*Δ^2 + 15*Δ - 34) *
        e2 + (3*Δ + 16) * e3 + (12*Δ^2 - 16*Δ - 10) * e4 + (-8*Δ^2 + 14*Δ + 4) * e5 + (4*Δ^2 + 10*Δ
        - 6) * e6
  rw [F.levelSum_spin2_2]
  rw [F.levelSum_spin2_0]
  have hd0 : (Δ + 3 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 3).ne'
  have hd1 : (2*Δ - 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ - 1).ne'
  have hd2 : (Δ - 2 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ - 2).ne'
  have hden : ((Δ + 3) * (2*Δ - 1) * (Δ - 2) : ℝ) ≠ 0 := (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)
  have hb : casimir3d_b2 Δ 2 * ((Δ + 3) * (2*Δ - 1) * (Δ - 2)) = 3*Δ^3 - Δ^2 - 18*Δ + 12 := by
    rw [casimir3d_b2_closed_form Δ 2 (by intro h; apply hd1; linear_combination h)
      (by intro h; apply hd0; linear_combination h) (by intro h; apply hd2; linear_combination h)]
    rw [one_add_div_mul_eq (by intro h; apply hden; push_cast at h; linear_combination h)
      (by push_cast; ring)]
    push_cast
    ring
  have key2 := mul_left_cancel₀ hQ key
  apply mul_left_cancel₀ hden
  linear_combination key2 - (F.a 0 (-2) + F.a 0 0 + F.a 0 2) * hb

theorem CasimirFormalBlock.row_spin2_5_m3 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (12 - 8*Δ) * F.a 0 0 + (12*Δ - 8) * F.a 2 0 + (16*Δ + 20) * F.a 4 (-4) + (-16*Δ - 8) * F.a 4
        (-2) = 0 := by
  have z0 : F.a (-2) (-4) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-6) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 (-6) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-3)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 8) * z0 - (4*Δ - 4) * z1 - (8*Δ + 24) * z2 - (-12*Δ - 28) * z3

theorem CasimirFormalBlock.row_spin2_5_5 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (8*Δ + 8) * F.a 0 2 + (-12*Δ - 12) * F.a 2 2 + (16*Δ + 36) * F.a 4 4 + (-16*Δ - 56) * F.a 4 6 =
        0 := by
  have z0 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 6 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 8 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 8 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 5
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 24) * z0 - (4*Δ + 44) * z1 - (-8*Δ - 68) * z2 - (12*Δ + 72) * z3

theorem CasimirFormalBlock.row_spin2_5_m7 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (12*Δ + 48) * F.a 2 (-4) + (-16*Δ - 80) * F.a 4 (-6) = 0 := by
  have z0 : F.a (-2) (-8) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) (-6) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-10) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 0 (-4) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 2 (-10) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 4 (-8) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-7)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 96) * z0 - (4*Δ + 68) * z1 - (8*Δ + 128) * z2 - (-8*Δ - 44) * z3 -
      (-12*Δ - 132) * z4 - (16*Δ + 108) * z5

theorem CasimirFormalBlock.row_spin2_5_m1 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (16 - 8*Δ) * F.a 0 2 + (-12*Δ) * F.a 2 (-4) + (12*Δ - 12) * F.a 2 2 + (16*Δ) * F.a 4 (-2) + (4 -
        16*Δ) * F.a 4 0 = 0 := by
  have z0 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-4) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-1)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (12 - 4*Δ) * z0 - (4*Δ - 16) * z1 - (8*Δ - 4) * z2

theorem CasimirFormalBlock.row_spin2_5_7 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (-12*Δ - 48) * F.a 2 4 + (16*Δ + 80) * F.a 4 6 = 0 := by
  have z0 : F.a (-2) 6 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 8 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 4 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 0 10 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 2 10 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 4 8 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 7
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 68) * z0 - (4*Δ + 96) * z1 - (8*Δ + 44) * z2 - (-8*Δ - 128) * z3 -
      (12*Δ + 132) * z4 - (-16*Δ - 108) * z5

theorem CasimirFormalBlock.row_spin2_5_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (8*Δ - 16) * F.a 0 (-2) + (12 - 12*Δ) * F.a 2 (-2) + (12*Δ) * F.a 2 4 + (16*Δ - 4) * F.a 4 0 +
        (-16*Δ) * F.a 4 2 = 0 := by
  have z0 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 4 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 1
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (16 - 4*Δ) * z0 - (4*Δ - 12) * z1 - (4 - 8*Δ) * z2

theorem CasimirFormalBlock.row_spin2_5_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 2) :
    (8*Δ - 12) * F.a 0 0 + (8 - 12*Δ) * F.a 2 0 + (16*Δ + 8) * F.a 4 2 + (-16*Δ - 20) * F.a 4 4 = 0
        := by
  have z0 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 6 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 6 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 3
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4 - 4*Δ) * z0 - (4*Δ + 8) * z1 - (-8*Δ - 24) * z2 - (12*Δ + 28) * z3

/-- Spin `2`: the formal Casimir equations force `b_4`. Generated certificate:
14 equation rows, multiplier `32*(4*Delta - 1)*(4*Delta + 5)*(4*Delta + 9)`. -/
theorem CasimirFormalBlock.levelSum_four_eq_spin2 {Δ : ℝ} (F : CasimirFormalBlock Δ 2)
    (hΔ : (3 : ℝ) ≤ Δ) :
    F.levelSum 4 = casimir3d_b4 Δ 2 * F.levelSum 0 := by
  have hQ : (32 * (4*Δ - 1) * (4*Δ + 5) * (4*Δ + 9) : ℝ) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (32 : ℝ) ≠ 0) (by linarith : (0 : ℝ) < 4*Δ
        - 1).ne') (by linarith : (0 : ℝ) < 4*Δ + 5).ne') (by linarith : (0 : ℝ) < 4*Δ + 9).ne')
  have e0 := F.row_spin2_3_m5
  have e1 := F.row_spin2_5_m3
  have e2 := F.row_spin2_1_m1
  have e3 := F.row_spin2_5_5
  have e4 := F.row_spin2_3_3
  have e5 := F.row_spin2_3_1
  have e6 := F.row_spin2_3_m3
  have e7 := F.row_spin2_5_m7
  have e8 := F.row_spin2_3_5
  have e9 := F.row_spin2_5_m1
  have e10 := F.row_spin2_5_7
  have e11 := F.row_spin2_1_1
  have e12 := F.row_spin2_5_1
  have e13 := F.row_spin2_5_3
  have key : 32 * (4*Δ - 1) * (4*Δ + 5) * (4*Δ + 9) * ((8*Δ^6 + 48*Δ^5 - 10*Δ^4 - 252*Δ^3 + 2*Δ^2 +
      60*Δ) * (F.a 4 (-6) + F.a 4 (-4) + F.a 4 (-2) + F.a 4 0 + F.a 4 2 + F.a 4 4 + F.a 4 6)) = 32 *
      (4*Δ - 1) * (4*Δ + 5) * (4*Δ + 9) * ((15*Δ^6 + 65*Δ^5 - 109*Δ^4 - 361*Δ^3 + 198*Δ^2 + 48*Δ) *
      (F.a 0 (-2) + F.a 0 0 + F.a 0 2)) := by
    linear_combination (-9216*Δ^8 - 56448*Δ^7 - 12864*Δ^6 + 268248*Δ^5 + 229596*Δ^4 - 142692*Δ^3 -
        168366*Δ^2 - 21048*Δ + 7560) * e0 + (1024*Δ^8 + 8192*Δ^7 + 10432*Δ^6 - 38272*Δ^5 - 63536*Δ^4
        + 26336*Δ^3 + 15216*Δ^2 - 4320*Δ) * e1 + (-768*Δ^8 - 4512*Δ^7 + 13184*Δ^6 + 175462*Δ^5 +
        384162*Δ^4 + 142933*Δ^3 - 187174*Δ^2 - 134244*Δ + 22680) * e2 + (5120*Δ^8 + 38400*Δ^7 +
        39744*Δ^6 - 171648*Δ^5 - 247056*Δ^4 + 42912*Δ^3 + 91600*Δ^2 - 16800*Δ) * e3 + (9216*Δ^8 +
        85632*Δ^7 + 207104*Δ^6 - 76552*Δ^5 - 758380*Δ^4 - 740340*Δ^3 - 154764*Δ^2 - 13284*Δ + 22680)
        * e4 + (4608*Δ^8 + 46848*Δ^7 + 142880*Δ^6 + 91840*Δ^5 - 157928*Δ^4 - 88528*Δ^3 + 83400*Δ^2 -
        10800*Δ) * e5 + (-4608*Δ^8 - 39552*Δ^7 - 65376*Δ^6 + 171384*Δ^5 + 434508*Δ^4 - 37188*Δ^3 -
        385764*Δ^2 - 96084*Δ + 22680) * e6 + (-1024*Δ^8 - 4352*Δ^7 + 1088*Δ^6 + 19792*Δ^5 +
        12416*Δ^4 - 8996*Δ^3 - 3156*Δ^2 + 1080*Δ) * e7 + (13824*Δ^8 + 100992*Δ^7 + 141920*Δ^6 -
        294440*Δ^5 - 692396*Δ^4 - 246964*Δ^3 + 57402*Δ^2 - 21288*Δ + 7560) * e8 + (2048*Δ^8 +
        18176*Δ^7 + 35200*Δ^6 - 58288*Δ^5 - 194048*Δ^4 - 58516*Δ^3 + 76520*Δ^2 + 17988*Δ - 7560) *
        e9 + (6144*Δ^8 + 35072*Δ^7 + 19456*Δ^6 - 155056*Δ^5 - 183920*Δ^4 + 44732*Δ^3 + 66268*Δ^2 -
        12840*Δ) * e10 + (5760*Δ^8 + 59040*Δ^7 + 151480*Δ^6 + 16022*Δ^5 - 299742*Δ^4 - 362347*Δ^3 -
        151262*Δ^2 - 35604*Δ + 22680) * e11 + (3072*Δ^8 + 27904*Δ^7 + 58304*Δ^6 - 77744*Δ^5 -
        310288*Δ^4 - 140660*Δ^3 + 104120*Δ^2 + 39588*Δ - 7560) * e12 + (4096*Δ^8 + 35328*Δ^7 +
        61312*Δ^6 - 133632*Δ^5 - 354848*Δ^4 - 16320*Δ^3 + 160416*Δ^2 - 25920*Δ) * e13
  rw [F.levelSum_spin2_4]
  rw [F.levelSum_spin2_0]
  have hd0 : (Δ + 3 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 3).ne'
  have hd1 : (Δ + 5 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 5).ne'
  have hd2 : (2*Δ - 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ - 1).ne'
  have hd3 : (2*Δ + 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ + 1).ne'
  have hd4 : (Δ - 2 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ - 2).ne'
  have hd5 : (Δ : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ).ne'
  have hden : (2 * (Δ + 3) * (Δ + 5) * (2*Δ - 1) * (2*Δ + 1) * (Δ - 2) * (Δ) : ℝ) ≠ 0 :=
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num :
      (2 : ℝ) ≠ 0) hd0) hd1) hd2) hd3) hd4) hd5)
  have hb : casimir3d_b4 Δ 2 * (2 * (Δ + 3) * (Δ + 5) * (2*Δ - 1) * (2*Δ + 1) * (Δ - 2) * (Δ)) =
      15*Δ^6 + 65*Δ^5 - 109*Δ^4 - 361*Δ^3 + 198*Δ^2 + 48*Δ := by
    unfold casimir3d_b4
    rw [one_add_div_mul_eq (by intro h; apply hden; push_cast at h; linear_combination h)
      (by push_cast; ring)]
    push_cast
    ring
  have key2 := mul_left_cancel₀ hQ key
  apply mul_left_cancel₀ hden
  linear_combination key2 - (F.a 0 (-2) + F.a 0 0 + F.a 0 2) * hb

theorem CasimirFormalBlock.levelSum_spin4_0 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    F.levelSum 0 = F.a 0 (-4) + F.a 0 (-2) + F.a 0 0 + F.a 0 2 + F.a 0 4 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin4_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    F.levelSum 1 = F.a 1 (-5) + F.a 1 (-3) + F.a 1 (-1) + F.a 1 1 + F.a 1 3 + F.a 1 5 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin4_2 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    F.levelSum 2 = F.a 2 (-6) + F.a 2 (-4) + F.a 2 (-2) + F.a 2 0 + F.a 2 2 + F.a 2 4 + F.a 2 6 :=
        by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin4_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    F.levelSum 3 = F.a 3 (-7) + F.a 3 (-5) + F.a 3 (-3) + F.a 3 (-1) + F.a 3 1 + F.a 3 3 + F.a 3 5 +
        F.a 3 7 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.levelSum_spin4_4 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    F.levelSum 4 = F.a 4 (-8) + F.a 4 (-6) + F.a 4 (-4) + F.a 4 (-2) + F.a 4 0 + F.a 4 2 + F.a 4 4 +
        F.a 4 6 + F.a 4 8 := by
  simp only [CasimirFormalBlock.levelSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem CasimirFormalBlock.row_spin4_2_m4 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (4*Δ - 4) * F.a 1 (-5) + (20 - 4*Δ) * F.a 1 (-3) = 0 := by
  have z0 : F.a (-5) (-5) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) (-3) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-7) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) (-1) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) (-7) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) (-1) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 (-4)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 20) * z0 - (4 - 8*Δ) * z1 - (28 - 4*Δ) * z2 - (4*Δ + 20) * z3 -
      (-20) * z4 - (-28) * z5

theorem CasimirFormalBlock.row_spin4_2_6 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (4*Δ + 16) * F.a 1 5 = 0 := by
  have z0 : F.a (-5) 5 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) 7 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) 3 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 9 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) 9 = 0 := F.a_eq_zero (by omega)
  have z6 : F.a 1 7 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 6
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 40) * z0 - (64 - 8*Δ) * z1 - (8 - 4*Δ) * z2 - (4*Δ - 80) * z3 - (72)
      * z5 - (-4*Δ - 40) * z6

theorem CasimirFormalBlock.row_spin4_2_m6 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (-4*Δ - 16) * F.a 1 (-5) = 0 := by
  have z0 : F.a (-5) (-7) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) (-5) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-9) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) (-3) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) (-9) = 0 := F.a_eq_zero (by omega)
  have z6 : F.a 1 (-7) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 (-6)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 64) * z0 - (40 - 8*Δ) * z1 - (80 - 4*Δ) * z2 - (4*Δ - 8) * z3 -
      (-72) * z4 - (4*Δ + 40) * z6

theorem CasimirFormalBlock.row_spin4_2_4 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (4*Δ - 20) * F.a 1 3 + (4 - 4*Δ) * F.a 1 5 = 0 := by
  have z0 : F.a (-5) 3 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) 5 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) 1 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 7 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) 1 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) 7 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 4
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ - 4) * z0 - (20 - 8*Δ) * z1 - (-4*Δ - 20) * z2 - (4*Δ - 28) * z3 -
      (28) * z4 - (20) * z5

theorem CasimirFormalBlock.row_spin4_2_m2 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (4*Δ - 32) * F.a 1 (-3) + (40 - 4*Δ) * F.a 1 (-1) = 0 := by
  have z0 : F.a (-5) (-3) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) (-1) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-5) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 1 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) (-5) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) 1 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 (-2)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ + 8) * z0 - (-8*Δ - 16) * z1 - (-4*Δ - 8) * z2 - (4*Δ + 32) * z3 -
      (16) * z4 - (-40) * z5

theorem CasimirFormalBlock.row_spin4_2_2 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (4*Δ - 40) * F.a 1 1 + (32 - 4*Δ) * F.a 1 3 = 0 := by
  have z0 : F.a (-5) 1 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-5) 3 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-3) (-1) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-3) 5 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-1) (-1) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-1) 5 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 2 2
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (8*Δ + 16) * z0 - (-8*Δ - 8) * z1 - (-4*Δ - 32) * z2 - (4*Δ + 8) * z3 -
      (40) * z4 - (-16) * z5

/-- Spin `4`: the formal Casimir equations force level-1 sum vanishes (`b_1 = 0`). Generated
    certificate:
6 equation rows, multiplier `4*(Delta - 10)*(Delta - 5)*(Delta + 4)`. -/
theorem CasimirFormalBlock.levelSum_one_eq_zero_spin4 {Δ : ℝ} (F : CasimirFormalBlock Δ 4)
    (hΔ : (5 : ℝ) < Δ) (hne0 : Δ ≠ 5) (hne1 : Δ ≠ 10) :
    F.levelSum 1 = 0 := by
  have hQ : (4 * (Δ - 10) * (Δ - 5) * (Δ + 4) : ℝ) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (fun h => hne1 (by linarith)
        : (Δ - 10 : ℝ) ≠ 0)) (fun h => hne0 (by linarith) : (Δ - 5 : ℝ) ≠ 0)) (by linarith : (0 : ℝ)
        < Δ + 4).ne')
  have e0 := F.row_spin4_2_m4
  have e1 := F.row_spin4_2_6
  have e2 := F.row_spin4_2_m6
  have e3 := F.row_spin4_2_4
  have e4 := F.row_spin4_2_m2
  have e5 := F.row_spin4_2_2
  have key : 4 * (Δ - 10) * (Δ - 5) * (Δ + 4) * (F.a 1 (-5) + F.a 1 (-3) + F.a 1 (-1) + F.a 1 1 +
      F.a 1 3 + F.a 1 5) = 0 := by
    linear_combination (-2*Δ^2 + 10*Δ + 72) * e0 + (3*Δ^2 - 35*Δ + 68) * e1 + (-3*Δ^2 + 35*Δ - 68) *
        e2 + (2*Δ^2 - 10*Δ - 72) * e3 + (-Δ^2 + Δ + 20) * e4 + (Δ^2 - Δ - 20) * e5
  rw [F.levelSum_spin4_1]
  exact (mul_eq_zero.mp key).resolve_left hQ

theorem CasimirFormalBlock.row_spin4_3_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (44 - 4*Δ) * F.a 0 (-2) + (4*Δ - 32) * F.a 0 4 + (8*Δ - 44) * F.a 2 0 + (40 - 8*Δ) * F.a 2 2 = 0
        := by
  have z0 : F.a (-4) 0 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 2 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 1
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ + 32) * z0 - (-4*Δ - 28) * z1 - (-40) * z2 - (28) * z3

theorem CasimirFormalBlock.row_spin4_3_m3 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (4*Δ - 40) * F.a 0 0 + (8*Δ - 20) * F.a 2 (-4) + (32 - 8*Δ) * F.a 2 (-2) = 0 := by
  have z0 : F.a (-4) (-4) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) (-2) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 (-6) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 (-3)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ + 8) * z0 - (-4*Δ - 20) * z1 - (36) * z3 - (4 - 4*Δ) * z4

theorem CasimirFormalBlock.row_spin4_1_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (-28) * F.a 0 2 + (16) * F.a 0 4 = 0 := by
  have z0 : F.a (-6) 2 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-6) 4 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-4) 0 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-4) 6 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-2) 6 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 1 3
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (12*Δ - 8) * z0 - (20 - 12*Δ) * z1 - (-8*Δ - 16) * z2 - (8*Δ - 20) * z3 -
      (4*Δ + 28) * z4 - (8 - 4*Δ) * z5

theorem CasimirFormalBlock.row_spin4_3_7 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (-4*Δ - 16) * F.a 0 4 + (8*Δ + 40) * F.a 2 6 = 0 := by
  have z0 : F.a (-4) 6 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 8 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 10 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 10 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 2 8 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 7
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 52) * z0 - (80 - 4*Δ) * z1 - (20) * z2 - (-104) * z3 - (4*Δ + 100) *
      z4 - (-8*Δ - 68) * z5

theorem CasimirFormalBlock.row_spin4_1_m3 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (-16) * F.a 0 (-4) + (28) * F.a 0 (-2) = 0 := by
  have z0 : F.a (-6) (-4) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-6) (-2) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-4) (-6) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-4) 0 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-2) (-6) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 1 (-3)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (12*Δ - 20) * z0 - (8 - 12*Δ) * z1 - (20 - 8*Δ) * z2 - (8*Δ + 16) * z3 -
      (4*Δ - 8) * z4 - (-4*Δ - 28) * z5

theorem CasimirFormalBlock.row_spin4_3_5 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (20 - 4*Δ) * F.a 0 2 + (8*Δ - 4) * F.a 2 4 + (-8*Δ - 16) * F.a 2 6 = 0 := by
  have z0 : F.a (-4) 4 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 6 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) 8 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 8 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 5
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 8) * z0 - (28 - 4*Δ) * z1 - (-16) * z2 - (-44) * z3 - (4*Δ + 40) *
      z4

theorem CasimirFormalBlock.row_spin4_1_m1 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (-36) * F.a 0 (-2) + (40) * F.a 0 0 = 0 := by
  have z0 : F.a (-6) (-2) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-6) 0 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-4) (-4) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-4) 2 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-2) (-4) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 1 (-1)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (12*Δ) * z0 - (-12*Δ - 4) * z1 - (-8*Δ - 8) * z2 - (8*Δ + 20) * z3 - (4*Δ +
      20) * z4 - (-4*Δ - 32) * z5

theorem CasimirFormalBlock.row_spin4_1_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (-40) * F.a 0 0 + (36) * F.a 0 2 = 0 := by
  have z0 : F.a (-6) 0 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-6) 2 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-4) (-2) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-4) 4 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 1 1
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (12*Δ + 4) * z0 - (-12*Δ) * z1 - (-8*Δ - 20) * z2 - (8*Δ + 8) * z3 - (4*Δ +
      32) * z4 - (-4*Δ - 20) * z5

theorem CasimirFormalBlock.row_spin4_3_m7 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (4*Δ + 16) * F.a 0 (-4) + (-8*Δ - 40) * F.a 2 (-6) = 0 := by
  have z0 : F.a (-4) (-8) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) (-6) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) (-10) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) (-4) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 (-10) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 2 (-8) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 (-7)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 80) * z0 - (52 - 4*Δ) * z1 - (104) * z2 - (-20) * z3 - (-4*Δ - 100)
      * z4 - (8*Δ + 68) * z5

theorem CasimirFormalBlock.row_spin4_3_m5 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (4*Δ - 20) * F.a 0 (-2) + (8*Δ + 16) * F.a 2 (-6) + (4 - 8*Δ) * F.a 2 (-4) = 0 := by
  have z0 : F.a (-4) (-6) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) (-4) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) (-8) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 (-8) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 (-5)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ - 28) * z0 - (8 - 4*Δ) * z1 - (44) * z2 - (16) * z3 - (-4*Δ - 40) * z4

theorem CasimirFormalBlock.row_spin4_3_3 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (40 - 4*Δ) * F.a 0 0 + (8*Δ - 32) * F.a 2 2 + (20 - 8*Δ) * F.a 2 4 = 0 := by
  have z0 : F.a (-4) 2 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-4) 4 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 0 6 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 3 3
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4*Δ + 20) * z0 - (-4*Δ - 8) * z1 - (-36) * z2 - (4*Δ - 4) * z4

/-- Spin `4`: the formal Casimir equations force `b_2`. Generated certificate:
11 equation rows, multiplier `16*(2*Delta - 11)`. -/
theorem CasimirFormalBlock.levelSum_two_eq_spin4 {Δ : ℝ} (F : CasimirFormalBlock Δ 4)
    (hΔ : (5 : ℝ) ≤ Δ) (hne0 : Δ ≠ 11 / 2) :
    F.levelSum 2 = casimir3d_b2 Δ 4 * F.levelSum 0 := by
  have hQ : (16 * (2*Δ - 11) : ℝ) ≠ 0 :=
    (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) (fun h => hne0 (by linarith) : (2*Δ - 11 : ℝ) ≠ 0))
  have e0 := F.row_spin4_3_1
  have e1 := F.row_spin4_3_m3
  have e2 := F.row_spin4_1_3
  have e3 := F.row_spin4_3_7
  have e4 := F.row_spin4_1_m3
  have e5 := F.row_spin4_3_5
  have e6 := F.row_spin4_1_m1
  have e7 := F.row_spin4_1_1
  have e8 := F.row_spin4_3_m7
  have e9 := F.row_spin4_3_m5
  have e10 := F.row_spin4_3_3
  have key : 16 * (2*Δ - 11) * ((2*Δ^3 + Δ^2 - 41*Δ + 20) * (F.a 2 (-6) + F.a 2 (-4) + F.a 2 (-2) +
      F.a 2 0 + F.a 2 2 + F.a 2 4 + F.a 2 6)) = 16 * (2*Δ - 11) * ((3*Δ^3 - Δ^2 - 60*Δ + 40) * (F.a
      0 (-4) + F.a 0 (-2) + F.a 0 0 + F.a 0 2 + F.a 0 4)) := by
    linear_combination (8*Δ^3 + 4*Δ^2 - 164*Δ + 80) * e0 + (-8*Δ^3 + 8*Δ^2 + 218*Δ - 110) * e1 +
        (24*Δ^3 - 24*Δ^2 - 717*Δ + 1284) * e2 + (32*Δ^3 - 232*Δ^2 + 200*Δ + 684) * e3 + (-12*Δ^3 +
        24*Δ^2 + 399*Δ - 924) * e4 + (24*Δ^3 - 80*Δ^2 - 614*Δ + 1930) * e5 + (6*Δ^2 + 41*Δ - 22) *
        e6 + (12*Δ^3 + 6*Δ^2 - 331*Δ + 122) * e7 + (-24*Δ^3 + 188*Δ^2 - 220*Δ - 484) * e8 + (-16*Δ^3
        + 60*Δ^2 + 414*Δ - 1430) * e9 + (16*Δ^3 - 12*Δ^2 - 418*Δ + 210) * e10
  rw [F.levelSum_spin4_2]
  rw [F.levelSum_spin4_0]
  have hd0 : (Δ + 5 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 5).ne'
  have hd1 : (2*Δ - 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ - 1).ne'
  have hd2 : (Δ - 4 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ - 4).ne'
  have hden : ((Δ + 5) * (2*Δ - 1) * (Δ - 4) : ℝ) ≠ 0 := (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)
  have hb : casimir3d_b2 Δ 4 * ((Δ + 5) * (2*Δ - 1) * (Δ - 4)) = 3*Δ^3 - Δ^2 - 60*Δ + 40 := by
    rw [casimir3d_b2_closed_form Δ 4 (by intro h; apply hd1; linear_combination h)
      (by intro h; apply hd0; linear_combination h) (by intro h; apply hd2; linear_combination h)]
    rw [one_add_div_mul_eq (by intro h; apply hden; push_cast at h; linear_combination h)
      (by push_cast; ring)]
    push_cast
    ring
  have key2 := mul_left_cancel₀ hQ key
  apply mul_left_cancel₀ hden
  linear_combination key2 - (F.a 0 (-4) + F.a 0 (-2) + F.a 0 0 + F.a 0 2 + F.a 0 4) * hb

theorem CasimirFormalBlock.row_spin4_5_m7 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (-8*Δ - 16) * F.a 0 (-4) + (12*Δ + 20) * F.a 2 (-4) + (16*Δ + 80) * F.a 4 (-8) + (-16*Δ - 52) *
        F.a 4 (-6) = 0 := by
  have z0 : F.a (-2) (-8) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) (-6) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-10) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 (-10) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-7)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 68) * z0 - (4*Δ + 40) * z1 - (8*Δ + 100) * z2 - (-12*Δ - 104) * z3

theorem CasimirFormalBlock.row_spin4_5_m1 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (8*Δ - 32) * F.a 0 (-4) + (44 - 8*Δ) * F.a 0 2 + (28 - 12*Δ) * F.a 2 (-4) + (12*Δ - 40) * F.a 2
        2 + (16*Δ - 28) * F.a 4 (-2) + (32 - 16*Δ) * F.a 4 0 = 0 := by
  have z0 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-1)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (40 - 4*Δ) * z0 - (4*Δ - 44) * z1

theorem CasimirFormalBlock.row_spin4_5_5 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (8*Δ - 20) * F.a 0 2 + (16 - 12*Δ) * F.a 2 2 + (16*Δ + 8) * F.a 4 4 + (-16*Δ - 28) * F.a 4 6 = 0
        := by
  have z0 : F.a (-2) 4 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 6 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 8 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 8 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 5
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (4 - 4*Δ) * z0 - (4*Δ + 16) * z1 - (-8*Δ - 40) * z2 - (12*Δ + 44) * z3

theorem CasimirFormalBlock.row_spin4_5_m9 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (12*Δ + 72) * F.a 2 (-6) + (-16*Δ - 112) * F.a 4 (-8) = 0 := by
  have z0 : F.a (-2) (-10) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) (-8) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-12) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 0 (-6) = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 2 (-12) = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 4 (-10) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-9)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 136) * z0 - (4*Δ + 100) * z1 - (8*Δ + 176) * z2 - (-8*Δ - 68) * z3
      - (-12*Δ - 180) * z4 - (16*Δ + 148) * z5

theorem CasimirFormalBlock.row_spin4_5_m5 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (20 - 8*Δ) * F.a 0 (-2) + (12*Δ - 16) * F.a 2 (-2) + (16*Δ + 28) * F.a 4 (-6) + (-16*Δ - 8) *
        F.a 4 (-4) = 0 := by
  have z0 : F.a (-2) (-6) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) (-4) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-8) = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 (-8) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-5)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 16) * z0 - (4*Δ - 4) * z1 - (8*Δ + 40) * z2 - (-12*Δ - 44) * z3

theorem CasimirFormalBlock.row_spin4_5_7 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (8*Δ + 16) * F.a 0 4 + (-12*Δ - 20) * F.a 2 4 + (16*Δ + 52) * F.a 4 6 + (-16*Δ - 80) * F.a 4 8 =
        0 := by
  have z0 : F.a (-2) 6 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 8 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 10 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 2 10 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 7
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 40) * z0 - (4*Δ + 68) * z1 - (-8*Δ - 100) * z2 - (12*Δ + 104) * z3

theorem CasimirFormalBlock.row_spin4_5_9 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (-12*Δ - 72) * F.a 2 6 + (16*Δ + 112) * F.a 4 8 = 0 := by
  have z0 : F.a (-2) 8 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 10 = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 6 = 0 := F.a_eq_zero (by omega)
  have z3 : F.a 0 12 = 0 := F.a_eq_zero (by omega)
  have z4 : F.a 2 12 = 0 := F.a_eq_zero (by omega)
  have z5 : F.a 4 10 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 9
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (-4*Δ - 100) * z0 - (4*Δ + 136) * z1 - (8*Δ + 68) * z2 - (-8*Δ - 176) * z3
      - (12*Δ + 180) * z4 - (-16*Δ - 148) * z5

theorem CasimirFormalBlock.row_spin4_5_m3 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (40 - 8*Δ) * F.a 0 0 + (-12*Δ) * F.a 2 (-6) + (12*Δ - 36) * F.a 2 0 + (16*Δ - 8) * F.a 4 (-4) +
        (20 - 16*Δ) * F.a 4 (-2) = 0 := by
  have z0 : F.a (-2) (-4) = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) (-2) = 0 := F.a_eq_zero (by omega)
  have z2 : F.a 0 (-6) = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 (-3)
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (20 - 4*Δ) * z0 - (4*Δ - 32) * z1 - (8*Δ - 4) * z2

theorem CasimirFormalBlock.row_spin4_5_1 {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    (8*Δ - 44) * F.a 0 (-2) + (32 - 8*Δ) * F.a 0 4 + (40 - 12*Δ) * F.a 2 (-2) + (12*Δ - 28) * F.a 2
        4 + (16*Δ - 32) * F.a 4 0 + (28 - 16*Δ) * F.a 4 2 = 0 := by
  have z0 : F.a (-2) 0 = 0 := F.a_eq_zero (by omega)
  have z1 : F.a (-2) 2 = 0 := F.a_eq_zero (by omega)
  have e := F.eqn 5 1
  norm_num only [casEqn, casTerm, casimir3d] at e
  linear_combination e - (44 - 4*Δ) * z0 - (4*Δ - 40) * z1

/-- Spin `4`: the formal Casimir equations force `b_4`. Generated certificate:
20 equation rows, multiplier `64*(2*Delta - 11)*(4*Delta - 7)*(4*Delta - 5)*(4*Delta + 13)`. -/
theorem CasimirFormalBlock.levelSum_four_eq_spin4 {Δ : ℝ} (F : CasimirFormalBlock Δ 4)
    (hΔ : (5 : ℝ) ≤ Δ) (hne0 : Δ ≠ 11 / 2) :
    F.levelSum 4 = casimir3d_b4 Δ 4 * F.levelSum 0 := by
  have hQ : (64 * (2*Δ - 11) * (4*Δ - 7) * (4*Δ - 5) * (4*Δ + 13) : ℝ) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (64 : ℝ) ≠ 0) (fun h => hne0
        (by linarith) : (2*Δ - 11 : ℝ) ≠ 0)) (by linarith : (0 : ℝ) < 4*Δ - 7).ne') (by linarith :
        (0 : ℝ) < 4*Δ - 5).ne') (by linarith : (0 : ℝ) < 4*Δ + 13).ne')
  have e0 := F.row_spin4_1_m1
  have e1 := F.row_spin4_5_m7
  have e2 := F.row_spin4_5_m1
  have e3 := F.row_spin4_3_m5
  have e4 := F.row_spin4_3_5
  have e5 := F.row_spin4_3_m3
  have e6 := F.row_spin4_5_5
  have e7 := F.row_spin4_5_m9
  have e8 := F.row_spin4_5_m5
  have e9 := F.row_spin4_1_3
  have e10 := F.row_spin4_3_1
  have e11 := F.row_spin4_5_7
  have e12 := F.row_spin4_5_9
  have e13 := F.row_spin4_1_m3
  have e14 := F.row_spin4_3_3
  have e15 := F.row_spin4_1_1
  have e16 := F.row_spin4_5_m3
  have e17 := F.row_spin4_3_7
  have e18 := F.row_spin4_3_m7
  have e19 := F.row_spin4_5_1
  have key : 64 * (2*Δ - 11) * (4*Δ - 7) * (4*Δ - 5) * (4*Δ + 13) * ((8*Δ^6 + 48*Δ^5 - 234*Δ^4 -
      924*Δ^3 + 2298*Δ^2 + 228*Δ - 560) * (F.a 4 (-8) + F.a 4 (-6) + F.a 4 (-4) + F.a 4 (-2) + F.a 4
      0 + F.a 4 2 + F.a 4 4 + F.a 4 6 + F.a 4 8)) = 64 * (2*Δ - 11) * (4*Δ - 7) * (4*Δ - 5) * (4*Δ +
      13) * ((15*Δ^6 + 65*Δ^5 - 529*Δ^4 - 1201*Δ^3 + 4874*Δ^2 - 1240*Δ - 1120) * (F.a 0 (-4) + F.a 0
      (-2) + F.a 0 0 + F.a 0 2 + F.a 0 4)) := by
    linear_combination (3072*Δ^9 + 23424*Δ^8 - 58560*Δ^7 - 1034744*Δ^6 + 2561952*Δ^5 + 18815028*Δ^4
        - 30324321*Δ^3 - 82209720*Δ^2 + 147208428*Δ - 36596560) * e0 + (-20480*Δ^9 + 20480*Δ^8 +
        1320704*Δ^7 - 2880512*Δ^6 - 19396704*Δ^5 + 64861248*Δ^4 - 18969496*Δ^3 - 109930880*Δ^2 +
        111697432*Δ - 29407840) * e1 + (-8192*Δ^9 - 21504*Δ^8 + 530432*Δ^7 + 722496*Δ^6 -
        10173792*Δ^5 - 1794960*Δ^4 + 56064824*Δ^3 - 47644080*Δ^2 - 13388600*Δ + 12012000) * e2 +
        (-36864*Δ^9 - 56832*Δ^8 + 2298112*Δ^7 + 345440*Δ^6 - 38515296*Δ^5 + 41030976*Δ^4 +
        121664964*Δ^3 - 223648224*Δ^2 + 153045740*Δ - 97605200) * e3 + (55296*Δ^9 + 58368*Δ^8 -
        3678592*Δ^7 + 1276864*Δ^6 + 71201568*Δ^5 - 104517336*Δ^4 - 352202484*Δ^3 + 828719928*Δ^2 -
        243453020*Δ - 273338800) * e4 + (-18432*Δ^9 - 67584*Δ^8 + 996224*Δ^7 + 1933184*Δ^6 -
        15348144*Δ^5 + 6033984*Δ^4 + 72915156*Δ^3 - 157565760*Δ^2 + 124907884*Δ - 32112080) * e5 +
        (4096*Δ^9 + 1024*Δ^8 - 285952*Δ^7 + 278720*Δ^6 + 5628480*Δ^5 - 11442288*Δ^4 - 24050272*Δ^3 +
        88288496*Δ^2 - 81902240*Δ + 22422400) * e6 + (-24576*Δ^9 + 87040*Δ^8 + 1099264*Δ^7 -
        4107584*Δ^6 - 10814016*Δ^5 + 52203888*Δ^4 - 30319056*Δ^3 - 68808328*Δ^2 + 81459320*Δ -
        22607200) * e7 + (-16384*Δ^9 - 14336*Δ^8 + 1126912*Δ^7 - 424576*Δ^6 - 22247520*Δ^5 +
        32127072*Δ^4 + 105835768*Δ^3 - 280530976*Δ^2 + 207593288*Δ - 48208160) * e8 + (55296*Δ^9 +
        177408*Δ^8 - 3434688*Δ^7 - 4002288*Δ^6 + 68591196*Δ^5 - 45084348*Δ^4 - 362741823*Δ^3 +
        612258840*Δ^2 - 109261944*Δ - 179447520) * e9 + (18432*Δ^9 + 84480*Δ^8 - 882816*Δ^7 -
        2186784*Δ^6 + 15580800*Δ^5 + 5821704*Δ^4 - 90420120*Δ^3 + 83069688*Δ^2 + 21644952*Δ -
        21097440) * e10 + (8192*Δ^9 - 15360*Δ^8 - 519680*Δ^7 + 1603008*Δ^6 + 6674304*Δ^5 -
        31911984*Δ^4 + 29868256*Δ^3 + 25392048*Δ^2 - 47679520*Δ + 15523200) * e11 + (12288*Δ^9 -
        57344*Δ^8 - 480512*Δ^7 + 2503936*Δ^6 + 2929632*Δ^5 - 27675936*Δ^4 + 34268472*Δ^3 +
        11117384*Δ^2 - 36298960*Δ + 12689600) * e12 + (-23040*Δ^9 - 64128*Δ^8 + 1485984*Δ^7 +
        623112*Δ^6 - 23692248*Δ^5 + 34586784*Δ^4 + 42767685*Δ^3 - 122712252*Δ^2 + 102505560*Δ -
        51928800) * e13 + (36864*Δ^9 + 124416*Δ^8 - 2141696*Δ^7 - 3781088*Δ^6 + 38148816*Δ^5 +
        3916056*Δ^4 - 210127284*Δ^3 + 226984680*Δ^2 - 3332620*Δ - 30175600) * e14 + (29184*Δ^9 +
        133632*Δ^8 - 1587168*Δ^7 - 4357472*Δ^6 + 29988156*Δ^5 + 14795808*Δ^4 - 175039725*Δ^3 +
        166089540*Δ^2 - 10172292*Δ + 94640) * e15 + (-12288*Δ^9 - 25600*Δ^8 + 821504*Δ^7 +
        685376*Δ^6 - 16349280*Δ^5 + 4200624*Δ^4 + 94228200*Δ^3 - 104235632*Δ^2 - 22548008*Δ +
        25785760) * e16 + (73728*Δ^9 - 175104*Δ^8 - 3923200*Δ^7 + 12966976*Δ^6 + 35850288*Δ^5 -
        156512856*Δ^4 + 23646408*Δ^3 + 331175244*Δ^2 - 196281368*Δ - 86494240) * e17 + (-55296*Δ^9 +
        93696*Δ^8 + 2915968*Δ^7 - 6934240*Δ^6 - 31818576*Δ^5 + 97772016*Δ^4 - 2119056*Δ^3 -
        189453564*Δ^2 + 189753152*Δ - 79735040) * e18 + (-4096*Δ^9 - 10240*Δ^8 + 267520*Δ^7 +
        332416*Δ^6 - 5186112*Δ^5 - 447648*Δ^4 + 28988032*Δ^3 - 25534304*Δ^2 - 6927040*Δ + 6406400) *
        e19
  rw [F.levelSum_spin4_4]
  rw [F.levelSum_spin4_0]
  have hd0 : (Δ + 5 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 5).ne'
  have hd1 : (Δ + 7 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ + 7).ne'
  have hd2 : (2*Δ - 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ - 1).ne'
  have hd3 : (2*Δ + 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 2*Δ + 1).ne'
  have hd4 : (Δ - 4 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ - 4).ne'
  have hd5 : (Δ - 2 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Δ - 2).ne'
  have hden : (2 * (Δ + 5) * (Δ + 7) * (2*Δ - 1) * (2*Δ + 1) * (Δ - 4) * (Δ - 2) : ℝ) ≠ 0 :=
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num :
      (2 : ℝ) ≠ 0) hd0) hd1) hd2) hd3) hd4) hd5)
  have hb : casimir3d_b4 Δ 4 * (2 * (Δ + 5) * (Δ + 7) * (2*Δ - 1) * (2*Δ + 1) * (Δ - 4) * (Δ - 2)) =
      15*Δ^6 + 65*Δ^5 - 529*Δ^4 - 1201*Δ^3 + 4874*Δ^2 - 1240*Δ - 1120 := by
    unfold casimir3d_b4
    rw [one_add_div_mul_eq (by intro h; apply hden; push_cast at h; linear_combination h)
      (by push_cast; ring)]
    push_cast
    ring
  have key2 := mul_left_cancel₀ hQ key
  apply mul_left_cancel₀ hden
  linear_combination key2 - (F.a 0 (-4) + F.a 0 (-2) + F.a 0 0 + F.a 0 2 + F.a 0 4) * hb
end CasimirFormalSpins

/-! ## C. All spins: the level-2 resonances and the named gap -/

section CasimirFormalAllSpins

/-- Level-2 resonance of the quadratic Casimir: the level-2 Gegenbauer component of degree
`j ≤ ℓ - 4` has the same eigenvalue, `casimir3d (Δ + 2) j = casimir3d Δ ℓ`. There the quadratic
Casimir equation alone does not fix `c_1 / c_0` (`casimirB2Resonant_spin4` is such a point). -/
def casimirB2Resonant (Δ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ j : ℕ, j + 4 ≤ ℓ ∧ Even j ∧ 4 * Δ = (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1) + 2

/-- A resonance is an equality of quadratic Casimir eigenvalues. -/
theorem casimirB2Resonant_casimir_eq {Δ : ℝ} {ℓ j : ℕ}
    (h : 4 * Δ = (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1) + 2) :
    casimir3d (Δ + 2) j = casimir3d Δ ℓ := by
  unfold casimir3d
  linear_combination h

/-- `Δ = 11/2` is a level-2 resonance of spin `4` (with `j = 0`), inside the unitarity region. -/
theorem casimirB2Resonant_spin4 : casimirB2Resonant (11 / 2) 4 :=
  ⟨0, by norm_num, ⟨0, rfl⟩, by norm_num⟩

/-- **Named gap (even spins `ℓ ≥ 6`).** Off the level-2 resonances, every formal spin-`ℓ`
solution of the Casimir equation has `levelSum 2 = b_2(Δ, ℓ) · levelSum 0`. Proved below for
`ℓ = 2, 4` (and `ℓ = 0` in `levelSum_two_eq_spin0`). The theorems below use it only for even
`ℓ ≥ 6`: unitary blocks have even spin, and for odd `ℓ` the predicate `casimirB2Resonant` misses
the resonance `j = ℓ - 3`, so the odd-spin statement is likely false. The even case is proved in
`Bootstrap3DCasimirPDEAllSpins`. -/
def CasimirFormalB2Exact (ℓ : ℕ) : Prop :=
  ∀ Δ : ℝ, (ℓ : ℝ) + 1 ≤ Δ → ¬ casimirB2Resonant Δ ℓ →
    ∀ F : CasimirFormalBlock Δ ℓ, F.levelSum 2 = casimir3d_b2 Δ ℓ * F.levelSum 0

theorem casimirFormalB2Exact_two : CasimirFormalB2Exact 2 := by
  intro Δ hΔ _ F
  exact F.levelSum_two_eq_spin2 (by norm_num at hΔ; linarith)

theorem casimirFormalB2Exact_four : CasimirFormalB2Exact 4 := by
  intro Δ hΔ hres F
  refine F.levelSum_two_eq_spin4 (by norm_num at hΔ; linarith) ?_
  rintro rfl
  exact hres casimirB2Resonant_spin4

end CasimirFormalAllSpins

/-! ## D. Blocks carrying a formal Casimir series, and the `Λ = 7` bound without ratio fields -/

section CasimirPDEBootstrap

/-- A `Λ = 7` unitary 3D block whose radial coefficients are the diagonal level sums of a formal
Casimir solution. Compared with `Unitary3DBlockData7` there is no `hc1_eq` field: the ratios are
derived from `formal`. -/
structure Unitary3DBlockData7PDE (a Δ : ℝ) (ℓ : ℕ) where
  /-- Radial coefficients `c_k` in `g(x, 0) = ∑' k, c_k ρ(1/2 + x)^{Δ + 2k}`. -/
  c : ℕ → ℝ
  /-- 3D unitarity bound. -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)
  /-- `c_0 > 0`. -/
  hc0_pos : 0 < c 0
  /-- `c_k ≥ 0` for `k ≥ 2`. -/
  hck_nonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ c k
  /-- Summability of the radial-derivative series at `x = 0`. -/
  hsumm : ∀ r : Fin 8, Summable (fun k : ℕ => c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0)
  /-- The formal `(ρ, ρ̄)` Casimir solution. -/
  formal : CasimirFormalBlock Δ ℓ
  /-- On `z = z̄` (`ρ = ρ̄`), `c_k` is the coefficient of `ρ^{Δ + 2k}`. -/
  hc_diag : ∀ k : ℕ, c k = formal.levelSum (2 * k)

/-- The `Λ = 7` crossing vector, as for `Unitary3DBlockData7`. -/
def Unitary3DBlockData7PDE.crossingVec {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7PDE a Δ ℓ) : Fin 10 → ℝ :=
  crossing3dVec7 a (casimir3d Δ ℓ)
    (fun r => ∑' k : ℕ, B.c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0)

/-- Forget the formal series once `c_1 = b_2 c_0` is known. -/
def Unitary3DBlockData7PDE.toBlockData7 {a Δ : ℝ} {ℓ : ℕ} (B : Unitary3DBlockData7PDE a Δ ℓ)
    (h1 : B.c 1 = casimir3d_b2 Δ ℓ * B.c 0) : Unitary3DBlockData7 a Δ ℓ where
  c := B.c
  hunit := B.hunit
  hc0_pos := B.hc0_pos
  hc1_eq := h1
  hck_nonneg := B.hck_nonneg
  hsumm := B.hsumm

theorem Unitary3DBlockData7PDE.toBlockData7_crossingVec {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7PDE a Δ ℓ) (h1 : B.c 1 = casimir3d_b2 Δ ℓ * B.c 0) :
    (B.toBlockData7 h1).crossingVec = B.crossingVec := rfl

/-- `c_1 = b_2 c_0`, derived for scalars. -/
theorem Unitary3DBlockData7PDE.c1_eq_scalar {a Δ : ℝ} (B : Unitary3DBlockData7PDE a Δ 0) :
    B.c 1 = casimir3d_b2 Δ 0 * B.c 0 := by
  have hΔ : 1 / 2 < Δ := by
    rcases B.hunit with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · omega
  rw [B.hc_diag 1, B.hc_diag 0]
  exact B.formal.levelSum_two_eq_spin0 hΔ

/-- `c_2 = b_4 c_0`, derived for scalars. -/
theorem Unitary3DBlockData7PDE.c2_eq_scalar {a Δ : ℝ} (B : Unitary3DBlockData7PDE a Δ 0) :
    B.c 2 = casimir3d_b4 Δ 0 * B.c 0 := by
  have hΔ : 1 / 2 < Δ := by
    rcases B.hunit with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · omega
  rw [B.hc_diag 2, B.hc_diag 0]
  exact B.formal.levelSum_four_eq_spin0 hΔ

/-- A scalar formal-series block is a `Unitary3DBlockData7B4` block: both ratio fields of
`Bootstrap3DHighOrderB4` are theorems here. -/
def Unitary3DBlockData7PDE.toB4 {a Δ : ℝ} (B : Unitary3DBlockData7PDE a Δ 0) :
    Unitary3DBlockData7B4 a Δ 0 :=
  { B.toBlockData7 B.c1_eq_scalar with hc2_eq := B.c2_eq_scalar }

/-- `c_1 = b_2 c_0` for every spin off the level-2 resonances, given the named gap for even `ℓ ≥ 6`;
spins `0, 2, 4` are proved. -/
theorem Unitary3DBlockData7PDE.c1_eq {a Δ : ℝ} {ℓ : ℕ} (B : Unitary3DBlockData7PDE a Δ ℓ)
    (hP : ∀ ℓ' : ℕ, 6 ≤ ℓ' → Even ℓ' → CasimirFormalB2Exact ℓ')
    (hres : ¬ casimirB2Resonant Δ ℓ) :
    B.c 1 = casimir3d_b2 Δ ℓ * B.c 0 := by
  rw [B.hc_diag 1, B.hc_diag 0]
  rcases B.hunit with ⟨rfl, hΔ⟩ | ⟨hl2, ⟨k, hk⟩, hΔ⟩
  · exact B.formal.levelSum_two_eq_spin0 hΔ
  · rcases (by omega : ℓ = 2 ∨ ℓ = 4 ∨ 6 ≤ ℓ) with h2 | h4 | h6
    · subst h2
      exact casimirFormalB2Exact_two Δ hΔ hres B.formal
    · subst h4
      exact casimirFormalB2Exact_four Δ hΔ hres B.formal
    · exact hP ℓ h6 ⟨k, hk⟩ Δ hΔ hres B.formal

/-- A unitary `Λ = 7` 3D crossing solution whose blocks carry formal Casimir series. The only
radial-ratio hypothesis left is `hc1_resonant`, at the level-2 resonances, where the quadratic
Casimir equation does not fix `c_1 / c_0`. -/
structure Unitary3DCrossingSolution7PDE (a : ℝ) where
  /-- Index type of non-identity primaries. -/
  ι : Type*
  /-- Scaling dimensions. -/
  dim : ι → ℝ
  /-- Spins. -/
  spin : ι → ℕ
  /-- Squared OPE coefficients. -/
  weight : ι → ℝ
  /-- `λ² ≥ 0`. -/
  hweight_nonneg : ∀ i, 0 ≤ weight i
  /-- Block data with a formal Casimir series. -/
  block : ∀ i, Unitary3DBlockData7PDE a (dim i) (spin i)
  /-- Summability of the weighted crossing sum. -/
  hsumm : ∀ j : Fin 10, Summable (fun i => weight i * (block i).crossingVec j)
  /-- The `Λ = 7` crossing equation. -/
  hcrossing : ∀ j : Fin 10,
    identity3dCrossingVec7 a j + ∑' i, weight i * (block i).crossingVec j = 0
  /-- `c_1 = b_2 c_0` at level-2 resonances only. -/
  hc1_resonant : ∀ i, casimirB2Resonant (dim i) (spin i) →
    (block i).c 1 = casimir3d_b2 (dim i) (spin i) * (block i).c 0

/-- `c_1 = b_2 c_0` for every block of a formal-series solution, given the named gap. -/
theorem Unitary3DCrossingSolution7PDE.c1_eq {a : ℝ} (S : Unitary3DCrossingSolution7PDE a)
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ) (i : S.ι) :
    (S.block i).c 1 = casimir3d_b2 (S.dim i) (S.spin i) * (S.block i).c 0 := by
  by_cases hres : casimirB2Resonant (S.dim i) (S.spin i)
  · exact S.hc1_resonant i hres
  · exact (S.block i).c1_eq hP hres

/-- **Exclusion principle for formal-series solutions:** the hypotheses on the functional are
those of `Unitary3DCrossingSolution7B4.exists_scalar_lt`. -/
theorem Unitary3DCrossingSolution7PDE.exists_scalar_lt {a Δ_gap : ℝ}
    (S : Unitary3DCrossingSolution7PDE a)
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (α : Fin 10 → ℝ) (hid : 0 < ∑ j : Fin 10, α j * identity3dCrossingVec7 a j)
    (hscalar : ∀ (Δ : ℝ) (B : Unitary3DBlockData7B4 a Δ 0), Δ_gap ≤ Δ →
      0 ≤ ∑ j : Fin 10, α j * B.crossingVec j)
    (hspin : ∀ (Δ : ℝ) (ℓ : ℕ) (B : Unitary3DBlockData7 a Δ ℓ), 2 ≤ ℓ → Even ℓ →
      (ℓ : ℝ) + 1 ≤ Δ → 0 ≤ ∑ j : Fin 10, α j * B.crossingVec j) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < Δ_gap := by
  by_contra hnone
  push Not at hnone
  have hblock_nn : ∀ i : S.ι, 0 ≤ ∑ j : Fin 10, α j * (S.block i).crossingVec j := by
    intro i
    suffices ∀ (ℓ : ℕ) (B : Unitary3DBlockData7PDE a (S.dim i) ℓ),
        (ℓ = 0 → Δ_gap ≤ S.dim i) → B.c 1 = casimir3d_b2 (S.dim i) ℓ * B.c 0 →
        0 ≤ ∑ j : Fin 10, α j * B.crossingVec j from
      this (S.spin i) (S.block i) (hnone i) (S.c1_eq hP i)
    intro ℓ B hni h1
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hl2, hev, hΔ⟩
    · exact hscalar (S.dim i) B.toB4 (hni rfl)
    · rw [← B.toBlockData7_crossingVec h1]
      exact hspin (S.dim i) ℓ (B.toBlockData7 h1) hl2 hev hΔ
  have hterm_nn : ∀ i : S.ι,
      0 ≤ S.weight i * ∑ j : Fin 10, α j * (S.block i).crossingVec j :=
    fun i => mul_nonneg (S.hweight_nonneg i) (hblock_nn i)
  have h1 : ∀ j : Fin 10, α j * identity3dCrossingVec7 a j +
      ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j) = 0 := by
    intro j
    rw [tsum_mul_left, ← mul_add, S.hcrossing j, mul_zero]
  have h2 : ∑ j : Fin 10, (α j * identity3dCrossingVec7 a j +
      ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j)) = 0 := by
    simp [h1]
  rw [Finset.sum_add_distrib] at h2
  have hswap : (∑ j : Fin 10, ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j)) =
      ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) := by
    rw [← Summable.tsum_finsetSum (fun j _ => (S.hsumm j).mul_left (α j))]
    refine tsum_congr fun i => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hswap] at h2
  have htsum_nn :
      0 ≤ ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) :=
    tsum_nonneg hterm_nn
  linarith

/-- **Headline (`Δ_ε < 1.46`, `ν < 0.6494`) with `b_2`, `b_4` derived from the Casimir equation:**
every unitary `Λ = 7` formal-series crossing solution at `Δ_σ = 51815 / 100000` has a scalar with
`Δ_ε < 73 / 50` and `1 / (3 - Δ_ε) < 50 / 77`, given only the named gap `CasimirFormalB2Exact ℓ`
for even spins `ℓ ≥ 6` (and `hc1_resonant` at level-2 resonances). The `b_4` hypothesis `hc2_eq` of
`bootstrap3d_ising_lambda7_b4_gap_and_nu_bound` is gone, and `b_2` is derived for spins
`0, 2, 4`. -/
theorem bootstrap3d_ising_lambda7_pde_gap_and_nu_bound
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (S : Unitary3DCrossingSolution7PDE ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 := by
  obtain ⟨i, hspin, hdim⟩ := S.exists_scalar_lt hP ising3dDualAlpha7B4
    ising3dDualAlpha7B4_identity_pos
    (fun Δ B hΔ => ising3dDualAlpha7B4_scalar_nonneg hΔ B)
    (fun Δ ℓ B hℓ hev hΔ => ising3dDualAlpha7B4_spinning_nonneg hℓ hev hΔ B)
  refine ⟨i, hspin, hdim, ?_⟩
  have hpos : 0 < 3 - S.dim i := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

end CasimirPDEBootstrap

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
