/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder

/-!
# Genuine `Λ = 9` (15-component) 3D Conformal Bootstrap Certificate: `Δ_ε < 29 / 20`

This module extends the `Λ = 7` (10-component) reduction of `Bootstrap3DHighOrder` to derivative
order `Λ = 9`. The 15 crossing components are the normalized Taylor coefficients `[x^m y^(2k)]`
(`m` odd, `m + 2k ≤ 9`) of `((1 - 2x)² - 4y²)^a g(x, y)`, built from the radial derivatives
`g^{(0..9)}(0)` and the transverse slices `G₂, G₄, G₆, G₈` that the `y¹, y³, y⁵, y⁷` coefficients of
the 3D Casimir equation determine (`casimir3d_pde9_derivs_at_zero`).

## Main result

`bootstrap3d_ising_lambda9_gap_and_nu_bound`: every `Unitary3DCrossingSolution9` at
`Δ_σ = 51815 / 100000` contains a scalar primary with `Δ_ε < 29 / 20` and `ν < 20 / 31`.

## Hypotheses (read before comparing)

`Unitary3DBlockData9` asks more of each block than the `Λ = 7` data. Besides `c₁ = b₂ c₀` it
records `c₂ = b₄(Δ, ℓ) c₀` for every block and `c₃ = b₆(Δ) c₀` for scalars (`casimir3d9_b4`,
`casimir3d9_b6`). These ratios come from an exact rational solution of the Casimir recursion done
outside Lean; they enter only as structure fields, exactly as `b₂` does at `Λ = 7`.

A float LP over the same block families shows what each ingredient buys: at `Λ = 9` without the
extra levels it stalls between about `1.455` and `1.49`; with them it reaches `1.45` (the exact
certificate below) and is infeasible at `1.44`. The gain therefore comes from the higher
derivative order and the extra exact radial levels together, not from `Λ = 9` alone.

## Comparison at `Δ_σ = 51815 / 100000`

| source | `Λ` | extra block hypotheses | `Δ_ε` | `ν` |
|---|---|---|---|---|
| `Bootstrap3DHighOrder` | 7 | none | `< 38 / 25` | `< 25 / 37` |
| `Bootstrap3DLambda7Sharp` (atlas-lean PR #14) | 7 | none | `< 301 / 200` | `< 200 / 299` |
| `Bootstrap3DHighOrderB4` (atlas-lean PR #21) | 7 | `c₂ = b₄ c₀` | `< 73 / 50` | `< 50 / 77` |
| this module | 9 | `c₂ = b₄ c₀`, scalar `c₃ = b₆ c₀` | `< 29 / 20` | `< 20 / 31` |
| numerical island (`BootstrapDualCertificate`) | — | full blocks | `1.412625` | — |

The certified bound is an upper bound only; the numerical island value is quoted from the
`BootstrapDualCertificate` module docstring and is not used in any proof.

## Certificate

The dual functional `ising3dDualAlpha9` has `α₀ = 1` and six-significant-digit rational entries.
Its pairing with the radial basis is an explicit quartic in `C₂` over `ℚ(√2)[p]` (`l9Phi_eq`).
Positivity reduces to 34 univariate polynomials in `ℚ(√2)[s]`, each checked by a twelve-digit
`√2` bracket, Bernstein coefficients on 42 subintervals and a shifted-tail expansion.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section


/-! ## A. Exact 9th-order radial basis calculus at `x = 0` -/

section RadialBasisCalculus9

/-- Exact values of `L^{(7)}(0)` and `L^{(8)}(0)` from the recurrence
`iteratedDeriv_radialLogFactor_rec`. -/
theorem iteratedDeriv_radialLogFactor_seven_eight :
    iteratedDeriv 7 radialLogFactor 0 = -(781830 * Real.sqrt 2) ∧
    iteratedDeriv 8 radialLogFactor 0 = 16563330 * Real.sqrt 2 := by
  obtain ⟨-, -, -, -, -, h5, h6⟩ := iteratedDeriv_radialLogFactor_zero_eq
  have h7 : iteratedDeriv 7 radialLogFactor 0 = -(781830 * Real.sqrt 2) := by
    rw [iteratedDeriv_radialLogFactor_rec 5, h6, h5]; norm_num; ring
  have h8 : iteratedDeriv 8 radialLogFactor 0 = 16563330 * Real.sqrt 2 := by
    rw [iteratedDeriv_radialLogFactor_rec 6, h7, h6]; norm_num; ring
  exact ⟨h7, h8⟩

/-- Exact normalized derivative coefficients `r_p^{(k)}(0) / r_p(0)` for `k = 0, ..., 9`. -/
def radialPowDerivCoeff9 (k : Fin 10) (p : ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2 * Real.sqrt 2 * p
  | ⟨2, _⟩ => 8 * p ^ 2 - 2 * Real.sqrt 2 * p
  | ⟨3, _⟩ => 16 * Real.sqrt 2 * p ^ 3 - 24 * p ^ 2 + 14 * Real.sqrt 2 * p
  | ⟨4, _⟩ => 64 * p ^ 4 - 96 * Real.sqrt 2 * p ^ 3 + 248 * p ^ 2 - 54 * Real.sqrt 2 * p
  | ⟨5, _⟩ => 128 * Real.sqrt 2 * p ^ 5 - 640 * p ^ 4 + 1360 * Real.sqrt 2 * p ^ 3 - 1640 * p ^ 2 +
      642 * Real.sqrt 2 * p
  | ⟨6, _⟩ => 512 * p ^ 6 - 1920 * Real.sqrt 2 * p ^ 5 + 11840 * p ^ 4 - 13440 * Real.sqrt 2 * p ^ 3
      + 22568 * p ^ 2 - 4530 * Real.sqrt 2 * p
  | ⟨7, _⟩ => 1024 * Real.sqrt 2 * p ^ 7 - 10752 * p ^ 6 + 44800 * Real.sqrt 2 * p ^ 5 - 161280 *
      p ^ 4 + 219856 * Real.sqrt 2 * p ^ 3 - 233688 * p ^ 2 + 75150 * Real.sqrt 2 * p
  | ⟨8, _⟩ => 4096 * p ^ 8 - 28672 * Real.sqrt 2 * p ^ 7 + 308224 * p ^ 6 - 797440 * Real.sqrt 2 *
      p ^ 5 + 3137344 * p ^ 4 - 3034528 * Real.sqrt 2 * p ^ 3 + 4122936 * p ^ 2 - 781830 * Real.sqrt
      2 * p
  | ⟨9, _⟩ => 8192 * Real.sqrt 2 * p ^ 9 - 147456 * p ^ 8 + 989184 * Real.sqrt 2 * p ^ 7 - 6902784 *
      p ^ 6 + 18307968 * Real.sqrt 2 * p ^ 5 - 54681984 * p ^ 4 + 59857936 * Real.sqrt 2 * p ^ 3 -
      58358376 * p ^ 2 + 16563330 * Real.sqrt 2 * p

/-- **Exact 0th through 9th derivatives of `r_p(x) = ρ(1/2 + x)^p` at `x = 0`.** -/
theorem iteratedDeriv_radialPow_zero9 (p : ℝ) (k : Fin 10) :
    iteratedDeriv k (radialPow p) 0 = radialPowDerivCoeff9 k p * radialPow p 0 := by
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6⟩ := iteratedDeriv_radialLogFactor_zero_eq
  obtain ⟨hL7, hL8⟩ := iteratedDeriv_radialLogFactor_seven_eight
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : iteratedDeriv 0 (radialPow p) 0 = radialPowDerivCoeff9 0 p * radialPow p 0 :=
    iteratedDeriv_radialPow_zero p 0
  have hr1 : iteratedDeriv 1 (radialPow p) 0 = radialPowDerivCoeff9 1 p * radialPow p 0 :=
    iteratedDeriv_radialPow_zero p 1
  have hr2 : iteratedDeriv 2 (radialPow p) 0 = radialPowDerivCoeff9 2 p * radialPow p 0 :=
    iteratedDeriv_radialPow_zero p 2
  have hr3 : iteratedDeriv 3 (radialPow p) 0 = radialPowDerivCoeff9 3 p * radialPow p 0 :=
    iteratedDeriv_radialPow_zero p 3
  have hr4 : iteratedDeriv 4 (radialPow p) 0 = radialPowDerivCoeff9 4 p * radialPow p 0 :=
    iteratedDeriv_radialPow_zero p 4
  have hr5 : iteratedDeriv 5 (radialPow p) 0 = radialPowDerivCoeff9 5 p * radialPow p 0 :=
    iteratedDeriv_radialPow_zero p 5
  have hr6 : iteratedDeriv 6 (radialPow p) 0 = radialPowDerivCoeff9 6 p * radialPow p 0 :=
    iteratedDeriv_radialPow_zero p 6
  have hr7 : iteratedDeriv 7 (radialPow p) 0 = radialPowDerivCoeff9 7 p * radialPow p 0 :=
    iteratedDeriv_radialPow_zero p 7
  have hr8 : iteratedDeriv 8 (radialPow p) 0 = radialPowDerivCoeff9 8 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 7, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hr0, hr1, hr2, hr3, hr4, hr5,
      hr6, hr7, radialPowDerivCoeff9]
    norm_num [Nat.choose]
    linear_combination (2048 * p ^ 8 + 154112 * p ^ 6 + 1568672 * p ^ 4 + 2061468 * p ^ 2) *
      radialPow p 0 * hs2
  have hr9 : iteratedDeriv 9 (radialPow p) 0 = radialPowDerivCoeff9 9 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 8, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hr0, hr1, hr2, hr3, hr4,
      hr5, hr6, hr7, hr8, radialPowDerivCoeff9]
    norm_num [Nat.choose]
    linear_combination (-73728 * p ^ 8 - 3451392 * p ^ 6 - 27340992 * p ^ 4 - 29179188 * p ^ 2) *
      radialPow p 0 * hs2
  fin_cases k
  · exact hr0
  · exact hr1
  · exact hr2
  · exact hr3
  · exact hr4
  · exact hr5
  · exact hr6
  · exact hr7
  · exact hr8
  · exact hr9

end RadialBasisCalculus9

/-! ## B. The `y⁷` Casimir slice, transverse derivatives and the 15-component vector -/

section Casimir3DPDE9

/-- Exact `y⁷`-slice of the 3D `SO(4, 1)` quadratic Casimir PDE along `y = 0`. -/
def casimir3d_eq7 (C2 x g4' g4'' g6 g6' g6'' g8 : ℝ) : ℝ :=
  (8 + 16 * x - 32 * x ^ 2 - 64 * x ^ 3) * g8 +
  ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2 - x ^ 3) * g6'' +
  ((9 / 4 : ℝ) - 15 * x - 39 * x ^ 2) * g6' +
  (-30 - C2 - 108 * x) * g6 +
  (-(1 / 2 : ℝ) - 3 * x) * g4'' - 9 * g4'

/-- **Exact 2D `SO(4, 1)` Casimir operator projection onto `y¹, y³, y⁵, y⁷`** for a `y`-even
block `g = G₀ + G₂ y² + G₄ y⁴ + G₆ y⁶ + G₈ y⁸` (same operator as `casimir3d_2d_pde_y_coeffs`). -/
theorem casimir3d_2d_pde_y_coeffs9
    (C2 x y g0 g0' g0'' g2 g2' g2'' g4 g4' g4'' g6 g6' g6'' g8 g8' g8'' : ℝ) :
    let z := (1 / 2 : ℝ) + x + y
    let zb := (1 / 2 : ℝ) + x - y
    let g := g0 + g2 * y ^ 2 + g4 * y ^ 4 + g6 * y ^ 6 + g8 * y ^ 8
    let gx := g0' + g2' * y ^ 2 + g4' * y ^ 4 + g6' * y ^ 6 + g8' * y ^ 8
    let gy := 2 * g2 * y + 4 * g4 * y ^ 3 + 6 * g6 * y ^ 5 + 8 * g8 * y ^ 7
    let gxx := g0'' + g2'' * y ^ 2 + g4'' * y ^ 4 + g6'' * y ^ 6 + g8'' * y ^ 8
    let gxy := 2 * g2' * y + 4 * g4' * y ^ 3 + 6 * g6' * y ^ 5 + 8 * g8' * y ^ 7
    let gyy := 2 * g2 + 12 * g4 * y ^ 2 + 30 * g6 * y ^ 4 + 56 * g8 * y ^ 6
    let gz := (gx + gy) / 2
    let gzb := (gx - gy) / 2
    let gzz := (gxx + 2 * gxy + gyy) / 4
    let gzbzb := (gxx - 2 * gxy + gyy) / 4
    let Dz := z ^ 2 * (1 - z) * gzz - z ^ 2 * gz
    let Dzb := zb ^ 2 * (1 - zb) * gzbzb - zb ^ 2 * gzb
    let cas := 2 * y * (Dz + Dzb - (C2 / 2) * g) + z * zb * ((1 - z) * gz - (1 - zb) * gzb)
    ∃ rem9 rem11 : ℝ,
      cas = y * casimir3d_eq1 C2 x g0 g0' g0'' g2 +
        y ^ 3 * casimir3d_eq3 C2 x g0' g0'' g2 g2' g2'' g4 +
        y ^ 5 * casimir3d_eq5 C2 x g2' g2'' g4 g4' g4'' g6 +
        y ^ 7 * casimir3d_eq7 C2 x g4' g4'' g6 g6' g6'' g8 +
        y ^ 9 * rem9 + y ^ 11 * rem11 := by
  intro z zb g gx gy gxx gxy gyy gz gzb gzz gzbzb Dz Dzb cas
  refine ⟨ (-13 * g6' + g6'' * (-3 * x - 1/2) + g8 * (-C2 - 192 * x - 48) + g8' * (-51 * x ^ 2 - 19
    * x + 13/4) + g8'' * (-x ^ 3 - x ^ 2/2 + x/4 + 1/8)), (-17 * g8' + g8'' * (-3 * x - 1/2)), ?_⟩
  simp only [cas, Dz, Dzb, gzz, gzbzb, gz, gzb, g, gx, gy, gxx, gxy, gyy, z, zb, casimir3d_eq1,
    casimir3d_eq3, casimir3d_eq5, casimir3d_eq7]
  ring

/-- Transverse derivatives `G_2^{(n)}(0)` solved from the `y^1` slice. -/
def casimir3d9_G2_0 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -2 * ((1 / 8 : ℝ) * g 2 - (3 / 4 : ℝ) * g 1 - C2 * g 0)

def casimir3d9_G2_1 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -2 * (casimir3d9_G2_0 C2 g + (1 / 8 : ℝ) * g 3 - (1 / 2 : ℝ) * g 2 - 3 * g 1 - C2 * g 1)

def casimir3d9_G2_2 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -2 * (2 * casimir3d9_G2_1 C2 g - 4 * casimir3d9_G2_0 C2 g + (1 / 8 : ℝ) * g 4 - (1 / 4 : ℝ) * g 3
    - 7 * g 2 - 6 * g 1 - C2 * g 2)

def casimir3d9_G2_3 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -2 * (3 * casimir3d9_G2_2 C2 g - 12 * casimir3d9_G2_1 C2 g - 24 * casimir3d9_G2_0 C2 g +
    (1 / 8 : ℝ) * g 5 - 12 * g 3 - 24 * g 2 - C2 * g 3)

def casimir3d9_G2_4 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -2 * (4 * casimir3d9_G2_3 C2 g - 24 * casimir3d9_G2_2 C2 g - 96 * casimir3d9_G2_1 C2 g +
    (1 / 8 : ℝ) * g 6 + (1 / 4 : ℝ) * g 5 - 18 * g 4 - 60 * g 3 - C2 * g 4)

def casimir3d9_G2_5 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -2 * (5 * casimir3d9_G2_4 C2 g - 40 * casimir3d9_G2_3 C2 g - 240 * casimir3d9_G2_2 C2 g +
    (1 / 8 : ℝ) * g 7 + (1 / 2 : ℝ) * g 6 - 25 * g 5 - 120 * g 4 - C2 * g 5)

def casimir3d9_G2_6 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -2 * (6 * casimir3d9_G2_5 C2 g - 60 * casimir3d9_G2_4 C2 g - 480 * casimir3d9_G2_3 C2 g +
    (1 / 8 : ℝ) * g 8 + (3 / 4 : ℝ) * g 7 - 33 * g 6 - 210 * g 5 - C2 * g 6)

def casimir3d9_G2_7 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -2 * (7 * casimir3d9_G2_6 C2 g - 84 * casimir3d9_G2_5 C2 g - 840 * casimir3d9_G2_4 C2 g +
    (1 / 8 : ℝ) * g 9 + g 8 - 42 * g 7 - 336 * g 6 - C2 * g 7)

/-- The 8 transverse derivatives `G_2^{(0..7)}(0)` packaged. -/
def casimir3d9_G2 (C2 : ℝ) (g : Fin 10 → ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => casimir3d9_G2_0 C2 g
  | ⟨1, _⟩ => casimir3d9_G2_1 C2 g
  | ⟨2, _⟩ => casimir3d9_G2_2 C2 g
  | ⟨3, _⟩ => casimir3d9_G2_3 C2 g
  | ⟨4, _⟩ => casimir3d9_G2_4 C2 g
  | ⟨5, _⟩ => casimir3d9_G2_5 C2 g
  | ⟨6, _⟩ => casimir3d9_G2_6 C2 g
  | ⟨7, _⟩ => casimir3d9_G2_7 C2 g

/-- Transverse derivatives `G_4^{(n)}(0)` solved from the `y^3` slice. -/
def casimir3d9_G4_0 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((1 / 8 : ℝ) * casimir3d9_G2_2 C2 g + (1 / 4 : ℝ) * casimir3d9_G2_1 C2 g - C2 *
    casimir3d9_G2_0 C2 g - 6 * casimir3d9_G2_0 C2 g - (1 / 2 : ℝ) * g 2 - g 1)

def casimir3d9_G4_1 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (4 * casimir3d9_G4_0 C2 g + (1 / 8 : ℝ) * casimir3d9_G2_3 C2 g + (1 / 2 : ℝ) *
    casimir3d9_G2_2 C2 g - 13 * casimir3d9_G2_1 C2 g - C2 * casimir3d9_G2_1 C2 g - 12 *
    casimir3d9_G2_0 C2 g - (1 / 2 : ℝ) * g 3 - 4 * g 2)

def casimir3d9_G4_2 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (8 * casimir3d9_G4_1 C2 g - 16 * casimir3d9_G4_0 C2 g + (1 / 8 : ℝ) *
    casimir3d9_G2_4 C2 g + (3 / 4 : ℝ) * casimir3d9_G2_3 C2 g - 21 * casimir3d9_G2_2 C2 g - 54 *
    casimir3d9_G2_1 C2 g - C2 * casimir3d9_G2_2 C2 g - (1 / 2 : ℝ) * g 4 - 7 * g 3)

def casimir3d9_G4_3 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (12 * casimir3d9_G4_2 C2 g - 48 * casimir3d9_G4_1 C2 g - 96 * casimir3d9_G4_0 C2 g
    + (1 / 8 : ℝ) * casimir3d9_G2_5 C2 g + casimir3d9_G2_4 C2 g - 30 * casimir3d9_G2_3 C2 g - 132 *
    casimir3d9_G2_2 C2 g - C2 * casimir3d9_G2_3 C2 g - (1 / 2 : ℝ) * g 5 - 10 * g 4)

def casimir3d9_G4_4 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (16 * casimir3d9_G4_3 C2 g - 96 * casimir3d9_G4_2 C2 g - 384 * casimir3d9_G4_1 C2 g
    + (1 / 8 : ℝ) * casimir3d9_G2_6 C2 g + (5 / 4 : ℝ) * casimir3d9_G2_5 C2 g - 40 * casimir3d9_G2_4
    C2 g - 252 * casimir3d9_G2_3 C2 g - C2 * casimir3d9_G2_4 C2 g - (1 / 2 : ℝ) * g 6 - 13 * g 5)

def casimir3d9_G4_5 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (20 * casimir3d9_G4_4 C2 g - 160 * casimir3d9_G4_3 C2 g - 960 * casimir3d9_G4_2 C2
    g + (1 / 8 : ℝ) * casimir3d9_G2_7 C2 g + (3 / 2 : ℝ) * casimir3d9_G2_6 C2 g - 51 *
    casimir3d9_G2_5 C2 g - 420 * casimir3d9_G2_4 C2 g - C2 * casimir3d9_G2_5 C2 g - (1 / 2 : ℝ) * g
    7 - 16 * g 6)

/-- The 6 transverse derivatives `G_4^{(0..5)}(0)` packaged. -/
def casimir3d9_G4 (C2 : ℝ) (g : Fin 10 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => casimir3d9_G4_0 C2 g
  | ⟨1, _⟩ => casimir3d9_G4_1 C2 g
  | ⟨2, _⟩ => casimir3d9_G4_2 C2 g
  | ⟨3, _⟩ => casimir3d9_G4_3 C2 g
  | ⟨4, _⟩ => casimir3d9_G4_4 C2 g
  | ⟨5, _⟩ => casimir3d9_G4_5 C2 g

/-- Transverse derivatives `G_6^{(n)}(0)` solved from the `y^5` slice. -/
def casimir3d9_G6_0 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(2 / 9 : ℝ) * ((1 / 8 : ℝ) * casimir3d9_G4_2 C2 g + (5 / 4 : ℝ) * casimir3d9_G4_1 C2 g - C2 *
    casimir3d9_G4_0 C2 g - 16 * casimir3d9_G4_0 C2 g - (1 / 2 : ℝ) * casimir3d9_G2_2 C2 g - 5 *
    casimir3d9_G2_1 C2 g)

def casimir3d9_G6_1 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(2 / 9 : ℝ) * (9 * casimir3d9_G6_0 C2 g + (1 / 8 : ℝ) * casimir3d9_G4_3 C2 g + (3 / 2 : ℝ) *
    casimir3d9_G4_2 C2 g - 27 * casimir3d9_G4_1 C2 g - C2 * casimir3d9_G4_1 C2 g - 48 *
    casimir3d9_G4_0 C2 g - (1 / 2 : ℝ) * casimir3d9_G2_3 C2 g - 8 * casimir3d9_G2_2 C2 g)

def casimir3d9_G6_2 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(2 / 9 : ℝ) * (18 * casimir3d9_G6_1 C2 g - 36 * casimir3d9_G6_0 C2 g + (1 / 8 : ℝ) *
    casimir3d9_G4_4 C2 g + (7 / 4 : ℝ) * casimir3d9_G4_3 C2 g - 39 * casimir3d9_G4_2 C2 g - 150 *
    casimir3d9_G4_1 C2 g - C2 * casimir3d9_G4_2 C2 g - (1 / 2 : ℝ) * casimir3d9_G2_4 C2 g - 11 *
    casimir3d9_G2_3 C2 g)

def casimir3d9_G6_3 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(2 / 9 : ℝ) * (27 * casimir3d9_G6_2 C2 g - 108 * casimir3d9_G6_1 C2 g - 216 * casimir3d9_G6_0 C2
    g + (1 / 8 : ℝ) * casimir3d9_G4_5 C2 g + 2 * casimir3d9_G4_4 C2 g - 52 * casimir3d9_G4_3 C2 g -
    312 * casimir3d9_G4_2 C2 g - C2 * casimir3d9_G4_3 C2 g - (1 / 2 : ℝ) * casimir3d9_G2_5 C2 g - 14
    * casimir3d9_G2_4 C2 g)

/-- The 4 transverse derivatives `G_6^{(0..3)}(0)` packaged. -/
def casimir3d9_G6 (C2 : ℝ) (g : Fin 10 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => casimir3d9_G6_0 C2 g
  | ⟨1, _⟩ => casimir3d9_G6_1 C2 g
  | ⟨2, _⟩ => casimir3d9_G6_2 C2 g
  | ⟨3, _⟩ => casimir3d9_G6_3 C2 g

/-- Transverse derivatives `G_8^{(n)}(0)` solved from the `y^7` slice. -/
def casimir3d9_G8_0 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(1 / 8 : ℝ) * ((1 / 8 : ℝ) * casimir3d9_G6_2 C2 g + (9 / 4 : ℝ) * casimir3d9_G6_1 C2 g - C2 *
    casimir3d9_G6_0 C2 g - 30 * casimir3d9_G6_0 C2 g - (1 / 2 : ℝ) * casimir3d9_G4_2 C2 g - 9 *
    casimir3d9_G4_1 C2 g)

def casimir3d9_G8_1 (C2 : ℝ) (g : Fin 10 → ℝ) : ℝ :=
  -(1 / 8 : ℝ) * (16 * casimir3d9_G8_0 C2 g + (1 / 8 : ℝ) * casimir3d9_G6_3 C2 g + (5 / 2 : ℝ) *
    casimir3d9_G6_2 C2 g - 45 * casimir3d9_G6_1 C2 g - C2 * casimir3d9_G6_1 C2 g - 108 *
    casimir3d9_G6_0 C2 g - (1 / 2 : ℝ) * casimir3d9_G4_3 C2 g - 12 * casimir3d9_G4_2 C2 g)

/-- The 2 transverse derivatives `G_8^{(0..1)}(0)` packaged. -/
def casimir3d9_G8 (C2 : ℝ) (g : Fin 10 → ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => casimir3d9_G8_0 C2 g
  | ⟨1, _⟩ => casimir3d9_G8_1 C2 g

/-- Normalized Taylor coefficient `[x^m] W_{2r}(x)` of the `y^{2r}`-slice of
`((1 - 2 x)² - 4 y²)^a` (`r ∈ {0, 1, 2, 3, 4}`). -/
def crossingW9 (a : ℝ) (r m : ℕ) : ℝ :=
  match r with
  | 0 => binomPowCoeff (2 * a) m
  | 1 => (-4 * a) * binomPowCoeff (2 * a - 2) m
  | 2 => (8 * a * (a - 1)) * binomPowCoeff (2 * a - 4) m
  | 3 => (-(32 / 3 : ℝ) * a * (a - 1) * (a - 2)) * binomPowCoeff (2 * a - 6) m
  | _ => ((32 / 3 : ℝ) * a * (a - 1) * (a - 2) * (a - 3)) * binomPowCoeff (2 * a - 8) m

/-- Normalized Cauchy product `∑_{j=0}^m crossingW9 a r (m - j) * (G_j / j!)`. -/
def crossingSliceTerm9 (a : ℝ) (r m : ℕ) (G : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), crossingW9 a r (m - j) * (G j / (j.factorial : ℝ))

/-- **Exact 15-component `Λ = 9` 3D crossing vector**: normalized Taylor coefficients `[x^m y^(2k)]`
of `((1 - 2 x)² - 4 y²)^a g(x, y)` at the origin, ordered as `0`: `(1, 0)`, `1`: `(3, 0)`, `2`:
`(5, 0)`, `3`: `(7, 0)`, `4`: `(9, 0)`, `5`: `(1, 2)`, `6`: `(3, 2)`, `7`: `(5, 2)`, `8`: `(7, 2)`,
`9`: `(1, 4)`, `10`: `(3, 4)`, `11`: `(5, 4)`, `12`: `(1, 6)`, `13`: `(3, 6)`, `14`: `(1, 8)`. -/
def crossing3dVec9 (a C2 : ℝ) (g : Fin 10 → ℝ) : Fin 15 → ℝ :=
  let G0 : ℕ → ℝ := fun n => if h : n < 10 then g ⟨n, h⟩ else 0
  let G2 : ℕ → ℝ := fun n => if h : n < 8 then casimir3d9_G2 C2 g ⟨n, h⟩ else 0
  let G4 : ℕ → ℝ := fun n => if h : n < 6 then casimir3d9_G4 C2 g ⟨n, h⟩ else 0
  let G6 : ℕ → ℝ := fun n => if h : n < 4 then casimir3d9_G6 C2 g ⟨n, h⟩ else 0
  let G8 : ℕ → ℝ := fun n => if h : n < 2 then casimir3d9_G8 C2 g ⟨n, h⟩ else 0
  fun j => match j with
  | ⟨0, _⟩ => crossingSliceTerm9 a 0 1 G0
  | ⟨1, _⟩ => crossingSliceTerm9 a 0 3 G0
  | ⟨2, _⟩ => crossingSliceTerm9 a 0 5 G0
  | ⟨3, _⟩ => crossingSliceTerm9 a 0 7 G0
  | ⟨4, _⟩ => crossingSliceTerm9 a 0 9 G0
  | ⟨5, _⟩ => crossingSliceTerm9 a 0 1 G2 + crossingSliceTerm9 a 1 1 G0
  | ⟨6, _⟩ => crossingSliceTerm9 a 0 3 G2 + crossingSliceTerm9 a 1 3 G0
  | ⟨7, _⟩ => crossingSliceTerm9 a 0 5 G2 + crossingSliceTerm9 a 1 5 G0
  | ⟨8, _⟩ => crossingSliceTerm9 a 0 7 G2 + crossingSliceTerm9 a 1 7 G0
  | ⟨9, _⟩ => crossingSliceTerm9 a 0 1 G4 + crossingSliceTerm9 a 1 1 G2 + crossingSliceTerm9 a 2 1
      G0
  | ⟨10, _⟩ => crossingSliceTerm9 a 0 3 G4 + crossingSliceTerm9 a 1 3 G2 + crossingSliceTerm9 a 2 3
      G0
  | ⟨11, _⟩ => crossingSliceTerm9 a 0 5 G4 + crossingSliceTerm9 a 1 5 G2 + crossingSliceTerm9 a 2 5
      G0
  | ⟨12, _⟩ => crossingSliceTerm9 a 0 1 G6 + crossingSliceTerm9 a 1 1 G4 + crossingSliceTerm9 a 2 1
      G2 + crossingSliceTerm9 a 3 1 G0
  | ⟨13, _⟩ => crossingSliceTerm9 a 0 3 G6 + crossingSliceTerm9 a 1 3 G4 + crossingSliceTerm9 a 2 3
      G2 + crossingSliceTerm9 a 3 3 G0
  | ⟨14, _⟩ => crossingSliceTerm9 a 0 1 G8 + crossingSliceTerm9 a 1 1 G6 + crossingSliceTerm9 a 2 1
      G4 + crossingSliceTerm9 a 3 1 G2 + crossingSliceTerm9 a 4 1 G0

/-- Identity-block 15-component `Λ = 9` crossing vector (`C_2 = 0`, `g = 1`). -/
def identity3dCrossingVec9 (a : ℝ) : Fin 15 → ℝ :=
  crossing3dVec9 a 0 (fun r => if r.val = 0 then 1 else 0)

/-- Normalized 15-component crossing vector of the radial basis function `r_p(x)`, divided by
`r_p(0) = ρ(1/2)^p > 0`. -/
def radialBasisVec3D9 (a C2 p : ℝ) : Fin 15 → ℝ :=
  crossing3dVec9 a C2 (fun r => radialPowDerivCoeff9 r p)

private lemma l9A_2_0 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G2_0 C2 (g + h) = casimir3d9_G2_0 C2 g + casimir3d9_G2_0 C2 h := by
  unfold casimir3d9_G2_0
  simp only [Pi.add_apply]; ring

private lemma l9A_2_1 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G2_1 C2 (g + h) = casimir3d9_G2_1 C2 g + casimir3d9_G2_1 C2 h := by
  unfold casimir3d9_G2_1
  rw [l9A_2_0 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_2_2 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G2_2 C2 (g + h) = casimir3d9_G2_2 C2 g + casimir3d9_G2_2 C2 h := by
  unfold casimir3d9_G2_2
  rw [l9A_2_0 C2 g h, l9A_2_1 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_2_3 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G2_3 C2 (g + h) = casimir3d9_G2_3 C2 g + casimir3d9_G2_3 C2 h := by
  unfold casimir3d9_G2_3
  rw [l9A_2_0 C2 g h, l9A_2_1 C2 g h, l9A_2_2 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_2_4 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G2_4 C2 (g + h) = casimir3d9_G2_4 C2 g + casimir3d9_G2_4 C2 h := by
  unfold casimir3d9_G2_4
  rw [l9A_2_1 C2 g h, l9A_2_2 C2 g h, l9A_2_3 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_2_5 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G2_5 C2 (g + h) = casimir3d9_G2_5 C2 g + casimir3d9_G2_5 C2 h := by
  unfold casimir3d9_G2_5
  rw [l9A_2_2 C2 g h, l9A_2_3 C2 g h, l9A_2_4 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_2_6 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G2_6 C2 (g + h) = casimir3d9_G2_6 C2 g + casimir3d9_G2_6 C2 h := by
  unfold casimir3d9_G2_6
  rw [l9A_2_3 C2 g h, l9A_2_4 C2 g h, l9A_2_5 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_2_7 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G2_7 C2 (g + h) = casimir3d9_G2_7 C2 g + casimir3d9_G2_7 C2 h := by
  unfold casimir3d9_G2_7
  rw [l9A_2_4 C2 g h, l9A_2_5 C2 g h, l9A_2_6 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_4_0 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G4_0 C2 (g + h) = casimir3d9_G4_0 C2 g + casimir3d9_G4_0 C2 h := by
  unfold casimir3d9_G4_0
  rw [l9A_2_0 C2 g h, l9A_2_1 C2 g h, l9A_2_2 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_4_1 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G4_1 C2 (g + h) = casimir3d9_G4_1 C2 g + casimir3d9_G4_1 C2 h := by
  unfold casimir3d9_G4_1
  rw [l9A_2_0 C2 g h, l9A_2_1 C2 g h, l9A_2_2 C2 g h, l9A_2_3 C2 g h, l9A_4_0 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_4_2 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G4_2 C2 (g + h) = casimir3d9_G4_2 C2 g + casimir3d9_G4_2 C2 h := by
  unfold casimir3d9_G4_2
  rw [l9A_2_1 C2 g h, l9A_2_2 C2 g h, l9A_2_3 C2 g h, l9A_2_4 C2 g h, l9A_4_0 C2 g h, l9A_4_1 C2 g
    h]
  simp only [Pi.add_apply]; ring

private lemma l9A_4_3 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G4_3 C2 (g + h) = casimir3d9_G4_3 C2 g + casimir3d9_G4_3 C2 h := by
  unfold casimir3d9_G4_3
  rw [l9A_2_2 C2 g h, l9A_2_3 C2 g h, l9A_2_4 C2 g h, l9A_2_5 C2 g h, l9A_4_0 C2 g h, l9A_4_1 C2 g
    h, l9A_4_2 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_4_4 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G4_4 C2 (g + h) = casimir3d9_G4_4 C2 g + casimir3d9_G4_4 C2 h := by
  unfold casimir3d9_G4_4
  rw [l9A_2_3 C2 g h, l9A_2_4 C2 g h, l9A_2_5 C2 g h, l9A_2_6 C2 g h, l9A_4_1 C2 g h, l9A_4_2 C2 g
    h, l9A_4_3 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_4_5 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G4_5 C2 (g + h) = casimir3d9_G4_5 C2 g + casimir3d9_G4_5 C2 h := by
  unfold casimir3d9_G4_5
  rw [l9A_2_4 C2 g h, l9A_2_5 C2 g h, l9A_2_6 C2 g h, l9A_2_7 C2 g h, l9A_4_2 C2 g h, l9A_4_3 C2 g
    h, l9A_4_4 C2 g h]
  simp only [Pi.add_apply]; ring

private lemma l9A_6_0 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G6_0 C2 (g + h) = casimir3d9_G6_0 C2 g + casimir3d9_G6_0 C2 h := by
  unfold casimir3d9_G6_0
  rw [l9A_2_1 C2 g h, l9A_2_2 C2 g h, l9A_4_0 C2 g h, l9A_4_1 C2 g h, l9A_4_2 C2 g h]
  ring

private lemma l9A_6_1 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G6_1 C2 (g + h) = casimir3d9_G6_1 C2 g + casimir3d9_G6_1 C2 h := by
  unfold casimir3d9_G6_1
  rw [l9A_2_2 C2 g h, l9A_2_3 C2 g h, l9A_4_0 C2 g h, l9A_4_1 C2 g h, l9A_4_2 C2 g h, l9A_4_3 C2 g
    h, l9A_6_0 C2 g h]
  ring

private lemma l9A_6_2 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G6_2 C2 (g + h) = casimir3d9_G6_2 C2 g + casimir3d9_G6_2 C2 h := by
  unfold casimir3d9_G6_2
  rw [l9A_2_3 C2 g h, l9A_2_4 C2 g h, l9A_4_1 C2 g h, l9A_4_2 C2 g h, l9A_4_3 C2 g h, l9A_4_4 C2 g
    h, l9A_6_0 C2 g h, l9A_6_1 C2 g h]
  ring

private lemma l9A_6_3 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G6_3 C2 (g + h) = casimir3d9_G6_3 C2 g + casimir3d9_G6_3 C2 h := by
  unfold casimir3d9_G6_3
  rw [l9A_2_4 C2 g h, l9A_2_5 C2 g h, l9A_4_2 C2 g h, l9A_4_3 C2 g h, l9A_4_4 C2 g h, l9A_4_5 C2 g
    h, l9A_6_0 C2 g h, l9A_6_1 C2 g h, l9A_6_2 C2 g h]
  ring

private lemma l9A_8_0 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G8_0 C2 (g + h) = casimir3d9_G8_0 C2 g + casimir3d9_G8_0 C2 h := by
  unfold casimir3d9_G8_0
  rw [l9A_4_1 C2 g h, l9A_4_2 C2 g h, l9A_6_0 C2 g h, l9A_6_1 C2 g h, l9A_6_2 C2 g h]
  ring

private lemma l9A_8_1 (C2 : ℝ) (g h : Fin 10 → ℝ) :
    casimir3d9_G8_1 C2 (g + h) = casimir3d9_G8_1 C2 g + casimir3d9_G8_1 C2 h := by
  unfold casimir3d9_G8_1
  rw [l9A_4_2 C2 g h, l9A_4_3 C2 g h, l9A_6_0 C2 g h, l9A_6_1 C2 g h, l9A_6_2 C2 g h, l9A_6_3 C2 g
    h, l9A_8_0 C2 g h]
  ring

private lemma l9S_2_0 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G2_0 C2 (s • g) = s * casimir3d9_G2_0 C2 g := by
  unfold casimir3d9_G2_0
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_2_1 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G2_1 C2 (s • g) = s * casimir3d9_G2_1 C2 g := by
  unfold casimir3d9_G2_1
  rw [l9S_2_0 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_2_2 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G2_2 C2 (s • g) = s * casimir3d9_G2_2 C2 g := by
  unfold casimir3d9_G2_2
  rw [l9S_2_0 C2 s g, l9S_2_1 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_2_3 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G2_3 C2 (s • g) = s * casimir3d9_G2_3 C2 g := by
  unfold casimir3d9_G2_3
  rw [l9S_2_0 C2 s g, l9S_2_1 C2 s g, l9S_2_2 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_2_4 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G2_4 C2 (s • g) = s * casimir3d9_G2_4 C2 g := by
  unfold casimir3d9_G2_4
  rw [l9S_2_1 C2 s g, l9S_2_2 C2 s g, l9S_2_3 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_2_5 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G2_5 C2 (s • g) = s * casimir3d9_G2_5 C2 g := by
  unfold casimir3d9_G2_5
  rw [l9S_2_2 C2 s g, l9S_2_3 C2 s g, l9S_2_4 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_2_6 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G2_6 C2 (s • g) = s * casimir3d9_G2_6 C2 g := by
  unfold casimir3d9_G2_6
  rw [l9S_2_3 C2 s g, l9S_2_4 C2 s g, l9S_2_5 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_2_7 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G2_7 C2 (s • g) = s * casimir3d9_G2_7 C2 g := by
  unfold casimir3d9_G2_7
  rw [l9S_2_4 C2 s g, l9S_2_5 C2 s g, l9S_2_6 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_4_0 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G4_0 C2 (s • g) = s * casimir3d9_G4_0 C2 g := by
  unfold casimir3d9_G4_0
  rw [l9S_2_0 C2 s g, l9S_2_1 C2 s g, l9S_2_2 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_4_1 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G4_1 C2 (s • g) = s * casimir3d9_G4_1 C2 g := by
  unfold casimir3d9_G4_1
  rw [l9S_2_0 C2 s g, l9S_2_1 C2 s g, l9S_2_2 C2 s g, l9S_2_3 C2 s g, l9S_4_0 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_4_2 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G4_2 C2 (s • g) = s * casimir3d9_G4_2 C2 g := by
  unfold casimir3d9_G4_2
  rw [l9S_2_1 C2 s g, l9S_2_2 C2 s g, l9S_2_3 C2 s g, l9S_2_4 C2 s g, l9S_4_0 C2 s g, l9S_4_1 C2 s
    g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_4_3 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G4_3 C2 (s • g) = s * casimir3d9_G4_3 C2 g := by
  unfold casimir3d9_G4_3
  rw [l9S_2_2 C2 s g, l9S_2_3 C2 s g, l9S_2_4 C2 s g, l9S_2_5 C2 s g, l9S_4_0 C2 s g, l9S_4_1 C2 s
    g, l9S_4_2 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_4_4 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G4_4 C2 (s • g) = s * casimir3d9_G4_4 C2 g := by
  unfold casimir3d9_G4_4
  rw [l9S_2_3 C2 s g, l9S_2_4 C2 s g, l9S_2_5 C2 s g, l9S_2_6 C2 s g, l9S_4_1 C2 s g, l9S_4_2 C2 s
    g, l9S_4_3 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_4_5 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G4_5 C2 (s • g) = s * casimir3d9_G4_5 C2 g := by
  unfold casimir3d9_G4_5
  rw [l9S_2_4 C2 s g, l9S_2_5 C2 s g, l9S_2_6 C2 s g, l9S_2_7 C2 s g, l9S_4_2 C2 s g, l9S_4_3 C2 s
    g, l9S_4_4 C2 s g]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma l9S_6_0 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G6_0 C2 (s • g) = s * casimir3d9_G6_0 C2 g := by
  unfold casimir3d9_G6_0
  rw [l9S_2_1 C2 s g, l9S_2_2 C2 s g, l9S_4_0 C2 s g, l9S_4_1 C2 s g, l9S_4_2 C2 s g]
  ring

private lemma l9S_6_1 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G6_1 C2 (s • g) = s * casimir3d9_G6_1 C2 g := by
  unfold casimir3d9_G6_1
  rw [l9S_2_2 C2 s g, l9S_2_3 C2 s g, l9S_4_0 C2 s g, l9S_4_1 C2 s g, l9S_4_2 C2 s g, l9S_4_3 C2 s
    g, l9S_6_0 C2 s g]
  ring

private lemma l9S_6_2 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G6_2 C2 (s • g) = s * casimir3d9_G6_2 C2 g := by
  unfold casimir3d9_G6_2
  rw [l9S_2_3 C2 s g, l9S_2_4 C2 s g, l9S_4_1 C2 s g, l9S_4_2 C2 s g, l9S_4_3 C2 s g, l9S_4_4 C2 s
    g, l9S_6_0 C2 s g, l9S_6_1 C2 s g]
  ring

private lemma l9S_6_3 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G6_3 C2 (s • g) = s * casimir3d9_G6_3 C2 g := by
  unfold casimir3d9_G6_3
  rw [l9S_2_4 C2 s g, l9S_2_5 C2 s g, l9S_4_2 C2 s g, l9S_4_3 C2 s g, l9S_4_4 C2 s g, l9S_4_5 C2 s
    g, l9S_6_0 C2 s g, l9S_6_1 C2 s g, l9S_6_2 C2 s g]
  ring

private lemma l9S_8_0 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G8_0 C2 (s • g) = s * casimir3d9_G8_0 C2 g := by
  unfold casimir3d9_G8_0
  rw [l9S_4_1 C2 s g, l9S_4_2 C2 s g, l9S_6_0 C2 s g, l9S_6_1 C2 s g, l9S_6_2 C2 s g]
  ring

private lemma l9S_8_1 (C2 s : ℝ) (g : Fin 10 → ℝ) :
    casimir3d9_G8_1 C2 (s • g) = s * casimir3d9_G8_1 C2 g := by
  unfold casimir3d9_G8_1
  rw [l9S_4_2 C2 s g, l9S_4_3 C2 s g, l9S_6_0 C2 s g, l9S_6_1 C2 s g, l9S_6_2 C2 s g, l9S_6_3 C2 s
    g, l9S_8_0 C2 s g]
  ring

private lemma crossingSliceTerm9_add (a : ℝ) (r m : ℕ) (G H : ℕ → ℝ) :
    crossingSliceTerm9 a r m (fun n => G n + H n) =
      crossingSliceTerm9 a r m G + crossingSliceTerm9 a r m H := by
  unfold crossingSliceTerm9
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma crossingSliceTerm9_smul (a s : ℝ) (r m : ℕ) (G : ℕ → ℝ) :
    crossingSliceTerm9 a r m (fun n => s * G n) = s * crossingSliceTerm9 a r m G := by
  unfold crossingSliceTerm9
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma casimir3d9_G2_add (C2 : ℝ) (g h : Fin 10 → ℝ) (m : Fin 8) :
    casimir3d9_G2 C2 (g + h) m = casimir3d9_G2 C2 g m + casimir3d9_G2 C2 h m := by
  fin_cases m <;> simp only [casimir3d9_G2] <;>
    first
      | exact l9A_2_0 C2 g h
      | exact l9A_2_1 C2 g h
      | exact l9A_2_2 C2 g h
      | exact l9A_2_3 C2 g h
      | exact l9A_2_4 C2 g h
      | exact l9A_2_5 C2 g h
      | exact l9A_2_6 C2 g h
      | exact l9A_2_7 C2 g h

private lemma casimir3d9_G2_smul (C2 s : ℝ) (g : Fin 10 → ℝ) (m : Fin 8) :
    casimir3d9_G2 C2 (s • g) m = s * casimir3d9_G2 C2 g m := by
  fin_cases m <;> simp only [casimir3d9_G2] <;>
    first
      | exact l9S_2_0 C2 s g
      | exact l9S_2_1 C2 s g
      | exact l9S_2_2 C2 s g
      | exact l9S_2_3 C2 s g
      | exact l9S_2_4 C2 s g
      | exact l9S_2_5 C2 s g
      | exact l9S_2_6 C2 s g
      | exact l9S_2_7 C2 s g

private lemma casimir3d9_G4_add (C2 : ℝ) (g h : Fin 10 → ℝ) (m : Fin 6) :
    casimir3d9_G4 C2 (g + h) m = casimir3d9_G4 C2 g m + casimir3d9_G4 C2 h m := by
  fin_cases m <;> simp only [casimir3d9_G4] <;>
    first
      | exact l9A_4_0 C2 g h
      | exact l9A_4_1 C2 g h
      | exact l9A_4_2 C2 g h
      | exact l9A_4_3 C2 g h
      | exact l9A_4_4 C2 g h
      | exact l9A_4_5 C2 g h

private lemma casimir3d9_G4_smul (C2 s : ℝ) (g : Fin 10 → ℝ) (m : Fin 6) :
    casimir3d9_G4 C2 (s • g) m = s * casimir3d9_G4 C2 g m := by
  fin_cases m <;> simp only [casimir3d9_G4] <;>
    first
      | exact l9S_4_0 C2 s g
      | exact l9S_4_1 C2 s g
      | exact l9S_4_2 C2 s g
      | exact l9S_4_3 C2 s g
      | exact l9S_4_4 C2 s g
      | exact l9S_4_5 C2 s g

private lemma casimir3d9_G6_add (C2 : ℝ) (g h : Fin 10 → ℝ) (m : Fin 4) :
    casimir3d9_G6 C2 (g + h) m = casimir3d9_G6 C2 g m + casimir3d9_G6 C2 h m := by
  fin_cases m <;> simp only [casimir3d9_G6] <;>
    first
      | exact l9A_6_0 C2 g h
      | exact l9A_6_1 C2 g h
      | exact l9A_6_2 C2 g h
      | exact l9A_6_3 C2 g h

private lemma casimir3d9_G6_smul (C2 s : ℝ) (g : Fin 10 → ℝ) (m : Fin 4) :
    casimir3d9_G6 C2 (s • g) m = s * casimir3d9_G6 C2 g m := by
  fin_cases m <;> simp only [casimir3d9_G6] <;>
    first
      | exact l9S_6_0 C2 s g
      | exact l9S_6_1 C2 s g
      | exact l9S_6_2 C2 s g
      | exact l9S_6_3 C2 s g

private lemma casimir3d9_G8_add (C2 : ℝ) (g h : Fin 10 → ℝ) (m : Fin 2) :
    casimir3d9_G8 C2 (g + h) m = casimir3d9_G8 C2 g m + casimir3d9_G8 C2 h m := by
  fin_cases m <;> simp only [casimir3d9_G8] <;>
    first | exact l9A_8_0 C2 g h | exact l9A_8_1 C2 g h

private lemma casimir3d9_G8_smul (C2 s : ℝ) (g : Fin 10 → ℝ) (m : Fin 2) :
    casimir3d9_G8 C2 (s • g) m = s * casimir3d9_G8 C2 g m := by
  fin_cases m <;> simp only [casimir3d9_G8] <;>
    first | exact l9S_8_0 C2 s g | exact l9S_8_1 C2 s g

/-- Exact `ℝ`-linear map realizing the `j`-th component of `crossing3dVec9 a C2`. -/
def crossing3dLinearMap9 (a C2 : ℝ) (j : Fin 15) : (Fin 10 → ℝ) →ₗ[ℝ] ℝ where
  toFun g := crossing3dVec9 a C2 g j
  map_add' g h := by
    have h0 : (fun n => if hn : n < 10 then (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 10 then g ⟨n, hn⟩ else 0) +
          (if hn : n < 10 then h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs <;> simp
    have h2 : (fun n => if hn : n < 8 then casimir3d9_G2 C2 (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 8 then casimir3d9_G2 C2 g ⟨n, hn⟩ else 0) +
          (if hn : n < 8 then casimir3d9_G2 C2 h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d9_G2_add C2 g h ⟨n, hn⟩
      · ring
    have h4 : (fun n => if hn : n < 6 then casimir3d9_G4 C2 (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 6 then casimir3d9_G4 C2 g ⟨n, hn⟩ else 0) +
          (if hn : n < 6 then casimir3d9_G4 C2 h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d9_G4_add C2 g h ⟨n, hn⟩
      · ring
    have h6 : (fun n => if hn : n < 4 then casimir3d9_G6 C2 (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 4 then casimir3d9_G6 C2 g ⟨n, hn⟩ else 0) +
          (if hn : n < 4 then casimir3d9_G6 C2 h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d9_G6_add C2 g h ⟨n, hn⟩
      · ring
    have h8 : (fun n => if hn : n < 2 then casimir3d9_G8 C2 (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 2 then casimir3d9_G8 C2 g ⟨n, hn⟩ else 0) +
          (if hn : n < 2 then casimir3d9_G8 C2 h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d9_G8_add C2 g h ⟨n, hn⟩
      · ring
    fin_cases j <;>
      simp only [crossing3dVec9, h0, h2, h4, h6, h8, crossingSliceTerm9_add] <;> ring
  map_smul' s g := by
    have h0 : (fun n => if hn : n < 10 then (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 10 then g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs <;> simp
    have h2 : (fun n => if hn : n < 8 then casimir3d9_G2 C2 (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 8 then casimir3d9_G2 C2 g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d9_G2_smul C2 s g ⟨n, hn⟩
      · ring
    have h4 : (fun n => if hn : n < 6 then casimir3d9_G4 C2 (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 6 then casimir3d9_G4 C2 g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d9_G4_smul C2 s g ⟨n, hn⟩
      · ring
    have h6 : (fun n => if hn : n < 4 then casimir3d9_G6 C2 (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 4 then casimir3d9_G6 C2 g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d9_G6_smul C2 s g ⟨n, hn⟩
      · ring
    have h8 : (fun n => if hn : n < 2 then casimir3d9_G8 C2 (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 2 then casimir3d9_G8 C2 g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d9_G8_smul C2 s g ⟨n, hn⟩
      · ring
    fin_cases j <;>
      simp only [crossing3dVec9, h0, h2, h4, h6, h8, crossingSliceTerm9_smul, RingHom.id_apply,
        smul_eq_mul] <;> ring

/-- Exact finite-basis expansion of `crossing3dVec9 a C2 g j` over `r : Fin 10`. -/
theorem crossing3dVec9_eq_sum_basis (a C2 : ℝ) (g : Fin 10 → ℝ) (j : Fin 15) :
    crossing3dVec9 a C2 g j =
      ∑ r : Fin 10, crossing3dVec9 a C2 (Pi.single r 1) j * g r := by
  have hg : g = ∑ r : Fin 10, g r • Pi.single r (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc crossing3dVec9 a C2 g j
      = crossing3dLinearMap9 a C2 j (∑ r : Fin 10, g r • Pi.single r (1 : ℝ)) := by
        conv_lhs => rw [hg]
        rfl
    _ = ∑ r : Fin 10, g r * crossing3dLinearMap9 a C2 j (Pi.single r 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
    _ = ∑ r : Fin 10, crossing3dVec9 a C2 (Pi.single r 1) j * g r := by
        refine Finset.sum_congr rfl fun r _ => by simp [crossing3dLinearMap9, mul_comm]

/-- Evaluating `crossing3dVec9 a C2` on the exact derivatives `iteratedDeriv r (radialPow p) 0`
equals `radialPow p 0 * radialBasisVec3D9 a C2 p`. -/
theorem crossing3dVec9_radialPow_eq (a C2 p : ℝ) (j : Fin 15) :
    crossing3dVec9 a C2 (fun r => iteratedDeriv r (radialPow p) 0) j =
      radialPow p 0 * radialBasisVec3D9 a C2 p j := by
  have hfun : (fun r : Fin 10 => iteratedDeriv r (radialPow p) 0) =
      radialPow p 0 • (fun r => radialPowDerivCoeff9 r p) := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, iteratedDeriv_radialPow_zero9, mul_comm]
  rw [hfun]
  unfold radialBasisVec3D9
  have h := (crossing3dLinearMap9 a C2 j).map_smul (radialPow p 0)
    (fun r => radialPowDerivCoeff9 r p)
  simpa only [crossing3dLinearMap9, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using h

/-- Generic `n`-th derivative at `0` of a Casimir slice of the shape shared by `y¹, y³, y⁵, y⁷`. -/
private lemma l9_eqShape_iteratedDeriv_zero {A c0 c1 c2 d0 d1 m0 m1 f : ℝ} {Gm Gk Gp : ℝ → ℝ}
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => (A + (2 * A) * x + (-4 * A) * x ^ 2 + (-8 * A) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        (c0 + c1 * x + c2 * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (d0 + d1 * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        (m0 + m1 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        (f + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0] fun _ => (0 : ℝ))
    (n : ℕ) :
    iteratedDeriv n (fun x => (A + (2 * A) * x + (-4 * A) * x ^ 2 + (-8 * A) * x ^ 3) * Gp x) 0 +
      iteratedDeriv n (fun x => ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 +
        (-1) * x ^ 3) * deriv (deriv Gk) x) 0 +
      iteratedDeriv n (fun x => (c0 + c1 * x + c2 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) 0 +
      iteratedDeriv n (fun x => (d0 + d1 * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x) 0 +
      iteratedDeriv n (fun x => (m0 + m1 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x) 0 +
      iteratedDeriv n (fun x => (f + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) 0 = 0 := by
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hzero := heq.iteratedDeriv_eq n
  have hz0 : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) 0 = 0 := iteratedDeriv_const_zero
  rw [hz0] at hzero
  have hcub : ∀ (a0 a1 a2 a3 : ℝ) {F : ℝ → ℝ}, ContDiffAt ℝ ⊤ F 0 →
      ContDiffAt ℝ n (fun x => (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3) * F x) 0 :=
    fun a0 a1 a2 a3 F hF =>
      (((((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
        (contDiffAt_const.mul (contDiffAt_id.pow 2))).add
        (contDiffAt_const.mul (contDiffAt_id.pow 3))).mul hF).of_le le_top)
  have hT1 := hcub A (2 * A) (-4 * A) (-8 * A) hGp
  have hT2 := hcub (1 / 8) (1 / 4) (-(1 / 2)) (-1) hGk''
  have hT3 := hcub c0 c1 c2 0 hGk'
  have hT4 := hcub d0 d1 0 0 hGk
  have hT5 := hcub m0 m1 0 0 hGm''
  have hT6 := hcub f 0 0 0 hGm'
  rw [iteratedDeriv_fun_add ((((hT1.add hT2).add hT3).add hT4).add hT5) hT6,
    iteratedDeriv_fun_add (((hT1.add hT2).add hT3).add hT4) hT5,
    iteratedDeriv_fun_add ((hT1.add hT2).add hT3) hT4,
    iteratedDeriv_fun_add (hT1.add hT2) hT3, iteratedDeriv_fun_add hT1 hT2] at hzero
  exact hzero

private lemma l9_pde_G2_0 {C2 : ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
        (1 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gk) x +
        ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg0 : g 0 = iteratedDeriv 0 Gk 0)
    (hg1 : g 1 = iteratedDeriv 1 Gk 0)
    (hg2 : g 2 = iteratedDeriv 2 Gk 0) :
    iteratedDeriv 0 Gp 0 = casimir3d9_G2_0 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGk hGk hGp heq 0
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  unfold casimir3d9_G2_0
  rw [hg0, hg1, hg2]
  linarith

private lemma l9_pde_G2_1 {C2 : ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
        (1 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gk) x +
        ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg1 : g 1 = iteratedDeriv 1 Gk 0)
    (hg2 : g 2 = iteratedDeriv 2 Gk 0)
    (hg3 : g 3 = iteratedDeriv 3 Gk 0)
    (hp20 : iteratedDeriv 0 Gp 0 = casimir3d9_G2_0 C2 g) :
    iteratedDeriv 1 Gp 0 = casimir3d9_G2_1 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGk hGk hGp heq 1
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp20] at h
  unfold casimir3d9_G2_1
  rw [hg1, hg2, hg3]
  linarith

private lemma l9_pde_G2_2 {C2 : ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
        (1 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gk) x +
        ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg1 : g 1 = iteratedDeriv 1 Gk 0)
    (hg2 : g 2 = iteratedDeriv 2 Gk 0)
    (hg3 : g 3 = iteratedDeriv 3 Gk 0)
    (hg4 : g 4 = iteratedDeriv 4 Gk 0)
    (hp20 : iteratedDeriv 0 Gp 0 = casimir3d9_G2_0 C2 g)
    (hp21 : iteratedDeriv 1 Gp 0 = casimir3d9_G2_1 C2 g) :
    iteratedDeriv 2 Gp 0 = casimir3d9_G2_2 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGk hGk hGp heq 2
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp20, hp21] at h
  unfold casimir3d9_G2_2
  rw [hg1, hg2, hg3, hg4]
  linarith

private lemma l9_pde_G2_3 {C2 : ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
        (1 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gk) x +
        ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg2 : g 2 = iteratedDeriv 2 Gk 0)
    (hg3 : g 3 = iteratedDeriv 3 Gk 0)
    (hg5 : g 5 = iteratedDeriv 5 Gk 0)
    (hp20 : iteratedDeriv 0 Gp 0 = casimir3d9_G2_0 C2 g)
    (hp21 : iteratedDeriv 1 Gp 0 = casimir3d9_G2_1 C2 g)
    (hp22 : iteratedDeriv 2 Gp 0 = casimir3d9_G2_2 C2 g) :
    iteratedDeriv 3 Gp 0 = casimir3d9_G2_3 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGk hGk hGp heq 3
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp20, hp21, hp22] at h
  unfold casimir3d9_G2_3
  rw [hg2, hg3, hg5]
  linarith

private lemma l9_pde_G2_4 {C2 : ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
        (1 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gk) x +
        ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg3 : g 3 = iteratedDeriv 3 Gk 0)
    (hg4 : g 4 = iteratedDeriv 4 Gk 0)
    (hg5 : g 5 = iteratedDeriv 5 Gk 0)
    (hg6 : g 6 = iteratedDeriv 6 Gk 0)
    (hp21 : iteratedDeriv 1 Gp 0 = casimir3d9_G2_1 C2 g)
    (hp22 : iteratedDeriv 2 Gp 0 = casimir3d9_G2_2 C2 g)
    (hp23 : iteratedDeriv 3 Gp 0 = casimir3d9_G2_3 C2 g) :
    iteratedDeriv 4 Gp 0 = casimir3d9_G2_4 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGk hGk hGp heq 4
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp21, hp22, hp23] at h
  unfold casimir3d9_G2_4
  rw [hg3, hg4, hg5, hg6]
  linarith

private lemma l9_pde_G2_5 {C2 : ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
        (1 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gk) x +
        ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg4 : g 4 = iteratedDeriv 4 Gk 0)
    (hg5 : g 5 = iteratedDeriv 5 Gk 0)
    (hg6 : g 6 = iteratedDeriv 6 Gk 0)
    (hg7 : g 7 = iteratedDeriv 7 Gk 0)
    (hp22 : iteratedDeriv 2 Gp 0 = casimir3d9_G2_2 C2 g)
    (hp23 : iteratedDeriv 3 Gp 0 = casimir3d9_G2_3 C2 g)
    (hp24 : iteratedDeriv 4 Gp 0 = casimir3d9_G2_4 C2 g) :
    iteratedDeriv 5 Gp 0 = casimir3d9_G2_5 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGk hGk hGp heq 5
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp22, hp23, hp24] at h
  unfold casimir3d9_G2_5
  rw [hg4, hg5, hg6, hg7]
  linarith

private lemma l9_pde_G2_6 {C2 : ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
        (1 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gk) x +
        ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg5 : g 5 = iteratedDeriv 5 Gk 0)
    (hg6 : g 6 = iteratedDeriv 6 Gk 0)
    (hg7 : g 7 = iteratedDeriv 7 Gk 0)
    (hg8 : g 8 = iteratedDeriv 8 Gk 0)
    (hp23 : iteratedDeriv 3 Gp 0 = casimir3d9_G2_3 C2 g)
    (hp24 : iteratedDeriv 4 Gp 0 = casimir3d9_G2_4 C2 g)
    (hp25 : iteratedDeriv 5 Gp 0 = casimir3d9_G2_5 C2 g) :
    iteratedDeriv 6 Gp 0 = casimir3d9_G2_6 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGk hGk hGp heq 6
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp23, hp24, hp25] at h
  unfold casimir3d9_G2_6
  rw [hg5, hg6, hg7, hg8]
  linarith

private lemma l9_pde_G2_7 {C2 : ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
        (1 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gk) x +
        ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gk x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg6 : g 6 = iteratedDeriv 6 Gk 0)
    (hg7 : g 7 = iteratedDeriv 7 Gk 0)
    (hg8 : g 8 = iteratedDeriv 8 Gk 0)
    (hg9 : g 9 = iteratedDeriv 9 Gk 0)
    (hp24 : iteratedDeriv 4 Gp 0 = casimir3d9_G2_4 C2 g)
    (hp25 : iteratedDeriv 5 Gp 0 = casimir3d9_G2_5 C2 g)
    (hp26 : iteratedDeriv 6 Gp 0 = casimir3d9_G2_6 C2 g) :
    iteratedDeriv 7 Gp 0 = casimir3d9_G2_7 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGk hGk hGp heq 7
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp24, hp25, hp26] at h
  unfold casimir3d9_G2_7
  rw [hg6, hg7, hg8, hg9]
  linarith

private lemma l9_pde_G4_0 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((2 : ℝ) + (2 * (2 : ℝ)) * x + (-4 * (2 : ℝ)) * x ^ 2 + (-8 * (2 : ℝ)) * x ^ 3)
        * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((1 / 4 : ℝ) + (-7 : ℝ) * x + (-15 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-6 : ℝ) - C2) + (-12 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-1 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg1 : g 1 = iteratedDeriv 1 Gm 0)
    (hg2 : g 2 = iteratedDeriv 2 Gm 0)
    (hp20 : iteratedDeriv 0 Gk 0 = casimir3d9_G2_0 C2 g)
    (hp21 : iteratedDeriv 1 Gk 0 = casimir3d9_G2_1 C2 g)
    (hp22 : iteratedDeriv 2 Gk 0 = casimir3d9_G2_2 C2 g) :
    iteratedDeriv 0 Gp 0 = casimir3d9_G4_0 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 0
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp20, hp21, hp22] at h
  unfold casimir3d9_G4_0
  rw [hg1, hg2]
  linarith

private lemma l9_pde_G4_1 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((2 : ℝ) + (2 * (2 : ℝ)) * x + (-4 * (2 : ℝ)) * x ^ 2 + (-8 * (2 : ℝ)) * x ^ 3)
        * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((1 / 4 : ℝ) + (-7 : ℝ) * x + (-15 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-6 : ℝ) - C2) + (-12 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-1 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg2 : g 2 = iteratedDeriv 2 Gm 0)
    (hg3 : g 3 = iteratedDeriv 3 Gm 0)
    (hp20 : iteratedDeriv 0 Gk 0 = casimir3d9_G2_0 C2 g)
    (hp21 : iteratedDeriv 1 Gk 0 = casimir3d9_G2_1 C2 g)
    (hp22 : iteratedDeriv 2 Gk 0 = casimir3d9_G2_2 C2 g)
    (hp23 : iteratedDeriv 3 Gk 0 = casimir3d9_G2_3 C2 g)
    (hp40 : iteratedDeriv 0 Gp 0 = casimir3d9_G4_0 C2 g) :
    iteratedDeriv 1 Gp 0 = casimir3d9_G4_1 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 1
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp20, hp21, hp22, hp23, hp40] at h
  unfold casimir3d9_G4_1
  rw [hg2, hg3]
  linarith

private lemma l9_pde_G4_2 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((2 : ℝ) + (2 * (2 : ℝ)) * x + (-4 * (2 : ℝ)) * x ^ 2 + (-8 * (2 : ℝ)) * x ^ 3)
        * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((1 / 4 : ℝ) + (-7 : ℝ) * x + (-15 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-6 : ℝ) - C2) + (-12 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-1 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg3 : g 3 = iteratedDeriv 3 Gm 0)
    (hg4 : g 4 = iteratedDeriv 4 Gm 0)
    (hp21 : iteratedDeriv 1 Gk 0 = casimir3d9_G2_1 C2 g)
    (hp22 : iteratedDeriv 2 Gk 0 = casimir3d9_G2_2 C2 g)
    (hp23 : iteratedDeriv 3 Gk 0 = casimir3d9_G2_3 C2 g)
    (hp24 : iteratedDeriv 4 Gk 0 = casimir3d9_G2_4 C2 g)
    (hp40 : iteratedDeriv 0 Gp 0 = casimir3d9_G4_0 C2 g)
    (hp41 : iteratedDeriv 1 Gp 0 = casimir3d9_G4_1 C2 g) :
    iteratedDeriv 2 Gp 0 = casimir3d9_G4_2 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 2
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp21, hp22, hp23, hp24, hp40, hp41] at h
  unfold casimir3d9_G4_2
  rw [hg3, hg4]
  linarith

private lemma l9_pde_G4_3 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((2 : ℝ) + (2 * (2 : ℝ)) * x + (-4 * (2 : ℝ)) * x ^ 2 + (-8 * (2 : ℝ)) * x ^ 3)
        * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((1 / 4 : ℝ) + (-7 : ℝ) * x + (-15 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-6 : ℝ) - C2) + (-12 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-1 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg4 : g 4 = iteratedDeriv 4 Gm 0)
    (hg5 : g 5 = iteratedDeriv 5 Gm 0)
    (hp22 : iteratedDeriv 2 Gk 0 = casimir3d9_G2_2 C2 g)
    (hp23 : iteratedDeriv 3 Gk 0 = casimir3d9_G2_3 C2 g)
    (hp24 : iteratedDeriv 4 Gk 0 = casimir3d9_G2_4 C2 g)
    (hp25 : iteratedDeriv 5 Gk 0 = casimir3d9_G2_5 C2 g)
    (hp40 : iteratedDeriv 0 Gp 0 = casimir3d9_G4_0 C2 g)
    (hp41 : iteratedDeriv 1 Gp 0 = casimir3d9_G4_1 C2 g)
    (hp42 : iteratedDeriv 2 Gp 0 = casimir3d9_G4_2 C2 g) :
    iteratedDeriv 3 Gp 0 = casimir3d9_G4_3 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 3
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp22, hp23, hp24, hp25, hp40, hp41, hp42] at h
  unfold casimir3d9_G4_3
  rw [hg4, hg5]
  linarith

private lemma l9_pde_G4_4 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((2 : ℝ) + (2 * (2 : ℝ)) * x + (-4 * (2 : ℝ)) * x ^ 2 + (-8 * (2 : ℝ)) * x ^ 3)
        * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((1 / 4 : ℝ) + (-7 : ℝ) * x + (-15 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-6 : ℝ) - C2) + (-12 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-1 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg5 : g 5 = iteratedDeriv 5 Gm 0)
    (hg6 : g 6 = iteratedDeriv 6 Gm 0)
    (hp23 : iteratedDeriv 3 Gk 0 = casimir3d9_G2_3 C2 g)
    (hp24 : iteratedDeriv 4 Gk 0 = casimir3d9_G2_4 C2 g)
    (hp25 : iteratedDeriv 5 Gk 0 = casimir3d9_G2_5 C2 g)
    (hp26 : iteratedDeriv 6 Gk 0 = casimir3d9_G2_6 C2 g)
    (hp41 : iteratedDeriv 1 Gp 0 = casimir3d9_G4_1 C2 g)
    (hp42 : iteratedDeriv 2 Gp 0 = casimir3d9_G4_2 C2 g)
    (hp43 : iteratedDeriv 3 Gp 0 = casimir3d9_G4_3 C2 g) :
    iteratedDeriv 4 Gp 0 = casimir3d9_G4_4 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 4
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp23, hp24, hp25, hp26, hp41, hp42, hp43] at h
  unfold casimir3d9_G4_4
  rw [hg5, hg6]
  linarith

private lemma l9_pde_G4_5 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((2 : ℝ) + (2 * (2 : ℝ)) * x + (-4 * (2 : ℝ)) * x ^ 2 + (-8 * (2 : ℝ)) * x ^ 3)
        * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((1 / 4 : ℝ) + (-7 : ℝ) * x + (-15 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-6 : ℝ) - C2) + (-12 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-1 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hg6 : g 6 = iteratedDeriv 6 Gm 0)
    (hg7 : g 7 = iteratedDeriv 7 Gm 0)
    (hp24 : iteratedDeriv 4 Gk 0 = casimir3d9_G2_4 C2 g)
    (hp25 : iteratedDeriv 5 Gk 0 = casimir3d9_G2_5 C2 g)
    (hp26 : iteratedDeriv 6 Gk 0 = casimir3d9_G2_6 C2 g)
    (hp27 : iteratedDeriv 7 Gk 0 = casimir3d9_G2_7 C2 g)
    (hp42 : iteratedDeriv 2 Gp 0 = casimir3d9_G4_2 C2 g)
    (hp43 : iteratedDeriv 3 Gp 0 = casimir3d9_G4_3 C2 g)
    (hp44 : iteratedDeriv 4 Gp 0 = casimir3d9_G4_4 C2 g) :
    iteratedDeriv 5 Gp 0 = casimir3d9_G4_5 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 5
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp24, hp25, hp26, hp27, hp42, hp43, hp44] at h
  unfold casimir3d9_G4_5
  rw [hg6, hg7]
  linarith

private lemma l9_pde_G6_0 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((9 / 2 : ℝ) + (2 * (9 / 2 : ℝ)) * x + (-4 * (9 / 2 : ℝ)) * x ^ 2 + (-8 *
        (9 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((5 / 4 : ℝ) + (-11 : ℝ) * x + (-27 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-16 : ℝ) - C2) + (-48 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-5 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hp21 : iteratedDeriv 1 Gm 0 = casimir3d9_G2_1 C2 g)
    (hp22 : iteratedDeriv 2 Gm 0 = casimir3d9_G2_2 C2 g)
    (hp40 : iteratedDeriv 0 Gk 0 = casimir3d9_G4_0 C2 g)
    (hp41 : iteratedDeriv 1 Gk 0 = casimir3d9_G4_1 C2 g)
    (hp42 : iteratedDeriv 2 Gk 0 = casimir3d9_G4_2 C2 g) :
    iteratedDeriv 0 Gp 0 = casimir3d9_G6_0 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 0
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp21, hp22, hp40, hp41, hp42] at h
  unfold casimir3d9_G6_0
  linarith

private lemma l9_pde_G6_1 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((9 / 2 : ℝ) + (2 * (9 / 2 : ℝ)) * x + (-4 * (9 / 2 : ℝ)) * x ^ 2 + (-8 *
        (9 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((5 / 4 : ℝ) + (-11 : ℝ) * x + (-27 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-16 : ℝ) - C2) + (-48 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-5 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hp22 : iteratedDeriv 2 Gm 0 = casimir3d9_G2_2 C2 g)
    (hp23 : iteratedDeriv 3 Gm 0 = casimir3d9_G2_3 C2 g)
    (hp40 : iteratedDeriv 0 Gk 0 = casimir3d9_G4_0 C2 g)
    (hp41 : iteratedDeriv 1 Gk 0 = casimir3d9_G4_1 C2 g)
    (hp42 : iteratedDeriv 2 Gk 0 = casimir3d9_G4_2 C2 g)
    (hp43 : iteratedDeriv 3 Gk 0 = casimir3d9_G4_3 C2 g)
    (hp60 : iteratedDeriv 0 Gp 0 = casimir3d9_G6_0 C2 g) :
    iteratedDeriv 1 Gp 0 = casimir3d9_G6_1 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 1
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp22, hp23, hp40, hp41, hp42, hp43, hp60] at h
  unfold casimir3d9_G6_1
  linarith

private lemma l9_pde_G6_2 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((9 / 2 : ℝ) + (2 * (9 / 2 : ℝ)) * x + (-4 * (9 / 2 : ℝ)) * x ^ 2 + (-8 *
        (9 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((5 / 4 : ℝ) + (-11 : ℝ) * x + (-27 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-16 : ℝ) - C2) + (-48 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-5 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hp23 : iteratedDeriv 3 Gm 0 = casimir3d9_G2_3 C2 g)
    (hp24 : iteratedDeriv 4 Gm 0 = casimir3d9_G2_4 C2 g)
    (hp41 : iteratedDeriv 1 Gk 0 = casimir3d9_G4_1 C2 g)
    (hp42 : iteratedDeriv 2 Gk 0 = casimir3d9_G4_2 C2 g)
    (hp43 : iteratedDeriv 3 Gk 0 = casimir3d9_G4_3 C2 g)
    (hp44 : iteratedDeriv 4 Gk 0 = casimir3d9_G4_4 C2 g)
    (hp60 : iteratedDeriv 0 Gp 0 = casimir3d9_G6_0 C2 g)
    (hp61 : iteratedDeriv 1 Gp 0 = casimir3d9_G6_1 C2 g) :
    iteratedDeriv 2 Gp 0 = casimir3d9_G6_2 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 2
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp23, hp24, hp41, hp42, hp43, hp44, hp60, hp61] at h
  unfold casimir3d9_G6_2
  linarith

private lemma l9_pde_G6_3 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((9 / 2 : ℝ) + (2 * (9 / 2 : ℝ)) * x + (-4 * (9 / 2 : ℝ)) * x ^ 2 + (-8 *
        (9 / 2 : ℝ)) * x ^ 3) * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((5 / 4 : ℝ) + (-11 : ℝ) * x + (-27 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-16 : ℝ) - C2) + (-48 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-5 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hp24 : iteratedDeriv 4 Gm 0 = casimir3d9_G2_4 C2 g)
    (hp25 : iteratedDeriv 5 Gm 0 = casimir3d9_G2_5 C2 g)
    (hp42 : iteratedDeriv 2 Gk 0 = casimir3d9_G4_2 C2 g)
    (hp43 : iteratedDeriv 3 Gk 0 = casimir3d9_G4_3 C2 g)
    (hp44 : iteratedDeriv 4 Gk 0 = casimir3d9_G4_4 C2 g)
    (hp45 : iteratedDeriv 5 Gk 0 = casimir3d9_G4_5 C2 g)
    (hp60 : iteratedDeriv 0 Gp 0 = casimir3d9_G6_0 C2 g)
    (hp61 : iteratedDeriv 1 Gp 0 = casimir3d9_G6_1 C2 g)
    (hp62 : iteratedDeriv 2 Gp 0 = casimir3d9_G6_2 C2 g) :
    iteratedDeriv 3 Gp 0 = casimir3d9_G6_3 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 3
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp24, hp25, hp42, hp43, hp44, hp45, hp60, hp61, hp62] at h
  unfold casimir3d9_G6_3
  linarith

private lemma l9_pde_G8_0 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((8 : ℝ) + (2 * (8 : ℝ)) * x + (-4 * (8 : ℝ)) * x ^ 2 + (-8 * (8 : ℝ)) * x ^ 3)
        * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((9 / 4 : ℝ) + (-15 : ℝ) * x + (-39 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-30 : ℝ) - C2) + (-108 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-9 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hp41 : iteratedDeriv 1 Gm 0 = casimir3d9_G4_1 C2 g)
    (hp42 : iteratedDeriv 2 Gm 0 = casimir3d9_G4_2 C2 g)
    (hp60 : iteratedDeriv 0 Gk 0 = casimir3d9_G6_0 C2 g)
    (hp61 : iteratedDeriv 1 Gk 0 = casimir3d9_G6_1 C2 g)
    (hp62 : iteratedDeriv 2 Gk 0 = casimir3d9_G6_2 C2 g) :
    iteratedDeriv 0 Gp 0 = casimir3d9_G8_0 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 0
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp41, hp42, hp60, hp61, hp62] at h
  unfold casimir3d9_G8_0
  linarith

private lemma l9_pde_G8_1 {C2 : ℝ} {Gm : ℝ → ℝ} {Gk Gp : ℝ → ℝ} (g : Fin 10 → ℝ)
    (hGm : ContDiffAt ℝ ⊤ Gm 0) (hGk : ContDiffAt ℝ ⊤ Gk 0) (hGp : ContDiffAt ℝ ⊤ Gp 0)
    (heq : (fun x => ((8 : ℝ) + (2 * (8 : ℝ)) * x + (-4 * (8 : ℝ)) * x ^ 2 + (-8 * (8 : ℝ)) * x ^ 3)
        * Gp x +
        ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv Gk) x +
        ((9 / 4 : ℝ) + (-15 : ℝ) * x + (-39 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv Gk x +
        (((-30 : ℝ) - C2) + (-108 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * Gk x +
        ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv Gm) x +
        ((-9 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv Gm x) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (hp42 : iteratedDeriv 2 Gm 0 = casimir3d9_G4_2 C2 g)
    (hp43 : iteratedDeriv 3 Gm 0 = casimir3d9_G4_3 C2 g)
    (hp60 : iteratedDeriv 0 Gk 0 = casimir3d9_G6_0 C2 g)
    (hp61 : iteratedDeriv 1 Gk 0 = casimir3d9_G6_1 C2 g)
    (hp62 : iteratedDeriv 2 Gk 0 = casimir3d9_G6_2 C2 g)
    (hp63 : iteratedDeriv 3 Gk 0 = casimir3d9_G6_3 C2 g)
    (hp80 : iteratedDeriv 0 Gp 0 = casimir3d9_G8_0 C2 g) :
    iteratedDeriv 1 Gp 0 = casimir3d9_G8_1 C2 g := by
  have hGk' : ContDiffAt ℝ ⊤ (deriv Gk) 0 := hGk.derivWithin (by simp)
  have hGk'' : ContDiffAt ℝ ⊤ (deriv (deriv Gk)) 0 := hGk'.derivWithin (by simp)
  have hdk1 : ∀ k : ℕ, iteratedDeriv k (deriv Gk) 0 = iteratedDeriv (k + 1) Gk 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdk2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gk)) 0 = iteratedDeriv (k + 2) Gk 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hGm' : ContDiffAt ℝ ⊤ (deriv Gm) 0 := hGm.derivWithin (by simp)
  have hGm'' : ContDiffAt ℝ ⊤ (deriv (deriv Gm)) 0 := hGm'.derivWithin (by simp)
  have hdm1 : ∀ k : ℕ, iteratedDeriv k (deriv Gm) 0 = iteratedDeriv (k + 1) Gm 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hdm2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Gm)) 0 = iteratedDeriv (k + 2) Gm 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have h := l9_eqShape_iteratedDeriv_zero hGm hGk hGp heq 1
  simp only [iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGp, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk,
      iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk', iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGk'',
      hdk1, hdk2, iteratedDeriv_cubic_mul_zero _ _ _ _ _ hGm', iteratedDeriv_cubic_mul_zero _ _ _ _
      _ hGm'', hdm1, hdm2] at h
  norm_num [Nat.descFactorial, -iteratedDeriv_zero, -iteratedDeriv_one] at h
  rw [hp42, hp43, hp60, hp61, hp62, hp63, hp80] at h
  unfold casimir3d9_G8_1
  linarith

/-- **Exact `Λ = 9` transverse derivative determination from the 3D `SO(4, 1)` Casimir PDE:**
for smooth `y`-even slices `G0, ..., G8` solving the `y¹, y³, y⁵, y⁷` Casimir projections near
`x = 0`, all 20 transverse derivatives `G2^{(0..7)}(0)`, `G4^{(0..5)}(0)`, `G6^{(0..3)}(0)`,
`G8^{(0..1)}(0)` equal `casimir3d9_G2`, `casimir3d9_G4`, `casimir3d9_G6`, `casimir3d9_G8` applied
to `G0^{(0..9)}(0)`. -/
theorem casimir3d_pde9_derivs_at_zero {C2 : ℝ} {G0 G2 G4 G6 G8 : ℝ → ℝ}
    (hG0 : ContDiffAt ℝ ⊤ G0 0) (hG2 : ContDiffAt ℝ ⊤ G2 0) (hG4 : ContDiffAt ℝ ⊤ G4 0)
    (hG6 : ContDiffAt ℝ ⊤ G6 0) (hG8 : ContDiffAt ℝ ⊤ G8 0)
    (heq1 : (fun x => casimir3d_eq1 C2 x (G0 x) (deriv G0 x) (deriv (deriv G0) x) (G2 x)) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ))
    (heq3 : (fun x => casimir3d_eq3 C2 x (deriv G0 x) (deriv (deriv G0) x) (G2 x) (deriv G2 x)
        (deriv (deriv G2) x) (G4 x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ))
    (heq5 : (fun x => casimir3d_eq5 C2 x (deriv G2 x) (deriv (deriv G2) x) (G4 x) (deriv G4 x)
        (deriv (deriv G4) x) (G6 x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ))
    (heq7 : (fun x => casimir3d_eq7 C2 x (deriv G4 x) (deriv (deriv G4) x) (G6 x) (deriv G6 x)
        (deriv (deriv G6) x) (G8 x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ)) :
    (∀ m : Fin 8, iteratedDeriv m G2 0 = casimir3d9_G2 C2 (fun r => iteratedDeriv r G0 0) m) ∧
    (∀ m : Fin 6, iteratedDeriv m G4 0 = casimir3d9_G4 C2 (fun r => iteratedDeriv r G0 0) m) ∧
    (∀ m : Fin 4, iteratedDeriv m G6 0 = casimir3d9_G6 C2 (fun r => iteratedDeriv r G0 0) m) ∧
    (∀ m : Fin 2, iteratedDeriv m G8 0 = casimir3d9_G8 C2 (fun r => iteratedDeriv r G0 0) m) := by
  let g : Fin 10 → ℝ := fun r => iteratedDeriv r G0 0
  have hg0 : g 0 = iteratedDeriv 0 G0 0 := rfl
  have hg1 : g 1 = iteratedDeriv 1 G0 0 := rfl
  have hg2 : g 2 = iteratedDeriv 2 G0 0 := rfl
  have hg3 : g 3 = iteratedDeriv 3 G0 0 := rfl
  have hg4 : g 4 = iteratedDeriv 4 G0 0 := rfl
  have hg5 : g 5 = iteratedDeriv 5 G0 0 := rfl
  have hg6 : g 6 = iteratedDeriv 6 G0 0 := rfl
  have hg7 : g 7 = iteratedDeriv 7 G0 0 := rfl
  have hg8 : g 8 = iteratedDeriv 8 G0 0 := rfl
  have hg9 : g 9 = iteratedDeriv 9 G0 0 := rfl
  have hs1 : (fun x => casimir3d_eq1 C2 x (G0 x) (deriv G0 x) (deriv (deriv G0) x) (G2 x)) =
      fun x => ((1 / 2 : ℝ) + (2 * (1 / 2 : ℝ)) * x + (-4 * (1 / 2 : ℝ)) * x ^ 2 + (-8 *
          (1 / 2 : ℝ)) * x ^ 3) * G2 x +
          ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
            deriv (deriv G0) x +
          ((-3 / 4 : ℝ) + (-3 : ℝ) * x + (-3 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv G0 x +
          (((0 : ℝ) - C2) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * G0 x +
          ((0 : ℝ) + (0 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv G0) x +
          ((0 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv G0 x := by
    ext x; unfold casimir3d_eq1; ring
  rw [hs1] at heq1
  have hs3 : (fun x => casimir3d_eq3 C2 x (deriv G0 x) (deriv (deriv G0) x) (G2 x) (deriv G2 x)
      (deriv (deriv G2) x) (G4 x)) =
      fun x => ((2 : ℝ) + (2 * (2 : ℝ)) * x + (-4 * (2 : ℝ)) * x ^ 2 + (-8 * (2 : ℝ)) * x ^ 3) * G4
          x +
          ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
            deriv (deriv G2) x +
          ((1 / 4 : ℝ) + (-7 : ℝ) * x + (-15 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv G2 x +
          (((-6 : ℝ) - C2) + (-12 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * G2 x +
          ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv G0) x +
          ((-1 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv G0 x := by
    ext x; unfold casimir3d_eq3; ring
  rw [hs3] at heq3
  have hs5 : (fun x => casimir3d_eq5 C2 x (deriv G2 x) (deriv (deriv G2) x) (G4 x) (deriv G4 x)
      (deriv (deriv G4) x) (G6 x)) =
      fun x => ((9 / 2 : ℝ) + (2 * (9 / 2 : ℝ)) * x + (-4 * (9 / 2 : ℝ)) * x ^ 2 + (-8 *
          (9 / 2 : ℝ)) * x ^ 3) * G6 x +
          ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
            deriv (deriv G4) x +
          ((5 / 4 : ℝ) + (-11 : ℝ) * x + (-27 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv G4 x +
          (((-16 : ℝ) - C2) + (-48 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * G4 x +
          ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv G2) x +
          ((-5 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv G2 x := by
    ext x; unfold casimir3d_eq5; ring
  rw [hs5] at heq5
  have hs7 : (fun x => casimir3d_eq7 C2 x (deriv G4 x) (deriv (deriv G4) x) (G6 x) (deriv G6 x)
      (deriv (deriv G6) x) (G8 x)) =
      fun x => ((8 : ℝ) + (2 * (8 : ℝ)) * x + (-4 * (8 : ℝ)) * x ^ 2 + (-8 * (8 : ℝ)) * x ^ 3) * G8
          x +
          ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
            deriv (deriv G6) x +
          ((9 / 4 : ℝ) + (-15 : ℝ) * x + (-39 : ℝ) * x ^ 2 + 0 * x ^ 3) * deriv G6 x +
          (((-30 : ℝ) - C2) + (-108 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * G6 x +
          ((-1 / 2 : ℝ) + (-3 : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv G4) x +
          ((-9 : ℝ) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv G4 x := by
    ext x; unfold casimir3d_eq7; ring
  rw [hs7] at heq7
  have h20 := l9_pde_G2_0 g hG0 hG2 heq1 hg0 hg1 hg2
  have h21 := l9_pde_G2_1 g hG0 hG2 heq1 hg1 hg2 hg3 h20
  have h22 := l9_pde_G2_2 g hG0 hG2 heq1 hg1 hg2 hg3 hg4 h20 h21
  have h23 := l9_pde_G2_3 g hG0 hG2 heq1 hg2 hg3 hg5 h20 h21 h22
  have h24 := l9_pde_G2_4 g hG0 hG2 heq1 hg3 hg4 hg5 hg6 h21 h22 h23
  have h25 := l9_pde_G2_5 g hG0 hG2 heq1 hg4 hg5 hg6 hg7 h22 h23 h24
  have h26 := l9_pde_G2_6 g hG0 hG2 heq1 hg5 hg6 hg7 hg8 h23 h24 h25
  have h27 := l9_pde_G2_7 g hG0 hG2 heq1 hg6 hg7 hg8 hg9 h24 h25 h26
  have h40 := l9_pde_G4_0 g hG0 hG2 hG4 heq3 hg1 hg2 h20 h21 h22
  have h41 := l9_pde_G4_1 g hG0 hG2 hG4 heq3 hg2 hg3 h20 h21 h22 h23 h40
  have h42 := l9_pde_G4_2 g hG0 hG2 hG4 heq3 hg3 hg4 h21 h22 h23 h24 h40 h41
  have h43 := l9_pde_G4_3 g hG0 hG2 hG4 heq3 hg4 hg5 h22 h23 h24 h25 h40 h41 h42
  have h44 := l9_pde_G4_4 g hG0 hG2 hG4 heq3 hg5 hg6 h23 h24 h25 h26 h41 h42 h43
  have h45 := l9_pde_G4_5 g hG0 hG2 hG4 heq3 hg6 hg7 h24 h25 h26 h27 h42 h43 h44
  have h60 := l9_pde_G6_0 g hG2 hG4 hG6 heq5 h21 h22 h40 h41 h42
  have h61 := l9_pde_G6_1 g hG2 hG4 hG6 heq5 h22 h23 h40 h41 h42 h43 h60
  have h62 := l9_pde_G6_2 g hG2 hG4 hG6 heq5 h23 h24 h41 h42 h43 h44 h60 h61
  have h63 := l9_pde_G6_3 g hG2 hG4 hG6 heq5 h24 h25 h42 h43 h44 h45 h60 h61 h62
  have h80 := l9_pde_G8_0 g hG4 hG6 hG8 heq7 h41 h42 h60 h61 h62
  have h81 := l9_pde_G8_1 g hG4 hG6 hG8 heq7 h42 h43 h60 h61 h62 h63 h80
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    fin_cases m
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
    · exact h25
    · exact h26
    · exact h27
  · intro m
    fin_cases m
    · exact h40
    · exact h41
    · exact h42
    · exact h43
    · exact h44
    · exact h45
  · intro m
    fin_cases m
    · exact h60
    · exact h61
    · exact h62
    · exact h63
  · intro m
    fin_cases m
    · exact h80
    · exact h81

end Casimir3DPDE9

/-! ## C. Quartic Bernstein reduction and `Λ = 9` unitary blocks with exact radial levels -/

section Unitary3DBlock9

/-- Exact level-4 radial ratio `b₄(Δ, ℓ) = c₂ / c₀` of the 3D diagonal block expansion. -/
def casimir3d9_b4 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  1 + (Δ - 1) * (Δ + (ℓ : ℝ)) * (Δ - (ℓ : ℝ) - 1) * (7 * Δ ^ 3 + 31 * Δ ^ 2 - 7 * Δ * (ℓ : ℝ) ^ 2 -
      7 * Δ * (ℓ : ℝ) + 40 * Δ - 2 * (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 12) /
    (2 * (Δ - (ℓ : ℝ)) * (2 * Δ - 1) * (2 * Δ + 1) * (Δ - (ℓ : ℝ) + 2) * (Δ + (ℓ : ℝ) + 1) * (Δ +
        (ℓ : ℝ) + 3))

/-- Exact level-6 radial ratio `b₆(Δ) = c₃ / c₀` of the 3D diagonal scalar block expansion. -/
def casimir3d9_b6 (Δ : ℝ) : ℝ :=
  Δ * (Δ + 2) * (35 * Δ ^ 4 + 210 * Δ ^ 3 + 252 * Δ ^ 2 - 2 * Δ - 15) /
    (2 * (Δ + 1) * (Δ + 3) * (Δ + 5) * (2 * Δ - 1) * (2 * Δ + 1) * (2 * Δ + 3))

/-- Shifted coefficient `e₀ = f(L)` of `f(y) = c0 + c1 y + c2 y² + c3 y³ + c4 y⁴`. -/
def bern4E0 (c0 c1 c2 c3 c4 L : ℝ) : ℝ := c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3 + c4 * L ^ 4

/-- Shifted coefficient `e₁ = f'(L)`. -/
def bern4E1 (c1 c2 c3 c4 L : ℝ) : ℝ := c1 + 2 * c2 * L + 3 * c3 * L ^ 2 + 4 * c4 * L ^ 3

/-- Shifted coefficient `e₂ = f''(L) / 2`. -/
def bern4E2 (c2 c3 c4 L : ℝ) : ℝ := c2 + 3 * c3 * L + 6 * c4 * L ^ 2

/-- Shifted coefficient `e₃ = f'''(L) / 6`. -/
def bern4E3 (c3 c4 L : ℝ) : ℝ := c3 + 4 * c4 * L

/-- **Exact 1D quartic Bernstein positivity reduction:** if `L ≤ C2 ≤ U` and the five quartic
Bernstein coefficients of `f(y) = c0 + c1 y + c2 y² + c3 y³ + c4 y⁴` on `[L, U]` (written in the
shifted coefficients `e_k = f^{(k)}(L) / k!`) are nonnegative, then `0 ≤ f(C2)`. -/
theorem quartic_bernstein_nonneg {c0 c1 c2 c3 c4 L U C2 : ℝ}
    (hL : L ≤ C2) (hU : C2 ≤ U)
    (hB0 : 0 ≤ bern4E0 c0 c1 c2 c3 c4 L)
    (hB1 : 0 ≤ 4 * bern4E0 c0 c1 c2 c3 c4 L + bern4E1 c1 c2 c3 c4 L * (U - L))
    (hB2 : 0 ≤ 6 * bern4E0 c0 c1 c2 c3 c4 L + 3 * bern4E1 c1 c2 c3 c4 L * (U - L) +
      bern4E2 c2 c3 c4 L * (U - L) ^ 2)
    (hB3 : 0 ≤ 4 * bern4E0 c0 c1 c2 c3 c4 L + 3 * bern4E1 c1 c2 c3 c4 L * (U - L) +
      2 * bern4E2 c2 c3 c4 L * (U - L) ^ 2 + bern4E3 c3 c4 L * (U - L) ^ 3)
    (hB4 : 0 ≤ bern4E0 c0 c1 c2 c3 c4 L + bern4E1 c1 c2 c3 c4 L * (U - L) +
      bern4E2 c2 c3 c4 L * (U - L) ^ 2 + bern4E3 c3 c4 L * (U - L) ^ 3 + c4 * (U - L) ^ 4) :
    0 ≤ c0 + c1 * C2 + c2 * C2 ^ 2 + c3 * C2 ^ 3 + c4 * C2 ^ 4 := by
  by_cases hW : U - L = 0
  · have hC : C2 = L := by linarith
    rw [hC]; simpa [bern4E0] using hB0
  · have hWpos : 0 < U - L := lt_of_le_of_ne (by linarith) (Ne.symm hW)
    set y1 : ℝ := C2 - L
    set y2 : ℝ := U - C2
    have hy1 : 0 ≤ y1 := by linarith
    have hy2 : 0 ≤ y2 := by linarith
    have hid : (U - L) ^ 4 * (c0 + c1 * C2 + c2 * C2 ^ 2 + c3 * C2 ^ 3 + c4 * C2 ^ 4) =
        bern4E0 c0 c1 c2 c3 c4 L * y2 ^ 4 +
        (4 * bern4E0 c0 c1 c2 c3 c4 L + bern4E1 c1 c2 c3 c4 L * (U - L)) * y1 * y2 ^ 3 +
        (6 * bern4E0 c0 c1 c2 c3 c4 L + 3 * bern4E1 c1 c2 c3 c4 L * (U - L) +
          bern4E2 c2 c3 c4 L * (U - L) ^ 2) * y1 ^ 2 * y2 ^ 2 +
        (4 * bern4E0 c0 c1 c2 c3 c4 L + 3 * bern4E1 c1 c2 c3 c4 L * (U - L) +
          2 * bern4E2 c2 c3 c4 L * (U - L) ^ 2 + bern4E3 c3 c4 L * (U - L) ^ 3) * y1 ^ 3 * y2 +
        (bern4E0 c0 c1 c2 c3 c4 L + bern4E1 c1 c2 c3 c4 L * (U - L) +
          bern4E2 c2 c3 c4 L * (U - L) ^ 2 + bern4E3 c3 c4 L * (U - L) ^ 3 +
          c4 * (U - L) ^ 4) * y1 ^ 4 := by
      dsimp only [y1, y2]; unfold bern4E0 bern4E1 bern4E2 bern4E3; ring
    have hprod_nn :
        0 ≤ (U - L) ^ 4 * (c0 + c1 * C2 + c2 * C2 ^ 2 + c3 * C2 ^ 3 + c4 * C2 ^ 4) := by
      rw [hid]; positivity
    exact nonneg_of_mul_nonneg_right hprod_nn (pow_pos hWpos 4)

/-- A unitary 3D (`SO(4, 1)`) conformal block at derivative order `Λ = 9` for external scalar
dimension `a = Δ_σ`, scaling dimension `Δ` and even spin `ℓ`, with convergent positive radial
expansion `g(x, 0) = ∑_{k=0}^∞ c_k ρ(1/2 + x)^{Δ + 2k}` along the diagonal. Besides the `Λ = 7`
data (`c_0 > 0`, `c_1 = b_2(Δ, ℓ) c_0`), the next exact Casimir-recursion levels are recorded:
`c_2 = b_4(Δ, ℓ) c_0` for every block and `c_3 = b_6(Δ) c_0` for scalars; `c_k ≥ 0` for
`k ≥ 3`. The ratios `b_4`, `b_6` come from an exact rational solution of the Casimir recursion
(checked outside Lean); they enter only through `hc2_eq` and `hc3_eq`, as `b_2` enters through
`hc1_eq`. -/
structure Unitary3DBlockData9 (a Δ : ℝ) (ℓ : ℕ) where
  /-- Positive radial expansion coefficients `c_k` in `g(x, 0) = ∑' k, c_k ρ(1/2 + x)^{Δ + 2k}`. -/
  c : ℕ → ℝ
  /-- 3D unitarity bound (`Δ > 1/2` for scalars `ℓ = 0`; `Δ ≥ ℓ + 1` for even spins `ℓ ≥ 2`). -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)
  /-- Strictly positive leading normalization `c_0 > 0`. -/
  hc0_pos : 0 < c 0
  /-- Exact 3D Casimir recursion ratio `c_1 = b_2(Δ, ℓ) · c_0`. -/
  hc1_eq : c 1 = casimir3d_b2 Δ ℓ * c 0
  /-- Exact level-4 ratio `c_2 = b_4(Δ, ℓ) · c_0`. -/
  hc2_eq : c 2 = casimir3d9_b4 Δ ℓ * c 0
  /-- Exact level-6 ratio for scalars, `c_3 = b_6(Δ) · c_0`. -/
  hc3_eq : ℓ = 0 → c 3 = casimir3d9_b6 Δ * c 0
  /-- Reflection positivity of the higher radial descendants `c_k ≥ 0` for all `k ≥ 3`. -/
  hck_nonneg : ∀ k : ℕ, 3 ≤ k → 0 ≤ c k
  /-- Summability of the 0th through 9th radial-derivative series at `x = 0`. -/
  hsumm : ∀ r : Fin 10, Summable (fun k : ℕ => c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ)))
      0)

/-- The 15-component `Λ = 9` 3D crossing vector of a unitary 3D conformal block. -/
def Unitary3DBlockData9.crossingVec {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData9 a Δ ℓ) : Fin 15 → ℝ :=
  crossing3dVec9 a (casimir3d Δ ℓ)
    (fun r => ∑' k : ℕ, B.c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0)

/-- Componentwise radial-series expansion of `B.crossingVec`. -/
theorem Unitary3DBlockData9.crossingVec_eq_tsum {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData9 a Δ ℓ) (j : Fin 15) :
    Summable (fun k : ℕ =>
      B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D9 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) ∧
    B.crossingVec j =
      ∑' k : ℕ, B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D9 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j := by
  let F : ℕ → Fin 10 → ℝ :=
    fun k r => B.c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0
  let w : Fin 10 → ℝ := fun r => crossing3dVec9 a (casimir3d Δ ℓ) (Pi.single r 1) j
  have hterm : ∀ k : ℕ,
      B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D9 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j =
      ∑ r : Fin 10, w r * F k r := by
    intro k
    have h1 := crossing3dVec9_radialPow_eq a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j
    have h2 := (crossing3dLinearMap9 a (casimir3d Δ ℓ) j).map_smul (B.c k)
      (fun r => iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0)
    have h3 : B.c k • (fun r : Fin 10 => iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0) =
        F k := rfl
    rw [mul_assoc, ← h1]
    have h4 : B.c k * crossing3dVec9 a (casimir3d Δ ℓ)
        (fun r => iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0) j =
        crossing3dVec9 a (casimir3d Δ ℓ) (F k) j := by
      simpa only [crossing3dLinearMap9, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, h3] using
        h2.symm
    rw [h4, crossing3dVec9_eq_sum_basis]
  have hs_r : ∀ r : Fin 10, Summable (fun k => w r * F k r) :=
    fun r => (B.hsumm r).mul_left (w r)
  have hS : Summable (fun k => ∑ r : Fin 10, w r * F k r) :=
    summable_sum fun r _ => hs_r r
  simp_rw [hterm]
  refine ⟨hS, ?_⟩
  unfold Unitary3DBlockData9.crossingVec
  rw [crossing3dVec9_eq_sum_basis]
  calc ∑ r : Fin 10, w r * ∑' k, F k r
      = ∑ r : Fin 10, ∑' k, w r * F k r := by
        refine Finset.sum_congr rfl fun r _ => (tsum_mul_left).symm
    _ = ∑' k, ∑ r : Fin 10, w r * F k r := (Summable.tsum_finsetSum fun r _ => hs_r r).symm

/-- The value `Φ(C_2, p) = α · radialBasisVec3D9 a C_2 p` of a 15-component functional. -/
def phi9 (a : ℝ) (α : Fin 15 → ℝ) (C2 p : ℝ) : ℝ :=
  ∑ j : Fin 15, α j * radialBasisVec3D9 a C2 p j

/-- Splitting of `α · B.crossingVec` into the first `K` radial terms and the remainder. -/
theorem Unitary3DBlockData9.functional_eq_split {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData9 a Δ ℓ) (α : Fin 15 → ℝ) (K : ℕ) :
    ∑ j : Fin 15, α j * B.crossingVec j =
      (∑ k ∈ Finset.range K, B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        phi9 a α (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))) +
      ∑' k : ℕ, B.c (k + K) * radialPow (Δ + 2 * ((k + K : ℕ) : ℝ)) 0 *
        phi9 a α (casimir3d Δ ℓ) (Δ + 2 * ((k + K : ℕ) : ℝ)) := by
  let f : ℕ → ℝ := fun k =>
    B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 * phi9 a α (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))
  have hsumm_j : ∀ j : Fin 15, Summable (fun k : ℕ =>
      α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D9 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)) :=
    fun j => (B.crossingVec_eq_tsum j).1.mul_left (α j)
  have hdot_eq : (∑ j : Fin 15, α j * B.crossingVec j) = ∑' k : ℕ, f k := by
    calc (∑ j : Fin 15, α j * B.crossingVec j)
        = ∑ j : Fin 15, ∑' k : ℕ, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D9 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(B.crossingVec_eq_tsum j).2, tsum_mul_left]
      _ = ∑' k : ℕ, ∑ j : Fin 15, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D9 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) :=
          (Summable.tsum_finsetSum fun j _ => hsumm_j j).symm
      _ = ∑' k : ℕ, f k := by
          congr 1; ext k; simp only [f, phi9, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hsumm_f : Summable f := by
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin 15))) fun j _ => hsumm_j j
    refine hsum.congr fun k => ?_
    simp only [f, phi9, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hdot_eq, ← hsumm_f.sum_add_tsum_nat_add K]

/-- `radialPow (Δ + 2k) 0 = radialPow Δ 0 · ρ(1/2)^{2k}`. -/
theorem radialPow_add_two_mul_zero (Δ : ℝ) (k : ℕ) :
    radialPow (Δ + 2 * (k : ℝ)) 0 = radialPow Δ 0 * (rhoCoord (1 / 2) ^ 2) ^ k := by
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  unfold radialPow
  rw [add_zero, Real.rpow_add hrho_pos, ← pow_mul,
    show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- Nonnegativity of the remainder `∑_{k ≥ K} c_k r_{Δ+2k}(0) Φ(Δ + 2k)` when every `c_k` there is
nonnegative and `Φ(C_2, Δ + 2K + t) ≥ 0` for `t ≥ 0`. -/
theorem Unitary3DBlockData9.tail_nonneg {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData9 a Δ ℓ) (α : Fin 15 → ℝ) (K : ℕ) (hK : 3 ≤ K)
    (htail : ∀ t : ℝ, 0 ≤ t → 0 ≤ phi9 a α (casimir3d Δ ℓ) (Δ + 2 * (K : ℝ) + t)) :
    0 ≤ ∑' k : ℕ, B.c (k + K) * radialPow (Δ + 2 * ((k + K : ℕ) : ℝ)) 0 *
        phi9 a α (casimir3d Δ ℓ) (Δ + 2 * ((k + K : ℕ) : ℝ)) := by
  refine tsum_nonneg fun k => ?_
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  have hck : 0 ≤ B.c (k + K) := B.hck_nonneg (k + K) (by omega)
  have hrk : 0 ≤ radialPow (Δ + 2 * ((k + K : ℕ) : ℝ)) 0 := by
    unfold radialPow; rw [add_zero]; exact (Real.rpow_pos_of_pos hrho_pos _).le
  have hphi : 0 ≤ phi9 a α (casimir3d Δ ℓ) (Δ + 2 * ((k + K : ℕ) : ℝ)) := by
    have hrew : Δ + 2 * ((k + K : ℕ) : ℝ) = Δ + 2 * (K : ℝ) + 2 * (k : ℝ) := by push_cast; ring
    rw [hrew]; exact htail _ (by positivity)
  exact mul_nonneg (mul_nonneg hck hrk) hphi

/-- **Scalar reduction:** with the exact levels `c_1, c_2, c_3`, a scalar block is
nonnegative under `α` if the four-term combination
`Φ(Δ) + b_2 ρ² Φ(Δ+2) + b_4 ρ⁴ Φ(Δ+4) + b_6 ρ⁶ Φ(Δ+6)` is nonnegative and
`Φ(Δ + 8 + t) ≥ 0` for every `t ≥ 0`. -/
theorem Unitary3DBlockData9.functional_nonneg_scalar {a Δ : ℝ}
    (B : Unitary3DBlockData9 a Δ 0) (α : Fin 15 → ℝ)
    (hquad : 0 ≤ phi9 a α (casimir3d Δ 0) Δ +
      casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 * phi9 a α (casimir3d Δ 0) (Δ + 2) +
      casimir3d9_b4 Δ 0 * (rhoCoord (1 / 2) ^ 2) ^ 2 * phi9 a α (casimir3d Δ 0) (Δ + 4) +
      casimir3d9_b6 Δ * (rhoCoord (1 / 2) ^ 2) ^ 3 * phi9 a α (casimir3d Δ 0) (Δ + 6))
    (htail : ∀ t : ℝ, 0 ≤ t → 0 ≤ phi9 a α (casimir3d Δ 0) (Δ + 8 + t)) :
    0 ≤ ∑ j : Fin 15, α j * B.crossingVec j := by
  rw [B.functional_eq_split α 4]
  have hT := B.tail_nonneg α 4 (by norm_num) (fun t ht => by
    have := htail t ht; rwa [show Δ + 2 * ((4 : ℕ) : ℝ) = Δ + 8 by push_cast; ring])
  have hr0 : 0 < radialPow Δ 0 := by
    unfold radialPow; rw [add_zero]; exact Real.rpow_pos_of_pos (rhoCoord_pos (by norm_num)) Δ
  have hlead : (∑ k ∈ Finset.range 4, B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
      phi9 a α (casimir3d Δ 0) (Δ + 2 * (k : ℝ))) =
      B.c 0 * radialPow Δ 0 * (phi9 a α (casimir3d Δ 0) Δ +
      casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 * phi9 a α (casimir3d Δ 0) (Δ + 2) +
      casimir3d9_b4 Δ 0 * (rhoCoord (1 / 2) ^ 2) ^ 2 * phi9 a α (casimir3d Δ 0) (Δ + 4) +
      casimir3d9_b6 Δ * (rhoCoord (1 / 2) ^ 2) ^ 3 * phi9 a α (casimir3d Δ 0) (Δ + 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [radialPow_add_two_mul_zero Δ 1, radialPow_add_two_mul_zero Δ 2,
      radialPow_add_two_mul_zero Δ 3, B.hc1_eq, B.hc2_eq, B.hc3_eq rfl]
    push_cast
    ring_nf
  rw [hlead]
  have := mul_nonneg (mul_nonneg B.hc0_pos.le hr0.le) hquad
  linarith

/-- **Exact spin reduction:** with the exact levels `c_1, c_2`, a block is nonnegative under `α` if
`Φ(Δ) + b_2 ρ² Φ(Δ+2) + b_4 ρ⁴ Φ(Δ+4) ≥ 0` and `Φ(Δ + 6 + t) ≥ 0` for every `t ≥ 0`. -/
theorem Unitary3DBlockData9.functional_nonneg_triple {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData9 a Δ ℓ) (α : Fin 15 → ℝ)
    (htrip : 0 ≤ phi9 a α (casimir3d Δ ℓ) Δ +
      casimir3d_b2 Δ ℓ * rhoCoord (1 / 2) ^ 2 * phi9 a α (casimir3d Δ ℓ) (Δ + 2) +
      casimir3d9_b4 Δ ℓ * (rhoCoord (1 / 2) ^ 2) ^ 2 * phi9 a α (casimir3d Δ ℓ) (Δ + 4))
    (htail : ∀ t : ℝ, 0 ≤ t → 0 ≤ phi9 a α (casimir3d Δ ℓ) (Δ + 6 + t)) :
    0 ≤ ∑ j : Fin 15, α j * B.crossingVec j := by
  rw [B.functional_eq_split α 3]
  have hT := B.tail_nonneg α 3 le_rfl (fun t ht => by
    have := htail t ht; rwa [show Δ + 2 * ((3 : ℕ) : ℝ) = Δ + 6 by push_cast; ring])
  have hr0 : 0 < radialPow Δ 0 := by
    unfold radialPow; rw [add_zero]; exact Real.rpow_pos_of_pos (rhoCoord_pos (by norm_num)) Δ
  have hlead : (∑ k ∈ Finset.range 3, B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
      phi9 a α (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))) =
      B.c 0 * radialPow Δ 0 * (phi9 a α (casimir3d Δ ℓ) Δ +
      casimir3d_b2 Δ ℓ * rhoCoord (1 / 2) ^ 2 * phi9 a α (casimir3d Δ ℓ) (Δ + 2) +
      casimir3d9_b4 Δ ℓ * (rhoCoord (1 / 2) ^ 2) ^ 2 * phi9 a α (casimir3d Δ ℓ) (Δ + 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [radialPow_add_two_mul_zero Δ 1, radialPow_add_two_mul_zero Δ 2, B.hc1_eq, B.hc2_eq]
    push_cast
    ring_nf
  rw [hlead]
  have := mul_nonneg (mul_nonneg B.hc0_pos.le hr0.le) htrip
  linarith

/-- **Relaxed spin reduction:** if `b2_lo ≤ b_2(Δ, ℓ)`, `b4_lo ≤ b_4(Δ, ℓ)`,
`Φ(Δ) + b2_lo ρ² Φ(Δ+2) + b4_lo ρ⁴ Φ(Δ+4) ≥ 0` and `Φ(Δ + 2 + t) ≥ 0` for every `t ≥ 0`, then the
block is nonnegative under `α`. -/
theorem Unitary3DBlockData9.functional_nonneg_lowTriple {a Δ b2_lo b4_lo : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData9 a Δ ℓ) (α : Fin 15 → ℝ)
    (hb2 : b2_lo ≤ casimir3d_b2 Δ ℓ) (hb4 : b4_lo ≤ casimir3d9_b4 Δ ℓ)
    (htrip : 0 ≤ phi9 a α (casimir3d Δ ℓ) Δ +
      b2_lo * rhoCoord (1 / 2) ^ 2 * phi9 a α (casimir3d Δ ℓ) (Δ + 2) +
      b4_lo * (rhoCoord (1 / 2) ^ 2) ^ 2 * phi9 a α (casimir3d Δ ℓ) (Δ + 4))
    (htail : ∀ t : ℝ, 0 ≤ t → 0 ≤ phi9 a α (casimir3d Δ ℓ) (Δ + 2 + t)) :
    0 ≤ ∑ j : Fin 15, α j * B.crossingVec j := by
  have h2 : 0 ≤ phi9 a α (casimir3d Δ ℓ) (Δ + 2) := by simpa using htail 0 le_rfl
  have h4 : 0 ≤ phi9 a α (casimir3d Δ ℓ) (Δ + 4) := by
    have := htail 2 (by norm_num); rwa [show Δ + 2 + 2 = Δ + 4 by ring] at this
  refine B.functional_nonneg_triple α ?_ (fun t ht => ?_)
  · have hrho2 : 0 ≤ rhoCoord (1 / 2) ^ 2 := sq_nonneg _
    have e2 : 0 ≤ (casimir3d_b2 Δ ℓ - b2_lo) * rhoCoord (1 / 2) ^ 2 *
        phi9 a α (casimir3d Δ ℓ) (Δ + 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hb2) hrho2) h2
    have e4 : 0 ≤ (casimir3d9_b4 Δ ℓ - b4_lo) * (rhoCoord (1 / 2) ^ 2) ^ 2 *
        phi9 a α (casimir3d Δ ℓ) (Δ + 4) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hb4) (pow_nonneg hrho2 2)) h4
    nlinarith
  · have := htail (4 + t) (by linarith); rwa [show Δ + 2 + (4 + t) = Δ + 6 + t by ring] at this

/-- A unitary 3D `SO(4, 1)` crossing-equation solution at derivative order `Λ = 9` for an
identical-scalar four-point function `⟨σ σ σ σ⟩` with external dimension `a = Δ_σ`, across all
even spins and arbitrary nonnegative OPE-squared weights. -/
structure Unitary3DCrossingSolution9 (a : ℝ) where
  /-- Index type of non-identity primary operators in the `σ × σ` OPE. -/
  ι : Type*
  /-- Scaling dimensions `Δ_i` of the non-identity primaries. -/
  dim : ι → ℝ
  /-- Even spins `ℓ_i` of the non-identity primaries. -/
  spin : ι → ℕ
  /-- Squared OPE coefficients `λ_{σσ O_i}² ≥ 0`. -/
  weight : ι → ℝ
  /-- Unitarity (reflection positivity) of squared OPE coefficients. -/
  hweight_nonneg : ∀ i, 0 ≤ weight i
  /-- Exact unitary 3D conformal block data at order `Λ = 9` for each primary `i`. -/
  block : ∀ i, Unitary3DBlockData9 a (dim i) (spin i)
  /-- Summability of the weighted `Λ = 9` crossing sum for each of the 15 components. -/
  hsumm : ∀ j : Fin 15, Summable (fun i => weight i * (block i).crossingVec j)
  /-- Exact 15-component `Λ = 9` 3D crossing equation. -/
  hcrossing : ∀ j : Fin 15,
    identity3dCrossingVec9 a j + ∑' i, weight i * (block i).crossingVec j = 0

/-- **Generic `Λ = 9` 3D bootstrap exclusion principle.** -/
theorem Unitary3DCrossingSolution9.exists_scalar_lt {a Δ_gap : ℝ}
    (S : Unitary3DCrossingSolution9 a) (α : Fin 15 → ℝ)
    (hid : 0 < ∑ j : Fin 15, α j * identity3dCrossingVec9 a j)
    (hscalar : ∀ (Δ : ℝ) (B : Unitary3DBlockData9 a Δ 0), Δ_gap ≤ Δ →
      0 ≤ ∑ j : Fin 15, α j * B.crossingVec j)
    (hspin : ∀ (Δ : ℝ) (ℓ : ℕ) (B : Unitary3DBlockData9 a Δ ℓ), 2 ≤ ℓ → Even ℓ →
      (ℓ : ℝ) + 1 ≤ Δ → 0 ≤ ∑ j : Fin 15, α j * B.crossingVec j) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < Δ_gap := by
  by_contra hnone
  push Not at hnone
  have hblock_nn : ∀ i : S.ι, 0 ≤ ∑ j : Fin 15, α j * (S.block i).crossingVec j := by
    intro i
    suffices ∀ (ℓ : ℕ) (B : Unitary3DBlockData9 a (S.dim i) ℓ),
        (ℓ = 0 → Δ_gap ≤ S.dim i) → 0 ≤ ∑ j : Fin 15, α j * B.crossingVec j from
      this (S.spin i) (S.block i) (hnone i)
    intro ℓ B hni
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hl2, hev, hΔ⟩
    · exact hscalar (S.dim i) B (hni rfl)
    · exact hspin (S.dim i) ℓ B hl2 hev hΔ
  have hterm_nn : ∀ i : S.ι,
      0 ≤ S.weight i * ∑ j : Fin 15, α j * (S.block i).crossingVec j :=
    fun i => mul_nonneg (S.hweight_nonneg i) (hblock_nn i)
  have hsum_zero :
      (∑ j : Fin 15, α j * identity3dCrossingVec9 a j) +
      ∑' i : S.ι, S.weight i * (∑ j : Fin 15, α j * (S.block i).crossingVec j) = 0 := by
    have h1 : ∀ j : Fin 15, α j * identity3dCrossingVec9 a j +
        ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j) = 0 := by
      intro j
      rw [tsum_mul_left, ← mul_add, S.hcrossing j, mul_zero]
    have h2 : ∑ j : Fin 15, (α j * identity3dCrossingVec9 a j +
        ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j)) = 0 := by
      simp [h1]
    rw [Finset.sum_add_distrib] at h2
    have hswap : (∑ j : Fin 15, ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j)) =
        ∑' i : S.ι, S.weight i * (∑ j : Fin 15, α j * (S.block i).crossingVec j) := by
      rw [← Summable.tsum_finsetSum (fun j _ => (S.hsumm j).mul_left (α j))]
      congr 1; ext i; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap] at h2
    exact h2
  have htsum_nn :
      0 ≤ ∑' i : S.ι, S.weight i * (∑ j : Fin 15, α j * (S.block i).crossingVec j) :=
    tsum_nonneg hterm_nn
  linarith

end Unitary3DBlock9


/-! ## D. The `Λ = 9` certificate: exact radial data at `Δ_σ = 51815 / 100000`

The transverse slices of the radial basis function and the 15 components of
`radialBasisVec3D9 ising3dDeltaSigma C2 p` are written as explicit polynomials in
`(C2, p, √2)`; every identity is closed by `ring`. -/

section L9Cert

private theorem l9_sqrt_two_gt : (141421356237 : ℝ) / 100000000000 < Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

private theorem l9_sqrt_two_lt : Real.sqrt 2 < (141421356238 : ℝ) / 100000000000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

private def l9GapLo : ℝ := Real.sqrt 2 - (141421356237 : ℝ) / 100000000000

private def l9GapHi : ℝ := (141421356238 : ℝ) / 100000000000 - Real.sqrt 2

private theorem l9GapLo_nonneg : 0 ≤ l9GapLo := by
  unfold l9GapLo; linarith [l9_sqrt_two_gt]

private theorem l9GapHi_nonneg : 0 ≤ l9GapHi := by
  unfold l9GapHi; linarith [l9_sqrt_two_lt]

private def l9R2_0 (C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 2 * Real.sqrt 2 * p - (2 : ℝ) * p ^ 2 + (2 : ℝ) * C2

private def l9R2_1 (C2 p : ℝ) : ℝ :=
  -(1 : ℝ) / 2 * Real.sqrt 2 * p + (18 : ℝ) * p ^ 2 - (4 : ℝ) * Real.sqrt 2 * p ^ 3 - (4 : ℝ) * C2
    + (4 : ℝ) * Real.sqrt 2 * C2 * p

private def l9R2_2 (C2 p : ℝ) : ℝ :=
  (93 : ℝ) / 2 * Real.sqrt 2 * p - (50 : ℝ) * p ^ 2 + (48 : ℝ) * Real.sqrt 2 * p ^ 3
    - (16 : ℝ) * p ^ 4 + (32 : ℝ) * C2 - (20 : ℝ) * Real.sqrt 2 * C2 * p + (16 : ℝ) * C2 * p ^ 2

private def l9R2_3 (C2 p : ℝ) : ℝ :=
  -(87 : ℝ) / 2 * Real.sqrt 2 * p + (854 : ℝ) * p ^ 2 - (340 : ℝ) * Real.sqrt 2 * p ^ 3
    + (256 : ℝ) * p ^ 4 - (32 : ℝ) * Real.sqrt 2 * p ^ 5 - (192 : ℝ) * C2
    + (244 : ℝ) * Real.sqrt 2 * C2 * p - (144 : ℝ) * C2 * p ^ 2
    + (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 3

private def l9R2_4 (C2 p : ℝ) : ℝ :=
  (6063 : ℝ) / 2 * Real.sqrt 2 * p - (4550 : ℝ) * p ^ 2 + (5400 : ℝ) * Real.sqrt 2 * p ^ 3
    - (3152 : ℝ) * p ^ 4 + (672 : ℝ) * Real.sqrt 2 * p ^ 5 - (128 : ℝ) * p ^ 6 + (2304 : ℝ) * C2
    - (2252 : ℝ) * Real.sqrt 2 * C2 * p + (2416 : ℝ) * C2 * p ^ 2
    - (448 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 + (128 : ℝ) * C2 * p ^ 4

private def l9R2_5 (C2 p : ℝ) : ℝ :=
  -(13185 : ℝ) / 2 * Real.sqrt 2 * p + (103194 : ℝ) * p ^ 2 - (54724 : ℝ) * Real.sqrt 2 * p ^ 3
    + (56160 : ℝ) * p ^ 4 - (12160 : ℝ) * Real.sqrt 2 * p ^ 5 + (3456 : ℝ) * p ^ 6
    - (256 : ℝ) * Real.sqrt 2 * p ^ 7 - (23040 : ℝ) * C2 + (33724 : ℝ) * Real.sqrt 2 * C2 * p
    - (31280 : ℝ) * C2 * p ^ 2 + (9760 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 - (2560 : ℝ) * C2 * p ^ 4
    + (256 : ℝ) * Real.sqrt 2 * C2 * p ^ 5

private def l9R2_6 (C2 p : ℝ) : ℝ :=
  (909045 : ℝ) / 2 * Real.sqrt 2 * p - (844002 : ℝ) * p ^ 2 + (1091296 : ℝ) * Real.sqrt 2 * p ^ 3
    - (836176 : ℝ) * p ^ 4 + (255040 : ℝ) * Real.sqrt 2 * p ^ 5 - (83968 : ℝ) * p ^ 6
    + (8704 : ℝ) * Real.sqrt 2 * p ^ 7 - (1024 : ℝ) * p ^ 8 + (368640 : ℝ) * C2
    - (449748 : ℝ) * Real.sqrt 2 * C2 * p + (572176 : ℝ) * C2 * p ^ 2 - (167040 : ℝ) * Real.sqrt 2
    * C2 * p ^ 3 + (69760 : ℝ) * C2 * p ^ 4 - (6912 : ℝ) * Real.sqrt 2 * C2 * p ^ 5
    + (1024 : ℝ) * C2 * p ^ 6

private def l9R2_7 (C2 p : ℝ) : ℝ :=
  -(3373335 : ℝ) / 2 * Real.sqrt 2 * p + (23388246 : ℝ) * p ^ 2
    - (14858980 : ℝ) * Real.sqrt 2 * p ^ 3 + (17650752 : ℝ) * p ^ 4
    - (4993632 : ℝ) * Real.sqrt 2 * p ^ 5 + (2091264 : ℝ) * p ^ 6
    - (268800 : ℝ) * Real.sqrt 2 * p ^ 7 + (43008 : ℝ) * p ^ 8 - (2048 : ℝ) * Real.sqrt 2 * p ^ 9
    - (5160960 : ℝ) * C2 + (8329044 : ℝ) * Real.sqrt 2 * C2 * p - (9674000 : ℝ) * C2 * p ^ 2
    + (3665312 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 - (1514240 : ℝ) * C2 * p ^ 4 + (229376 : ℝ)
    * Real.sqrt 2 * C2 * p ^ 5 - (35840 : ℝ) * C2 * p ^ 6 + (2048 : ℝ) * Real.sqrt 2 * C2 * p ^ 7

private def l9R4_0 (C2 p : ℝ) : ℝ :=
  (261 : ℝ) / 32 * Real.sqrt 2 * p - (25 : ℝ) / 8 * p ^ 2 - (5 : ℝ) / 2 * Real.sqrt 2 * p ^ 3
    + (1 : ℝ) * p ^ 4 + (9 : ℝ) / 2 * C2 + (5 : ℝ) / 2 * Real.sqrt 2 * C2 * p - (2 : ℝ) * C2 * p ^ 2
    + (1 : ℝ) * C2 ^ 2

private def l9R4_1 (C2 p : ℝ) : ℝ :=
  -(255 : ℝ) / 32 * Real.sqrt 2 * p + (643 : ℝ) / 8 * p ^ 2 - (31 : ℝ) / 4 * Real.sqrt 2 * p ^ 3
    - (14 : ℝ) * p ^ 4 + (2 : ℝ) * Real.sqrt 2 * p ^ 5 - (19 : ℝ) * C2
    + (21 : ℝ) / 2 * Real.sqrt 2 * C2 * p + (18 : ℝ) * C2 * p ^ 2
    - (4 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 - (4 : ℝ) * C2 ^ 2 + (2 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p

private def l9R4_2 (C2 p : ℝ) : ℝ :=
  (13895 : ℝ) / 32 * Real.sqrt 2 * p - (3547 : ℝ) / 8 * p ^ 2 + (229 : ℝ) * Real.sqrt 2 * p ^ 3
    + (13 : ℝ) * p ^ 4 - (38 : ℝ) * Real.sqrt 2 * p ^ 5 + (8 : ℝ) * p ^ 6 + (268 : ℝ) * C2
    - (103 : ℝ) / 2 * Real.sqrt 2 * C2 * p - (42 : ℝ) * C2 * p ^ 2
    + (56 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 - (16 : ℝ) * C2 * p ^ 4 + (40 : ℝ) * C2 ^ 2
    - (18 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p + (8 : ℝ) * C2 ^ 2 * p ^ 2

private def l9R4_3 (C2 p : ℝ) : ℝ :=
  -(38457 : ℝ) / 32 * Real.sqrt 2 * p + (84837 : ℝ) / 8 * p ^ 2
    - (12127 : ℝ) / 4 * Real.sqrt 2 * p ^ 3 + (644 : ℝ) * p ^ 4 + (252 : ℝ) * Real.sqrt 2 * p ^ 5
    - (200 : ℝ) * p ^ 6 + (16 : ℝ) * Real.sqrt 2 * p ^ 7 - (2328 : ℝ) * C2
    + (4035 : ℝ) / 2 * Real.sqrt 2 * C2 * p + (658 : ℝ) * C2 * p ^ 2
    - (508 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 + (320 : ℝ) * C2 * p ^ 4
    - (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 5 - (384 : ℝ) * C2 ^ 2
    + (278 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p - (120 : ℝ) * C2 ^ 2 * p ^ 2 + (16 : ℝ) * Real.sqrt 2
    * C2 ^ 2 * p ^ 3

private def l9R4_4 (C2 p : ℝ) : ℝ :=
  (2010525 : ℝ) / 32 * Real.sqrt 2 * p - (726777 : ℝ) / 8 * p ^ 2
    + (140789 : ℝ) / 2 * Real.sqrt 2 * p ^ 3 - (22039 : ℝ) * p ^ 4
    - (2036 : ℝ) * Real.sqrt 2 * p ^ 5 + (2640 : ℝ) * p ^ 6 - (512 : ℝ) * Real.sqrt 2 * p ^ 7
    + (64 : ℝ) * p ^ 8 + (41088 : ℝ) * C2 - (44689 : ℝ) / 2 * Real.sqrt 2 * C2 * p
    + (7866 : ℝ) * C2 * p ^ 2 + (8096 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 - (5104 : ℝ) * C2 * p ^ 4
    + (864 : ℝ) * Real.sqrt 2 * C2 * p ^ 5 - (128 : ℝ) * C2 * p ^ 6 + (5376 : ℝ) * C2 ^ 2
    - (3830 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p + (2552 : ℝ) * C2 ^ 2 * p ^ 2 - (352 : ℝ) * Real.sqrt 2
    * C2 ^ 2 * p ^ 3 + (64 : ℝ) * C2 ^ 2 * p ^ 4

private def l9R4_5 (C2 p : ℝ) : ℝ :=
  -(9613695 : ℝ) / 32 * Real.sqrt 2 * p + (20106611 : ℝ) / 8 * p ^ 2 - (4161475 : ℝ) / 4 * Real.sqrt
    2 * p ^ 3 + (626670 : ℝ) * p ^ 4 - (30018 : ℝ) * Real.sqrt 2 * p ^ 5 - (43632 : ℝ) * p ^ 6
    + (10400 : ℝ) * Real.sqrt 2 * p ^ 7 - (2560 : ℝ) * p ^ 8 + (128 : ℝ) * Real.sqrt 2 * p ^ 9
    - (526080 : ℝ) * C2 + (1121233 : ℝ) / 2 * Real.sqrt 2 * C2 * p - (109370 : ℝ) * C2 * p ^ 2
    - (71084 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 + (100960 : ℝ) * C2 * p ^ 4
    - (19904 : ℝ) * Real.sqrt 2 * C2 * p ^ 5 + (4480 : ℝ) * C2 * p ^ 6
    - (256 : ℝ) * Real.sqrt 2 * C2 * p ^ 7 - (76800 : ℝ) * C2 ^ 2
    + (68762 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p - (46920 : ℝ) * C2 ^ 2 * p ^ 2 + (9680 : ℝ) * Real.sqrt
    2 * C2 ^ 2 * p ^ 3 - (1920 : ℝ) * C2 ^ 2 * p ^ 4 + (128 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p ^ 5

private def l9R6_0 (C2 p : ℝ) : ℝ :=
  (9125 : ℝ) / 384 * Real.sqrt 2 * p - (641 : ℝ) / 96 * p ^ 2 - (293 : ℝ) / 24 * Real.sqrt 2 * p ^ 3
    + (191 : ℝ) / 36 * p ^ 4 + (1 : ℝ) / 2 * Real.sqrt 2 * p ^ 5 - (2 : ℝ) / 9 * p ^ 6
    + (233 : ℝ) / 18 * C2 + (183 : ℝ) / 16 * Real.sqrt 2 * C2 * p - (355 : ℝ) / 36 * C2 * p ^ 2
    - (1 : ℝ) * Real.sqrt 2 * C2 * p ^ 3 + (2 : ℝ) / 3 * C2 * p ^ 4 + (41 : ℝ) / 9 * C2 ^ 2
    + (1 : ℝ) / 2 * Real.sqrt 2 * C2 ^ 2 * p - (2 : ℝ) / 3 * C2 ^ 2 * p ^ 2 + (2 : ℝ) / 9 * C2 ^ 3

private def l9R6_1 (C2 p : ℝ) : ℝ :=
  -(16075 : ℝ) / 384 * Real.sqrt 2 * p + (30863 : ℝ) / 96 * p ^ 2
    + (107 : ℝ) / 16 * Real.sqrt 2 * p ^ 3 - (637 : ℝ) / 6 * p ^ 4
    + (118 : ℝ) / 9 * Real.sqrt 2 * p ^ 5 + (10 : ℝ) / 3 * p ^ 6 - (4 : ℝ) / 9 * Real.sqrt 2 * p ^ 7
    - (81 : ℝ) * C2 + (2549 : ℝ) / 144 * Real.sqrt 2 * C2 * p + (1589 : ℝ) / 12 * C2 * p ^ 2
    - (445 : ℝ) / 18 * Real.sqrt 2 * C2 * p ^ 3 - (8 : ℝ) * C2 * p ^ 4
    + (4 : ℝ) / 3 * Real.sqrt 2 * C2 * p ^ 5 - (88 : ℝ) / 3 * C2 ^ 2 + (209 : ℝ) / 18 * Real.sqrt 2
    * C2 ^ 2 * p + (6 : ℝ) * C2 ^ 2 * p ^ 2 - (4 : ℝ) / 3 * Real.sqrt 2 * C2 ^ 2 * p ^ 3
    - (4 : ℝ) / 3 * C2 ^ 3 + (4 : ℝ) / 9 * Real.sqrt 2 * C2 ^ 3 * p

private def l9R6_2 (C2 p : ℝ) : ℝ :=
  (1078183 : ℝ) / 384 * Real.sqrt 2 * p - (80681 : ℝ) / 32 * p ^ 2
    + (7133 : ℝ) / 12 * Real.sqrt 2 * p ^ 3 + (9005 : ℝ) / 12 * p ^ 4
    - (3205 : ℝ) / 9 * Real.sqrt 2 * p ^ 5 + (400 : ℝ) / 9 * p ^ 6
    + (88 : ℝ) / 9 * Real.sqrt 2 * p ^ 7 - (16 : ℝ) / 9 * p ^ 8 + (15008 : ℝ) / 9 * C2 + (29257 : ℝ)
    / 144 * Real.sqrt 2 * C2 * p - (37045 : ℝ) / 36 * C2 * p ^ 2 + (4454 : ℝ) / 9 * Real.sqrt 2 * C2
    * p ^ 3 - (602 : ℝ) / 9 * C2 * p ^ 4 - (76 : ℝ) / 3 * Real.sqrt 2 * C2 * p ^ 5
    + (16 : ℝ) / 3 * C2 * p ^ 6 + (1280 : ℝ) / 3 * C2 ^ 2 - (2609 : ℝ) / 18 * Real.sqrt 2 * C2 ^ 2
    * p + (58 : ℝ) / 9 * C2 ^ 2 * p ^ 2 + (64 : ℝ) / 3 * Real.sqrt 2 * C2 ^ 2 * p ^ 3
    - (16 : ℝ) / 3 * C2 ^ 2 * p ^ 4 + (16 : ℝ) * C2 ^ 3 - (52 : ℝ) / 9 * Real.sqrt 2 * C2 ^ 3 * p
    + (16 : ℝ) / 9 * C2 ^ 3 * p ^ 2

private def l9R6_3 (C2 p : ℝ) : ℝ :=
  -(1455615 : ℝ) / 128 * Real.sqrt 2 * p + (7890905 : ℝ) / 96 * p ^ 2 - (711167 : ℝ) / 48
    * Real.sqrt 2 * p ^ 3 - (28894 : ℝ) / 3 * p ^ 4 + (94157 : ℝ) / 18 * Real.sqrt 2 * p ^ 5
    - (5788 : ℝ) / 3 * p ^ 6 + (232 : ℝ) / 9 * Real.sqrt 2 * p ^ 7 + (160 : ℝ) / 3 * p ^ 8
    - (32 : ℝ) / 9 * Real.sqrt 2 * p ^ 9 - (18688 : ℝ) * C2 + (1487447 : ℝ) / 144 * Real.sqrt 2 * C2
    * p + (234119 : ℝ) / 12 * C2 * p ^ 2 - (147689 : ℝ) / 18 * Real.sqrt 2 * C2 * p ^ 3
    + (7652 : ℝ) / 3 * C2 * p ^ 4 + (608 : ℝ) / 9 * Real.sqrt 2 * C2 * p ^ 5
    - (144 : ℝ) * C2 * p ^ 6 + (32 : ℝ) / 3 * Real.sqrt 2 * C2 * p ^ 7 - (16448 : ℝ) / 3 * C2 ^ 2
    + (60791 : ℝ) / 18 * Real.sqrt 2 * C2 ^ 2 * p - (1330 : ℝ) / 3 * C2 ^ 2 * p ^ 2 - (1804 : ℝ) / 9
    * Real.sqrt 2 * C2 ^ 2 * p ^ 3 + (128 : ℝ) * C2 ^ 2 * p ^ 4 - (32 : ℝ) / 3 * Real.sqrt 2
    * C2 ^ 2 * p ^ 5 - (608 : ℝ) / 3 * C2 ^ 3 + (964 : ℝ) / 9 * Real.sqrt 2 * C2 ^ 3 * p
    - (112 : ℝ) / 3 * C2 ^ 3 * p ^ 2 + (32 : ℝ) / 9 * Real.sqrt 2 * C2 ^ 3 * p ^ 3

private def l9R8_0 (C2 p : ℝ) : ℝ :=
  (1847807 : ℝ) / 24576 * Real.sqrt 2 * p - (27345 : ℝ) / 2048 * p ^ 2 - (78883 : ℝ) / 1536
    * Real.sqrt 2 * p ^ 3 + (17735 : ℝ) / 768 * p ^ 4 + (2089 : ℝ) / 576 * Real.sqrt 2 * p ^ 5
    - (283 : ℝ) / 144 * p ^ 6 - (1 : ℝ) / 36 * Real.sqrt 2 * p ^ 7 + (1 : ℝ) / 36 * p ^ 8
    + (11705 : ℝ) / 288 * C2 + (106679 : ℝ) / 2304 * Real.sqrt 2 * C2 * p
    - (23819 : ℝ) / 576 * C2 * p ^ 2 - (127 : ℝ) / 18 * Real.sqrt 2 * C2 * p ^ 3
    + (131 : ℝ) / 24 * C2 * p ^ 4 + (1 : ℝ) / 12 * Real.sqrt 2 * C2 * p ^ 5
    - (1 : ℝ) / 9 * C2 * p ^ 6 + (2633 : ℝ) / 144 * C2 ^ 2 + (1975 : ℝ) / 576 * Real.sqrt 2 * C2 ^ 2
    * p - (241 : ℝ) / 48 * C2 ^ 2 * p ^ 2 - (1 : ℝ) / 12 * Real.sqrt 2 * C2 ^ 2 * p ^ 3
    + (1 : ℝ) / 6 * C2 ^ 2 * p ^ 4 + (55 : ℝ) / 36 * C2 ^ 3 + (1 : ℝ) / 36 * Real.sqrt 2 * C2 ^ 3
    * p - (1 : ℝ) / 9 * C2 ^ 3 * p ^ 2 + (1 : ℝ) / 36 * C2 ^ 4

private def l9R8_1 (C2 p : ℝ) : ℝ :=
  -(1544775 : ℝ) / 8192 * Real.sqrt 2 * p + (7656913 : ℝ) / 6144 * p ^ 2 + (538451 : ℝ) / 3072
    * Real.sqrt 2 * p ^ 3 - (228869 : ℝ) / 384 * p ^ 4 + (70903 : ℝ) / 1152 * Real.sqrt 2 * p ^ 5
    + (567 : ℝ) / 16 * p ^ 6 - (353 : ℝ) / 72 * Real.sqrt 2 * p ^ 7 - (1 : ℝ) / 3 * p ^ 8
    + (1 : ℝ) / 18 * Real.sqrt 2 * p ^ 9 - (16069 : ℝ) / 48 * C2 - (45863 : ℝ) / 2304 * Real.sqrt 2
    * C2 * p + (140057 : ℝ) / 192 * C2 * p ^ 2 - (32203 : ℝ) / 288 * Real.sqrt 2 * C2 * p ^ 3
    - (2993 : ℝ) / 36 * C2 * p ^ 4 + (83 : ℝ) / 6 * Real.sqrt 2 * C2 * p ^ 5
    + (11 : ℝ) / 9 * C2 * p ^ 6 - (2 : ℝ) / 9 * Real.sqrt 2 * C2 * p ^ 7 - (5827 : ℝ) / 36 * C2 ^ 2
    + (9661 : ℝ) / 192 * Real.sqrt 2 * C2 ^ 2 * p + (8749 : ℝ) / 144 * C2 ^ 2 * p ^ 2 - (311 : ℝ)
    / 24 * Real.sqrt 2 * C2 ^ 2 * p ^ 3 - (5 : ℝ) / 3 * C2 ^ 2 * p ^ 4 + (1 : ℝ) / 3 * Real.sqrt 2
    * C2 ^ 2 * p ^ 5 - (235 : ℝ) / 18 * C2 ^ 3 + (145 : ℝ) / 36 * Real.sqrt 2 * C2 ^ 3 * p
    + (1 : ℝ) * C2 ^ 3 * p ^ 2 - (2 : ℝ) / 9 * Real.sqrt 2 * C2 ^ 3 * p ^ 3 - (2 : ℝ) / 9 * C2 ^ 4
    + (1 : ℝ) / 18 * Real.sqrt 2 * C2 ^ 4 * p

private theorem l9R2_0_eq (C2 p : ℝ) :
    casimir3d9_G2_0 C2 (fun r => radialPowDerivCoeff9 r p) = l9R2_0 C2 p := by
  unfold casimir3d9_G2_0
  simp only [radialPowDerivCoeff9, l9R2_0]
  ring

private theorem l9R2_1_eq (C2 p : ℝ) :
    casimir3d9_G2_1 C2 (fun r => radialPowDerivCoeff9 r p) = l9R2_1 C2 p := by
  unfold casimir3d9_G2_1
  rw [l9R2_0_eq]
  simp only [radialPowDerivCoeff9, l9R2_1, l9R2_0]
  ring

private theorem l9R2_2_eq (C2 p : ℝ) :
    casimir3d9_G2_2 C2 (fun r => radialPowDerivCoeff9 r p) = l9R2_2 C2 p := by
  unfold casimir3d9_G2_2
  rw [l9R2_0_eq, l9R2_1_eq]
  simp only [radialPowDerivCoeff9, l9R2_2, l9R2_0, l9R2_1]
  ring

private theorem l9R2_3_eq (C2 p : ℝ) :
    casimir3d9_G2_3 C2 (fun r => radialPowDerivCoeff9 r p) = l9R2_3 C2 p := by
  unfold casimir3d9_G2_3
  rw [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq]
  simp only [radialPowDerivCoeff9, l9R2_3, l9R2_0, l9R2_1, l9R2_2]
  ring

private theorem l9R2_4_eq (C2 p : ℝ) :
    casimir3d9_G2_4 C2 (fun r => radialPowDerivCoeff9 r p) = l9R2_4 C2 p := by
  unfold casimir3d9_G2_4
  rw [l9R2_1_eq, l9R2_2_eq, l9R2_3_eq]
  simp only [radialPowDerivCoeff9, l9R2_4, l9R2_1, l9R2_2, l9R2_3]
  ring

private theorem l9R2_5_eq (C2 p : ℝ) :
    casimir3d9_G2_5 C2 (fun r => radialPowDerivCoeff9 r p) = l9R2_5 C2 p := by
  unfold casimir3d9_G2_5
  rw [l9R2_2_eq, l9R2_3_eq, l9R2_4_eq]
  simp only [radialPowDerivCoeff9, l9R2_5, l9R2_2, l9R2_3, l9R2_4]
  ring

private theorem l9R2_6_eq (C2 p : ℝ) :
    casimir3d9_G2_6 C2 (fun r => radialPowDerivCoeff9 r p) = l9R2_6 C2 p := by
  unfold casimir3d9_G2_6
  rw [l9R2_3_eq, l9R2_4_eq, l9R2_5_eq]
  simp only [radialPowDerivCoeff9, l9R2_6, l9R2_3, l9R2_4, l9R2_5]
  ring

private theorem l9R2_7_eq (C2 p : ℝ) :
    casimir3d9_G2_7 C2 (fun r => radialPowDerivCoeff9 r p) = l9R2_7 C2 p := by
  unfold casimir3d9_G2_7
  rw [l9R2_4_eq, l9R2_5_eq, l9R2_6_eq]
  simp only [radialPowDerivCoeff9, l9R2_7, l9R2_4, l9R2_5, l9R2_6]
  ring

private theorem l9R4_0_eq (C2 p : ℝ) :
    casimir3d9_G4_0 C2 (fun r => radialPowDerivCoeff9 r p) = l9R4_0 C2 p := by
  unfold casimir3d9_G4_0
  rw [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq]
  simp only [radialPowDerivCoeff9, l9R4_0, l9R2_0, l9R2_1, l9R2_2]
  ring

private theorem l9R4_1_eq (C2 p : ℝ) :
    casimir3d9_G4_1 C2 (fun r => radialPowDerivCoeff9 r p) = l9R4_1 C2 p := by
  unfold casimir3d9_G4_1
  rw [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq, l9R2_3_eq, l9R4_0_eq]
  simp only [radialPowDerivCoeff9, l9R4_1, l9R2_0, l9R2_1, l9R2_2, l9R2_3, l9R4_0]
  ring

private theorem l9R4_2_eq (C2 p : ℝ) :
    casimir3d9_G4_2 C2 (fun r => radialPowDerivCoeff9 r p) = l9R4_2 C2 p := by
  unfold casimir3d9_G4_2
  rw [l9R2_1_eq, l9R2_2_eq, l9R2_3_eq, l9R2_4_eq, l9R4_0_eq, l9R4_1_eq]
  simp only [radialPowDerivCoeff9, l9R4_2, l9R2_1, l9R2_2, l9R2_3, l9R2_4, l9R4_0, l9R4_1]
  ring

private theorem l9R4_3_eq (C2 p : ℝ) :
    casimir3d9_G4_3 C2 (fun r => radialPowDerivCoeff9 r p) = l9R4_3 C2 p := by
  unfold casimir3d9_G4_3
  rw [l9R2_2_eq, l9R2_3_eq, l9R2_4_eq, l9R2_5_eq, l9R4_0_eq, l9R4_1_eq, l9R4_2_eq]
  simp only [radialPowDerivCoeff9, l9R4_3, l9R2_2, l9R2_3, l9R2_4, l9R2_5, l9R4_0, l9R4_1, l9R4_2]
  ring

private theorem l9R4_4_eq (C2 p : ℝ) :
    casimir3d9_G4_4 C2 (fun r => radialPowDerivCoeff9 r p) = l9R4_4 C2 p := by
  unfold casimir3d9_G4_4
  rw [l9R2_3_eq, l9R2_4_eq, l9R2_5_eq, l9R2_6_eq, l9R4_1_eq, l9R4_2_eq, l9R4_3_eq]
  simp only [radialPowDerivCoeff9, l9R4_4, l9R2_3, l9R2_4, l9R2_5, l9R2_6, l9R4_1, l9R4_2, l9R4_3]
  ring

private theorem l9R4_5_eq (C2 p : ℝ) :
    casimir3d9_G4_5 C2 (fun r => radialPowDerivCoeff9 r p) = l9R4_5 C2 p := by
  unfold casimir3d9_G4_5
  rw [l9R2_4_eq, l9R2_5_eq, l9R2_6_eq, l9R2_7_eq, l9R4_2_eq, l9R4_3_eq, l9R4_4_eq]
  simp only [radialPowDerivCoeff9, l9R4_5, l9R2_4, l9R2_5, l9R2_6, l9R2_7, l9R4_2, l9R4_3, l9R4_4]
  ring

private theorem l9R6_0_eq (C2 p : ℝ) :
    casimir3d9_G6_0 C2 (fun r => radialPowDerivCoeff9 r p) = l9R6_0 C2 p := by
  unfold casimir3d9_G6_0
  rw [l9R2_1_eq, l9R2_2_eq, l9R4_0_eq, l9R4_1_eq, l9R4_2_eq]
  simp only [l9R6_0, l9R2_1, l9R2_2, l9R4_0, l9R4_1, l9R4_2]
  ring

private theorem l9R6_1_eq (C2 p : ℝ) :
    casimir3d9_G6_1 C2 (fun r => radialPowDerivCoeff9 r p) = l9R6_1 C2 p := by
  unfold casimir3d9_G6_1
  rw [l9R2_2_eq, l9R2_3_eq, l9R4_0_eq, l9R4_1_eq, l9R4_2_eq, l9R4_3_eq, l9R6_0_eq]
  simp only [l9R6_1, l9R2_2, l9R2_3, l9R4_0, l9R4_1, l9R4_2, l9R4_3, l9R6_0]
  ring

private theorem l9R6_2_eq (C2 p : ℝ) :
    casimir3d9_G6_2 C2 (fun r => radialPowDerivCoeff9 r p) = l9R6_2 C2 p := by
  unfold casimir3d9_G6_2
  rw [l9R2_3_eq, l9R2_4_eq, l9R4_1_eq, l9R4_2_eq, l9R4_3_eq, l9R4_4_eq, l9R6_0_eq, l9R6_1_eq]
  simp only [l9R6_2, l9R2_3, l9R2_4, l9R4_1, l9R4_2, l9R4_3, l9R4_4, l9R6_0, l9R6_1]
  ring

private theorem l9R6_3_eq (C2 p : ℝ) :
    casimir3d9_G6_3 C2 (fun r => radialPowDerivCoeff9 r p) = l9R6_3 C2 p := by
  unfold casimir3d9_G6_3
  rw [l9R2_4_eq, l9R2_5_eq, l9R4_2_eq, l9R4_3_eq, l9R4_4_eq, l9R4_5_eq, l9R6_0_eq, l9R6_1_eq,
    l9R6_2_eq]
  simp only [l9R6_3, l9R2_4, l9R2_5, l9R4_2, l9R4_3, l9R4_4, l9R4_5, l9R6_0, l9R6_1, l9R6_2]
  ring

private theorem l9R8_0_eq (C2 p : ℝ) :
    casimir3d9_G8_0 C2 (fun r => radialPowDerivCoeff9 r p) = l9R8_0 C2 p := by
  unfold casimir3d9_G8_0
  rw [l9R4_1_eq, l9R4_2_eq, l9R6_0_eq, l9R6_1_eq, l9R6_2_eq]
  simp only [l9R8_0, l9R4_1, l9R4_2, l9R6_0, l9R6_1, l9R6_2]
  ring

private theorem l9R8_1_eq (C2 p : ℝ) :
    casimir3d9_G8_1 C2 (fun r => radialPowDerivCoeff9 r p) = l9R8_1 C2 p := by
  unfold casimir3d9_G8_1
  rw [l9R4_2_eq, l9R4_3_eq, l9R6_0_eq, l9R6_1_eq, l9R6_2_eq, l9R6_3_eq, l9R8_0_eq]
  simp only [l9R8_1, l9R4_2, l9R4_3, l9R6_0, l9R6_1, l9R6_2, l9R6_3, l9R8_0]
  ring

private def l9BA_0 (_C2 _p : ℝ) : ℝ :=
  -(10363 : ℝ) / 5000

private def l9BB_0 (_C2 p : ℝ) : ℝ :=
  (2 : ℝ) * p

private def l9BA_1 (_C2 p : ℝ) : ℝ :=
  (12084055951 : ℝ) / 250000000000 - (15363 : ℝ) / 1250 * p ^ 2

private def l9BB_1 (_C2 p : ℝ) : ℝ :=
  (341730307 : ℝ) / 75000000 * p + (8 : ℝ) / 3 * p ^ 3

private def l9BA_2 (_C2 p : ℝ) : ℝ :=
  (7032700259057957319 : ℝ) / 125000000000000000000 - (6598336867147 : ℝ) / 187500000000 * p ^ 2
    - (20363 : ℝ) / 1875 * p ^ 4

private def l9BB_2 (_C2 p : ℝ) : ℝ :=
  (25588702097199787 : ℝ) / 2500000000000000 * p + (371706769 : ℝ) / 18750000 * p ^ 3
    + (16 : ℝ) / 15 * p ^ 5

private def l9BA_3 (_C2 p : ℝ) : ℝ :=
  (658884232977758427636487491 : ℝ) / 6250000000000000000000000000 - (31450695200622805459129 : ℝ)
    / 281250000000000000000 * p ^ 2 - (18662375902147 : ℝ) / 281250000000 * p ^ 4
    - (101452 : ℝ) / 28125 * p ^ 6

private def l9BB_3 (_C2 p : ℝ) : ℝ :=
  (373376334025237446636277421 : ℝ) / 13125000000000000000000000 * p + (467418574259539361 : ℝ)
    / 5625000000000000 * p ^ 3 + (2038510307 : ℝ) / 140625000 * p ^ 5 + (64 : ℝ) / 315 * p ^ 7

private def l9BA_4 (_C2 p : ℝ) : ℝ :=
  (304034205785428913569259205535545731 : ℝ) / 1250000000000000000000000000000000000
    - (12293883094450071819253208367689 : ℝ) / 32812500000000000000000000000 * p ^ 2
    - (4901186732798060464227 : ℝ) / 15625000000000000000 * p ^ 4 - (1366883886561 : ℝ)
    / 39062500000 * p ^ 6 - (40484 : ℝ) / 65625 * p ^ 8

private def l9BB_4 (_C2 p : ℝ) : ℝ :=
  (686388923848745120884784774344888321 : ℝ) / 7875000000000000000000000000000000 * p
    + (28689252885415841448956086789 : ℝ) / 88593750000000000000000000 * p ^ 3
    + (3882674218782438083 : ℝ) / 42187500000000000 * p ^ 5 + (3111900307 : ℝ) / 738281250 * p ^ 7
    + (64 : ℝ) / 2835 * p ^ 9

private def l9BA_5 (C2 p : ℝ) : ℝ :=
  -(99868231 : ℝ) / 25000000 + (55363 : ℝ) / 2500 * p ^ 2 - (20363 : ℝ) / 2500 * C2

private def l9BB_5 (C2 p : ℝ) : ℝ :=
  -(118993 : ℝ) / 10000 * p - (4 : ℝ) * p ^ 3 + (4 : ℝ) * C2 * p

private def l9BA_6 (C2 p : ℝ) : ℝ :=
  -(19373829914760213 : ℝ) / 1250000000000000 + (70394017787147 : ℝ) / 375000000000 * p ^ 2
    + (111089 : ℝ) / 1875 * p ^ 4 - (8170733634049 : ℝ) / 125000000000 * C2
    - (25363 : ℝ) / 625 * C2 * p ^ 2

private def l9BB_6 (C2 p : ℝ) : ℝ :=
  -(107754941925793 : ℝ) / 1500000000000 * p - (1402961769 : ℝ) / 12500000 * p ^ 3
    - (16 : ℝ) / 3 * p ^ 5 + (2313510307 : ℝ) / 37500000 * C2 * p + (16 : ℝ) / 3 * C2 * p ^ 3

private def l9BA_7 (C2 p : ℝ) : ℝ :=
  -(38117269676399247879796797 : ℝ) / 625000000000000000000000 + (228665711043505554553043 : ℝ)
    / 187500000000000000000 * p ^ 2 + (69696194542147 : ℝ) / 93750000000 * p ^ 4
    + (74726 : ℝ) / 1875 * p ^ 6 - (24542566566272431392681 : ℝ) / 62500000000000000000 * C2
    - (14710229979049 : ℝ) / 31250000000 * C2 * p ^ 2 - (20242 : ℝ) / 625 * C2 * p ^ 4

private def l9BB_7 (C2 p : ℝ) : ℝ :=
  -(286739851394784672882161 : ℝ) / 750000000000000000000 * p - (3577839451413649361 : ℝ)
    / 3750000000000000 * p ^ 3 - (1518545269 : ℝ) / 9375000 * p ^ 5 - (32 : ℝ) / 15 * p ^ 7
    + (597847931959159787 : ℝ) / 1250000000000000 * C2 * p + (1128966769 : ℝ) / 9375000 * C2 * p ^ 3
    + (32 : ℝ) / 15 * C2 * p ^ 5

private def l9BA_8 (C2 p : ℝ) : ℝ :=
  -(7538038159969311906675848071129233 : ℝ) / 31250000000000000000000000000000
    + (194876530610003669231632155557581 : ℝ) / 28125000000000000000000000000 * p ^ 2
    + (92823968825344781542681 : ℝ) / 15625000000000000000 * p ^ 4 + (10314599799683 : ℝ)
    / 15625000000 * p ^ 6 + (322904 : ℝ) / 28125 * p ^ 8 - (6549003472456955732825607522509 : ℝ)
    / 3125000000000000000000000000 * C2 - (503711868662097209609129 : ℝ) / 140625000000000000000
    * C2 * p ^ 2 - (70678628972147 : ℝ) / 140625000000 * C2 * p ^ 4
    - (282904 : ℝ) / 28125 * C2 * p ^ 6

private def l9BB_8 (C2 p : ℝ) : ℝ :=
  -(100054849542969702274417866603823 : ℝ) / 52500000000000000000000000000 * p
    - (122837397353879900043678597263 : ℝ) / 19687500000000000000000000 * p ^ 3
    - (4915188119621328361 : ℝ) / 2812500000000000 * p ^ 5 - (38868227149 : ℝ) / 492187500 * p ^ 7
    - (128 : ℝ) / 315 * p ^ 9 + (6487054229236541846770765807 : ℝ) / 2187500000000000000000000 * C2
    * p + (3413130825245419361 : ℝ) / 2812500000000000 * C2 * p ^ 3 + (4610290307 : ℝ) / 70312500
    * C2 * p ^ 5 + (128 : ℝ) / 315 * C2 * p ^ 7

private def l9BA_9 (C2 p : ℝ) : ℝ :=
  -(2959794762147 : ℝ) / 250000000000 + (1438363337 : ℝ) / 25000000 * p ^ 2
    - (80363 : ℝ) / 5000 * p ^ 4 - (350321981 : ℝ) / 12500000 * C2 + (55363 : ℝ) / 2500 * C2 * p ^ 2
    - (30363 : ℝ) / 5000 * C2 ^ 2

private def l9BB_9 (C2 p : ℝ) : ℝ :=
  -(4181337533 : ℝ) / 100000000 * p + (57219 : ℝ) / 10000 * p ^ 3 + (2 : ℝ) * p ^ 5
    - (29719 : ℝ) / 10000 * C2 * p - (4 : ℝ) * C2 * p ^ 3 + (2 : ℝ) * C2 ^ 2 * p

private def l9BA_10 (C2 p : ℝ) : ℝ :=
  -(1941094346203556952681 : ℝ) / 12500000000000000000 + (7080382287735473153 : ℝ)
    / 3750000000000000 * p ^ 2 + (9095843705951 : ℝ) / 250000000000 * p ^ 4
    - (156089 : ℝ) / 3750 * p ^ 6 - (415095722301341463 : ℝ) / 625000000000000 * C2
    + (64587523927147 : ℝ) / 375000000000 * C2 * p ^ 2 + (131089 : ℝ) / 1875 * C2 * p ^ 4
    - (26426151324049 : ℝ) / 250000000000 * C2 ^ 2 - (35363 : ℝ) / 1250 * C2 ^ 2 * p ^ 2

private def l9BB_10 (C2 p : ℝ) : ℝ :=
  -(12980008579632950989 : ℝ) / 15000000000000000 * p - (1043524434400237 : ℝ) / 1500000000000
    * p ^ 3 + (6943780307 : ℝ) / 75000000 * p ^ 5 + (8 : ℝ) / 3 * p ^ 7 + (472221032822737 : ℝ)
    / 1500000000000 * C2 * p - (5777035307 : ℝ) / 37500000 * C2 * p ^ 3 - (16 : ℝ) / 3 * C2 * p ^ 5
    + (4885290307 : ℝ) / 75000000 * C2 ^ 2 * p + (8 : ℝ) / 3 * C2 ^ 2 * p ^ 3

private def l9BA_11 (C2 p : ℝ) : ℝ :=
  -(8061251787918498245159281432689 : ℝ) / 6250000000000000000000000000
    + (49129182445887513198848377657 : ℝ) / 1875000000000000000000000 * p ^ 2
    + (807040544366227552907319 : ℝ) / 125000000000000000000 * p ^ 4 - (118553654717147 : ℝ)
    / 187500000000 * p ^ 6 - (50363 : ℝ) / 1875 * p ^ 8 - (2480399823553753541788408047 : ℝ)
    / 312500000000000000000000 * C2 - (86271117886764191082319 : ℝ) / 62500000000000000000 * C2
    * p ^ 2 + (40895074204049 : ℝ) / 31250000000 * C2 * p ^ 4 + (30242 : ℝ) / 625 * C2 * p ^ 6
    - (138530539240901920742681 : ℝ) / 125000000000000000000 * C2 ^ 2 - (114880843007147 : ℝ)
    / 187500000000 * C2 ^ 2 * p ^ 2 - (40363 : ℝ) / 1875 * C2 ^ 2 * p ^ 4

private def l9BB_11 (C2 p : ℝ) : ℝ :=
  -(24226263321110160288928104223 : ℝ) / 2500000000000000000000000 * p
    - (2196079575653240001525113 : ℝ) / 150000000000000000000 * p ^ 3 + (494171801611579361 : ℝ)
    / 7500000000000000 * p ^ 5 + (846901923 : ℝ) / 6250000 * p ^ 7 + (16 : ℝ) / 15 * p ^ 9
    + (919742244797570848872613 : ℝ) / 150000000000000000000 * C2 * p - (1790712920947489787 : ℝ)
    / 1250000000000000 * C2 * p ^ 3 - (2299716269 : ℝ) / 9375000 * C2 * p ^ 5
    - (32 : ℝ) / 15 * C2 * p ^ 7 + (6801861608263359361 : ℝ) / 7500000000000000 * C2 ^ 2 * p
    + (695408923 : ℝ) / 6250000 * C2 ^ 2 * p ^ 3 + (16 : ℝ) / 15 * C2 ^ 2 * p ^ 5

private def l9BA_12 (C2 p : ℝ) : ℝ :=
  -(48971777536230213 : ℝ) / 1250000000000000 + (5279768908193 : ℝ) / 31250000000 * p ^ 2
    - (20731790329 : ℝ) / 225000000 * p ^ 4 + (85363 : ℝ) / 22500 * p ^ 6 - (114878741346823 : ℝ)
    / 1125000000000 * C2 + (434311397 : ℝ) / 3515625 * C2 * p ^ 2 - (70363 : ℝ) / 7500 * C2 * p ^ 4
    - (7757889079 : ℝ) / 225000000 * C2 ^ 2 + (55363 : ℝ) / 7500 * C2 ^ 2 * p ^ 2
    - (40363 : ℝ) / 22500 * C2 ^ 3

private def l9BB_12 (C2 p : ℝ) : ℝ :=
  -(4665312769561 : ℝ) / 30000000000 * p + (9904413487 : ℝ) / 150000000 * p ^ 3
    + (142733 : ℝ) / 18000 * p ^ 5 - (4 : ℝ) / 9 * p ^ 7 - (5146037459 : ℝ) / 112500000 * C2 * p
    - (129233 : ℝ) / 9000 * C2 * p ^ 3 + (4 : ℝ) / 3 * C2 * p ^ 5
    + (115733 : ℝ) / 18000 * C2 ^ 2 * p - (4 : ℝ) / 3 * C2 ^ 2 * p ^ 3 + (4 : ℝ) / 9 * C2 ^ 3 * p

private def l9BA_13 (C2 p : ℝ) : ℝ :=
  -(67792313477462120789155599 : ℝ) / 62500000000000000000000 + (173153495661842678340251 : ℝ)
    / 14062500000000000000 * p ^ 2 - (3169023855351278963 : ℝ) / 1250000000000000 * p ^ 4
    - (353548732960951 : ℝ) / 1125000000000 * p ^ 6 + (6707 : ℝ) / 625 * p ^ 8
    - (267099047153189585696629 : ℝ) / 56250000000000000000 * C2 + (88486865414588257 : ℝ)
    / 21972656250000 * C2 * p ^ 2 + (155729090635951 : ℝ) / 375000000000 * C2 * p ^ 4
    - (55363 : ℝ) / 1875 * C2 * p ^ 6 - (14504496750776426917 : ℝ) / 11250000000000000 * C2 ^ 2
    - (20503123310951 : ℝ) / 375000000000 * C2 ^ 2 * p ^ 2 + (50363 : ℝ) / 1875 * C2 ^ 2 * p ^ 4
    - (56754169014049 : ℝ) / 1125000000000 * C2 ^ 3 - (15121 : ℝ) / 1875 * C2 ^ 3 * p ^ 2

private def l9BB_13 (C2 p : ℝ) : ℝ :=
  -(245295875691541200355799 : ℝ) / 37500000000000000000 * p - (53769821973074381161 : ℝ)
    / 22500000000000000 * p ^ 3 + (16546774139638801 : ℝ) / 13500000000000 * p ^ 5
    - (3846415307 : ℝ) / 337500000 * p ^ 7 - (16 : ℝ) / 27 * p ^ 9 + (10921735193863313527 : ℝ)
    / 16875000000000000 * C2 * p - (12135821731396301 : ℝ) / 6750000000000 * C2 * p ^ 3
    + (16424900921 : ℝ) / 337500000 * C2 * p ^ 5 + (16 : ℝ) / 9 * C2 * p ^ 7
    + (8615922598153801 : ℝ) / 13500000000000 * C2 ^ 2 * p - (20635555921 : ℝ) / 337500000 * C2 ^ 2
    * p ^ 3 - (16 : ℝ) / 9 * C2 ^ 2 * p ^ 5 + (8057070307 : ℝ) / 337500000 * C2 ^ 3 * p
    + (16 : ℝ) / 27 * C2 ^ 3 * p ^ 3

private def l9BA_14 (C2 p : ℝ) : ℝ :=
  -(3410247672290463342681 : ℝ) / 25000000000000000000 + (3885364974624974431 : ℝ)
    / 7500000000000000 * p ^ 2 - (1930066772998021 : ℝ) / 4500000000000 * p ^ 4
    + (15070403549 : ℝ) / 450000000 * p ^ 6 - (70363 : ℝ) / 180000 * p ^ 8
    - (237956744763643963 : ℝ) / 625000000000000 * C2 + (319411164225599 : ℝ) / 562500000000 * C2
    * p ^ 2 - (18120191261 : ℝ) / 225000000 * C2 * p ^ 4 + (65363 : ℝ) / 45000 * C2 * p ^ 6
    - (362271805364323 : ℝ) / 2250000000000 * C2 ^ 2 + (27625804397 : ℝ) / 450000000 * C2 ^ 2
    * p ^ 2 - (20121 : ℝ) / 10000 * C2 ^ 2 * p ^ 4 - (44832121 : ℝ) / 3125000 * C2 ^ 3
    + (55363 : ℝ) / 45000 * C2 ^ 3 * p ^ 2 - (50363 : ℝ) / 180000 * C2 ^ 4

private def l9BB_14 (C2 p : ℝ) : ℝ :=
  -(17638550630938489823 : ℝ) / 30000000000000000 * p + (1132467843716887 : ℝ) / 3000000000000
    * p ^ 3 + (37556616677 : ℝ) / 1800000000 * p ^ 5 - (78481 : ℝ) / 20000 * p ^ 7
    + (1 : ℝ) / 18 * p ^ 9 - (595359172828759 : ℝ) / 2250000000000 * C2 * p - (849229057 : ℝ)
    / 25000000 * C2 * p ^ 3 + (217943 : ℝ) / 20000 * C2 * p ^ 5 - (2 : ℝ) / 9 * C2 * p ^ 7
    + (23676937927 : ℝ) / 1800000000 * C2 ^ 2 * p - (200443 : ℝ) / 20000 * C2 ^ 2 * p ^ 3
    + (1 : ℝ) / 3 * C2 ^ 2 * p ^ 5 + (60981 : ℝ) / 20000 * C2 ^ 3 * p - (2 : ℝ) / 9 * C2 ^ 3 * p ^ 3
    + (1 : ℝ) / 18 * C2 ^ 4 * p

private theorem l9Basis_eq_0 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 0 =
      l9BA_0 C2 p + l9BB_0 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_0, l9BB_0]
  ring

private theorem l9Basis_eq_1 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 1 =
      l9BA_1 C2 p + l9BB_1 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_1, l9BB_1]
  ring

private theorem l9Basis_eq_2 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 2 =
      l9BA_2 C2 p + l9BB_2 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_2, l9BB_2]
  ring

private theorem l9Basis_eq_3 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 3 =
      l9BA_3 C2 p + l9BB_3 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_3, l9BB_3]
  ring

private theorem l9Basis_eq_4 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 4 =
      l9BA_4 C2 p + l9BB_4 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_4, l9BB_4]
  ring

private theorem l9Basis_eq_5 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 5 =
      l9BA_5 C2 p + l9BB_5 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2]
  simp only [l9R2_0_eq, l9R2_1_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_5, l9BB_5, l9R2_0, l9R2_1]
  ring

private theorem l9Basis_eq_6 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 6 =
      l9BA_6 C2 p + l9BB_6 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq, l9R2_3_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_6, l9BB_6, l9R2_0, l9R2_1, l9R2_2,
    l9R2_3]
  ring

private theorem l9Basis_eq_7 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 7 =
      l9BA_7 C2 p + l9BB_7 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq, l9R2_3_eq, l9R2_4_eq, l9R2_5_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_7, l9BB_7, l9R2_0, l9R2_1, l9R2_2,
    l9R2_3, l9R2_4, l9R2_5]
  ring

private theorem l9Basis_eq_8 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 8 =
      l9BA_8 C2 p + l9BB_8 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq, l9R2_3_eq, l9R2_4_eq, l9R2_5_eq, l9R2_6_eq, l9R2_7_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_8, l9BB_8, l9R2_0, l9R2_1, l9R2_2,
    l9R2_3, l9R2_4, l9R2_5, l9R2_6, l9R2_7]
  ring

private theorem l9Basis_eq_9 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 9 =
      l9BA_9 C2 p + l9BB_9 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2, casimir3d9_G4]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R4_0_eq, l9R4_1_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_9, l9BB_9, l9R2_0, l9R2_1, l9R4_0,
    l9R4_1]
  ring

private theorem l9Basis_eq_10 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 10 =
      l9BA_10 C2 p + l9BB_10 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2, casimir3d9_G4]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq, l9R2_3_eq, l9R4_0_eq, l9R4_1_eq, l9R4_2_eq, l9R4_3_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_10, l9BB_10, l9R2_0, l9R2_1, l9R2_2,
    l9R2_3, l9R4_0, l9R4_1, l9R4_2, l9R4_3]
  ring

private theorem l9Basis_eq_11 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 11 =
      l9BA_11 C2 p + l9BB_11 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2, casimir3d9_G4]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq, l9R2_3_eq, l9R2_4_eq, l9R2_5_eq, l9R4_0_eq, l9R4_1_eq,
    l9R4_2_eq, l9R4_3_eq, l9R4_4_eq, l9R4_5_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_11, l9BB_11, l9R2_0, l9R2_1, l9R2_2,
    l9R2_3, l9R2_4, l9R2_5, l9R4_0, l9R4_1, l9R4_2, l9R4_3, l9R4_4, l9R4_5]
  ring

private theorem l9Basis_eq_12 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 12 =
      l9BA_12 C2 p + l9BB_12 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2, casimir3d9_G4,
    casimir3d9_G6]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R4_0_eq, l9R4_1_eq, l9R6_0_eq, l9R6_1_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_12, l9BB_12, l9R2_0, l9R2_1, l9R4_0,
    l9R4_1, l9R6_0, l9R6_1]
  ring

private theorem l9Basis_eq_13 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 13 =
      l9BA_13 C2 p + l9BB_13 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2, casimir3d9_G4,
    casimir3d9_G6]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R2_2_eq, l9R2_3_eq, l9R4_0_eq, l9R4_1_eq, l9R4_2_eq, l9R4_3_eq,
    l9R6_0_eq, l9R6_1_eq, l9R6_2_eq, l9R6_3_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_13, l9BB_13, l9R2_0, l9R2_1, l9R2_2,
    l9R2_3, l9R4_0, l9R4_1, l9R4_2, l9R4_3, l9R6_0, l9R6_1, l9R6_2, l9R6_3]
  ring

private theorem l9Basis_eq_14 (C2 p : ℝ) :
    radialBasisVec3D9 ising3dDeltaSigma C2 p 14 =
      l9BA_14 C2 p + l9BB_14 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D9, crossing3dVec9, crossingSliceTerm9, crossingW9, binomPowCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Nat.factorial, casimir3d9_G2, casimir3d9_G4,
    casimir3d9_G6, casimir3d9_G8]
  simp only [l9R2_0_eq, l9R2_1_eq, l9R4_0_eq, l9R4_1_eq, l9R6_0_eq, l9R6_1_eq, l9R8_0_eq, l9R8_1_eq]
  simp only [radialPowDerivCoeff9, ising3dDeltaSigma, l9BA_14, l9BB_14, l9R2_0, l9R2_1, l9R4_0,
    l9R4_1, l9R6_0, l9R6_1, l9R8_0, l9R8_1]
  ring

/-- The `Λ = 9` dual functional (`α₀ = 1`, six-significant-digit rational entries). -/
def ising3dDualAlpha9 : Fin 15 → ℝ
  | ⟨0, _⟩ => (1 : ℝ)
  | ⟨1, _⟩ => (145129 : ℝ) / 200000
  | ⟨2, _⟩ => (-69937 : ℝ) / 250000
  | ⟨3, _⟩ => (200327 : ℝ) / 5000000
  | ⟨4, _⟩ => (775049 : ℝ) / 1000000000
  | ⟨5, _⟩ => (-46539 : ℝ) / 62500
  | ⟨6, _⟩ => (522313 : ℝ) / 10000000
  | ⟨7, _⟩ => (-115209 : ℝ) / 100000000
  | ⟨8, _⟩ => (-29291 : ℝ) / 50000000000
  | ⟨9, _⟩ => (191231 : ℝ) / 5000000
  | ⟨10, _⟩ => (-167303 : ℝ) / 100000000
  | ⟨11, _⟩ => (-79657 : ℝ) / 2500000000
  | ⟨12, _⟩ => (-60173 : ℝ) / 250000000
  | ⟨13, _⟩ => (401747 : ℝ) / 1000000000000
  | ⟨14, _⟩ => (153803 : ℝ) / 500000000

/-- Rational part of the `C_2^0` coefficient of `Φ(C_2, p)`. -/
def l9PA_c0 (p : ℝ) : ℝ :=
  (2143597992549509176126514784582110114308219 : ℝ) / 1250000000000000000000000000000000000000000000
    - (14884119882852700683860366576789613351533 : ℝ) / 1093750000000000000000000000000000000000
    * p ^ 2 + (19392195651910236456378302051737 : ℝ) / 14062500000000000000000000000000 * p ^ 4
    - (133761880127374615719317 : ℝ) / 1125000000000000000000000 * p ^ 6 + (1339048358693 : ℝ)
    / 5250000000000000 * p ^ 8

/-- `√2` part of the `C_2^0` coefficient of `Φ(C_2, p)`. -/
def l9PB_c0 (p : ℝ) : ℝ :=
  (72540601330512158082077468038524522946781729 : ℝ) / 7875000000000000000000000000000000000000000
    * p + (173482064194137422367879856631002271 : ℝ) / 1265625000000000000000000000000000000 * p ^ 3
    + (316057984037963753953749737 : ℝ) / 1687500000000000000000000000 * p ^ 5
    + (352413167530937243 : ℝ) / 87500000000000000000 * p ^ 7
    + (6063941 : ℝ) / 10125000000000 * p ^ 9

/-- Rational part of the `C_2^1` coefficient of `Φ(C_2, p)`. -/
def l9PA_c1 (p : ℝ) : ℝ :=
  (4643897949222253159184604458222683500071 : ℝ) / 1406250000000000000000000000000000000000
    - (2903254808876734409486826458113 : ℝ) / 3515625000000000000000000000000 * p ^ 2
    - (53777213098662923238563 : ℝ) / 375000000000000000000000 * p ^ 4 - (2064225466459 : ℝ)
    / 1875000000000000 * p ^ 6

/-- `√2` part of the `C_2^1` coefficient of `Φ(C_2, p)`. -/
def l9PB_c1 (p : ℝ) : ℝ :=
  -(3587359156135926906721327073669201599 : ℝ) / 2953125000000000000000000000000000000 * p
    + (237769415700779124681776749 : ℝ) / 843750000000000000000000000 * p ^ 3
    + (1167299338131301967 : ℝ) / 67500000000000000000 * p ^ 5
    + (367187 : ℝ) / 3937500000000 * p ^ 7

/-- Rational part of the `C_2^2` coefficient of `Φ(C_2, p)`. -/
def l9PA_c2 (p : ℝ) : ℝ :=
  -(57976598262493597908586111999 : ℝ) / 937500000000000000000000000000
    + (94430707932525281695409 : ℝ) / 1125000000000000000000000 * p ^ 2 + (36452517359 : ℝ)
    / 468750000000000 * p ^ 4

/-- `√2` part of the `C_2^2` coefficient of `Φ(C_2, p)`. -/
def l9PB_c2 (p : ℝ) : ℝ :=
  -(19786239190549859246886511 : ℝ) / 337500000000000000000000000 * p - (3642690143103621587 : ℝ)
    / 337500000000000000000 * p ^ 3 + (19078349 : ℝ) / 281250000000 * p ^ 5

/-- Rational part of the `C_2^3` coefficient of `Φ(C_2, p)`. -/
def l9PA_c3 (p : ℝ) : ℝ :=
  -(4501674845776247143603 : ℝ) / 1125000000000000000000000 + (2110524423089 : ℝ) / 5625000000000000
    * p ^ 2

/-- `√2` part of the `C_2^3` coefficient of `Φ(C_2, p)`. -/
def l9PB_c3 (p : ℝ) : ℝ :=
  (283676403900876329 : ℝ) / 337500000000000000000 * p - (114950503 : ℝ) / 1687500000000 * p ^ 3

/-- Rational part of the `C_2^4` coefficient of `Φ(C_2, p)`. -/
def l9PA_c4 (_p : ℝ) : ℝ :=
  -(7745980489 : ℝ) / 90000000000000

/-- `√2` part of the `C_2^4` coefficient of `Φ(C_2, p)`. -/
def l9PB_c4 (p : ℝ) : ℝ :=
  (153803 : ℝ) / 9000000000 * p

private lemma l9Sum_fin15 (f : Fin 15 → ℝ) :
    (∑ j : Fin 15, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 +
        (f 11 + (f 12 + (f 13 + f 14))))))))))))) := by
  rw [Fin.sum_univ_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- `C_2^k` coefficient (`k = 0, …, 4`) of `Φ(C_2, p) = phi9 ising3dDeltaSigma ising3dDualAlpha9 C_2
    p`. -/
def l9T (k : Fin 5) (p : ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => l9PA_c0 p + l9PB_c0 p * Real.sqrt 2
  | ⟨1, _⟩ => l9PA_c1 p + l9PB_c1 p * Real.sqrt 2
  | ⟨2, _⟩ => l9PA_c2 p + l9PB_c2 p * Real.sqrt 2
  | ⟨3, _⟩ => l9PA_c3 p + l9PB_c3 p * Real.sqrt 2
  | ⟨4, _⟩ => l9PA_c4 p + l9PB_c4 p * Real.sqrt 2

/-- Exact quartic-in-`C_2` form of the `Λ = 9` functional on the radial basis. -/
theorem l9Phi_eq (C2 p : ℝ) :
    phi9 ising3dDeltaSigma ising3dDualAlpha9 C2 p =
      l9T 0 p + l9T 1 p * C2 + l9T 2 p * C2 ^ 2 + l9T 3 p * C2 ^ 3 + l9T 4 p * C2 ^ 4 := by
  unfold phi9
  rw [l9Sum_fin15]
  rw [l9Basis_eq_0, l9Basis_eq_1, l9Basis_eq_2, l9Basis_eq_3, l9Basis_eq_4, l9Basis_eq_5,
    l9Basis_eq_6, l9Basis_eq_7, l9Basis_eq_8, l9Basis_eq_9, l9Basis_eq_10, l9Basis_eq_11,
    l9Basis_eq_12, l9Basis_eq_13, l9Basis_eq_14]
  simp only [l9T, ising3dDualAlpha9, l9PA_c0, l9PB_c0, l9PA_c1, l9PB_c1, l9PA_c2, l9PB_c2, l9PA_c3,
    l9PB_c3, l9PA_c4, l9PB_c4, l9BA_0, l9BB_0, l9BA_1, l9BB_1, l9BA_2, l9BB_2, l9BA_3, l9BB_3,
    l9BA_4, l9BB_4, l9BA_5, l9BB_5, l9BA_6, l9BB_6, l9BA_7, l9BB_7, l9BA_8, l9BB_8, l9BA_9, l9BB_9,
    l9BA_10, l9BB_10, l9BA_11, l9BB_11, l9BA_12, l9BB_12, l9BA_13, l9BB_13, l9BA_14, l9BB_14]
  ring

/-- `C_2^0` coefficient of `q0 Φ(D) + q2 ρ² Φ(D+2) + q4 ρ⁴ Φ(D+4) + q6 ρ⁶ Φ(D+6)`, with
`ρ(1/2)^{2m}` reduced in `ℚ(√2)`. -/
def l9W0 (D q0 q2 q4 q6 : ℝ) : ℝ :=
  (q0 * l9PA_c0 D + q2 * (17 * l9PA_c0 (D + 2) - 24 * l9PB_c0 (D + 2)) +
    q4 * (577 * l9PA_c0 (D + 4) - 816 * l9PB_c0 (D + 4)) +
    q6 * (19601 * l9PA_c0 (D + 6) - 27720 * l9PB_c0 (D + 6))) +
  (q0 * l9PB_c0 D + q2 * (17 * l9PB_c0 (D + 2) - 12 * l9PA_c0 (D + 2)) +
    q4 * (577 * l9PB_c0 (D + 4) - 408 * l9PA_c0 (D + 4)) +
    q6 * (19601 * l9PB_c0 (D + 6) - 13860 * l9PA_c0 (D + 6))) * Real.sqrt 2

/-- `C_2^1` coefficient of `q0 Φ(D) + q2 ρ² Φ(D+2) + q4 ρ⁴ Φ(D+4) + q6 ρ⁶ Φ(D+6)`, with
`ρ(1/2)^{2m}` reduced in `ℚ(√2)`. -/
def l9W1 (D q0 q2 q4 q6 : ℝ) : ℝ :=
  (q0 * l9PA_c1 D + q2 * (17 * l9PA_c1 (D + 2) - 24 * l9PB_c1 (D + 2)) +
    q4 * (577 * l9PA_c1 (D + 4) - 816 * l9PB_c1 (D + 4)) +
    q6 * (19601 * l9PA_c1 (D + 6) - 27720 * l9PB_c1 (D + 6))) +
  (q0 * l9PB_c1 D + q2 * (17 * l9PB_c1 (D + 2) - 12 * l9PA_c1 (D + 2)) +
    q4 * (577 * l9PB_c1 (D + 4) - 408 * l9PA_c1 (D + 4)) +
    q6 * (19601 * l9PB_c1 (D + 6) - 13860 * l9PA_c1 (D + 6))) * Real.sqrt 2

/-- `C_2^2` coefficient of `q0 Φ(D) + q2 ρ² Φ(D+2) + q4 ρ⁴ Φ(D+4) + q6 ρ⁶ Φ(D+6)`, with
`ρ(1/2)^{2m}` reduced in `ℚ(√2)`. -/
def l9W2 (D q0 q2 q4 q6 : ℝ) : ℝ :=
  (q0 * l9PA_c2 D + q2 * (17 * l9PA_c2 (D + 2) - 24 * l9PB_c2 (D + 2)) +
    q4 * (577 * l9PA_c2 (D + 4) - 816 * l9PB_c2 (D + 4)) +
    q6 * (19601 * l9PA_c2 (D + 6) - 27720 * l9PB_c2 (D + 6))) +
  (q0 * l9PB_c2 D + q2 * (17 * l9PB_c2 (D + 2) - 12 * l9PA_c2 (D + 2)) +
    q4 * (577 * l9PB_c2 (D + 4) - 408 * l9PA_c2 (D + 4)) +
    q6 * (19601 * l9PB_c2 (D + 6) - 13860 * l9PA_c2 (D + 6))) * Real.sqrt 2

/-- `C_2^3` coefficient of `q0 Φ(D) + q2 ρ² Φ(D+2) + q4 ρ⁴ Φ(D+4) + q6 ρ⁶ Φ(D+6)`, with
`ρ(1/2)^{2m}` reduced in `ℚ(√2)`. -/
def l9W3 (D q0 q2 q4 q6 : ℝ) : ℝ :=
  (q0 * l9PA_c3 D + q2 * (17 * l9PA_c3 (D + 2) - 24 * l9PB_c3 (D + 2)) +
    q4 * (577 * l9PA_c3 (D + 4) - 816 * l9PB_c3 (D + 4)) +
    q6 * (19601 * l9PA_c3 (D + 6) - 27720 * l9PB_c3 (D + 6))) +
  (q0 * l9PB_c3 D + q2 * (17 * l9PB_c3 (D + 2) - 12 * l9PA_c3 (D + 2)) +
    q4 * (577 * l9PB_c3 (D + 4) - 408 * l9PA_c3 (D + 4)) +
    q6 * (19601 * l9PB_c3 (D + 6) - 13860 * l9PA_c3 (D + 6))) * Real.sqrt 2

/-- `C_2^4` coefficient of `q0 Φ(D) + q2 ρ² Φ(D+2) + q4 ρ⁴ Φ(D+4) + q6 ρ⁶ Φ(D+6)`, with
`ρ(1/2)^{2m}` reduced in `ℚ(√2)`. -/
def l9W4 (D q0 q2 q4 q6 : ℝ) : ℝ :=
  (q0 * l9PA_c4 D + q2 * (17 * l9PA_c4 (D + 2) - 24 * l9PB_c4 (D + 2)) +
    q4 * (577 * l9PA_c4 (D + 4) - 816 * l9PB_c4 (D + 4)) +
    q6 * (19601 * l9PA_c4 (D + 6) - 27720 * l9PB_c4 (D + 6))) +
  (q0 * l9PB_c4 D + q2 * (17 * l9PB_c4 (D + 2) - 12 * l9PA_c4 (D + 2)) +
    q4 * (577 * l9PB_c4 (D + 4) - 408 * l9PA_c4 (D + 4)) +
    q6 * (19601 * l9PB_c4 (D + 6) - 13860 * l9PA_c4 (D + 6))) * Real.sqrt 2

private theorem l9_rho4 : (rhoCoord (1 / 2) ^ 2) ^ 2 = 577 - 408 * Real.sqrt 2 := by
  rw [rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 144 * hs2

private theorem l9_rho6 : (rhoCoord (1 / 2) ^ 2) ^ 3 = 19601 - 13860 * Real.sqrt 2 := by
  rw [rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (7344 - 1728 * Real.sqrt 2) * hs2

/-- The quartic `∑_k l9W_k · C2^k`. -/
private def l9WPoly (D q0 q2 q4 q6 C2 : ℝ) : ℝ :=
  l9W0 D q0 q2 q4 q6 + l9W1 D q0 q2 q4 q6 * C2 + l9W2 D q0 q2 q4 q6 * C2 ^ 2 +
    l9W3 D q0 q2 q4 q6 * C2 ^ 3 + l9W4 D q0 q2 q4 q6 * C2 ^ 4

/-- Exact quartic-in-`C_2` form of the weighted `(k = 0, 1, 2, 3)` radial functional. -/
private theorem l9Quad_eq (C2 D q0 q2 q4 q6 : ℝ) :
    q0 * phi9 ising3dDeltaSigma ising3dDualAlpha9 C2 D +
      q2 * rhoCoord (1 / 2) ^ 2 * phi9 ising3dDeltaSigma ising3dDualAlpha9 C2 (D + 2) +
      q4 * (rhoCoord (1 / 2) ^ 2) ^ 2 * phi9 ising3dDeltaSigma ising3dDualAlpha9 C2 (D + 4) +
      q6 * (rhoCoord (1 / 2) ^ 2) ^ 3 * phi9 ising3dDeltaSigma ising3dDualAlpha9 C2 (D + 6) =
    l9WPoly D q0 q2 q4 q6 C2 := by
  rw [l9_rho4, l9_rho6, rhoCoord_half_sq_eq]
  simp only [l9Phi_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold l9WPoly l9T l9W0 l9W1 l9W2 l9W3 l9W4
  linear_combination
    (-12 * q2 * (l9PB_c0 (D + 2) + l9PB_c1 (D + 2) * C2 + l9PB_c2 (D + 2) * C2 ^ 2 + l9PB_c3 (D + 2)
        * C2 ^ 3 + l9PB_c4 (D + 2) * C2 ^ 4) -
     408 * q4 * (l9PB_c0 (D + 4) + l9PB_c1 (D + 4) * C2 + l9PB_c2 (D + 4) * C2 ^ 2 + l9PB_c3 (D + 4)
         * C2 ^ 3 + l9PB_c4 (D + 4) * C2 ^ 4) -
     13860 * q6 * (l9PB_c0 (D + 6) + l9PB_c1 (D + 6) * C2 + l9PB_c2 (D + 6) * C2 ^ 2 + l9PB_c3
         (D + 6) * C2 ^ 3 + l9PB_c4 (D + 6) * C2 ^ 4)) * hs2

/-- Exact quartic-in-`C_2` form of the weighted `(k = 0, 1, 2)` radial functional. -/
private theorem l9Trip_eq (C2 D q0 q2 q4 : ℝ) :
    q0 * phi9 ising3dDeltaSigma ising3dDualAlpha9 C2 D +
      q2 * rhoCoord (1 / 2) ^ 2 * phi9 ising3dDeltaSigma ising3dDualAlpha9 C2 (D + 2) +
      q4 * (rhoCoord (1 / 2) ^ 2) ^ 2 * phi9 ising3dDeltaSigma ising3dDualAlpha9 C2 (D + 4) =
    l9WPoly D q0 q2 q4 0 C2 := by
  rw [← l9Quad_eq C2 D q0 q2 q4 0]
  ring

/-- Positive scalar denominator `Q(D) = 2 (D+1)(D+3)(D+5)(2D-1)(2D+1)(2D+3)` of `b_2, b_4, b_6`. -/
def l9Qsc (D : ℝ) : ℝ := 2 * (D + 1) * (D + 3) * (D + 5) * (2 * D - 1) * (2 * D + 1) * (2 * D + 3)

/-- `Q(D) · b_2(D, 0)`. -/
def l9Qsc2 (D : ℝ) : ℝ :=
  l9Qsc D + 2 * (D + 3) * (D + 5) * (2 * D + 1) * (2 * D + 3) * (D - 1) ^ 2

/-- `Q(D) · b_4(D, 0)`. -/
def l9Qsc4 (D : ℝ) : ℝ := l9Qsc D + (D + 5) * (2 * D + 3) * (D - 1) ^ 2 * (D + 2) * (7 * D + 3)

/-- `Q(D) · b_6(D)`. -/
def l9Qsc6 (D : ℝ) : ℝ :=
  D * (D + 2) * (35 * D ^ 4 + 210 * D ^ 3 + 252 * D ^ 2 - 2 * D - 15)

theorem l9Qsc_pos {D : ℝ} (hD : 1 / 2 < D) : 0 < l9Qsc D := by
  unfold l9Qsc
  have h1 : 0 < D + 1 := by linarith
  have h3 : 0 < D + 3 := by linarith
  have h5 : 0 < D + 5 := by linarith
  have h6 : 0 < 2 * D - 1 := by linarith
  have h7 : 0 < 2 * D + 1 := by linarith
  have h8 : 0 < 2 * D + 3 := by linarith
  positivity

theorem l9_b2_mul_Qsc {D : ℝ} (hD : 1 / 2 < D) : casimir3d_b2 D 0 * l9Qsc D = l9Qsc2 D := by
  rw [casimir3d_b2_scalar_exact hD]
  have h1 : D + 1 ≠ 0 := by linarith
  have h6 : 2 * D - 1 ≠ 0 := by linarith
  unfold l9Qsc2
  rw [add_mul, one_mul]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h1 h6)]
  unfold l9Qsc
  ring

/-- `b_4 · Q = Q + E` from the polynomial identity `N · Q = E · Den`. -/
private theorem l9_b4_mul {D : ℝ} {ℓ : ℕ}
    (hden : 2 * (D - (ℓ : ℝ)) * (2 * D - 1) * (2 * D + 1) * (D - (ℓ : ℝ) + 2) *
      (D + (ℓ : ℝ) + 1) * (D + (ℓ : ℝ) + 3) ≠ 0) (Q E : ℝ)
    (hQE : (D - 1) * (D + (ℓ : ℝ)) * (D - (ℓ : ℝ) - 1) * (7 * D ^ 3 + 31 * D ^ 2 -
      7 * D * (ℓ : ℝ) ^ 2 - 7 * D * (ℓ : ℝ) + 40 * D - 2 * (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 12) * Q =
      E * (2 * (D - (ℓ : ℝ)) * (2 * D - 1) * (2 * D + 1) * (D - (ℓ : ℝ) + 2) *
        (D + (ℓ : ℝ) + 1) * (D + (ℓ : ℝ) + 3))) :
    casimir3d9_b4 D ℓ * Q = Q + E := by
  unfold casimir3d9_b4
  rw [add_mul, one_mul]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff hden]
  exact hQE

private theorem l9_den_ne {D : ℝ} {ℓ : ℕ} (hD : (ℓ : ℝ) < D) (hD1 : 1 / 2 < D) :
    2 * (D - (ℓ : ℝ)) * (2 * D - 1) * (2 * D + 1) * (D - (ℓ : ℝ) + 2) *
      (D + (ℓ : ℝ) + 1) * (D + (ℓ : ℝ) + 3) ≠ 0 := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have a1 : 0 < D - ℓ := by linarith
  have a2 : 0 < 2 * D - 1 := by linarith
  have a3 : 0 < 2 * D + 1 := by linarith
  have a4 : 0 < D - ℓ + 2 := by linarith
  have a5 : 0 < D + ℓ + 1 := by linarith
  have a6 : 0 < D + ℓ + 3 := by linarith
  positivity

theorem l9_b4_mul_Qsc {D : ℝ} (hD : 1 / 2 < D) : casimir3d9_b4 D 0 * l9Qsc D = l9Qsc4 D := by
  unfold l9Qsc4
  refine l9_b4_mul (l9_den_ne (by push_cast; linarith) hD) _ _ ?_
  unfold l9Qsc
  push_cast
  ring

theorem l9_b6_mul_Qsc {D : ℝ} (hD : 1 / 2 < D) : casimir3d9_b6 D * l9Qsc D = l9Qsc6 D := by
  have hden : 2 * (D + 1) * (D + 3) * (D + 5) * (2 * D - 1) * (2 * D + 1) * (2 * D + 3) ≠ 0 := by
    have a1 : 0 < D + 1 := by linarith
    have a2 : 0 < D + 3 := by linarith
    have a3 : 0 < D + 5 := by linarith
    have a4 : 0 < 2 * D - 1 := by linarith
    have a5 : 0 < 2 * D + 1 := by linarith
    have a6 : 0 < 2 * D + 3 := by linarith
    positivity
  unfold casimir3d9_b6
  rw [div_mul_eq_mul_div, div_eq_iff hden]
  unfold l9Qsc6 l9Qsc
  ring

/-- Positive spin denominator `Q(D, ℓ) = 2 (D+ℓ+1)(D+ℓ+3)(2D-1)(2D+1)(D-ℓ)(D-ℓ+2)`. -/
def l9Qsp (D l : ℝ) : ℝ :=
  2 * (D + l + 1) * (D + l + 3) * (2 * D - 1) * (2 * D + 1) * (D - l) * (D - l + 2)

/-- `Q(D, ℓ) · b_2(D, ℓ)`. -/
def l9Qsp2 (D l : ℝ) : ℝ :=
  l9Qsp D l + 2 * (D + l + 3) * (2 * D + 1) * (D - l + 2) * (D - l - 1) * (D - 1) * (D + l)

/-- `Q(D, ℓ) · b_4(D, ℓ)`. -/
def l9Qsp4 (D l : ℝ) : ℝ :=
  l9Qsp D l + (D - 1) * (D + l) * (D - l - 1) *
    (7 * D ^ 3 + 31 * D ^ 2 - 7 * D * l ^ 2 - 7 * D * l + 40 * D - 2 * l ^ 2 - 2 * l + 12)

theorem l9Qsp_pos {D : ℝ} {ℓ : ℕ} (hD : (ℓ : ℝ) + 1 ≤ D) : 0 < l9Qsp D ℓ := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  unfold l9Qsp
  have h1 : 0 < D + ℓ + 1 := by linarith
  have h3 : 0 < D + ℓ + 3 := by linarith
  have h6 : 0 < 2 * D - 1 := by linarith
  have h7 : 0 < 2 * D + 1 := by linarith
  have h8 : 0 < D - ℓ := by linarith
  have h9 : 0 < D - ℓ + 2 := by linarith
  positivity

theorem l9_b2_mul_Qsp {D : ℝ} {ℓ : ℕ} (hD : (ℓ : ℝ) + 1 ≤ D) :
    casimir3d_b2 D ℓ * l9Qsp D ℓ = l9Qsp2 D ℓ := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have h1 : D + ℓ + 1 ≠ 0 := by linarith
  have h6 : 2 * D - 1 ≠ 0 := by linarith
  have h8 : D - ℓ ≠ 0 := by linarith
  rw [casimir3d_b2_closed_form D ℓ h6 h1 h8]
  unfold l9Qsp2
  rw [add_mul, one_mul]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero h1 h6) h8)]
  unfold l9Qsp
  ring

theorem l9_b4_mul_Qsp {D : ℝ} {ℓ : ℕ} (hD : (ℓ : ℝ) + 1 ≤ D) :
    casimir3d9_b4 D ℓ * l9Qsp D ℓ = l9Qsp4 D ℓ := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  unfold l9Qsp4
  refine l9_b4_mul (l9_den_ne (by linarith) (by linarith)) _ _ ?_
  unfold l9Qsp
  ring

/-- `b_4(Δ, ℓ) ≥ 1` on the spin unitarity region `Δ ≥ ℓ + 1`. -/
theorem casimir3d9_b4_ge_one {D : ℝ} {ℓ : ℕ} (hD : (ℓ : ℝ) + 1 ≤ D) : 1 ≤ casimir3d9_b4 D ℓ := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  set u : ℝ := D - ℓ - 1 with hu_def
  have hu : 0 ≤ u := by linarith
  have hDu : D = ℓ + 1 + u := by linarith
  have hN : 0 ≤ 7 * D ^ 3 + 31 * D ^ 2 - 7 * D * (ℓ : ℝ) ^ 2 - 7 * D * (ℓ : ℝ) + 40 * D -
      2 * (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 12 := by
    have e : 7 * D ^ 3 + 31 * D ^ 2 - 7 * D * (ℓ : ℝ) ^ 2 - 7 * D * (ℓ : ℝ) + 40 * D -
        2 * (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 12 =
        7 * u ^ 3 + 21 * u ^ 2 * ℓ + 52 * u ^ 2 + 14 * u * ℓ ^ 2 + 97 * u * ℓ + 123 * u +
          36 * ℓ ^ 2 + 114 * ℓ + 90 := by
      rw [hDu]; ring
    rw [e]; positivity
  have h1 : 0 ≤ D - 1 := by linarith
  have h2 : 0 ≤ D + ℓ := by linarith
  have h3 : 0 ≤ D - ℓ - 1 := by linarith
  have hden : 0 < 2 * (D - ℓ) * (2 * D - 1) * (2 * D + 1) * (D - ℓ + 2) * (D + ℓ + 1) *
      (D + ℓ + 3) := by
    have a1 : 0 < D - ℓ := by linarith
    have a2 : 0 < 2 * D - 1 := by linarith
    have a3 : 0 < 2 * D + 1 := by linarith
    have a4 : 0 < D - ℓ + 2 := by linarith
    have a5 : 0 < D + ℓ + 1 := by linarith
    have a6 : 0 < D + ℓ + 3 := by linarith
    positivity
  unfold casimir3d9_b4
  have := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) hN) hden.le
  linarith

/-- **Identity positivity** of `ising3dDualAlpha9` at `Δ_σ = 51815 / 100000`. -/
theorem ising3dDualAlpha9_identity_pos :
    0 < ∑ j : Fin 15, ising3dDualAlpha9 j * identity3dCrossingVec9 ising3dDeltaSigma j := by
  have hid_eq : identity3dCrossingVec9 ising3dDeltaSigma =
      radialBasisVec3D9 ising3dDeltaSigma 0 0 := by
    unfold identity3dCrossingVec9 radialBasisVec3D9
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff9]
  rw [hid_eq]
  change 0 < phi9 ising3dDeltaSigma ising3dDualAlpha9 0 0
  rw [l9Phi_eq]
  simp only [l9T, l9PA_c0, l9PB_c0]
  norm_num

/-- The five quartic Bernstein coefficients of `c0 + c1 y + … + c4 y⁴` on `[L, U]`. -/
private def l9Bern0 (c0 c1 c2 c3 c4 L _U : ℝ) : ℝ := bern4E0 c0 c1 c2 c3 c4 L

private def l9Bern1 (c0 c1 c2 c3 c4 L U : ℝ) : ℝ :=
  4 * bern4E0 c0 c1 c2 c3 c4 L + bern4E1 c1 c2 c3 c4 L * (U - L)

private def l9Bern2 (c0 c1 c2 c3 c4 L U : ℝ) : ℝ :=
  6 * bern4E0 c0 c1 c2 c3 c4 L + 3 * bern4E1 c1 c2 c3 c4 L * (U - L) +
    bern4E2 c2 c3 c4 L * (U - L) ^ 2

private def l9Bern3 (c0 c1 c2 c3 c4 L U : ℝ) : ℝ :=
  4 * bern4E0 c0 c1 c2 c3 c4 L + 3 * bern4E1 c1 c2 c3 c4 L * (U - L) +
    2 * bern4E2 c2 c3 c4 L * (U - L) ^ 2 + bern4E3 c3 c4 L * (U - L) ^ 3

private def l9Bern4 (c0 c1 c2 c3 c4 L U : ℝ) : ℝ :=
  bern4E0 c0 c1 c2 c3 c4 L + bern4E1 c1 c2 c3 c4 L * (U - L) +
    bern4E2 c2 c3 c4 L * (U - L) ^ 2 + bern4E3 c3 c4 L * (U - L) ^ 3 + c4 * (U - L) ^ 4

private def l9ScQuadVal (s : ℝ) : ℝ :=
  l9WPoly ((29 : ℝ) / 20 + s) (l9Qsc ((29 : ℝ) / 20 + s)) (l9Qsc2 ((29 : ℝ) / 20 + s))
    (l9Qsc4 ((29 : ℝ) / 20 + s)) (l9Qsc6 ((29 : ℝ) / 20 + s))
    (((29 : ℝ) / 20 + s) * ((29 : ℝ) / 20 + s - 3))

private def l9ScQuadExact (s : ℝ) : ℝ :=
  ((-255533487620174119868338177558421834605527042684400495967293461929 : ℝ)
    / 80000000000000000000000000000000000000000000000000000
    + (22586182739651961098981075656787356211315112707232820359819999031 : ℝ)
    / 10000000000000000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-497820638835431276204955225674834252691492582831084299188556500793 : ℝ)
    / 42000000000000000000000000000000000000000000000000000
    + (176006174995341481475667077642965854374512819125669873080458282283 : ℝ)
    / 21000000000000000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-16188660195433464809341356951821743786566440671408490601064698587 : ℝ)
    / 840000000000000000000000000000000000000000000000000
    + (2146333397291373178971201876282531279164352273820657807521320227 : ℝ)
    / 157500000000000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-192060076519221062995378510816387190202085653697417433457491911 : ℝ)
    / 10500000000000000000000000000000000000000000000000
    + (407420951497450584022767028006592083383733280213792827813716871 : ℝ)
    / 31500000000000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-71878917081873247233181288735491235744179997660521584307938141 : ℝ)
    / 6300000000000000000000000000000000000000000000000
    + (6353258821928756373387810660480213106702213164502274014353749 : ℝ)
    / 787500000000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-11784959803990427698584030636749811434569652060430651406207657 : ℝ)
    / 2362500000000000000000000000000000000000000000000
    + (12499837793464844630680039584225234567108943088054142437845151 : ℝ)
    / 3543750000000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-124812645166761365583378477508922849026336906281627100059107 : ℝ)
    / 78750000000000000000000000000000000000000000000
    + (1034248474908757330344757675323077856592843155036560150617 : ℝ)
    / 922851562500000000000000000000000000000000000 * Real.sqrt 2) * s ^ 6 + (
    (-366060639816069433121982145387576094382976909064660003 : ℝ)
    / 984375000000000000000000000000000000000000
    + (18636765255277370500029972621133204660458564821869767809 : ℝ)
    / 70875000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-19048642171736652863858314902746244660118811364131 : ℝ)
    / 295312500000000000000000000000000000000
    + (10102067609699529689352544195435818240479569541629 : ℝ)
    / 221484375000000000000000000000000000000 * Real.sqrt 2) * s ^ 8 + (
    (-10095919236828776448086331306875965805520653 : ℝ) / 1230468750000000000000000000000000
    + (73428605778579317054262432719287204377307537 : ℝ) / 12656250000000000000000000000000000
    * Real.sqrt 2) * s ^ 9 + ((-745939831849266218036590970696010556481 : ℝ)
    / 984375000000000000000000000000 + (197797153639811040690490498510054118077 : ℝ)
    / 369140625000000000000000000000 * Real.sqrt 2) * s ^ 10 + (
    (-1867796912059092353714247393001433 : ℝ) / 36914062500000000000000000
    + (31697575525660703202968716306842283 : ℝ) / 885937500000000000000000000 * Real.sqrt
    2) * s ^ 11 + ((-6019230881726101528003929133 : ℝ) / 2460937500000000000000
    + (3192183911514289003687431047 : ℝ) / 1845703125000000000000 * Real.sqrt 2) * s ^ 12 + (
    (-734560103391212490137 : ℝ) / 8789062500000000 + (18698897712762373255493 : ℝ)
    / 316406250000000000 * Real.sqrt 2) * s ^ 13 + ((-37785331640960687 : ℝ) / 21093750000000
    + (35067832996793239 : ℝ) / 27685546875000 * Real.sqrt 2) * s ^ 14 + (
    (-10713502327 : ℝ) / 615234375 + (545455459681 : ℝ) / 44296875000 * Real.sqrt 2) * s ^ 15

private theorem l9ScQuad_eq (s : ℝ) : l9ScQuadVal s = l9ScQuadExact s := by
  simp only [l9ScQuadVal, l9ScQuadExact, l9WPoly, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1,
    l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Qsc, l9Qsc2, l9Qsc4,
    l9Qsc6]
  ring

private def l9ScQuadLow (s : ℝ) : ℝ :=
  (6124117620441498699700517148721170876371975013162330047545806347 : ℝ)
    / 1000000000000000000000000000000000000000000000000000000000000000
    + (32156385656985888950816899754150413065340291032742242262311248649071 : ℝ)
    / 2100000000000000000000000000000000000000000000000000000000000000 * s
    + (439112090685014351621045653764225465332814339359061635762956901933 : ℝ)
    / 5250000000000000000000000000000000000000000000000000000000000 * s ^ 2
    + (62708015415752653682362428660881028498098012109545742465416441603 : ℝ)
    / 350000000000000000000000000000000000000000000000000000000000 * s ^ 3
    + (15598434012100495648775638028450360209456867372331282826165482513 : ℝ)
    / 78750000000000000000000000000000000000000000000000000000000 * s ^ 4
    + (4766193740918183775788167394241616946064407336212765575579339643 : ℝ)
    / 39375000000000000000000000000000000000000000000000000000000 * s ^ 5
    + (1150948950397549803965512004640588102948103545312573038907743 : ℝ)
    / 30761718750000000000000000000000000000000000000000000000 * s ^ 6
    + (3865408446417034043480029230452901859395282953379021324911 : ℝ)
    / 2362500000000000000000000000000000000000000000000000000 * s ^ 7
    - (20239557566686696506386984316217489038147565129903309 : ℝ)
    / 7382812500000000000000000000000000000000000000000 * s ^ 8
    - (2464858758013328155570447677114345152319041864039 : ℝ)
    / 2953125000000000000000000000000000000000000000 * s ^ 9
    - (72843968326130244524186900544789674874213 : ℝ) / 1367187500000000000000000000000000000000
    * s ^ 10 + (170146872577060530222399232700524152119 : ℝ) / 9843750000000000000000000000000000000
    * s ^ 11 + (220664941578901985769240720296713 : ℝ) / 61523437500000000000000000000000 * s ^ 12
    + (2367489142375000478990019947 : ℝ) / 10546875000000000000000000000 * s ^ 13
    + (748801096655357241983 : ℝ) / 131835937500000000000000 * s ^ 14 + (611373521097126799 : ℝ)
    / 1476562500000000000000 * s ^ 15

private theorem l9ScQuad_low_le {s : ℝ} (hs : 0 ≤ s) : l9ScQuadLow s ≤ l9ScQuadExact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9ScQuadExact s - l9ScQuadLow s =
      (22586182739651961098981075656787356211315112707232820359819999031 : ℝ)
      / 10000000000000000000000000000000000000000000000000000 * l9GapLo
      + (176006174995341481475667077642965854374512819125669873080458282283 : ℝ)
      / 21000000000000000000000000000000000000000000000000000 * l9GapLo * s
      + (2146333397291373178971201876282531279164352273820657807521320227 : ℝ)
      / 157500000000000000000000000000000000000000000000000 * l9GapLo * s ^ 2
      + (407420951497450584022767028006592083383733280213792827813716871 : ℝ)
      / 31500000000000000000000000000000000000000000000000 * l9GapLo * s ^ 3
      + (6353258821928756373387810660480213106702213164502274014353749 : ℝ)
      / 787500000000000000000000000000000000000000000000 * l9GapLo * s ^ 4
      + (12499837793464844630680039584225234567108943088054142437845151 : ℝ)
      / 3543750000000000000000000000000000000000000000000 * l9GapLo * s ^ 5
      + (1034248474908757330344757675323077856592843155036560150617 : ℝ)
      / 922851562500000000000000000000000000000000000 * l9GapLo * s ^ 6
      + (18636765255277370500029972621133204660458564821869767809 : ℝ)
      / 70875000000000000000000000000000000000000000 * l9GapLo * s ^ 7
      + (10102067609699529689352544195435818240479569541629 : ℝ)
      / 221484375000000000000000000000000000000 * l9GapLo * s ^ 8
      + (73428605778579317054262432719287204377307537 : ℝ) / 12656250000000000000000000000000000
      * l9GapLo * s ^ 9 + (197797153639811040690490498510054118077 : ℝ)
      / 369140625000000000000000000000 * l9GapLo * s ^ 10
      + (31697575525660703202968716306842283 : ℝ) / 885937500000000000000000000 * l9GapLo * s ^ 11
      + (3192183911514289003687431047 : ℝ) / 1845703125000000000000 * l9GapLo * s ^ 12
      + (18698897712762373255493 : ℝ) / 316406250000000000 * l9GapLo * s ^ 13
      + (35067832996793239 : ℝ) / 27685546875000 * l9GapLo * s ^ 14 + (545455459681 : ℝ)
      / 44296875000 * l9GapLo * s ^ 15 := by
    unfold l9ScQuadExact l9ScQuadLow l9GapLo
    ring
  have hrem : 0 ≤
      (22586182739651961098981075656787356211315112707232820359819999031 : ℝ)
      / 10000000000000000000000000000000000000000000000000000 * l9GapLo
      + (176006174995341481475667077642965854374512819125669873080458282283 : ℝ)
      / 21000000000000000000000000000000000000000000000000000 * l9GapLo * s
      + (2146333397291373178971201876282531279164352273820657807521320227 : ℝ)
      / 157500000000000000000000000000000000000000000000000 * l9GapLo * s ^ 2
      + (407420951497450584022767028006592083383733280213792827813716871 : ℝ)
      / 31500000000000000000000000000000000000000000000000 * l9GapLo * s ^ 3
      + (6353258821928756373387810660480213106702213164502274014353749 : ℝ)
      / 787500000000000000000000000000000000000000000000 * l9GapLo * s ^ 4
      + (12499837793464844630680039584225234567108943088054142437845151 : ℝ)
      / 3543750000000000000000000000000000000000000000000 * l9GapLo * s ^ 5
      + (1034248474908757330344757675323077856592843155036560150617 : ℝ)
      / 922851562500000000000000000000000000000000000 * l9GapLo * s ^ 6
      + (18636765255277370500029972621133204660458564821869767809 : ℝ)
      / 70875000000000000000000000000000000000000000 * l9GapLo * s ^ 7
      + (10102067609699529689352544195435818240479569541629 : ℝ)
      / 221484375000000000000000000000000000000 * l9GapLo * s ^ 8
      + (73428605778579317054262432719287204377307537 : ℝ) / 12656250000000000000000000000000000
      * l9GapLo * s ^ 9 + (197797153639811040690490498510054118077 : ℝ)
      / 369140625000000000000000000000 * l9GapLo * s ^ 10
      + (31697575525660703202968716306842283 : ℝ) / 885937500000000000000000000 * l9GapLo * s ^ 11
      + (3192183911514289003687431047 : ℝ) / 1845703125000000000000 * l9GapLo * s ^ 12
      + (18698897712762373255493 : ℝ) / 316406250000000000 * l9GapLo * s ^ 13
      + (35067832996793239 : ℝ) / 27685546875000 * l9GapLo * s ^ 14 + (545455459681 : ℝ)
      / 44296875000 * l9GapLo * s ^ 15 := by
    positivity
  linarith

private theorem l9ScQuad_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (4 : ℝ)) : 0 ≤ l9ScQuadLow s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1073741824 : ℝ) * l9ScQuadLow s =
      (6124117620441498699700517148721170876371975013162330047545806347 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 15
      + (257636904665974926024616330613572738287933762687767164891485374992429 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 14
      + (3074950230073739321389148356236506085311538726814641552898558631345793 : ℝ)
      / 1400000000000000000000000000000000000000000000000000000000000000 * s ^ 2
      * ((4 : ℝ) - s) ^ 13
      + (28929911935268563399601234541443290837406411617113098396815860937041601 : ℝ)
      / 840000000000000000000000000000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 12
      + (3968915115168503355969635088862672407816328139683959050998819262363591909 : ℝ)
      / 12600000000000000000000000000000000000000000000000000000000000000 * s ^ 4
      * ((4 : ℝ) - s) ^ 11
      + (13178172114776283700807930571974227339036815895831920425860433298466538567 : ℝ)
      / 7000000000000000000000000000000000000000000000000000000000000000 * s ^ 5
      * ((4 : ℝ) - s) ^ 10
      + (10897347149593423790935308481740781748578161733514198139157165540143879141 : ℝ)
      / 1400000000000000000000000000000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s) ^ 9
      + (866861803313811912756851152348496231433981120745927360753443230244257937857 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * s ^ 7
      * ((4 : ℝ) - s) ^ 8
      + (368532232251772308906754753254987215067427087771826126545899494993483248261 : ℝ)
      / 7560000000000000000000000000000000000000000000000000000000000000 * s ^ 8 * ((4 : ℝ) - s) ^ 7
      + (2822880310996476893038820180002095668622811746598146025384185170812853087519 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * s ^ 9
      * ((4 : ℝ) - s) ^ 6
      + (15357819635770719768426030905304033009330160204676399109046731729518397654869 : ℝ)
      / 189000000000000000000000000000000000000000000000000000000000000000 * s ^ 10
      * ((4 : ℝ) - s) ^ 5
      + (2300750969839286091000838025436258817415881540510432436188985994418684395271 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * s ^ 11
      * ((4 : ℝ) - s) ^ 4
      + (1121530254898701728325096364550840395552023002545459303021551374077512672421 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * s ^ 12
      * ((4 : ℝ) - s) ^ 3
      + (7155166577603208028830160957834836460993963201583083677356632477893578783 : ℝ)
      / 840000000000000000000000000000000000000000000000000000000000000 * s ^ 13 * ((4 : ℝ) - s) ^ 2
      + (5036812041764394714918390727274516641939604985170192608898787580322355013 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * s ^ 14 * ((4 : ℝ) - s)
      + (62955686149791412021921866130865734474616704046299770649169669827920387 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000 * s ^ 15 := by
    unfold l9ScQuadLow
    ring
  have hprod : 0 ≤ (1073741824 : ℝ) * l9ScQuadLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScQuad_iv1 {s : ℝ} (hl : (4 : ℝ) ≤ s)
    (hh : s ≤ (9 : ℝ) / 2) : 0 ≤ l9ScQuadLow s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have hz : 0 ≤ (9 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 32768 * l9ScQuadLow s =
      (62955686149791412021921866130865734474616704046299770649169669827920387 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000 * ((9 : ℝ) / 2 - s) ^ 15
      + (958095687661479246922228355278948587661502069033805542161887975378390763 : ℝ)
      / 1050000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ))
      * ((9 : ℝ) / 2 - s) ^ 14
      + (25780899696600020857804758643956874790443169892411644641008214112374926661 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2
      * ((9 : ℝ) / 2 - s) ^ 13
      + (480230674352905631515238762327221957394376632090896367636259629570362368131 : ℝ)
      / 18900000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3
      * ((9 : ℝ) / 2 - s) ^ 12
      + (546815601724799304425371130965375224919108441665216093462780841275949131887 : ℝ)
      / 7560000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4
      * ((9 : ℝ) / 2 - s) ^ 11
      + (442569213016411160290643509752933674563692053744109155957986653144963867041 : ℝ)
      / 2953125000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5
      * ((9 : ℝ) / 2 - s) ^ 10
      + (8817337591031817426078997461753862601113187497879922593956926007298767201221 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6
      * ((9 : ℝ) / 2 - s) ^ 9
      + (5243279799684788165745110935007592420837811349718841145867830798593713677729 : ℝ)
      / 18900000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7
      * ((9 : ℝ) / 2 - s) ^ 8
      + (9595173705627508455756739510930547505581124366167978484720801084025952383289 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 8
      * ((9 : ℝ) / 2 - s) ^ 7
      + (37464131246939870831349805419693482414353423143915788196749727234254656787 : ℝ)
      / 210000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 9
      * ((9 : ℝ) / 2 - s) ^ 6
      + (667298879870241760948546568366119670625846719825883053362315397499293577697 : ℝ)
      / 7000000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 10
      * ((9 : ℝ) / 2 - s) ^ 5
      + (239028022437673064136074752390111125429895329153425978202192770154843242263 : ℝ)
      / 6300000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 11
      * ((9 : ℝ) / 2 - s) ^ 4
      + (45590827451075384559651157427495934726267699850081394548949988029242131401 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 12
      * ((9 : ℝ) / 2 - s) ^ 3
      + (367486053237731643830566399364871575006437592179626365376092337665331897 : ℝ)
      / 175000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 13
      * ((9 : ℝ) / 2 - s) ^ 2
      + (5869931770602651119277456273992340511045337851023534311820462640225369 : ℝ)
      / 24000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 14
      * ((9 : ℝ) / 2 - s)
      + (6436539299457467590227148337234440565927498399647121585088014882717071 : ℝ)
      / 500000000000000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 15 := by
    unfold l9ScQuadLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 32768 * l9ScQuadLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScQuad_iv2 {s : ℝ} (hl : (9 : ℝ) / 2 ≤ s)
    (hh : s ≤ (37 : ℝ) / 8) : 0 ≤ l9ScQuadLow s := by
  have hy : 0 ≤ s - (9 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (37 : ℝ) / 8 - s := by linarith
  have key : (1 : ℝ) / 35184372088832 * l9ScQuadLow s =
      (6436539299457467590227148337234440565927498399647121585088014882717071 : ℝ)
      / 500000000000000000000000000000000000000000000000000000000000000 * ((37 : ℝ) / 8 - s) ^ 15
      + (86508048537221161027701388700258227631468281938530516972481954687780433 : ℝ)
      / 480000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2)
      * ((37 : ℝ) / 8 - s) ^ 14
      + (19709673160215060901323343766092540254637613312372942100104069231279652707 : ℝ)
      / 16800000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 2
      * ((37 : ℝ) / 8 - s) ^ 13
      + (105481456645367553682059605384354761391309347703566956235002623358919272087 : ℝ)
      / 22400000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 3
      * ((37 : ℝ) / 8 - s) ^ 12
      + (328330492751560175351579157881139205391982351018754858907784457380381479257 : ℝ)
      / 25200000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 4
      * ((37 : ℝ) / 8 - s) ^ 11
      + (106088143109554797197747570269248599665262763964915763517597949949227050030547 : ℝ)
      / 4032000000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 5
      * ((37 : ℝ) / 8 - s) ^ 10
      + (6458665172627653898998894415075610138438566702527884771480440831644896751657 : ℝ)
      / 161280000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 6
      * ((37 : ℝ) / 8 - s) ^ 9
      + (452412798523155142331519199279455586303910034521923278451200727582101033777299 : ℝ)
      / 9676800000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 7
      * ((37 : ℝ) / 8 - s) ^ 8
      + (17009518949287360641557817101497436152401210399160218709608577430265215322067 : ℝ)
      / 403200000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 8
      * ((37 : ℝ) / 8 - s) ^ 7
      + (23709545791309085751893490107272099636306355148788020557780396248501885755793 : ℝ)
      / 806400000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 9
      * ((37 : ℝ) / 8 - s) ^ 6
      + (47434098762866175549470179089342134834968153222413011711459558710174437292159 : ℝ)
      / 3024000000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 10
      * ((37 : ℝ) / 8 - s) ^ 5
      + (2027371830081474599213259524670699121423217252541617398221724696291447634503 : ℝ)
      / 322560000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 11
      * ((37 : ℝ) / 8 - s) ^ 4
      + (245837132649987497220084452425922724976647040466186876882630939610868784011 : ℝ)
      / 134400000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 12
      * ((37 : ℝ) / 8 - s) ^ 3
      + (16332847414680911426889634246125470941878035006891409207191083912866644239 : ℝ)
      / 44800000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 13
      * ((37 : ℝ) / 8 - s) ^ 2
      + (3982108165964732731660316654824661533840391156667859643824221081826196991 : ℝ)
      / 89600000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 14
      * ((37 : ℝ) / 8 - s)
      + (638640825390032248801603568277742261108791069192949154425250365203407547 : ℝ)
      / 256000000000000000000000000000000000000000000000000000000000000000 * (s - (9 : ℝ) / 2) ^ 15
          := by
    unfold l9ScQuadLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 35184372088832 * l9ScQuadLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScQuad_iv3 {s : ℝ} (hl : (37 : ℝ) / 8 ≤ s)
    (hh : s ≤ (75 : ℝ) / 16) : 0 ≤ l9ScQuadLow s := by
  have hy : 0 ≤ s - (37 : ℝ) / 8 := by linarith
  have hz : 0 ≤ (75 : ℝ) / 16 - s := by linarith
  have key : (1 : ℝ) / 1152921504606846976 * l9ScQuadLow s =
      (638640825390032248801603568277742261108791069192949154425250365203407547 : ℝ)
      / 256000000000000000000000000000000000000000000000000000000000000000
      * ((75 : ℝ) / 16 - s) ^ 15
      + (24305939335713100747859758182199116314492272732484358153493888680509887497 : ℝ)
      / 716800000000000000000000000000000000000000000000000000000000000000 * (s - (37 : ℝ) / 8)
      * ((75 : ℝ) / 16 - s) ^ 14
      + (61318083885276971532141079357982728259353830055440516959933152544048048821 : ℝ)
      / 286720000000000000000000000000000000000000000000000000000000000000 * (s - (37 : ℝ) / 8) ^ 2
      * ((75 : ℝ) / 16 - s) ^ 13
      + (7136639731489533772466769263775952893631592952137736944245005326768583910627 : ℝ)
      / 8601600000000000000000000000000000000000000000000000000000000000000 * (s - (37 : ℝ) / 8) ^ 3
      * ((75 : ℝ) / 16 - s) ^ 12
      + (114198817461743713649657148112191733209309322115620147525480611434098326852907 : ℝ)
      / 51609600000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 4 * ((75 : ℝ) / 16 - s) ^ 11
      + (6647735632033782146189150825002284425555277789239063202615282593522270665559573 : ℝ)
      / 1548288000000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 5 * ((75 : ℝ) / 16 - s) ^ 10
      + (61498206537583599685400029688157431134313531655102727408708788814801027788887 : ℝ)
      / 9830400000000000000000000000000000000000000000000000000000000000000 * (s - (37 : ℝ) / 8) ^ 6
      * ((75 : ℝ) / 16 - s) ^ 9
      + (574867537894801488706383100317238971694991324550685065903568134754340836881023 : ℝ)
      / 82575360000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 7 * ((75 : ℝ) / 16 - s) ^ 8
      + (115305119467953510403559794983184711609390608110745350729831725476632513393939 : ℝ)
      / 19353600000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 8 * ((75 : ℝ) / 16 - s) ^ 7
      + (404106889427810758843330918092001323034724880000344799985867826327925922658213 : ℝ)
      / 103219200000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 9 * ((75 : ℝ) / 16 - s) ^ 6
      + (144205158796648556679842250871141232480449020027946925504737928750752958319893 : ℝ)
      / 73728000000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 10 * ((75 : ℝ) / 16 - s) ^ 5
      + (150320743507201623954101041791189170522971049661076633874138528517123956596841 : ℝ)
      / 206438400000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 11 * ((75 : ℝ) / 16 - s) ^ 4
      + (134307542515470739352788954608716589850841331692528074411281136541339770201 : ℝ)
      / 688128000000000000000000000000000000000000000000000000000000000000 * (s - (37 : ℝ) / 8) ^ 12
      * ((75 : ℝ) / 16 - s) ^ 3
      + (610882070578953679960652547319313327125578216547304891425160706894052413689 : ℝ)
      / 17203200000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 13 * ((75 : ℝ) / 16 - s) ^ 2
      + (269891333472604724043206834394956131500274668020094868108758883704317097341 : ℝ)
      / 68812800000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 14 * ((75 : ℝ) / 16 - s)
      + (6526386776304424451669832401736060478595026514484613110360943638215980121 : ℝ)
      / 32768000000000000000000000000000000000000000000000000000000000000000
      * (s - (37 : ℝ) / 8) ^ 15 := by
    unfold l9ScQuadLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 1152921504606846976 * l9ScQuadLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScQuad_iv4 {s : ℝ} (hl : (75 : ℝ) / 16 ≤ s)
    (hh : s ≤ (19 : ℝ) / 4) : 0 ≤ l9ScQuadLow s := by
  have hy : 0 ≤ s - (75 : ℝ) / 16 := by linarith
  have hz : 0 ≤ (19 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 1152921504606846976 * l9ScQuadLow s =
      (6526386776304424451669832401736060478595026514484613110360943638215980121 : ℝ)
      / 32768000000000000000000000000000000000000000000000000000000000000000
      * ((19 : ℝ) / 4 - s) ^ 15
      + (70635516717287008205996303457207839325606001196217878921990282751644825141 : ℝ)
      / 34406400000000000000000000000000000000000000000000000000000000000000 * (s - (75 : ℝ) / 16)
      * ((19 : ℝ) / 4 - s) ^ 14
      + (21428136059446160433520366818322898953847851580066400733124879092060846531 : ℝ)
      / 2293760000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 2 * ((19 : ℝ) / 4 - s) ^ 13
      + (437059055676752434366470154860835367064101217268187972774854841249750654089 : ℝ)
      / 17203200000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 3 * ((19 : ℝ) / 4 - s) ^ 12
      + (10656829752018378299404380317270088939525692585402130891381381059308822438913 : ℝ)
      / 206438400000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 4 * ((19 : ℝ) / 4 - s) ^ 11
      + (4556201137042185832445484031951298841641028938906299933192905867500404391333 : ℝ)
      / 43008000000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 5 * ((19 : ℝ) / 4 - s) ^ 10
      + (25097216370886355596239616020537123122361014183910774333036162543510541751911 : ℝ)
      / 103219200000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 6 * ((19 : ℝ) / 4 - s) ^ 9
      + (15562471515996242171042662861394304208917631127383533283395189057464588899279 : ℝ)
      / 30965760000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 7 * ((19 : ℝ) / 4 - s) ^ 8
      + (990050689129449831852231982074577163085765898894316058104194638784612248376561 : ℝ)
      / 1238630400000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 8 * ((19 : ℝ) / 4 - s) ^ 7
      + (290291928054902706713052083762629076311061688468510936493671907705624441006519 : ℝ)
      / 309657600000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 9 * ((19 : ℝ) / 4 - s) ^ 6
      + (9726370553957494199763148288115612550132313500964184451666746102401441228931 : ℝ)
      / 12096000000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 10 * ((19 : ℝ) / 4 - s) ^ 5
      + (604285728832314439910558525023280447392899056268665182138877377509500841269 : ℝ)
      / 1209600000000000000000000000000000000000000000000000000000000000000
      * (s - (75 : ℝ) / 16) ^ 11 * ((19 : ℝ) / 4 - s) ^ 4
      + (118520414428910065821550038001931889933107406128776214305523043917327347 : ℝ)
      / 540000000000000000000000000000000000000000000000000000000000000 * (s - (75 : ℝ) / 16) ^ 12
      * ((19 : ℝ) / 4 - s) ^ 3
      + (2835914067733184767664111248465080777924106421491179755073968195145689 : ℝ)
      / 43750000000000000000000000000000000000000000000000000000000000 * (s - (75 : ℝ) / 16) ^ 13
      * ((19 : ℝ) / 4 - s) ^ 2
      + (23726290898431844514464935565763213904105020296207627385379625181623 : ℝ)
      / 2050781250000000000000000000000000000000000000000000000000000 * (s - (75 : ℝ) / 16) ^ 14
      * ((19 : ℝ) / 4 - s) + (1801780008346773585036820934572587932154581332856830037508113989 : ℝ)
      / 1907348632812500000000000000000000000000000000000000000000 * (s - (75 : ℝ) / 16) ^ 15 := by
    unfold l9ScQuadLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 1152921504606846976 * l9ScQuadLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScQuad_iv5 {s : ℝ} (hl : (19 : ℝ) / 4 ≤ s)
    (hh : s ≤ (5 : ℝ)) : 0 ≤ l9ScQuadLow s := by
  have hy : 0 ≤ s - (19 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (5 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 1073741824 * l9ScQuadLow s =
      (1801780008346773585036820934572587932154581332856830037508113989 : ℝ)
      / 1907348632812500000000000000000000000000000000000000000000 * ((5 : ℝ) - s) ^ 15
      + (12597594069839110959877374475220158808131339374186066170783952836617 : ℝ)
      / 512695312500000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4)
      * ((5 : ℝ) - s) ^ 14
      + (2275671979187623512423299534691131480027057948141464985048328072233707 : ℝ)
      / 8203125000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 2
      * ((5 : ℝ) - s) ^ 13
      + (107048722262153812937135818936534522826818234447680959891348046636946487 : ℝ)
      / 59062500000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 3
      * ((5 : ℝ) - s) ^ 12
      + (36703245790827929152167056282317103122171314397023390793819074898741972469 : ℝ)
      / 4725000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 4
      * ((5 : ℝ) - s) ^ 11
      + (20480179362187948649777324657980265839462690557879371531192332864157187819 : ℝ)
      / 875000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 5
      * ((5 : ℝ) - s) ^ 10
      + (3906997643788951019252414530107033493649853275880277817353162814865294866599 : ℝ)
      / 75600000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 6
      * ((5 : ℝ) - s) ^ 9
      + (3239740816655475471305079371647692386164038253077236908209308900643371291797 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 7
      * ((5 : ℝ) - s) ^ 8
      + (9086372045799329768897434226451273106882458927792842257513182773765312237 : ℝ)
      / 84000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 8
      * ((5 : ℝ) - s) ^ 7
      + (35195864416779396952479976656129535803161557389346549207116123184361858537 : ℝ)
      / 337500000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 9
      * ((5 : ℝ) - s) ^ 6
      + (14437389840573380302814163583724842171384345492353365932199867133198518094689 : ℝ)
      / 189000000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 10
      * ((5 : ℝ) - s) ^ 5
      + (29291799975887070136701079644643834211084809409890608805483133135136092359 : ℝ)
      / 700000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 11
      * ((5 : ℝ) - s) ^ 4
      + (11636842928176157206621589011018379857500325164029155170139962615267972179 : ℝ)
      / 700000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 12
      * ((5 : ℝ) - s) ^ 3
      + (619085945748267361639789280251786781117687407141631716401091935790509 : ℝ)
      / 136718750000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 13
      * ((5 : ℝ) - s) ^ 2
      + (2119848174845232191349374202345841385656358439725438174754835678914463317 : ℝ)
      / 2800000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 14
      * ((5 : ℝ) - s)
      + (58629929003775236573376818234805911407464460817416494571831145410008897 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000 * (s - (19 : ℝ) / 4) ^ 15
          := by
    unfold l9ScQuadLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 1073741824 * l9ScQuadLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScQuad_iv6 {s : ℝ} (hl : (5 : ℝ) ≤ s)
    (hh : s ≤ (6 : ℝ)) : 0 ≤ l9ScQuadLow s := by
  have hy : 0 ≤ s - (5 : ℝ) := by linarith
  have hz : 0 ≤ (6 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9ScQuadLow s =
      (58629929003775236573376818234805911407464460817416494571831145410008897 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000 * ((6 : ℝ) - s) ^ 15
      + (1916446195705935457505817509962937926471051506377855580532598910222007551 : ℝ)
      / 1400000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ))
      * ((6 : ℝ) - s) ^ 14
      + (4023457192387522429862098872189335329772723345705842700191473418734965331 : ℝ)
      / 280000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 2
      * ((6 : ℝ) - s) ^ 13
      + (126600694413996713587013056831918273513808981935833950354706078851454538763 : ℝ)
      / 1400000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 3
      * ((6 : ℝ) - s) ^ 12
      + (76702296778807738320575944034869325537483837824666516117898454233286693209 : ℝ)
      / 200000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 4
      * ((6 : ℝ) - s) ^ 11
      + (220403819981842472707942285767708128525458977512814676877125087167431868317989 : ℝ)
      / 189000000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 5
      * ((6 : ℝ) - s) ^ 10
      + (33211469260056567466082190503792432439772999598911417165169684766085604584363 : ℝ)
      / 12600000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 6
      * ((6 : ℝ) - s) ^ 9
      + (3798852936457269987128654192450768551933874518565685714239971862060419497689 : ℝ)
      / 840000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 7
      * ((6 : ℝ) - s) ^ 8
      + (224997316825894164978160283047786761728514672504555082498185355101986610144667 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 8
      * ((6 : ℝ) - s) ^ 7
      + (25288025079964932448728573588113477939468110112592307666103761512072986882663 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 9
      * ((6 : ℝ) - s) ^ 6
      + (292925129796000171292011542472001392085823663408313411056987211319521605370793 : ℝ)
      / 63000000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 10
      * ((6 : ℝ) - s) ^ 5
      + (33961265210975058637357071738809331730654413349047023978815704247695097419929 : ℝ)
      / 12600000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 11
      * ((6 : ℝ) - s) ^ 4
      + (954698439640957237917543054056362643206034792944067218894598503352444610451 : ℝ)
      / 840000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 12
      * ((6 : ℝ) - s) ^ 3
      + (1383455320343737508410036346425440287892480709596006985089231454668069293699 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 13
      * ((6 : ℝ) - s) ^ 2
      + (246602140951876814831377571259975070782340414868022542558146516796093945699 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 14
      * ((6 : ℝ) - s)
      + (4855565884826788471213123503093101877862347405538411159026838713566881407 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000 * (s - (5 : ℝ)) ^ 15 := by
    unfold l9ScQuadLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9ScQuadLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScQuad_iv7 {s : ℝ} (hl : (6 : ℝ) ≤ s)
    (hh : s ≤ (8 : ℝ)) : 0 ≤ l9ScQuadLow s := by
  have hy : 0 ≤ s - (6 : ℝ) := by linarith
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (32768 : ℝ) * l9ScQuadLow s =
      (4855565884826788471213123503093101877862347405538411159026838713566881407 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000 * ((8 : ℝ) - s) ^ 15
      + (16979906813140375655861007982585844534052113196428584957591179330878107781 : ℝ)
      / 168000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ))
      * ((8 : ℝ) - s) ^ 14
      + (4090982438294821030049316583640376559088984842052088255650141261947338040463 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 2
      * ((8 : ℝ) - s) ^ 13
      + (24229418468218343850651019545369790833575538508958876780199969386029522301021 : ℝ)
      / 4200000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 3
      * ((8 : ℝ) - s) ^ 12
      + (296056644956049152491356116032720695339323777021857366311598226977889040550721 : ℝ)
      / 12600000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 4
      * ((8 : ℝ) - s) ^ 11
      + (4394261388384085455238778181282224781334974163207212382971594802950324013681183 : ℝ)
      / 63000000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 5
      * ((8 : ℝ) - s) ^ 10
      + (131017882000264143221152180722845341317332636981578867112431163566940610620063 : ℝ)
      / 840000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 6
      * ((8 : ℝ) - s) ^ 9
      + (10117463267290905934893209828879111174835278413917047177176733710092580135130569 : ℝ)
      / 37800000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 7
      * ((8 : ℝ) - s) ^ 8
      + (4479502011264300493963387285513115663142072059608965227873567772777900958515431 : ℝ)
      / 12600000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 8
      * ((8 : ℝ) - s) ^ 7
      + (4606920363573013822692252555222999991454577372122607529685643126225229820559397 : ℝ)
      / 12600000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 9
      * ((8 : ℝ) - s) ^ 6
      + (7799412810265675277157525419245419326336607558784622598950609760614458323920047 : ℝ)
      / 27000000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 10
      * ((8 : ℝ) - s) ^ 5
      + (433995752795903472732199025323610473752611599523486540367747391897595410580129 : ℝ)
      / 2520000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 11
      * ((8 : ℝ) - s) ^ 4
      + (45012848366003065786682042050417791066505376041799130270577174632619306334879 : ℝ)
      / 600000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 12
      * ((8 : ℝ) - s) ^ 3
      + (31566289668495312642219044380623201503540830002418836326403360460766608765577 : ℝ)
      / 1400000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 13
      * ((8 : ℝ) - s) ^ 2
      + (836295923154106415197178143727952552051767533980280926771288992250814730277 : ℝ)
      / 200000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 14
      * ((8 : ℝ) - s)
      + (360788429618170394469561277319887597849221377020494301893460598530460498427 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 15 := by
    unfold l9ScQuadLow
    ring
  have hprod : 0 ≤ (32768 : ℝ) * l9ScQuadLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScQuad_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ l9ScQuadLow s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : l9ScQuadLow s =
      (360788429618170394469561277319887597849221377020494301893460598530460498427 : ℝ)
      / 1000000000000000000000000000000000000000000000000000000000000000
      + (61517341425101192052876422057927560373974149270300494727273200835141691251 : ℝ)
      / 100000000000000000000000000000000000000000000000000000000000000 * (s - (8 : ℝ))
      + (826621360394978731225341894158540089469735654488739962861171001301393271 : ℝ)
      / 1750000000000000000000000000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 2
      + (228141823816312404040393899549006052859032245362139521692524223186426889 : ℝ)
      / 1050000000000000000000000000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 3
      + (5288443071640063060619102252185682518355965203810257943311585685850753 : ℝ)
      / 78750000000000000000000000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 4
      + (1749854711832906818944796500297006611187198050496836249421924232408689 : ℝ)
      / 118125000000000000000000000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 5
      + (445930553209910307701375177694328681919424618435036408413329932083 : ℝ)
      / 184570312500000000000000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 6
      + (33483801756469415037237626291509700464258469069196965450143091 : ℝ)
      / 112500000000000000000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 7
      + (207025227042004853801850090220318193049360504323343076691 : ℝ)
      / 7382812500000000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 8
      + (6003708635596419259374226441697326015027080951735961 : ℝ)
      / 2953125000000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 9
      + (1396819789275888408811902129371105692059222083 : ℝ)
      / 12304687500000000000000000000000000000000 * (s - (8 : ℝ)) ^ 10
      + (143394547653093686693814767556561307496357 : ℝ) / 29531250000000000000000000000000000000
      * (s - (8 : ℝ)) ^ 11 + (28879446619896660024182147264430139 : ℝ)
      / 184570312500000000000000000000000 * (s - (8 : ℝ)) ^ 12 + (12807558660356362573052566649 : ℝ)
      / 3515625000000000000000000000 * (s - (8 : ℝ)) ^ 13 + (51094621758872010618881 : ℝ)
      / 922851562500000000000000 * (s - (8 : ℝ)) ^ 14 + (611373521097126799 : ℝ)
      / 1476562500000000000000 * (s - (8 : ℝ)) ^ 15 := by
    unfold l9ScQuadLow
    ring
  rw [key]
  positivity

private theorem l9ScQuad_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScQuadLow s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact l9ScQuad_iv0 hs h0
  rcases le_or_gt s ((9 : ℝ) / 2) with h1 | h1
  · exact l9ScQuad_iv1 h0.le h1
  rcases le_or_gt s ((37 : ℝ) / 8) with h2 | h2
  · exact l9ScQuad_iv2 h1.le h2
  rcases le_or_gt s ((75 : ℝ) / 16) with h3 | h3
  · exact l9ScQuad_iv3 h2.le h3
  rcases le_or_gt s ((19 : ℝ) / 4) with h4 | h4
  · exact l9ScQuad_iv4 h3.le h4
  rcases le_or_gt s ((5 : ℝ)) with h5 | h5
  · exact l9ScQuad_iv5 h4.le h5
  rcases le_or_gt s ((6 : ℝ)) with h6 | h6
  · exact l9ScQuad_iv6 h5.le h6
  rcases le_or_gt s ((8 : ℝ)) with h7 | h7
  · exact l9ScQuad_iv7 h6.le h7
  exact l9ScQuad_tail h7.le

private theorem l9ScQuad_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScQuadVal s := by
  rw [l9ScQuad_eq]
  exact le_trans (l9ScQuad_low_nonneg hs) (l9ScQuad_low_le hs)

private def l9ScTailB0 (q : ℝ) : ℝ :=
  l9Bern0 (l9T 0 ((189 : ℝ) / 20 + q)) (l9T 1 ((189 : ℝ) / 20 + q)) (l9T 2 ((189 : ℝ) / 20 + q))
      (l9T 3 ((189 : ℝ) / 20 + q)) (l9T 4 ((189 : ℝ) / 20 + q)) ((-9 : ℝ) / 4)
    ((29 : ℝ) / 20 * ((29 : ℝ) / 20 - 3) + q ^ 2)

private def l9ScTail0Exact (s : ℝ) : ℝ :=
  ((-67672547336513979688274425918602340737232485671781 : ℝ)
    / 1250000000000000000000000000000000000000000000
    + (95795715492521976292344369356622115100833925187 : ℝ)
    / 2500000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-52156012808869103622814371656048734839491391 : ℝ) / 1562500000000000000000000000000000000000
    + (206441966324660099167543759343765849960752361729 : ℝ)
    / 7875000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-8684535443549947206656905101053848469351533 : ℝ) / 1093750000000000000000000000000000000000
    + (2424509304211515591084151427138098265897 : ℝ) / 312500000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-6439324894864373314262832106444773 : ℝ)
    / 7812500000000000000000000000000 + (1635472568809359545512819058859262252271 : ℝ)
    / 1265625000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-166862001922442557486253518417013 : ℝ) / 14062500000000000000000000000000
    + (32917510717651817382062085659 : ℝ) / 250000000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (6815690050472622854683029 : ℝ) / 1250000000000000000000000
    + (14011770964443671772478037237 : ℝ) / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (586507020565434829280683 : ℝ) / 1125000000000000000000000 + (77216510532786138927 : ℝ)
    / 250000000000000000000 * Real.sqrt 2) * s ^ 6 + ((12051435228237 : ℝ) / 625000000000000
    + (520869280983937243 : ℝ) / 87500000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (1339048358693 : ℝ) / 5250000000000000 + (127342761 : ℝ) / 2500000000000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (6063941 : ℝ) / 10125000000000 * Real.sqrt 2) * s ^ 9

private theorem l9ScTail0_eq (s : ℝ) : l9ScTailB0 s = l9ScTail0Exact s := by
  simp only [l9ScTailB0, l9ScTail0Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0,
    l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern0, bern4E0]
  ring

private def l9ScTail0Low (s : ℝ) : ℝ :=
  (13050539343454381136016330943494487220954575289533841319 : ℝ)
    / 250000000000000000000000000000000000000000000000000000
    + (138508209818880250305452848752016440633856721553142583513 : ℝ)
    / 37500000000000000000000000000000000000000000000000000 * s
    + (663234669365734814299358779944272915922614497447123 : ℝ)
    / 218750000000000000000000000000000000000000000000 * s ^ 2
    + (42324561824209027844908972949551158408474684421409 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (39227359055967647791291582252021623146647 : ℝ) / 225000000000000000000000000000000000000
    * s ^ 4 + (967227269962548550546042210450776065723 : ℝ) / 56250000000000000000000000000000000000
    * s ^ 5 + (215581976904003866848115959439291 : ℝ) / 225000000000000000000000000000000 * s ^ 6
    + (34626019047751062673879233513 : ℝ) / 1250000000000000000000000000000 * s ^ 7
    + (1717237064012267157497 : ℝ) / 5250000000000000000000000 * s ^ 8 + (285856920120383339 : ℝ)
    / 337500000000000000000000 * s ^ 9

private theorem l9ScTail0_low_le {s : ℝ} (hs : 0 ≤ s) : l9ScTail0Low s ≤ l9ScTail0Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9ScTail0Exact s - l9ScTail0Low s =
      (95795715492521976292344369356622115100833925187 : ℝ)
      / 2500000000000000000000000000000000000000000 * l9GapLo
      + (206441966324660099167543759343765849960752361729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (2424509304211515591084151427138098265897 : ℝ) / 312500000000000000000000000000000000
      * l9GapLo * s ^ 2 + (1635472568809359545512819058859262252271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3
      + (32917510717651817382062085659 : ℝ) / 250000000000000000000000000 * l9GapLo * s ^ 4
      + (14011770964443671772478037237 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (77216510532786138927 : ℝ) / 250000000000000000000 * l9GapLo * s ^ 6
      + (520869280983937243 : ℝ) / 87500000000000000000 * l9GapLo * s ^ 7 + (127342761 : ℝ)
      / 2500000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ) / 10125000000000 * l9GapLo * s ^ 9 := by
    unfold l9ScTail0Exact l9ScTail0Low l9GapLo
    ring
  have hrem : 0 ≤
      (95795715492521976292344369356622115100833925187 : ℝ)
      / 2500000000000000000000000000000000000000000 * l9GapLo
      + (206441966324660099167543759343765849960752361729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (2424509304211515591084151427138098265897 : ℝ) / 312500000000000000000000000000000000
      * l9GapLo * s ^ 2 + (1635472568809359545512819058859262252271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3
      + (32917510717651817382062085659 : ℝ) / 250000000000000000000000000 * l9GapLo * s ^ 4
      + (14011770964443671772478037237 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (77216510532786138927 : ℝ) / 250000000000000000000 * l9GapLo * s ^ 6
      + (520869280983937243 : ℝ) / 87500000000000000000 * l9GapLo * s ^ 7 + (127342761 : ℝ)
      / 2500000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ) / 10125000000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9ScTail0_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9ScTail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9ScTail0Low s =
      (13050539343454381136016330943494487220954575289533841319 : ℝ)
      / 250000000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (3122528758650873296781497910514679967642907963880265385873 : ℝ)
      / 750000000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (45228258701393757006030036878550698957775983749284557392931 : ℝ)
      / 1312500000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (219427654798245790574953582107474873249100883585126345254253 : ℝ)
      / 1687500000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (318690859282110097255754687365518762899892086630159952329713 : ℝ)
      / 1125000000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (435578990164701479623213621994495043914821477759810853405173 : ℝ)
      / 1125000000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (572433090805852346450030242048488928223871129350935408480633 : ℝ)
      / 1687500000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (104550476380473291166249304193449390347742818397198568222299 : ℝ)
      / 562500000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (916723552800222611189098335613723975248957038425030920631553 : ℝ)
      / 15750000000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (5980093762161269238771942726929105647717451617257749194217 : ℝ)
      / 750000000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9ScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9ScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScTail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9ScTail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9ScTail0Low s =
      (5980093762161269238771942726929105647717451617257749194217 : ℝ)
      / 750000000000000000000000000000000000000000000000000000
      + (10675708412412863746939941988793849608482065861834183853773 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (14321975055673850956722816758149374677442003796021367 : ℝ)
      / 1968750000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (79849395797470515045182864059432768761382434421409 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (62028953751952835413452572023758409461107 : ℝ) / 225000000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (1324358168552408993389649225279497565723 : ℝ)
      / 56250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (87095817789503889291061397888557 : ℝ) / 75000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 6 + (796636281939600075800543903773 : ℝ) / 26250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 7 + (585752344276373608319 : ℝ) / 1750000000000000000000000
      * (s - (1 : ℝ)) ^ 8 + (285856920120383339 : ℝ) / 337500000000000000000000 * (s - (1 : ℝ)) ^ 9
          := by
    unfold l9ScTail0Low
    ring
  rw [key]
  positivity

private theorem l9ScTail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9ScTail0_iv0 hs h0
  exact l9ScTail0_tail h0.le

private theorem l9ScTail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTailB0 s := by
  rw [l9ScTail0_eq]
  exact le_trans (l9ScTail0_low_nonneg hs) (l9ScTail0_low_le hs)

private def l9ScTailB1 (q : ℝ) : ℝ :=
  l9Bern1 (l9T 0 ((189 : ℝ) / 20 + q)) (l9T 1 ((189 : ℝ) / 20 + q)) (l9T 2 ((189 : ℝ) / 20 + q))
      (l9T 3 ((189 : ℝ) / 20 + q)) (l9T 4 ((189 : ℝ) / 20 + q)) ((-9 : ℝ) / 4)
    ((29 : ℝ) / 20 * ((29 : ℝ) / 20 - 3) + q ^ 2)

private def l9ScTail1Exact (s : ℝ) : ℝ :=
  ((-609067227206760412555709172699058048741852370691029 : ℝ)
    / 2812500000000000000000000000000000000000000000
    + (95798137301709331262594413177282902711075930187 : ℝ)
    / 625000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-52156994956582795411646106179240175088991391 : ℝ) / 390625000000000000000000000000000000000
    + (619337196910572293462535335808552958779999090187 : ℝ)
    / 5906250000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-332670091378720914093519785962324466776654691 : ℝ) / 9843750000000000000000000000000000000000
    + (10182518466842889156922030323677701361989 : ℝ) / 312500000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-16807475170793142821725577751603669 : ℝ)
    / 3906250000000000000000000000000 + (52572337761509558556229137397553717958791 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-603252959734005047851645711703209 : ℝ) / 2343750000000000000000000000000
    + (424706386343845175119908637069 : ℝ) / 625000000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-1378400457123485234913411 : ℝ) / 625000000000000000000000 + (4569306141291658544908917497 : ℝ)
    / 93750000000000000000000000 * Real.sqrt 2) * s ^ 5 + ((525235206973980031407043 : ℝ)
    / 1125000000000000000000000 + (510226227257003399933 : ℝ) / 250000000000000000000 * Real.sqrt
    2) * s ^ 6 + ((91918795968729 : ℝ) / 6250000000000000 + (96801361174491791089 : ℝ)
    / 2362500000000000000000 * Real.sqrt 2) * s ^ 7 + ((-1059094678283 : ℝ) / 13125000000000000
    + (262396449 : ℝ) / 1250000000000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (88199857 : ℝ)
    / 35437500000000 * Real.sqrt 2) * s ^ 9

private theorem l9ScTail1_eq (s : ℝ) : l9ScTailB1 s = l9ScTail1Exact s := by
  simp only [l9ScTailB1, l9ScTail1Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0,
    l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern1, bern4E0, bern4E1]
  ring

private def l9ScTail1Low (s : ℝ) : ℝ :=
  (117677078322577058487814949302822031921865738581021236871 : ℝ)
    / 562500000000000000000000000000000000000000000000000000
    + (415529999083898737280876352170030746692935478660553235539 : ℝ)
    / 28125000000000000000000000000000000000000000000000000 * s
    + (24187592728076633092092670632337965722759288772149759 : ℝ)
    / 1968750000000000000000000000000000000000000000000 * s ^ 2
    + (172519806573640268356844342915950062409238404610927 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (131927422699065237620887088725227857648059 : ℝ) / 187500000000000000000000000000000000000
    * s ^ 4 + (208507154902222406624142639687093126263 : ℝ) / 3125000000000000000000000000000000000
    * s ^ 5 + (754459006812154780856813374389089 : ℝ) / 225000000000000000000000000000000 * s ^ 6
    + (817348108119155262144269103433 : ℝ) / 11250000000000000000000000000000 * s ^ 7
    + (567458759819808850673 : ℝ) / 2625000000000000000000000 * s ^ 8 + (593968733183307529 : ℝ)
    / 168750000000000000000000 * s ^ 9

private theorem l9ScTail1_low_le {s : ℝ} (hs : 0 ≤ s) : l9ScTail1Low s ≤ l9ScTail1Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9ScTail1Exact s - l9ScTail1Low s =
      (95798137301709331262594413177282902711075930187 : ℝ)
      / 625000000000000000000000000000000000000000 * l9GapLo
      + (619337196910572293462535335808552958779999090187 : ℝ)
      / 5906250000000000000000000000000000000000000 * l9GapLo * s
      + (10182518466842889156922030323677701361989 : ℝ) / 312500000000000000000000000000000000
      * l9GapLo * s ^ 2 + (52572337761509558556229137397553717958791 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (424706386343845175119908637069 : ℝ) / 625000000000000000000000000 * l9GapLo * s ^ 4
      + (4569306141291658544908917497 : ℝ) / 93750000000000000000000000 * l9GapLo * s ^ 5
      + (510226227257003399933 : ℝ) / 250000000000000000000 * l9GapLo * s ^ 6
      + (96801361174491791089 : ℝ) / 2362500000000000000000 * l9GapLo * s ^ 7 + (262396449 : ℝ)
      / 1250000000000 * l9GapLo * s ^ 8 + (88199857 : ℝ) / 35437500000000 * l9GapLo * s ^ 9 := by
    unfold l9ScTail1Exact l9ScTail1Low l9GapLo
    ring
  have hrem : 0 ≤
      (95798137301709331262594413177282902711075930187 : ℝ)
      / 625000000000000000000000000000000000000000 * l9GapLo
      + (619337196910572293462535335808552958779999090187 : ℝ)
      / 5906250000000000000000000000000000000000000 * l9GapLo * s
      + (10182518466842889156922030323677701361989 : ℝ) / 312500000000000000000000000000000000
      * l9GapLo * s ^ 2 + (52572337761509558556229137397553717958791 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (424706386343845175119908637069 : ℝ) / 625000000000000000000000000 * l9GapLo * s ^ 4
      + (4569306141291658544908917497 : ℝ) / 93750000000000000000000000 * l9GapLo * s ^ 5
      + (510226227257003399933 : ℝ) / 250000000000000000000 * l9GapLo * s ^ 6
      + (96801361174491791089 : ℝ) / 2362500000000000000000 * l9GapLo * s ^ 7 + (262396449 : ℝ)
      / 1250000000000 * l9GapLo * s ^ 8 + (88199857 : ℝ) / 35437500000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9ScTail1_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9ScTail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9ScTail1Low s =
      (117677078322577058487814949302822031921865738581021236871 : ℝ)
      / 562500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (9369693686581168272007861587126013221155501220440255842619 : ℝ)
      / 562500000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (135855852041852317669424055729855379946479119941634123373793 : ℝ)
      / 984375000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (219942842707411176664407859095157150830341759772370605349253 : ℝ)
      / 421875000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (319771917002529755429006215268034747610240900581400506824713 : ℝ)
      / 281250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (437482820904982852376246401781395192864576773414833097800173 : ℝ)
      / 281250000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (575452137425114036598993479001454007262824037818777648275633 : ℝ)
      / 421875000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (105187850427001693413294301948429651059735064548477632607299 : ℝ)
      / 140625000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (922988082319430866152414660042375484056880542022639707726553 : ℝ)
      / 3937500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (18074522621579788856991969365151742236387448784361519947651 : ℝ)
      / 562500000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9ScTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9ScTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScTail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9ScTail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9ScTail1Low s =
      (18074522621579788856991969365151742236387448784361519947651 : ℝ)
      / 562500000000000000000000000000000000000000000000000000
      + (10785342142004791591903970498109213841776436569606802448773 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (19355809006451213052483242372544233464529094139226513 : ℝ)
      / 656250000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (322339974315562461343695179300197371337996504610927 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (613170040802125438937194889364665974080877 : ℝ) / 562500000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (828557457834887377096993571968629128789 : ℝ)
      / 9375000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (870316167470520589241874248869709 : ℝ) / 225000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 6 + (5867605533908320525658603724031 : ℝ) / 78750000000000000000000000000000
      * (s - (1 : ℝ)) ^ 7 + (650614382465471904733 : ℝ) / 2625000000000000000000000
      * (s - (1 : ℝ)) ^ 8 + (593968733183307529 : ℝ) / 168750000000000000000000 * (s - (1 : ℝ)) ^ 9
          := by
    unfold l9ScTail1Low
    ring
  rw [key]
  positivity

private theorem l9ScTail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9ScTail1_iv0 hs h0
  exact l9ScTail1_tail h0.le

private theorem l9ScTail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTailB1 s := by
  rw [l9ScTail1_eq]
  exact le_trans (l9ScTail1_low_nonneg hs) (l9ScTail1_low_le hs)

private def l9ScTailB2 (q : ℝ) : ℝ :=
  l9Bern2 (l9T 0 ((189 : ℝ) / 20 + q)) (l9T 1 ((189 : ℝ) / 20 + q)) (l9T 2 ((189 : ℝ) / 20 + q))
      (l9T 3 ((189 : ℝ) / 20 + q)) (l9T 4 ((189 : ℝ) / 20 + q)) ((-9 : ℝ) / 4)
    ((29 : ℝ) / 20 * ((29 : ℝ) / 20 - 3) + q ^ 2)

private def l9ScTail2Exact (s : ℝ) : ℝ :=
  ((-203027176097624635058912007306609179942241623445343 : ℝ)
    / 625000000000000000000000000000000000000000000
    + (287401677299792113189411933769302068557703805561 : ℝ)
    / 1250000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-156473931304095141940969345569780826484224173 : ℝ) / 781250000000000000000000000000000000000
    + (1858045484532094623610616971819679069376973285561 : ℝ)
    / 11812500000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-529044973688262171465972461240760611369981291 : ℝ) / 9843750000000000000000000000000000000000
    + (3200098599243277032068128667157369148117 : ℝ) / 62500000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-31104415650435900772131555629398563 : ℝ)
    / 3906250000000000000000000000000 + (29675719919456952713368153718778252676997 : ℝ)
    / 2953125000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-9746947286767759789570767247866919 : ℝ) / 14062500000000000000000000000000
    + (1555451072198890606462831437259 : ℝ) / 1250000000000000000000000000 * Real.sqrt 2) * s ^ 4
    + ((-46913178840429070407975051 : ℝ) / 1250000000000000000000000
    + (162457512758682740225739451361 : ℝ) / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-45121955791654880944189 : ℝ) / 28125000000000000000000 + (113726049675454731291 : ℝ)
    / 25000000000000000000 * Real.sqrt 2) * s ^ 6 + ((-428957657039097 : ℝ) / 6250000000000000
    + (40590753814806273599 : ℝ) / 295312500000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-2780292366149 : ℝ) / 1640625000000000 + (2205807177 : ℝ) / 625000000000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (52940183 : ℝ) / 738281250000 * Real.sqrt 2) * s ^ 9

private theorem l9ScTail2_eq (s : ℝ) : l9ScTailB2 s = l9ScTail2Exact s := by
  simp only [l9ScTailB2, l9ScTail2Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0,
    l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern2, bern4E0, bern4E1, bern4E2]
  ring

private def l9ScTail2Low (s : ℝ) : ℝ :=
  (39299769000289673620449880805682023911701987904162633957 : ℝ)
    / 125000000000000000000000000000000000000000000000000000
    + (1246606106703370114794468735502876864439363194578786161617 : ℝ)
    / 56250000000000000000000000000000000000000000000000000 * s
    + (7349624944287328467462476067166476724641499269610927 : ℝ)
    / 393750000000000000000000000000000000000000000000 * s ^ 2
    + (87870796911714502804312181600561153592475792018109 : ℝ)
    / 14062500000000000000000000000000000000000000000 * s ^ 3
    + (1200010218774545455189296152865236264509447 : ℝ) / 1125000000000000000000000000000000000000
    * s ^ 4 + (5547227547254906638416998954222971829519 : ℝ)
    / 56250000000000000000000000000000000000 * s ^ 5 + (108652065027889271344493397207703 : ℝ)
    / 22500000000000000000000000000000 * s ^ 6 + (176836882174397686608888908903 : ℝ)
    / 1406250000000000000000000000000 * s ^ 7 + (4326679201022414571929 : ℝ)
    / 1312500000000000000000000 * s ^ 8 + (356517737109284351 : ℝ) / 3515625000000000000000 * s ^ 9

private theorem l9ScTail2_low_le {s : ℝ} (hs : 0 ≤ s) : l9ScTail2Low s ≤ l9ScTail2Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9ScTail2Exact s - l9ScTail2Low s =
      (287401677299792113189411933769302068557703805561 : ℝ)
      / 1250000000000000000000000000000000000000000 * l9GapLo
      + (1858045484532094623610616971819679069376973285561 : ℝ)
      / 11812500000000000000000000000000000000000000 * l9GapLo * s
      + (3200098599243277032068128667157369148117 : ℝ) / 62500000000000000000000000000000000
      * l9GapLo * s ^ 2 + (29675719919456952713368153718778252676997 : ℝ)
      / 2953125000000000000000000000000000000 * l9GapLo * s ^ 3
      + (1555451072198890606462831437259 : ℝ) / 1250000000000000000000000000 * l9GapLo * s ^ 4
      + (162457512758682740225739451361 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (113726049675454731291 : ℝ) / 25000000000000000000 * l9GapLo * s ^ 6
      + (40590753814806273599 : ℝ) / 295312500000000000000 * l9GapLo * s ^ 7 + (2205807177 : ℝ)
      / 625000000000 * l9GapLo * s ^ 8 + (52940183 : ℝ) / 738281250000 * l9GapLo * s ^ 9 := by
    unfold l9ScTail2Exact l9ScTail2Low l9GapLo
    ring
  have hrem : 0 ≤
      (287401677299792113189411933769302068557703805561 : ℝ)
      / 1250000000000000000000000000000000000000000 * l9GapLo
      + (1858045484532094623610616971819679069376973285561 : ℝ)
      / 11812500000000000000000000000000000000000000 * l9GapLo * s
      + (3200098599243277032068128667157369148117 : ℝ) / 62500000000000000000000000000000000
      * l9GapLo * s ^ 2 + (29675719919456952713368153718778252676997 : ℝ)
      / 2953125000000000000000000000000000000 * l9GapLo * s ^ 3
      + (1555451072198890606462831437259 : ℝ) / 1250000000000000000000000000 * l9GapLo * s ^ 4
      + (162457512758682740225739451361 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (113726049675454731291 : ℝ) / 25000000000000000000 * l9GapLo * s ^ 6
      + (40590753814806273599 : ℝ) / 295312500000000000000 * l9GapLo * s ^ 7 + (2205807177 : ℝ)
      / 625000000000 * l9GapLo * s ^ 8 + (52940183 : ℝ) / 738281250000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9ScTail2_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9ScTail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9ScTail2Low s =
      (39299769000289673620449880805682023911701987904162633957 : ℝ)
      / 125000000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (28115403423090865859145815055317781225635124911812896582857 : ℝ)
      / 1125000000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (45342311513504946602506523188162179247129357552419441522931 : ℝ)
      / 218750000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (220458051939197496778889274410520270235879535143333615444253 : ℝ)
      / 281250000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (962560133473870116652201427973994348377672307778454433959139 : ℝ)
      / 562500000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (439388822299775787686330573319733787144206169846074092195173 : ℝ)
      / 187500000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (578478636838561703651636434261178450500725166243463638070633 : ℝ)
      / 281250000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (317484301658488549052051349434295351184383122410863840976897 : ℝ)
      / 281250000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (2787898074639532170152463699722731948482911648996276734464659 : ℝ)
      / 7875000000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (54630944885401305239425960243623561684323327200193126937953 : ℝ)
      / 1125000000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9ScTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9ScTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScTail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9ScTail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9ScTail2Low s =
      (54630944885401305239425960243623561684323327200193126937953 : ℝ)
      / 1125000000000000000000000000000000000000000000000000000
      + (32692572657037502996568589781277621881472898230794513131319 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (5889566007375848876217836129525863162481878166377361 : ℝ)
      / 131250000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (54387378745889659803407952870864244630581880672703 : ℝ)
      / 4687500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (1841447430519057798983763045642594697461347 : ℝ) / 1125000000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (7336654273540205877560112195817036829519 : ℝ)
      / 56250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (43575421927794174168770825001613 : ℝ) / 7500000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (1533395915182744543158762362321 : ℝ) / 9843750000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (5524578797709609991289 : ℝ) / 1312500000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (356517737109284351 : ℝ) / 3515625000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9ScTail2Low
    ring
  rw [key]
  positivity

private theorem l9ScTail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9ScTail2_iv0 hs h0
  exact l9ScTail2_tail h0.le

private theorem l9ScTail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTailB2 s := by
  rw [l9ScTail2_eq]
  exact le_trans (l9ScTail2_low_nonneg hs) (l9ScTail2_low_le hs)

private def l9ScTailB3 (q : ℝ) : ℝ :=
  l9Bern3 (l9T 0 ((189 : ℝ) / 20 + q)) (l9T 1 ((189 : ℝ) / 20 + q)) (l9T 2 ((189 : ℝ) / 20 + q))
      (l9T 3 ((189 : ℝ) / 20 + q)) (l9T 4 ((189 : ℝ) / 20 + q)) ((-9 : ℝ) / 4)
    ((29 : ℝ) / 20 * ((29 : ℝ) / 20 - 3) + q ^ 2)

private def l9ScTail3Exact (s : ℝ) : ℝ :=
  ((-609095829286964964402494997439989055631897369981029 : ℝ)
    / 2812500000000000000000000000000000000000000000
    + (95802980887185597680731969282915436462809940187 : ℝ)
    / 625000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-52158959243215816046606253308226223556741391 : ℝ) / 390625000000000000000000000000000000000
    + (206453264258118806645951116545865067952244366729 : ℝ)
    / 1968750000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-372722949202570891148771297482608734494153697 : ℝ) / 9843750000000000000000000000000000000000
    + (11151467808451347840061765494319542958791 : ℝ) / 312500000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-4933011115540346567573496724625133 : ℝ)
    / 781250000000000000000000000000 + (66130538155957680436339976648747392749197 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-4651393056171067597524625860762689 : ℝ) / 7031250000000000000000000000000
    + (152626695318721662344061140973 : ℝ) / 156250000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-728664103183842633552969 : ℝ) / 15625000000000000000000 + (11184946288647257764514320361 : ℝ)
    / 140625000000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-17533537917425870511107 : ℝ)
    / 7031250000000000000000 + (16249306155568283063 : ℝ) / 3906250000000000000 * Real.sqrt
    2) * s ^ 6 + ((-37955829998127 : ℝ) / 390625000000000 + (11681515171367292527 : ℝ)
    / 73828125000000000000 * Real.sqrt 2) * s ^ 7 + ((-2155533117131 : ℝ) / 1230468750000000
    + (36729777 : ℝ) / 7812500000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (77768519 : ℝ) / 1107421875000
    * Real.sqrt 2) * s ^ 9

private theorem l9ScTail3_eq (s : ℝ) : l9ScTailB3 s = l9ScTail3Exact s := by
  simp only [l9ScTailB3, l9ScTail3Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0,
    l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern3, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9ScTail3Low (s : ℝ) : ℝ :=
  (118121540125597580984011881865717275200979782687704566871 : ℝ)
    / 562500000000000000000000000000000000000000000000000000
    + (138513579636102285078896396160698669124328648898018068513 : ℝ)
    / 9375000000000000000000000000000000000000000000000000 * s
    + (24809919354265273527092793100963317636400302975256421 : ℝ)
    / 1968750000000000000000000000000000000000000000000 * s ^ 2
    + (178963609032164722916928388207707887038530463461509 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (101234207126083616241782174494408008187409 : ℝ) / 140625000000000000000000000000000000000
    * s ^ 4 + (308664193571012166316957285686974480519 : ℝ) / 4687500000000000000000000000000000000
    * s ^ 5 + (11915221271163356646525288625379 : ℝ) / 3515625000000000000000000000000 * s ^ 6
    + (44507168165393032325288330519 : ℝ) / 351562500000000000000000000000 * s ^ 7
    + (241024292604981856387 : ℝ) / 49218750000000000000000 * s ^ 8 + (523720449024900143 : ℝ)
    / 5273437500000000000000 * s ^ 9

private theorem l9ScTail3_low_le {s : ℝ} (hs : 0 ≤ s) : l9ScTail3Low s ≤ l9ScTail3Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9ScTail3Exact s - l9ScTail3Low s =
      (95802980887185597680731969282915436462809940187 : ℝ)
      / 625000000000000000000000000000000000000000 * l9GapLo
      + (206453264258118806645951116545865067952244366729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (11151467808451347840061765494319542958791 : ℝ) / 312500000000000000000000000000000000
      * l9GapLo * s ^ 2 + (66130538155957680436339976648747392749197 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (152626695318721662344061140973 : ℝ) / 156250000000000000000000000 * l9GapLo * s ^ 4
      + (11184946288647257764514320361 : ℝ) / 140625000000000000000000000 * l9GapLo * s ^ 5
      + (16249306155568283063 : ℝ) / 3906250000000000000 * l9GapLo * s ^ 6
      + (11681515171367292527 : ℝ) / 73828125000000000000 * l9GapLo * s ^ 7 + (36729777 : ℝ)
      / 7812500000 * l9GapLo * s ^ 8 + (77768519 : ℝ) / 1107421875000 * l9GapLo * s ^ 9 := by
    unfold l9ScTail3Exact l9ScTail3Low l9GapLo
    ring
  have hrem : 0 ≤
      (95802980887185597680731969282915436462809940187 : ℝ)
      / 625000000000000000000000000000000000000000 * l9GapLo
      + (206453264258118806645951116545865067952244366729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (11151467808451347840061765494319542958791 : ℝ) / 312500000000000000000000000000000000
      * l9GapLo * s ^ 2 + (66130538155957680436339976648747392749197 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (152626695318721662344061140973 : ℝ) / 156250000000000000000000000 * l9GapLo * s ^ 4
      + (11184946288647257764514320361 : ℝ) / 140625000000000000000000000 * l9GapLo * s ^ 5
      + (16249306155568283063 : ℝ) / 3906250000000000000 * l9GapLo * s ^ 6
      + (11681515171367292527 : ℝ) / 73828125000000000000 * l9GapLo * s ^ 7 + (36729777 : ℝ)
      / 7812500000 * l9GapLo * s ^ 8 + (77768519 : ℝ) / 1107421875000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9ScTail3_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9ScTail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9ScTail3Low s =
      (118121540125597580984011881865717275200979782687704566871 : ℝ)
      / 562500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (3124636213098838444529963568811125208089512326023475070873 : ℝ)
      / 187500000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (136198023599371203831812117883008729220297942871288775763793 : ℝ)
      / 984375000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (220973282491121084321210681253542566759301583018327875539253 : ℝ)
      / 421875000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (107311747218299687754992591095900345624550267307408455271571 : ℝ)
      / 93750000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (441296993861145383087228824002680068935311680217596336590173 : ℝ)
      / 281250000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (581512569824333514507318445673581890750287396539055877865633 : ℝ)
      / 421875000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (106471206046822908510843589592450255883921338217317011377299 : ℝ)
      / 140625000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (311885576232324709637781014588266944895789462599567010638851 : ℝ)
      / 1312500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (18347623148019031595163769469559364775415012222319314677651 : ℝ)
      / 562500000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9ScTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9ScTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScTail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9ScTail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9ScTail3Low s =
      (18347623148019031595163769469559364775415012222319314677651 : ℝ)
      / 562500000000000000000000000000000000000000000000000000
      + (3670725493803747693032907213623985769396289703456929879591 : ℝ)
      / 65625000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (59770486518022184489073032399580205327716723859867681 : ℝ)
      / 1968750000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (331282939322416797568528105571095960110131263461509 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (155356033837978677665552857149947580265259 : ℝ) / 140625000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (1253376271232439281770960981705979441557 : ℝ)
      / 14062500000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (15542099973096227030077471761709 : ℝ) / 3515625000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (46306488638151365692690923737 : ℝ) / 273437500000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (285016810323073468399 : ℝ) / 49218750000000000000000 * (s - (1 : ℝ)) ^ 8
      + (523720449024900143 : ℝ) / 5273437500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9ScTail3Low
    ring
  rw [key]
  positivity

private theorem l9ScTail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9ScTail3_iv0 hs h0
  exact l9ScTail3_tail h0.le

private theorem l9ScTail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTailB3 s := by
  rw [l9ScTail3_eq]
  exact le_trans (l9ScTail3_low_nonneg hs) (l9ScTail3_low_le hs)

private def l9ScTailB4 (q : ℝ) : ℝ :=
  l9Bern4 (l9T 0 ((189 : ℝ) / 20 + q)) (l9T 1 ((189 : ℝ) / 20 + q)) (l9T 2 ((189 : ℝ) / 20 + q))
      (l9T 3 ((189 : ℝ) / 20 + q)) (l9T 4 ((189 : ℝ) / 20 + q)) ((-9 : ℝ) / 4)
    ((29 : ℝ) / 20 * ((29 : ℝ) / 20 - 3) + q ^ 2)

private def l9ScTail4Exact (s : ℝ) : ℝ :=
  ((-609110130189032259615752886126247424399557369626029 : ℝ)
    / 11250000000000000000000000000000000000000000000
    + (95805402663473513117908108375254604479301945187 : ℝ)
    / 2500000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-52159941382135058328256375154255206774991391 : ℝ) / 1562500000000000000000000000000000000000
    + (619371090701545308893460335543624461910725105187 : ℝ)
    / 23625000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-327290826336933872891483251060418178922211 : ℝ) / 32812500000000000000000000000000000000
    + (1454491987433169699861043496286150157149 : ℝ) / 156250000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-14296905301253576460660179384216769 : ℝ)
    / 7812500000000000000000000000000 + (182274081774308734963641772904515169111 : ℝ)
    / 88593750000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-30084945821013497395298396004607 : ℝ) / 140625000000000000000000000000
    + (21899231841117746689088408523 : ℝ) / 78125000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-130952752368737085004827 : ℝ) / 7812500000000000000000 + (999939557124299058201621767 : ℝ)
    / 42187500000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-110600064266766663217 : ℝ)
    / 117187500000000000000 + (5245394025920547877 : ℝ) / 3906250000000000000 * Real.sqrt 2) * s ^ 6
    + ((-6466599351393 : ℝ) / 195312500000000 + (41193984151907393 : ℝ) / 738281250000000000
    * Real.sqrt 2) * s ^ 7 + ((-23573820187 : ℝ) / 49218750000000 + (58304421 : ℝ) / 39062500000
    * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (775049 : ℝ) / 44296875000 * Real.sqrt 2) * s ^ 9

private theorem l9ScTail4_eq (s : ℝ) : l9ScTailB4 s = l9ScTail4Exact s := by
  simp only [l9ScTailB4, l9ScTail4Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0,
    l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern4, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9ScTail4Low (s : ℝ) : ℝ :=
  (118343777696395015003599383659677380865592625194171231871 : ℝ)
    / 2250000000000000000000000000000000000000000000000000000
    + (415546109105441389671172340919552163725576647601429690539 : ℝ)
    / 112500000000000000000000000000000000000000000000000000 * s
    + (1046712556102278077521750524819366395910177487054573 : ℝ)
    / 328125000000000000000000000000000000000000000000 * s ^ 2
    + (455464630464525187396445570813422755743668075967 : ℝ)
    / 421875000000000000000000000000000000000000000 * s ^ 3
    + (12830698697167547451373493920363630071559 : ℝ) / 70312500000000000000000000000000000000
    * s ^ 4 + (23566107348141827498749522827346803593 : ℝ) / 1406250000000000000000000000000000000
    * s ^ 5 + (1119431568761757607344293176547 : ℝ) / 1171875000000000000000000000000 * s ^ 6
    + (161015931082936845166045721 : ℝ) / 3515625000000000000000000000 * s ^ 7
    + (401596787488280497951 : ℝ) / 246093750000000000000000 * s ^ 8 + (5219451463339553 : ℝ)
    / 210937500000000000000 * s ^ 9

private theorem l9ScTail4_low_le {s : ℝ} (hs : 0 ≤ s) : l9ScTail4Low s ≤ l9ScTail4Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9ScTail4Exact s - l9ScTail4Low s =
      (95805402663473513117908108375254604479301945187 : ℝ)
      / 2500000000000000000000000000000000000000000 * l9GapLo
      + (619371090701545308893460335543624461910725105187 : ℝ)
      / 23625000000000000000000000000000000000000000 * l9GapLo * s
      + (1454491987433169699861043496286150157149 : ℝ) / 156250000000000000000000000000000000
      * l9GapLo * s ^ 2 + (182274081774308734963641772904515169111 : ℝ)
      / 88593750000000000000000000000000000 * l9GapLo * s ^ 3 + (21899231841117746689088408523 : ℝ)
      / 78125000000000000000000000 * l9GapLo * s ^ 4 + (999939557124299058201621767 : ℝ)
      / 42187500000000000000000000 * l9GapLo * s ^ 5 + (5245394025920547877 : ℝ)
      / 3906250000000000000 * l9GapLo * s ^ 6 + (41193984151907393 : ℝ) / 738281250000000000
      * l9GapLo * s ^ 7 + (58304421 : ℝ) / 39062500000 * l9GapLo * s ^ 8 + (775049 : ℝ)
      / 44296875000 * l9GapLo * s ^ 9 := by
    unfold l9ScTail4Exact l9ScTail4Low l9GapLo
    ring
  have hrem : 0 ≤
      (95805402663473513117908108375254604479301945187 : ℝ)
      / 2500000000000000000000000000000000000000000 * l9GapLo
      + (619371090701545308893460335543624461910725105187 : ℝ)
      / 23625000000000000000000000000000000000000000 * l9GapLo * s
      + (1454491987433169699861043496286150157149 : ℝ) / 156250000000000000000000000000000000
      * l9GapLo * s ^ 2 + (182274081774308734963641772904515169111 : ℝ)
      / 88593750000000000000000000000000000 * l9GapLo * s ^ 3 + (21899231841117746689088408523 : ℝ)
      / 78125000000000000000000000 * l9GapLo * s ^ 4 + (999939557124299058201621767 : ℝ)
      / 42187500000000000000000000 * l9GapLo * s ^ 5 + (5245394025920547877 : ℝ)
      / 3906250000000000000 * l9GapLo * s ^ 6 + (41193984151907393 : ℝ) / 738281250000000000
      * l9GapLo * s ^ 7 + (58304421 : ℝ) / 39062500000 * l9GapLo * s ^ 8 + (775049 : ℝ)
      / 44296875000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9ScTail4_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9ScTail4Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9ScTail4Low s =
      (118343777696395015003599383659677380865592625194171231871 : ℝ)
      / 2250000000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (9376016181376382928455841271328139702301866578776134897619 : ℝ)
      / 2250000000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (136369119217623811983416022925866677588615926560287976958793 : ℝ)
      / 3937500000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (221488534360698381147487945533522465035015589217665885634253 : ℝ)
      / 1687500000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (323017508399871169500214414908243849359431670327434670309713 : ℝ)
      / 1125000000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (443207335101188152771624164756998035190003130193462330985173 : ℝ)
      / 1125000000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (584553917163066031305920479708176027801762673119616867660633 : ℝ)
      / 1687500000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (11901905133379866512296125912149372792373192816028036195811 : ℝ)
      / 62500000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (942059544303200101849346737549982842200691945367778569011553 : ℝ)
      / 15750000000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (18486412399465012128363121608429003355528022274563837042651 : ℝ)
      / 2250000000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9ScTail4Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9ScTail4Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9ScTail4_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9ScTail4Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9ScTail4Low s =
      (18486412399465012128363121608429003355528022274563837042651 : ℝ)
      / 2250000000000000000000000000000000000000000000000000000
      + (11129221843154783111876496189052218459878672896487158233773 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (7586228990706787665709779674118003229098164992932719 : ℝ)
      / 984375000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (842875325606049514220941592283528688240084075967 : ℝ)
      / 421875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (19850676250557867835471990490792630969809 : ℝ) / 70312500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (33111443775548606754887537754885203593 : ℝ)
      / 1406250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (4653352170909818311575599576641 : ℝ) / 3515625000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (1470310643717208437123120047 : ℝ) / 24609375000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (456401027853345804451 : ℝ) / 246093750000000000000000 * (s - (1 : ℝ)) ^ 8
      + (5219451463339553 : ℝ) / 210937500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9ScTail4Low
    ring
  rw [key]
  positivity

private theorem l9ScTail4_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTail4Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9ScTail4_iv0 hs h0
  exact l9ScTail4_tail h0.le

private theorem l9ScTail4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9ScTailB4 s := by
  rw [l9ScTail4_eq]
  exact le_trans (l9ScTail4_low_nonneg hs) (l9ScTail4_low_le hs)

private def l9Sp2TripVal (s : ℝ) : ℝ :=
  l9WPoly ((3 : ℝ) + s) (l9Qsp ((3 : ℝ) + s) (2 : ℝ)) (l9Qsp2 ((3 : ℝ) + s) (2 : ℝ))
    (l9Qsp4 ((3 : ℝ) + s) (2 : ℝ)) 0 (((3 : ℝ) + s) * ((3 : ℝ) + s - 3) + (6 : ℝ))

private def l9Sp2TripExact (s : ℝ) : ℝ :=
  ((-229849786964587602746411090321359676767592577020738157 : ℝ)
    / 1562500000000000000000000000000000000000000
    + (40632085757661183155867021756912686064150541381617763 : ℝ)
    / 390625000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-849492985960194683414541438920315320639296807184493187 : ℝ)
    / 1562500000000000000000000000000000000000000
    + (6006825123485483421511171680795807666909750837202246569 : ℝ)
    / 15625000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-10850962106016180833593484897911555068525943232252214568271 : ℝ)
    / 13125000000000000000000000000000000000000000000
    + (639399582370543116812163549539081239670274704042023772709 : ℝ)
    / 1093750000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-18781508082645930883475192362014256057067617862131946654483 : ℝ)
    / 26250000000000000000000000000000000000000000000
    + (2490102078442454294025154994184832261706472770527393158673 : ℝ)
    / 4921875000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-1508094848565989965068480068677176464417524217942163955537 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (39989432959639060071961298582167901587526037055053838393 : ℝ)
    / 140625000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-4124829310965725468628633532810425701924884452245244734413 : ℝ)
    / 26250000000000000000000000000000000000000000000
    + (4921922413247778298089446892370437673022896010927142369827 : ℝ)
    / 44296875000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-10464355614864754879500634524031120821841185184317963422003 : ℝ)
    / 236250000000000000000000000000000000000000000000
    + (34256519026537412552324304834574578472896898576182154161 : ℝ)
    / 1093750000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 6 + (
    (-13553184804791226202500027142852904532177426970205771 : ℝ)
    / 1476562500000000000000000000000000000000000
    + (460009372169722199236780214348450025182712048390594587 : ℝ)
    / 70875000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-415895348885571873359273199587612399823921128833 : ℝ)
    / 295312500000000000000000000000000000000
    + (73520529927500009951975395032778117101858075409 : ℝ) / 73828125000000000000000000000000000000
    * Real.sqrt 2) * s ^ 8 + ((-9369484510434608590676585827634066493659 : ℝ)
    / 58593750000000000000000000000000 + (10017400146537794665534417492438414061321437 : ℝ)
    / 88593750000000000000000000000000000 * Real.sqrt 2) * s ^ 9 + (
    (-208974208569393650263917462338715141 : ℝ) / 15625000000000000000000000000
    + (249363068766001224564446944856194109 : ℝ) / 26367187500000000000000000000 * Real.sqrt
    2) * s ^ 10 + ((-2519447669741769856779836612467 : ℝ) / 3076171875000000000000000
    + (513108839996620155454475228893769 : ℝ) / 885937500000000000000000000 * Real.sqrt 2) * s ^ 11
    + ((-268673514536689708255019957 : ℝ) / 7382812500000000000000
    + (47500656046941512929186261 : ℝ) / 1845703125000000000000 * Real.sqrt 2) * s ^ 12 + (
    (-6578072665741042693 : ℝ) / 5767822265625000 + (1786445118165450903593 : ℝ)
    / 2214843750000000000 * Real.sqrt 2) * s ^ 13 + ((-3381020344829587 : ℝ) / 147656250000000
    + (42704359189259 : ℝ) / 2636718750000 * Real.sqrt 2) * s ^ 14 + ((-44952842 : ℝ) / 205078125
    + (6872359483 : ℝ) / 44296875000 * Real.sqrt 2) * s ^ 15

private theorem l9Sp2Trip_eq (s : ℝ) : l9Sp2TripVal s = l9Sp2TripExact s := by
  simp only [l9Sp2TripVal, l9Sp2TripExact, l9WPoly, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1,
    l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Qsp, l9Qsp2, l9Qsp4]
  ring

private def l9Sp2TripLow (s : ℝ) : ℝ :=
  (471846166372496722450586673992964722007721899590037831 : ℝ)
    / 39062500000000000000000000000000000000000000000000000
    + (369681607382637147600224774647078882902892394717451260000853 : ℝ)
    / 1562500000000000000000000000000000000000000000000000000 * s
    + (215698236288333746733014429538734131905213624999129331622608099 : ℝ)
    / 328125000000000000000000000000000000000000000000000000000 * s ^ 2
    + (112184097747584920642761328508544954554764840274162698249731167 : ℝ)
    / 164062500000000000000000000000000000000000000000000000000 * s ^ 3
    + (1387392760796123293801508826028196853901530838809108976869047 : ℝ)
    / 4687500000000000000000000000000000000000000000000000000 * s ^ 4
    - (1083559129996058887735182357891882649965883801065491060979667 : ℝ)
    / 1476562500000000000000000000000000000000000000000000000000 * s ^ 5
    - (153907138507310154676808567684225903893745277251085907012991761 : ℝ)
    / 2953125000000000000000000000000000000000000000000000000000 * s ^ 6
    - (5102556477370681790595535132292381322512879608933023300403 : ℝ)
    / 262500000000000000000000000000000000000000000000000000 * s ^ 7
    - (10668529298143742472386900995605158055323793601524067 : ℝ)
    / 7382812500000000000000000000000000000000000000000 * s ^ 8
    + (393176875459174695302144959350233724195473416789 : ℝ)
    / 421875000000000000000000000000000000000000000 * s ^ 9
    + (288561407669563690271594578647260386602611 : ℝ) / 878906250000000000000000000000000000000
    * s ^ 10 + (1485053650960335080788514076073726195751 : ℝ)
    / 29531250000000000000000000000000000000 * s ^ 11 + (769336888481187886692646407059857 : ℝ)
    / 184570312500000000000000000000000 * s ^ 12 + (4833454385528081284355139949 : ℝ)
    / 24609375000000000000000000000 * s ^ 13 + (12404446069173301408681 : ℝ)
    / 1845703125000000000000000 * s ^ 14 + (305670478022715157 : ℝ) / 1476562500000000000000
    * s ^ 15

private theorem l9Sp2Trip_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp2TripLow s ≤ l9Sp2TripExact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp2TripExact s - l9Sp2TripLow s =
      (40632085757661183155867021756912686064150541381617763 : ℝ)
      / 390625000000000000000000000000000000000000 * l9GapLo
      + (6006825123485483421511171680795807666909750837202246569 : ℝ)
      / 15625000000000000000000000000000000000000000 * l9GapLo * s
      + (639399582370543116812163549539081239670274704042023772709 : ℝ)
      / 1093750000000000000000000000000000000000000000 * l9GapLo * s ^ 2
      + (2490102078442454294025154994184832261706472770527393158673 : ℝ)
      / 4921875000000000000000000000000000000000000000 * l9GapLo * s ^ 3
      + (39989432959639060071961298582167901587526037055053838393 : ℝ)
      / 140625000000000000000000000000000000000000000 * l9GapLo * s ^ 4
      + (4921922413247778298089446892370437673022896010927142369827 : ℝ)
      / 44296875000000000000000000000000000000000000000 * l9GapLo * s ^ 5
      + (34256519026537412552324304834574578472896898576182154161 : ℝ)
      / 1093750000000000000000000000000000000000000000 * l9GapLo * s ^ 6
      + (460009372169722199236780214348450025182712048390594587 : ℝ)
      / 70875000000000000000000000000000000000000000 * l9GapLo * s ^ 7
      + (73520529927500009951975395032778117101858075409 : ℝ)
      / 73828125000000000000000000000000000000 * l9GapLo * s ^ 8
      + (10017400146537794665534417492438414061321437 : ℝ) / 88593750000000000000000000000000000
      * l9GapLo * s ^ 9 + (249363068766001224564446944856194109 : ℝ) / 26367187500000000000000000000
      * l9GapLo * s ^ 10 + (513108839996620155454475228893769 : ℝ) / 885937500000000000000000000
      * l9GapLo * s ^ 11 + (47500656046941512929186261 : ℝ) / 1845703125000000000000 * l9GapLo
      * s ^ 12 + (1786445118165450903593 : ℝ) / 2214843750000000000 * l9GapLo * s ^ 13
      + (42704359189259 : ℝ) / 2636718750000 * l9GapLo * s ^ 14 + (6872359483 : ℝ) / 44296875000
      * l9GapLo * s ^ 15 := by
    unfold l9Sp2TripExact l9Sp2TripLow l9GapLo
    ring
  have hrem : 0 ≤
      (40632085757661183155867021756912686064150541381617763 : ℝ)
      / 390625000000000000000000000000000000000000 * l9GapLo
      + (6006825123485483421511171680795807666909750837202246569 : ℝ)
      / 15625000000000000000000000000000000000000000 * l9GapLo * s
      + (639399582370543116812163549539081239670274704042023772709 : ℝ)
      / 1093750000000000000000000000000000000000000000 * l9GapLo * s ^ 2
      + (2490102078442454294025154994184832261706472770527393158673 : ℝ)
      / 4921875000000000000000000000000000000000000000 * l9GapLo * s ^ 3
      + (39989432959639060071961298582167901587526037055053838393 : ℝ)
      / 140625000000000000000000000000000000000000000 * l9GapLo * s ^ 4
      + (4921922413247778298089446892370437673022896010927142369827 : ℝ)
      / 44296875000000000000000000000000000000000000000 * l9GapLo * s ^ 5
      + (34256519026537412552324304834574578472896898576182154161 : ℝ)
      / 1093750000000000000000000000000000000000000000 * l9GapLo * s ^ 6
      + (460009372169722199236780214348450025182712048390594587 : ℝ)
      / 70875000000000000000000000000000000000000000 * l9GapLo * s ^ 7
      + (73520529927500009951975395032778117101858075409 : ℝ)
      / 73828125000000000000000000000000000000 * l9GapLo * s ^ 8
      + (10017400146537794665534417492438414061321437 : ℝ) / 88593750000000000000000000000000000
      * l9GapLo * s ^ 9 + (249363068766001224564446944856194109 : ℝ) / 26367187500000000000000000000
      * l9GapLo * s ^ 10 + (513108839996620155454475228893769 : ℝ) / 885937500000000000000000000
      * l9GapLo * s ^ 11 + (47500656046941512929186261 : ℝ) / 1845703125000000000000 * l9GapLo
      * s ^ 12 + (1786445118165450903593 : ℝ) / 2214843750000000000 * l9GapLo * s ^ 13
      + (42704359189259 : ℝ) / 2636718750000 * l9GapLo * s ^ 14 + (6872359483 : ℝ) / 44296875000
      * l9GapLo * s ^ 15 := by
    positivity
  linarith

private theorem l9Sp2Trip_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (2 : ℝ)) : 0 ≤ l9Sp2TripLow s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (32768 : ℝ) * l9Sp2TripLow s =
      (471846166372496722450586673992964722007721899590037831 : ℝ)
      / 39062500000000000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 15
      + (369823161232548896616959950649276772319494711287328271350153 : ℝ)
      / 781250000000000000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 14
      + (759234241220495489232645202631555538493668147912642287165597509 : ℝ)
      / 82031250000000000000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 13
      + (32312247953770215504946105501702678747218341408979224640707147 : ℝ)
      / 390625000000000000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 12
      + (18364176338298660750713793618715835482125993089442304948374512029 : ℝ)
      / 41015625000000000000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 11
      + (1209923115364501086771375855574990664602306233940678817661458416571 : ℝ)
      / 738281250000000000000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 10
      + (3165614527889048904656241233824923042424793972346750104358057570679 : ℝ)
      / 738281250000000000000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s) ^ 9
      + (169411230077874650891059711692441138498698425083866436589602531533 : ℝ)
      / 20507812500000000000000000000000000000000000000000000000 * s ^ 7 * ((2 : ℝ) - s) ^ 8
      + (1097114564593218527838375197393837405884152078668121942626812324363 : ℝ)
      / 92285156250000000000000000000000000000000000000000000000 * s ^ 8 * ((2 : ℝ) - s) ^ 7
      + (378553933551541470598422684388111406265184680210664517639277866167 : ℝ)
      / 29531250000000000000000000000000000000000000000000000000 * s ^ 9 * ((2 : ℝ) - s) ^ 6
      + (361467657935436721398043569697674563526400656977836170925848311231 : ℝ)
      / 35156250000000000000000000000000000000000000000000000000 * s ^ 10 * ((2 : ℝ) - s) ^ 5
      + (317510402481510190511449505291526832048212073445118195213803090821 : ℝ)
      / 52734375000000000000000000000000000000000000000000000000 * s ^ 11 * ((2 : ℝ) - s) ^ 4
      + (918118377976024205171197497016520058295740772767618877815684282041 : ℝ)
      / 369140625000000000000000000000000000000000000000000000000 * s ^ 12 * ((2 : ℝ) - s) ^ 3
      + (167905224595554898205035437144471489501666910025068711425893390383 : ℝ)
      / 246093750000000000000000000000000000000000000000000000000 * s ^ 13 * ((2 : ℝ) - s) ^ 2
      + (27268595459141398100332622216801386322702332134801975712295722651 : ℝ)
      / 246093750000000000000000000000000000000000000000000000000 * s ^ 14 * ((2 : ℝ) - s)
      + (3527394518140344671846891430274418069426301639622908668566061 : ℝ)
      / 439453125000000000000000000000000000000000000000000000 * s ^ 15 := by
    unfold l9Sp2TripLow
    ring
  have hprod : 0 ≤ (32768 : ℝ) * l9Sp2TripLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp2Trip_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s)
    (hh : s ≤ (4 : ℝ)) : 0 ≤ l9Sp2TripLow s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (32768 : ℝ) * l9Sp2TripLow s =
      (3527394518140344671846891430274418069426301639622908668566061 : ℝ)
      / 439453125000000000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 15
      + (31991632445616392386695153811808837243659535410862889919614102149 : ℝ)
      / 246093750000000000000000000000000000000000000000000000000 * (s - (2 : ℝ))
      * ((4 : ℝ) - s) ^ 14 + (15601849493746987880940725298305053493004517059328100688556713557 : ℝ)
      / 16406250000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2
      * ((4 : ℝ) - s) ^ 13 + (30537874784506626613652561169027435783033105318383753477765629781 : ℝ)
      / 7382812500000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3
      * ((4 : ℝ) - s) ^ 12
      + (4370320763131563079009428772510772188923192454476134604976117708039 : ℝ)
      / 369140625000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4
      * ((4 : ℝ) - s) ^ 11
      + (17202952652943576016498779052728605946194795169186476029075238571113 : ℝ)
      / 738281250000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5
      * ((4 : ℝ) - s) ^ 10
      + (23727811054693365928594150091643666825132082774754848459887641078683 : ℝ)
      / 738281250000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6
      * ((4 : ℝ) - s) ^ 9
      + (11788401571379868084228608353929980757257601589481846208053025036773 : ℝ)
      / 369140625000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7
      * ((4 : ℝ) - s) ^ 8
      + (4866813753609703239125639019848056368098789912241395076117586058641 : ℝ)
      / 184570312500000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 8
      * ((4 : ℝ) - s) ^ 7
      + (2149543931703579241315095016010768888025370565525444526087796738393 : ℝ)
      / 82031250000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 9
      * ((4 : ℝ) - s) ^ 6 + (230421940052401105739668297920642191441719930054854413992407342527 : ℝ)
      / 7031250000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 10
      * ((4 : ℝ) - s) ^ 5 + (596164517675008723637739724309596642799792546029762258476291117 : ℝ)
      / 17166137695312500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 11
      * ((4 : ℝ) - s) ^ 4
      + (1042757535008896978209051381791427369495914011989793542826631172167 : ℝ)
      / 41015625000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 12
      * ((4 : ℝ) - s) ^ 3 + (325591454737812909551927640096035135628426927690643883334618233157 : ℝ)
      / 27343750000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 13
      * ((4 : ℝ) - s) ^ 2 + (12620085760098452565952960143604371617340625311382887242782047681 : ℝ)
      / 3906250000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 14 * ((4 : ℝ) - s)
      + (758269798472509774319632425139247286841964019256239843218300709 : ℝ)
      / 1953125000000000000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 15 := by
    unfold l9Sp2TripLow
    ring
  have hprod : 0 ≤ (32768 : ℝ) * l9Sp2TripLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp2Trip_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ l9Sp2TripLow s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : l9Sp2TripLow s =
      (758269798472509774319632425139247286841964019256239843218300709 : ℝ)
      / 1953125000000000000000000000000000000000000000000000000
      + (10128008194076840663636012610573046987918295266304308053766973589 : ℝ)
      / 7812500000000000000000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (203479654002753926338397210977500228786732755481793503072879602649 : ℝ)
      / 109375000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2
      + (246525906504607112454786002536394260332204898472392561835520544847 : ℝ)
      / 164062500000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3
      + (76107230485056174481810983317499075343047308667446578463457156343 : ℝ)
      / 98437500000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4
      + (19112089521374571594538962308111597018050523044170522969591497581 : ℝ)
      / 70312500000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5
      + (3192152177930659242439535256127418157795857660043580110269207353 : ℝ)
      / 46875000000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6
      + (29453545628775693010452923674662651650058590956474594744216373 : ℝ)
      / 2362500000000000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7
      + (12484843033167195014064494107637626824743055786975545933 : ℝ)
      / 7382812500000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 8
      + (504922004538739041231302312015171122214847232317523 : ℝ)
      / 2953125000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 9
      + (26447891512451340274712980934334759744645259 : ℝ)
      / 2050781250000000000000000000000000000000 * (s - (4 : ℝ)) ^ 10
      + (1018666461386059235483143680281706093131 : ℝ) / 1406250000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 11 + (88462095023991356256747691859839 : ℝ)
      / 2929687500000000000000000000000 * (s - (4 : ℝ)) ^ 12 + (67962642505440512196510859847 : ℝ)
      / 73828125000000000000000000000 * (s - (4 : ℝ)) ^ 13 + (5047104560125276883383 : ℝ)
      / 263671875000000000000000 * (s - (4 : ℝ)) ^ 14 + (305670478022715157 : ℝ)
      / 1476562500000000000000 * (s - (4 : ℝ)) ^ 15 := by
    unfold l9Sp2TripLow
    ring
  rw [key]
  positivity

private theorem l9Sp2Trip_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2TripLow s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact l9Sp2Trip_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact l9Sp2Trip_iv1 h0.le h1
  exact l9Sp2Trip_tail h1.le

private theorem l9Sp2Trip_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2TripVal s := by
  rw [l9Sp2Trip_eq]
  exact le_trans (l9Sp2Trip_low_nonneg hs) (l9Sp2Trip_low_le hs)

private def l9Sp2TailB0 (q : ℝ) : ℝ :=
  l9Bern0 (l9T 0 ((9 : ℝ) + q)) (l9T 1 ((9 : ℝ) + q)) (l9T 2 ((9 : ℝ) + q)) (l9T 3 ((9 : ℝ) + q))
      (l9T 4 ((9 : ℝ) + q)) (6 : ℝ)
    (((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ))

private def l9Sp2Tail0Exact (s : ℝ) : ℝ :=
  ((-200752993938643486252281570683315664511294257075343 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (4733474661946331189242465970613120348849540247 : ℝ)
    / 125000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-18300742237903749031307723112270429120163797 : ℝ) / 546875000000000000000000000000000000000
    + (198382071516092125742453461146567892731114781729 : ℝ)
    / 7875000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-27294469196153393386327023993978825840054599 : ℝ) / 3281250000000000000000000000000000000000
    + (341070938851859142249971942340131002271 : ℝ) / 46875000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-378002225295661480851340685448263 : ℝ)
    / 390625000000000000000000000000 + (1507224595950082153882305585825131002271 : ℝ)
    / 1265625000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-489757837630044065009425310448263 : ℝ) / 14062500000000000000000000000000
    + (4516546324722657801208749737 : ℝ) / 37500000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (227198226904916952842049 : ℝ) / 62500000000000000000000 + (12893289699853055305618749737 : ℝ)
    / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 5 + ((509584410518170984280683 : ℝ)
    / 1125000000000000000000000 + (3630593071778435187 : ℝ) / 12500000000000000000 * Real.sqrt
    2) * s ^ 6 + ((4017145076079 : ℝ) / 218750000000000 + (1515820316992811729 : ℝ)
    / 262500000000000000000 * Real.sqrt 2) * s ^ 7 + ((1339048358693 : ℝ) / 5250000000000000
    + (6063941 : ℝ) / 125000000000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (6063941 : ℝ)
    / 10125000000000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp2Tail0_eq (s : ℝ) : l9Sp2TailB0 s = l9Sp2Tail0Exact s := by
  simp only [l9Sp2TailB0, l9Sp2Tail0Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern0, bern4E0]
  ring

private def l9Sp2Tail0Low (s : ℝ) : ℝ :=
  (713279831340890144312219762127553369471062400537911617 : ℝ)
    / 37500000000000000000000000000000000000000000000000000
    + (567464261443292195883662587177666164932506240344469264591 : ℝ)
    / 262500000000000000000000000000000000000000000000000000 * s
    + (64698311256663774817879538386781170853358639099589 : ℝ)
    / 32812500000000000000000000000000000000000000000 * s ^ 2
    + (30227008505743545319257136246211205686453315671409 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (1524402050144512955383028928914360779007 : ℝ) / 11250000000000000000000000000000000000
    * s ^ 4 + (812273909451012504534101471420942353223 : ℝ) / 56250000000000000000000000000000000000
    * s ^ 5 + (9716834670581769586243114401871 : ℝ) / 11250000000000000000000000000000 * s ^ 6
    + (232142258056734230698393634591 : ℝ) / 8750000000000000000000000000000 * s ^ 7
    + (84961403902234150357 : ℝ) / 262500000000000000000000 * s ^ 8 + (285856920120383339 : ℝ)
    / 337500000000000000000000 * s ^ 9

private theorem l9Sp2Tail0_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp2Tail0Low s ≤ l9Sp2Tail0Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp2Tail0Exact s - l9Sp2Tail0Low s =
      (4733474661946331189242465970613120348849540247 : ℝ)
      / 125000000000000000000000000000000000000000 * l9GapLo
      + (198382071516092125742453461146567892731114781729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (341070938851859142249971942340131002271 : ℝ) / 46875000000000000000000000000000000
      * l9GapLo * s ^ 2 + (1507224595950082153882305585825131002271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3 + (4516546324722657801208749737 : ℝ)
      / 37500000000000000000000000 * l9GapLo * s ^ 4 + (12893289699853055305618749737 : ℝ)
      / 1687500000000000000000000000 * l9GapLo * s ^ 5 + (3630593071778435187 : ℝ)
      / 12500000000000000000 * l9GapLo * s ^ 6 + (1515820316992811729 : ℝ) / 262500000000000000000
      * l9GapLo * s ^ 7 + (6063941 : ℝ) / 125000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ)
      / 10125000000000 * l9GapLo * s ^ 9 := by
    unfold l9Sp2Tail0Exact l9Sp2Tail0Low l9GapLo
    ring
  have hrem : 0 ≤
      (4733474661946331189242465970613120348849540247 : ℝ)
      / 125000000000000000000000000000000000000000 * l9GapLo
      + (198382071516092125742453461146567892731114781729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (341070938851859142249971942340131002271 : ℝ) / 46875000000000000000000000000000000
      * l9GapLo * s ^ 2 + (1507224595950082153882305585825131002271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3 + (4516546324722657801208749737 : ℝ)
      / 37500000000000000000000000 * l9GapLo * s ^ 4 + (12893289699853055305618749737 : ℝ)
      / 1687500000000000000000000000 * l9GapLo * s ^ 5 + (3630593071778435187 : ℝ)
      / 12500000000000000000 * l9GapLo * s ^ 6 + (1515820316992811729 : ℝ) / 262500000000000000000
      * l9GapLo * s ^ 7 + (6063941 : ℝ) / 125000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ)
      / 10125000000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp2Tail0_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp2Tail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp2Tail0Low s =
      (713279831340890144312219762127553369471062400537911617 : ℝ)
      / 37500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (306200445408884137487666216095851013604591585789178848231 : ℝ)
      / 131250000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (1309261774774388020494754096142930533848406690122004961053 : ℝ)
      / 65625000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (1616752965186123259397079695773896639488987272984327169233 : ℝ)
      / 21093750000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (1904591661795900281730719239542497033225535642158354494141 : ℝ)
      / 11250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (6586067490225286203688486597766237193788303529136112132239 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (17500371620909743219513208610753968904920416265721482058251 : ℝ)
      / 84375000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (2825472582508627624930432488820629803341436308060295481503 : ℝ)
      / 24609375000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (28589804038776552508758530979259205619890141285897687645797 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (18824523467042789624502641375280207919014725058894323513 : ℝ)
      / 3750000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp2Tail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp2Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp2Tail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp2Tail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp2Tail0Low s =
      (18824523467042789624502641375280207919014725058894323513 : ℝ)
      / 3750000000000000000000000000000000000000000000000000
      + (6988545313934319881551461220020387347047689075412583793773 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (50126096761339418611819507566311007694451912699863 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (59953797839267321425785191221561241270730815671409 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (249313096607757625215329962991996313223 : ℝ) / 1125000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (1136143694248274051120081044146857353223 : ℝ)
      / 56250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (396962302571713190543541903773 : ℝ) / 375000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (765196296668327085729980903773 : ℝ) / 26250000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (2898746744769227791 : ℝ) / 8750000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (285856920120383339 : ℝ) / 337500000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp2Tail0Low
    ring
  rw [key]
  positivity

private theorem l9Sp2Tail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2Tail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp2Tail0_iv0 hs h0
  exact l9Sp2Tail0_tail h0.le

private theorem l9Sp2Tail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2TailB0 s := by
  rw [l9Sp2Tail0_eq]
  exact le_trans (l9Sp2Tail0_low_nonneg hs) (l9Sp2Tail0_low_le hs)

private def l9Sp2TailB1 (q : ℝ) : ℝ :=
  l9Bern1 (l9T 0 ((9 : ℝ) + q)) (l9T 1 ((9 : ℝ) + q)) (l9T 2 ((9 : ℝ) + q)) (l9T 3 ((9 : ℝ) + q))
      (l9T 4 ((9 : ℝ) + q)) (6 : ℝ)
    (((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ))

private def l9Sp2Tail1Exact (s : ℝ) : ℝ :=
  ((-200752993938643486252281570683315664511294257075343 : ℝ)
    / 937500000000000000000000000000000000000000000
    + (4733474661946331189242465970613120348849540247 : ℝ)
    / 31250000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-453981514472641017753575968722844642499430631 : ℝ) / 3281250000000000000000000000000000000000
    + (205227429622814391036830441003598847102332781729 : ℝ)
    / 1968750000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-365966759503122666413003755591566939296154691 : ℝ) / 9843750000000000000000000000000000000000
    + (1977794522154365866651889235231582961523 : ℝ) / 61523437500000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-6098845026588823574779559154335947 : ℝ)
    / 1171875000000000000000000000000 + (51379321684461432494463928921015660458791 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-18565285143457750062709472300783 : ℝ) / 48828125000000000000000000000
    + (465676791994652921176200649 : ℝ) / 703125000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-1385002622624564179364927 : ℝ) / 125000000000000000000000
    + (40370720787677785573496776223 : ℝ) / 843750000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (172592754888208567407043 : ℝ) / 1125000000000000000000000 + (57200541107931956023 : ℝ)
    / 28125000000000000000 * Real.sqrt 2) * s ^ 6 + ((46829619047273 : ℝ) / 4375000000000000
    + (97764495883536791089 : ℝ) / 2362500000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-1059094678283 : ℝ) / 13125000000000000 + (65690909 : ℝ) / 328125000000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (88199857 : ℝ) / 35437500000000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp2Tail1_eq (s : ℝ) : l9Sp2TailB1 s = l9Sp2Tail1Exact s := by
  simp only [l9Sp2TailB1, l9Sp2Tail1Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern1, bern4E0, bern4E1]
  ring

private def l9Sp2Tail1Low (s : ℝ) : ℝ :=
  (713279831340890144312219762127553369471062400537911617 : ℝ)
    / 9375000000000000000000000000000000000000000000000000
    + (594883521977806490711753153721695268378553886206691264591 : ℝ)
    / 65625000000000000000000000000000000000000000000000000 * s
    + (50973158991728097424482718760021848134866965193951 : ℝ)
    / 6152343750000000000000000000000000000000000000 * s ^ 2
    + (126447929288213739512074481028934610552310327110927 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (13040877628466666824843504305097359271 : ℝ) / 23437500000000000000000000000000000 * s ^ 4
    + (1591468438595686844163153737001318117617 : ℝ) / 28125000000000000000000000000000000000
    * s ^ 5 + (8520859988194529237602508265451 : ℝ) / 2812500000000000000000000000000 * s ^ 6
    + (5451595676076372865364438724031 : ℝ) / 78750000000000000000000000000000 * s ^ 7
    + (6642360747513849433 : ℝ) / 32812500000000000000000 * s ^ 8 + (593968733183307529 : ℝ)
    / 168750000000000000000000 * s ^ 9

private theorem l9Sp2Tail1_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp2Tail1Low s ≤ l9Sp2Tail1Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp2Tail1Exact s - l9Sp2Tail1Low s =
      (4733474661946331189242465970613120348849540247 : ℝ)
      / 31250000000000000000000000000000000000000 * l9GapLo
      + (205227429622814391036830441003598847102332781729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (1977794522154365866651889235231582961523 : ℝ) / 61523437500000000000000000000000000
      * l9GapLo * s ^ 2 + (51379321684461432494463928921015660458791 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3 + (465676791994652921176200649 : ℝ)
      / 703125000000000000000000 * l9GapLo * s ^ 4 + (40370720787677785573496776223 : ℝ)
      / 843750000000000000000000000 * l9GapLo * s ^ 5 + (57200541107931956023 : ℝ)
      / 28125000000000000000 * l9GapLo * s ^ 6 + (97764495883536791089 : ℝ) / 2362500000000000000000
      * l9GapLo * s ^ 7 + (65690909 : ℝ) / 328125000000 * l9GapLo * s ^ 8 + (88199857 : ℝ)
      / 35437500000000 * l9GapLo * s ^ 9 := by
    unfold l9Sp2Tail1Exact l9Sp2Tail1Low l9GapLo
    ring
  have hrem : 0 ≤
      (4733474661946331189242465970613120348849540247 : ℝ)
      / 31250000000000000000000000000000000000000 * l9GapLo
      + (205227429622814391036830441003598847102332781729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (1977794522154365866651889235231582961523 : ℝ) / 61523437500000000000000000000000000
      * l9GapLo * s ^ 2 + (51379321684461432494463928921015660458791 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3 + (465676791994652921176200649 : ℝ)
      / 703125000000000000000000 * l9GapLo * s ^ 4 + (40370720787677785573496776223 : ℝ)
      / 843750000000000000000000000 * l9GapLo * s ^ 5 + (57200541107931956023 : ℝ)
      / 28125000000000000000 * l9GapLo * s ^ 6 + (97764495883536791089 : ℝ) / 2362500000000000000000
      * l9GapLo * s ^ 7 + (65690909 : ℝ) / 328125000000 * l9GapLo * s ^ 8 + (88199857 : ℝ)
      / 35437500000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp2Tail1_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp2Tail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp2Tail1Low s =
      (713279831340890144312219762127553369471062400537911617 : ℝ)
      / 9375000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (319910075676141284901711499367865565327615408720289848231 : ℝ)
      / 32812500000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (4111896291924091960941390207452453982180289832493420883159 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (1693835341592316965406102602323089165687494524443043544233 : ℝ)
      / 5273437500000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (1996168833722712456262054588964885430902702482342692494141 : ℝ)
      / 2812500000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (2301345575112423322227818139432958375488509406312124877413 : ℝ)
      / 2343750000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (18346177866035352677070600382293461369642990839805498058251 : ℝ)
      / 21093750000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (329093235055710525370828716972103214943107246959266282667 : ℝ)
      / 683593750000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (29964638704914207500146615127797347967265489425213235645797 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (59173637824142709878369368601753006299820914977458970539 : ℝ)
      / 2812500000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp2Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp2Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp2Tail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp2Tail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp2Tail1Low s =
      (59173637824142709878369368601753006299820914977458970539 : ℝ)
      / 2812500000000000000000000000000000000000000000000000
      + (7314753124295699723226087091307046001621687010585915793773 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (417930937357060019911655834200451804103967746575941 : ℝ)
      / 19687500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (246873240930811051922518638786366250317765327110927 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (554512895695707025277988768333143538073 : ℝ) / 625000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (2143938312117208909140430523358610617617 : ℝ)
      / 28125000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (7920425703387289858498734357167 : ℝ) / 2250000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (5589107677146118340965238724031 : ℝ) / 78750000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (6145444824467710087 : ℝ) / 26250000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (593968733183307529 : ℝ) / 168750000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp2Tail1Low
    ring
  rw [key]
  positivity

private theorem l9Sp2Tail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2Tail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp2Tail1_iv0 hs h0
  exact l9Sp2Tail1_tail h0.le

private theorem l9Sp2Tail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2TailB1 s := by
  rw [l9Sp2Tail1_eq]
  exact le_trans (l9Sp2Tail1_low_nonneg hs) (l9Sp2Tail1_low_le hs)

private def l9Sp2TailB2 (q : ℝ) : ℝ :=
  l9Bern2 (l9T 0 ((9 : ℝ) + q)) (l9T 1 ((9 : ℝ) + q)) (l9T 2 ((9 : ℝ) + q)) (l9T 3 ((9 : ℝ) + q))
      (l9T 4 ((9 : ℝ) + q)) (6 : ℝ)
    (((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ))

private def l9Sp2Tail2Exact (s : ℝ) : ℝ :=
  ((-200752993938643486252281570683315664511294257075343 : ℝ)
    / 625000000000000000000000000000000000000000000
    + (14200423985838993567727397911839361046548620741 : ℝ)
    / 62500000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-234372607617796029377883291375599493057465067 : ℝ) / 1093750000000000000000000000000000000000
    + (212072787729536656331207420860629801473550781729 : ℝ)
    / 1312500000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-201972440931958574027446221121471952755827097 : ℝ) / 3281250000000000000000000000000000000000
    + (8652314176068383178256997561339287644493 : ℝ) / 164062500000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-7612479049606709109105409188852733 : ℝ)
    / 781250000000000000000000000000 + (30168009808087574139793620780275076426997 : ℝ)
    / 2953125000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-4273463690149745847168078132288973 : ℝ) / 4687500000000000000000000000000
    + (141327472068326357830724383699 : ℝ) / 112500000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-3929681929572663852606967 : ℝ) / 75000000000000000000000
    + (165997035814756214495553726361 : ℝ) / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-59387425674183923044189 : ℝ) / 28125000000000000000000 + (541544304604208134721 : ℝ)
    / 112500000000000000000 * Real.sqrt 2) * s ^ 6 + ((-327279165182933 : ℝ) / 4375000000000000
    + (44695589021009148599 : ℝ) / 295312500000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-2780292366149 : ℝ) / 1640625000000000 + (4946909687 : ℝ) / 1312500000000 * Real.sqrt
    2) * s ^ 8 + ((0 : ℝ) + (52940183 : ℝ) / 738281250000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp2Tail2_eq (s : ℝ) : l9Sp2TailB2 s = l9Sp2Tail2Exact s := by
  simp only [l9Sp2TailB2, l9Sp2Tail2Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern2, bern4E0, bern4E1, bern4E2]
  ring

private def l9Sp2Tail2Low (s : ℝ) : ℝ :=
  (713279831340890144312219762127553369471062400537911617 : ℝ)
    / 6250000000000000000000000000000000000000000000000000
    + (622302782512320785539843720265724371824601532068913264591 : ℝ)
    / 43750000000000000000000000000000000000000000000000000 * s
    + (213759800708419087387670019252843893016521679252841 : ℝ)
    / 16406250000000000000000000000000000000000000000 * s ^ 2
    + (66137322918072703946431324221001638677844945768109 : ℝ)
    / 14062500000000000000000000000000000000000000000 * s ^ 3
    + (3243469972363353007317406697788339860221 : ℝ) / 3750000000000000000000000000000000000 * s ^ 4
    + (4877913864902064161039870346090599554519 : ℝ) / 56250000000000000000000000000000000000
    * s ^ 5 + (52830959749876588691996229604877 : ℝ) / 11250000000000000000000000000000 * s ^ 6
    + (1370592150725961043751749487321 : ℝ) / 9843750000000000000000000000000 * s ^ 7
    + (477175287825573167819 : ℝ) / 131250000000000000000000 * s ^ 8 + (356517737109284351 : ℝ)
    / 3515625000000000000000 * s ^ 9

private theorem l9Sp2Tail2_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp2Tail2Low s ≤ l9Sp2Tail2Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp2Tail2Exact s - l9Sp2Tail2Low s =
      (14200423985838993567727397911839361046548620741 : ℝ)
      / 62500000000000000000000000000000000000000 * l9GapLo
      + (212072787729536656331207420860629801473550781729 : ℝ)
      / 1312500000000000000000000000000000000000000 * l9GapLo * s
      + (8652314176068383178256997561339287644493 : ℝ) / 164062500000000000000000000000000000
      * l9GapLo * s ^ 2 + (30168009808087574139793620780275076426997 : ℝ)
      / 2953125000000000000000000000000000000 * l9GapLo * s ^ 3
      + (141327472068326357830724383699 : ℝ) / 112500000000000000000000000 * l9GapLo * s ^ 4
      + (165997035814756214495553726361 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (541544304604208134721 : ℝ) / 112500000000000000000 * l9GapLo * s ^ 6
      + (44695589021009148599 : ℝ) / 295312500000000000000 * l9GapLo * s ^ 7 + (4946909687 : ℝ)
      / 1312500000000 * l9GapLo * s ^ 8 + (52940183 : ℝ) / 738281250000 * l9GapLo * s ^ 9 := by
    unfold l9Sp2Tail2Exact l9Sp2Tail2Low l9GapLo
    ring
  have hrem : 0 ≤
      (14200423985838993567727397911839361046548620741 : ℝ)
      / 62500000000000000000000000000000000000000 * l9GapLo
      + (212072787729536656331207420860629801473550781729 : ℝ)
      / 1312500000000000000000000000000000000000000 * l9GapLo * s
      + (8652314176068383178256997561339287644493 : ℝ) / 164062500000000000000000000000000000
      * l9GapLo * s ^ 2 + (30168009808087574139793620780275076426997 : ℝ)
      / 2953125000000000000000000000000000000 * l9GapLo * s ^ 3
      + (141327472068326357830724383699 : ℝ) / 112500000000000000000000000 * l9GapLo * s ^ 4
      + (165997035814756214495553726361 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (541544304604208134721 : ℝ) / 112500000000000000000 * l9GapLo * s ^ 6
      + (44695589021009148599 : ℝ) / 295312500000000000000 * l9GapLo * s ^ 7 + (4946909687 : ℝ)
      / 1312500000000 * l9GapLo * s ^ 8 + (52940183 : ℝ) / 738281250000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp2Tail2_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp2Tail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp2Tail2Low s =
      (713279831340890144312219762127553369471062400537911617 : ℝ)
      / 6250000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (333619705943398432315756782639880117050639231651400848231 : ℝ)
      / 21875000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (4296146184614191125289411895142141603810683344620826883159 : ℝ)
      / 32812500000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (1771057764475725633851513614292922982507104900901759919233 : ℝ)
      / 3515625000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (696014590225033727380612881526226944619029440842343498047 : ℝ)
      / 625000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (21670915844184061596313029792612355139229678726209911396717 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (19198374529487444225222231178630655284288214163889514058251 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (9298961030030840810529029345781981563321987724119492819509 : ℝ)
      / 12304687500000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (94078008427887678935589220254961439835657552693586350937391 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (185776529336843546052219262433827542018272964334704911617 : ℝ)
      / 5625000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp2Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp2Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp2Tail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp2Tail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp2Tail2Low s =
      (185776529336843546052219262433827542018272964334704911617 : ℝ)
      / 5625000000000000000000000000000000000000000000000000
      + (22961205054323755077308915078349911635854414837277743381319 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (654976973336560525190385917928864861354552787329467 : ℝ)
      / 19687500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (128376443608747994386828443767541210467457445768109 : ℝ)
      / 14062500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (858812147997103686532185614612311896399 : ℝ) / 625000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (6639484662151303220329239172715429554519 : ℝ)
      / 56250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (4335783307613375218554975033563 : ℝ) / 750000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (1692834311321920807023949487321 : ℝ) / 9843750000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (119393049498858541951 : ℝ) / 26250000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (356517737109284351 : ℝ) / 3515625000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp2Tail2Low
    ring
  rw [key]
  positivity

private theorem l9Sp2Tail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2Tail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp2Tail2_iv0 hs h0
  exact l9Sp2Tail2_tail h0.le

private theorem l9Sp2Tail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2TailB2 s := by
  rw [l9Sp2Tail2_eq]
  exact le_trans (l9Sp2Tail2_low_nonneg hs) (l9Sp2Tail2_low_le hs)

private def l9Sp2TailB3 (q : ℝ) : ℝ :=
  l9Bern3 (l9T 0 ((9 : ℝ) + q)) (l9T 1 ((9 : ℝ) + q)) (l9T 2 ((9 : ℝ) + q)) (l9T 3 ((9 : ℝ) + q))
      (l9T 4 ((9 : ℝ) + q)) (6 : ℝ)
    (((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ))

private def l9Sp2Tail3Exact (s : ℝ) : ℝ :=
  ((-200752993938643486252281570683315664511294257075343 : ℝ)
    / 937500000000000000000000000000000000000000000
    + (4733474661946331189242465970613120348849540247 : ℝ)
    / 31250000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-161169638666181033252652398926517776576809879 : ℝ) / 1093750000000000000000000000000000000000
    + (218918145836258921625584400717660755844768781729 : ℝ)
    / 1968750000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-49051999715136018395732260875764089858572633 : ℝ) / 1093750000000000000000000000000000000000
    + (1564316329706966853699622108396936407149 : ℝ) / 41015625000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-1512693188537789640336592027217419 : ℝ)
    / 195312500000000000000000000000 + (69063196449962073128958103071707145249197 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-5773803571899411889888075990075189 : ℝ) / 7031250000000000000000000000000
    + (56582755697596742990493726361 : ℝ) / 56250000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-265309540389165169812587 : ℝ) / 4687500000000000000000 + (34994664950477852497565448583 : ℝ)
    / 421875000000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-19520573916702036598607 : ℝ)
    / 7031250000000000000000 + (31361011124141357617 : ℝ) / 7031250000000000000 * Real.sqrt
    2) * s ^ 6 + ((-26834660533531 : ℝ) / 273437500000000 + (12400084705311980027 : ℝ)
    / 73828125000000000000 * Real.sqrt 2) * s ^ 7 + ((-2155533117131 : ℝ) / 1230468750000000
    + (63974999 : ℝ) / 13671875000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (77768519 : ℝ)
    / 1107421875000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp2Tail3_eq (s : ℝ) : l9Sp2TailB3 s = l9Sp2Tail3Exact s := by
  simp only [l9Sp2TailB3, l9Sp2Tail3Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern3, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9Sp2Tail3Low (s : ℝ) : ℝ :=
  (713279831340890144312219762127553369471062400537911617 : ℝ)
    / 9375000000000000000000000000000000000000000000000000
    + (649722043046835080367934286809753475270649177931135264591 : ℝ)
    / 65625000000000000000000000000000000000000000000000000 * s
    + (12427579333028412084603113766589611888402076262771 : ℝ)
    / 1367187500000000000000000000000000000000000000 * s ^ 2
    + (138354028800408870502030842842545121905951955961509 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (3382967192861440923319085188152427463557 : ℝ) / 5625000000000000000000000000000000000 * s ^ 4
    + (853735704951166604374553493093049954057 : ℝ) / 14062500000000000000000000000000000000 * s ^ 5
    + (2483059334469511106437870407229 : ℝ) / 703125000000000000000000000000 * s ^ 6
    + (343033654024521231207398626133 : ℝ) / 2460937500000000000000000000000 * s ^ 7
    + (59871548943256468867 : ℝ) / 12304687500000000000000 * s ^ 8 + (523720449024900143 : ℝ)
    / 5273437500000000000000 * s ^ 9

private theorem l9Sp2Tail3_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp2Tail3Low s ≤ l9Sp2Tail3Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp2Tail3Exact s - l9Sp2Tail3Low s =
      (4733474661946331189242465970613120348849540247 : ℝ)
      / 31250000000000000000000000000000000000000 * l9GapLo
      + (218918145836258921625584400717660755844768781729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (1564316329706966853699622108396936407149 : ℝ) / 41015625000000000000000000000000000
      * l9GapLo * s ^ 2 + (69063196449962073128958103071707145249197 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (56582755697596742990493726361 : ℝ) / 56250000000000000000000000 * l9GapLo * s ^ 4
      + (34994664950477852497565448583 : ℝ) / 421875000000000000000000000 * l9GapLo * s ^ 5
      + (31361011124141357617 : ℝ) / 7031250000000000000 * l9GapLo * s ^ 6
      + (12400084705311980027 : ℝ) / 73828125000000000000 * l9GapLo * s ^ 7 + (63974999 : ℝ)
      / 13671875000 * l9GapLo * s ^ 8 + (77768519 : ℝ) / 1107421875000 * l9GapLo * s ^ 9 := by
    unfold l9Sp2Tail3Exact l9Sp2Tail3Low l9GapLo
    ring
  have hrem : 0 ≤
      (4733474661946331189242465970613120348849540247 : ℝ)
      / 31250000000000000000000000000000000000000 * l9GapLo
      + (218918145836258921625584400717660755844768781729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (1564316329706966853699622108396936407149 : ℝ) / 41015625000000000000000000000000000
      * l9GapLo * s ^ 2 + (69063196449962073128958103071707145249197 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (56582755697596742990493726361 : ℝ) / 56250000000000000000000000 * l9GapLo * s ^ 4
      + (34994664950477852497565448583 : ℝ) / 421875000000000000000000000 * l9GapLo * s ^ 5
      + (31361011124141357617 : ℝ) / 7031250000000000000 * l9GapLo * s ^ 6
      + (12400084705311980027 : ℝ) / 73828125000000000000 * l9GapLo * s ^ 7 + (63974999 : ℝ)
      / 13671875000 * l9GapLo * s ^ 8 + (77768519 : ℝ) / 1107421875000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp2Tail3_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp2Tail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp2Tail3Low s =
      (713279831340890144312219762127553369471062400537911617 : ℝ)
      / 9375000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (347329336210655579729802065911894668773663054582511848231 : ℝ)
      / 32812500000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (1493511667464487184842775783832618155478800202249410961053 : ℝ)
      / 16406250000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (1848415964478054225243642456135709877291568402360476294233 : ℝ)
      / 5273437500000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (2180199403240511511055370589799595354088693162711368494141 : ℝ)
      / 2812500000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (7544740031666973161953581062859196999246397598536899632239 : ℝ)
      / 7031250000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (20056297966547936034187722711628002980106086237973530058251 : ℝ)
      / 21093750000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (3238735581774533670248298124176193623824528364279598669003 : ℝ)
      / 6152343750000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (32771021766749956817697952465251922433751225703844331645797 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (64720691319701667361126237064487706875854394579010970539 : ℝ)
      / 2812500000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp2Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp2Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp2Tail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp2Tail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp2Tail3Low s =
      (64720691319701667361126237064487706875854394579010970539 : ℝ)
      / 2812500000000000000000000000000000000000000000000000
      + (8003013764662093619811576885375332898037042880932579793773 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (91350132168672493128000753082636756390563527306003 : ℝ)
      / 3937500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (268652454406104072374208446944264044434371955961509 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (1805944897605536772306763904432215790557 : ℝ) / 1875000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (1196874612773691265347521777096489954057 : ℝ)
      / 14062500000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (654157357971368560128293531899 : ℝ) / 140625000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (49736292875261100421888736237 : ℝ) / 273437500000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (7086967837277937187 : ℝ) / 1230468750000000000000 * (s - (1 : ℝ)) ^ 8
      + (523720449024900143 : ℝ) / 5273437500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp2Tail3Low
    ring
  rw [key]
  positivity

private theorem l9Sp2Tail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2Tail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp2Tail3_iv0 hs h0
  exact l9Sp2Tail3_tail h0.le

private theorem l9Sp2Tail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2TailB3 s := by
  rw [l9Sp2Tail3_eq]
  exact le_trans (l9Sp2Tail3_low_nonneg hs) (l9Sp2Tail3_low_le hs)

private def l9Sp2TailB4 (q : ℝ) : ℝ :=
  l9Bern4 (l9T 0 ((9 : ℝ) + q)) (l9T 1 ((9 : ℝ) + q)) (l9T 2 ((9 : ℝ) + q)) (l9T 3 ((9 : ℝ) + q))
      (l9T 4 ((9 : ℝ) + q)) (6 : ℝ)
    (((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ))

private def l9Sp2Tail4Exact (s : ℝ) : ℝ :=
  ((-200752993938643486252281570683315664511294257075343 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (4733474661946331189242465970613120348849540247 : ℝ)
    / 125000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-24913630838074707038007390540395383667296457 : ℝ) / 656250000000000000000000000000000000000
    + (225763503942981186919961380574691710215986781729 : ℝ)
    / 7875000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-1196340265550109297332743681270914122356633 : ℝ) / 98437500000000000000000000000000000000
    + (2022385899027543459685952441610664848259 : ℝ) / 196875000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-1048911563007405324234790191206629 : ℝ)
    / 468750000000000000000000000000 + (193879165385102081268650305511216594111 : ℝ)
    / 88593750000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-3982620435667708997303133661623 : ℝ) / 15625000000000000000000000000
    + (8199522150420280533707230913 : ℝ) / 28125000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-8872545629741423221399 : ℝ) / 468750000000000000000 + (1046503558561755283402071767 : ℝ)
    / 42187500000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-340629685051564484651 : ℝ)
    / 351562500000000000000 + (328126432172448947 : ℝ) / 234375000000000000 * Real.sqrt 2) * s ^ 6
    + ((-2627009520871 : ℝ) / 82031250000000 + (40593932502347393 : ℝ) / 738281250000000000
    * Real.sqrt 2) * s ^ 7 + ((-23573820187 : ℝ) / 49218750000000 + (5827513 : ℝ) / 4101562500
    * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (775049 : ℝ) / 44296875000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp2Tail4_eq (s : ℝ) : l9Sp2TailB4 s = l9Sp2Tail4Exact s := by
  simp only [l9Sp2TailB4, l9Sp2Tail4Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern4, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9Sp2Tail4Low (s : ℝ) : ℝ :=
  (713279831340890144312219762127553369471062400537911617 : ℝ)
    / 37500000000000000000000000000000000000000000000000000
    + (677141303581349375196024853353782578716696823793357264591 : ℝ)
    / 262500000000000000000000000000000000000000000000000000 * s
    + (46740503565037876020697792135478951092722988241383 : ℝ)
    / 19687500000000000000000000000000000000000000000 * s ^ 2
    + (361629808286609528555542149622636107382741300967 : ℝ)
    / 421875000000000000000000000000000000000000000 * s ^ 3
    + (147571954862523724370774243372683918127 : ℝ) / 937500000000000000000000000000000000 * s ^ 4
    + (22715013963659125435143428221582353593 : ℝ) / 1406250000000000000000000000000000000 * s ^ 5
    + (71086318154794264120947597317 : ℝ) / 70312500000000000000000000000 * s ^ 6
    + (1125513473563767834727080047 : ℝ) / 24609375000000000000000000000 * s ^ 7
    + (1883058871171245743 : ℝ) / 1230468750000000000000 * s ^ 8 + (5219451463339553 : ℝ)
    / 210937500000000000000 * s ^ 9

private theorem l9Sp2Tail4_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp2Tail4Low s ≤ l9Sp2Tail4Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp2Tail4Exact s - l9Sp2Tail4Low s =
      (4733474661946331189242465970613120348849540247 : ℝ)
      / 125000000000000000000000000000000000000000 * l9GapLo
      + (225763503942981186919961380574691710215986781729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (2022385899027543459685952441610664848259 : ℝ) / 196875000000000000000000000000000000
      * l9GapLo * s ^ 2 + (193879165385102081268650305511216594111 : ℝ)
      / 88593750000000000000000000000000000 * l9GapLo * s ^ 3 + (8199522150420280533707230913 : ℝ)
      / 28125000000000000000000000 * l9GapLo * s ^ 4 + (1046503558561755283402071767 : ℝ)
      / 42187500000000000000000000 * l9GapLo * s ^ 5 + (328126432172448947 : ℝ) / 234375000000000000
      * l9GapLo * s ^ 6 + (40593932502347393 : ℝ) / 738281250000000000 * l9GapLo * s ^ 7
      + (5827513 : ℝ) / 4101562500 * l9GapLo * s ^ 8 + (775049 : ℝ) / 44296875000 * l9GapLo * s ^ 9
          := by
    unfold l9Sp2Tail4Exact l9Sp2Tail4Low l9GapLo
    ring
  have hrem : 0 ≤
      (4733474661946331189242465970613120348849540247 : ℝ)
      / 125000000000000000000000000000000000000000 * l9GapLo
      + (225763503942981186919961380574691710215986781729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (2022385899027543459685952441610664848259 : ℝ) / 196875000000000000000000000000000000
      * l9GapLo * s ^ 2 + (193879165385102081268650305511216594111 : ℝ)
      / 88593750000000000000000000000000000 * l9GapLo * s ^ 3 + (8199522150420280533707230913 : ℝ)
      / 28125000000000000000000000 * l9GapLo * s ^ 4 + (1046503558561755283402071767 : ℝ)
      / 42187500000000000000000000 * l9GapLo * s ^ 5 + (328126432172448947 : ℝ) / 234375000000000000
      * l9GapLo * s ^ 6 + (40593932502347393 : ℝ) / 738281250000000000 * l9GapLo * s ^ 7
      + (5827513 : ℝ) / 4101562500 * l9GapLo * s ^ 8 + (775049 : ℝ) / 44296875000 * l9GapLo * s ^ 9
          := by
    positivity
  linarith

private theorem l9Sp2Tail4_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp2Tail4Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp2Tail4Low s =
      (713279831340890144312219762127553369471062400537911617 : ℝ)
      / 37500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (361038966477912727143847349183909220496686877513622848231 : ℝ)
      / 131250000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (4665062745261903248658136576519592570057441618875638883159 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (1925905672241007700092818852303761637384635028819192669233 : ℝ)
      / 21093750000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (2272618781784586469435171095543341103597517002895706494141 : ℝ)
      / 11250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (7867209800968989503362441929141341030600042288337162132239 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (20919299786799171803285370693147956788346607062057546058251 : ℝ)
      / 84375000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (375434437723847889571281986368433033696062510150299970167 : ℝ)
      / 2734375000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (34196941605107628048942194883014996312861613843159879645797 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (67551135662109706197987973671467144909111134379786970539 : ℝ)
      / 11250000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp2Tail4Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp2Tail4Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp2Tail4_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp2Tail4Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp2Tail4Low s =
      (67551135662109706197987973671467144909111134379786970539 : ℝ)
      / 11250000000000000000000000000000000000000000000000000
      + (8360273862021486855790228530009304979878400816105911793773 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (119461177303090685598033666552148709313328770376763 : ℝ)
      / 19687500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (704647066791015510086885632064454220790341300967 : ℝ)
      / 421875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (79703323012126651893683765656897254479 : ℝ) / 312500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (32720888417495123483401635956022353593 : ℝ)
      / 1406250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (96755626460917121488289198257 : ℝ) / 70312500000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (1448724589097193276207080047 : ℝ) / 24609375000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (4314160145993144551 : ℝ) / 2460937500000000000000 * (s - (1 : ℝ)) ^ 8
      + (5219451463339553 : ℝ) / 210937500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp2Tail4Low
    ring
  rw [key]
  positivity

private theorem l9Sp2Tail4_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2Tail4Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp2Tail4_iv0 hs h0
  exact l9Sp2Tail4_tail h0.le

private theorem l9Sp2Tail4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp2TailB4 s := by
  rw [l9Sp2Tail4_eq]
  exact le_trans (l9Sp2Tail4_low_nonneg hs) (l9Sp2Tail4_low_le hs)

private def l9Sp4TripVal (s : ℝ) : ℝ :=
  l9WPoly ((5 : ℝ) + s) (l9Qsp ((5 : ℝ) + s) (4 : ℝ)) (l9Qsp2 ((5 : ℝ) + s) (4 : ℝ))
    (l9Qsp4 ((5 : ℝ) + s) (4 : ℝ)) 0 (((5 : ℝ) + s) * ((5 : ℝ) + s - 3) + (20 : ℝ))

private def l9Sp4TripExact (s : ℝ) : ℝ :=
  ((-22373504902333783505294874656682320002505543035803719649 : ℝ)
    / 3125000000000000000000000000000000000000000
    + (3955114274977483504866650712219250411470446956554814791 : ℝ)
    / 781250000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-50165124239659166384489688438413178883303604838062292125529 : ℝ)
    / 2187500000000000000000000000000000000000000000
    + (1773605010334709926125159253123132121631233524270311271581 : ℝ)
    / 109375000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-59898138910057045518807652916617681302969176463885444471881 : ℝ)
    / 2187500000000000000000000000000000000000000000
    + (21177189831083072675416940285104294009435342576055560102177 : ℝ)
    / 1093750000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-156536332248818376394264685344233983132327868623477363939281 : ℝ)
    / 8750000000000000000000000000000000000000000000
    + (20753980246649995368117452612601812176304602692988636094461 : ℝ)
    / 1640625000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-27926619421326157564304709568315533881030184328745752180319 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (1234193925159595753981279697217261507072483412717498478689 : ℝ)
    / 234375000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-168199853800323697890815486634618273809901887649748402611251 : ℝ)
    / 78750000000000000000000000000000000000000000000
    + (7433459277552502276194195312416213385315715035644383981897 : ℝ)
    / 4921875000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-104240435217708789447509699236214731780186264399718426462003 : ℝ)
    / 236250000000000000000000000000000000000000000000
    + (27641002291220502555250245377403141403984489124069151759541 : ℝ)
    / 88593750000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 6 + (
    (-99451599728130727727183608590197188065856000172845771 : ℝ)
    / 1476562500000000000000000000000000000000000
    + (1125175686549454510778440596039471106424229573461611529 : ℝ)
    / 23625000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-2274554571857640226111449329873257254320421608833 : ℝ)
    / 295312500000000000000000000000000000000
    + (402095792622379278217872824768996784445567630409 : ℝ)
    / 73828125000000000000000000000000000000 * Real.sqrt 2) * s ^ 8 + (
    (-90726463150771798570130781116358184826871 : ℝ) / 136718750000000000000000000000000
    + (41572893474488624811054613317564474046121437 : ℝ) / 88593750000000000000000000000000000
    * Real.sqrt 2) * s ^ 9 + ((-6055825236971142861334119435866676269 : ℝ)
    / 140625000000000000000000000000 + (802950271401115560261813919378542859 : ℝ)
    / 26367187500000000000000000000 * Real.sqrt 2) * s ^ 10 + (
    (-6431918054386527068939220182467 : ℝ) / 3076171875000000000000000
    + (145553459567178371911636471512641 : ℝ) / 98437500000000000000000000 * Real.sqrt 2) * s ^ 11
    + ((-550563906166072905810059957 : ℝ) / 7382812500000000000000
    + (292028377270958685529103783 : ℝ) / 5537109375000000000000 * Real.sqrt 2) * s ^ 12 + (
    (-43085711739967613897 : ℝ) / 23071289062500000 + (108351275625658466059 : ℝ)
    / 82031250000000000 * Real.sqrt 2) * s ^ 13 + ((-4352001732029587 : ℝ) / 147656250000000
    + (384835007862313 : ℝ) / 18457031250000 * Real.sqrt 2) * s ^ 14 + ((-44952842 : ℝ) / 205078125
    + (6872359483 : ℝ) / 44296875000 * Real.sqrt 2) * s ^ 15

private theorem l9Sp4Trip_eq (s : ℝ) : l9Sp4TripVal s = l9Sp4TripExact s := by
  simp only [l9Sp4TripVal, l9Sp4TripExact, l9WPoly, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1,
    l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Qsp, l9Qsp2, l9Qsp4]
  ring

private def l9Sp4TripLow (s : ℝ) : ℝ :=
  (2281290082263166067136750381227032334145457933550567701467 : ℝ)
    / 78125000000000000000000000000000000000000000000000000
    + (4791977247146157657592217428181910265591257215193488055200697 : ℝ)
    / 10937500000000000000000000000000000000000000000000000000 * s
    - (38302679199569682861266593357341718201527785592079512363772051 : ℝ)
    / 109375000000000000000000000000000000000000000000000000000 * s ^ 2
    - (65289398145527841544073553316171403356340768375517997762165581 : ℝ)
    / 54687500000000000000000000000000000000000000000000000000 * s ^ 3
    + (7372248023425794732287325750420846519635533897471188871733293 : ℝ)
    / 23437500000000000000000000000000000000000000000000000000 * s ^ 4
    + (806311961970054815868402404611067454682959314063631953446041589 : ℝ)
    / 492187500000000000000000000000000000000000000000000000000 * s ^ 5
    + (1301234483145011400000537926636522087761405332734409261180511913 : ℝ)
    / 984375000000000000000000000000000000000000000000000000000 * s ^ 6
    + (1312031712291323330629967525153749319909480231891686815256373 : ℝ)
    / 2362500000000000000000000000000000000000000000000000000 * s ^ 7
    + (1068033407370670590494005186340128173580174922143010933 : ℝ)
    / 7382812500000000000000000000000000000000000000000 * s ^ 8
    + (73388562831977821305556435186505503613236713117523 : ℝ)
    / 2953125000000000000000000000000000000000000000 * s ^ 9
    + (2531059734689372325029285912642424287153861 : ℝ) / 878906250000000000000000000000000000000
    * s ^ 10 + (2229882940821746431711539536505109691917 : ℝ)
    / 9843750000000000000000000000000000000 * s ^ 11 + (250230033104229813560968592123873 : ℝ)
    / 20507812500000000000000000000000 * s ^ 12 + (34381573010224405623312139847 : ℝ)
    / 73828125000000000000000000000 * s ^ 13 + (23867088995025119796181 : ℝ)
    / 1845703125000000000000000 * s ^ 14 + (305670478022715157 : ℝ) / 1476562500000000000000
    * s ^ 15

private theorem l9Sp4Trip_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp4TripLow s ≤ l9Sp4TripExact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp4TripExact s - l9Sp4TripLow s =
      (3955114274977483504866650712219250411470446956554814791 : ℝ)
      / 781250000000000000000000000000000000000000 * l9GapLo
      + (1773605010334709926125159253123132121631233524270311271581 : ℝ)
      / 109375000000000000000000000000000000000000000 * l9GapLo * s
      + (21177189831083072675416940285104294009435342576055560102177 : ℝ)
      / 1093750000000000000000000000000000000000000000 * l9GapLo * s ^ 2
      + (20753980246649995368117452612601812176304602692988636094461 : ℝ)
      / 1640625000000000000000000000000000000000000000 * l9GapLo * s ^ 3
      + (1234193925159595753981279697217261507072483412717498478689 : ℝ)
      / 234375000000000000000000000000000000000000000 * l9GapLo * s ^ 4
      + (7433459277552502276194195312416213385315715035644383981897 : ℝ)
      / 4921875000000000000000000000000000000000000000 * l9GapLo * s ^ 5
      + (27641002291220502555250245377403141403984489124069151759541 : ℝ)
      / 88593750000000000000000000000000000000000000000 * l9GapLo * s ^ 6
      + (1125175686549454510778440596039471106424229573461611529 : ℝ)
      / 23625000000000000000000000000000000000000000 * l9GapLo * s ^ 7
      + (402095792622379278217872824768996784445567630409 : ℝ)
      / 73828125000000000000000000000000000000 * l9GapLo * s ^ 8
      + (41572893474488624811054613317564474046121437 : ℝ) / 88593750000000000000000000000000000
      * l9GapLo * s ^ 9 + (802950271401115560261813919378542859 : ℝ) / 26367187500000000000000000000
      * l9GapLo * s ^ 10 + (145553459567178371911636471512641 : ℝ) / 98437500000000000000000000
      * l9GapLo * s ^ 11 + (292028377270958685529103783 : ℝ) / 5537109375000000000000 * l9GapLo
      * s ^ 12 + (108351275625658466059 : ℝ) / 82031250000000000 * l9GapLo * s ^ 13
      + (384835007862313 : ℝ) / 18457031250000 * l9GapLo * s ^ 14 + (6872359483 : ℝ) / 44296875000
      * l9GapLo * s ^ 15 := by
    unfold l9Sp4TripExact l9Sp4TripLow l9GapLo
    ring
  have hrem : 0 ≤
      (3955114274977483504866650712219250411470446956554814791 : ℝ)
      / 781250000000000000000000000000000000000000 * l9GapLo
      + (1773605010334709926125159253123132121631233524270311271581 : ℝ)
      / 109375000000000000000000000000000000000000000 * l9GapLo * s
      + (21177189831083072675416940285104294009435342576055560102177 : ℝ)
      / 1093750000000000000000000000000000000000000000 * l9GapLo * s ^ 2
      + (20753980246649995368117452612601812176304602692988636094461 : ℝ)
      / 1640625000000000000000000000000000000000000000 * l9GapLo * s ^ 3
      + (1234193925159595753981279697217261507072483412717498478689 : ℝ)
      / 234375000000000000000000000000000000000000000 * l9GapLo * s ^ 4
      + (7433459277552502276194195312416213385315715035644383981897 : ℝ)
      / 4921875000000000000000000000000000000000000000 * l9GapLo * s ^ 5
      + (27641002291220502555250245377403141403984489124069151759541 : ℝ)
      / 88593750000000000000000000000000000000000000000 * l9GapLo * s ^ 6
      + (1125175686549454510778440596039471106424229573461611529 : ℝ)
      / 23625000000000000000000000000000000000000000 * l9GapLo * s ^ 7
      + (402095792622379278217872824768996784445567630409 : ℝ)
      / 73828125000000000000000000000000000000 * l9GapLo * s ^ 8
      + (41572893474488624811054613317564474046121437 : ℝ) / 88593750000000000000000000000000000
      * l9GapLo * s ^ 9 + (802950271401115560261813919378542859 : ℝ) / 26367187500000000000000000000
      * l9GapLo * s ^ 10 + (145553459567178371911636471512641 : ℝ) / 98437500000000000000000000
      * l9GapLo * s ^ 11 + (292028377270958685529103783 : ℝ) / 5537109375000000000000 * l9GapLo
      * s ^ 12 + (108351275625658466059 : ℝ) / 82031250000000000 * l9GapLo * s ^ 13
      + (384835007862313 : ℝ) / 18457031250000 * l9GapLo * s ^ 14 + (6872359483 : ℝ) / 44296875000
      * l9GapLo * s ^ 15 := by
    positivity
  linarith

private theorem l9Sp4Trip_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp4TripLow s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp4TripLow s =
      (2281290082263166067136750381227032334145457933550567701467 : ℝ)
      / 78125000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 15
      + (9582686419898806398579393228758678167296718875649680228281397 : ℝ)
      / 10937500000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 14
      + (967923777493577801070746152628499472100630540766942267479974529 : ℝ)
      / 109375000000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 13
      + (1037073490283835738578083006441874559041231604009943219962749089 : ℝ)
      / 21875000000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 12
      + (3240410965850088964334021757965289076398331215371186819219225411 : ℝ)
      / 20507812500000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 11
      + (86722982331059488936595939586051964010854388264877979116857435093 : ℝ)
      / 246093750000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 10
      + (268358533099847630129490567308467122233142835281072345084215704019 : ℝ)
      / 492187500000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 9
      + (885936070063462907266837794115659302962889842682103018389262156821 : ℝ)
      / 1476562500000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 8
      + (367393116827766076787741877099550645927448429971727532062401599391 : ℝ)
      / 738281250000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s) ^ 7
      + (553330487198141481606776344682628910165712038072311826819014906197 : ℝ)
      / 1476562500000000000000000000000000000000000000000000000000 * s ^ 9 * ((1 : ℝ) - s) ^ 6
      + (967361754689780341449357814515383141467104936979157909504009293571 : ℝ)
      / 2953125000000000000000000000000000000000000000000000000000 * s ^ 10 * ((1 : ℝ) - s) ^ 5
      + (873473621847785474732174802663907520328887371827784181758228618199 : ℝ)
      / 2953125000000000000000000000000000000000000000000000000000 * s ^ 11 * ((1 : ℝ) - s) ^ 4
      + (152213761581096556435062390309348649286004917675710814786750192921 : ℝ)
      / 738281250000000000000000000000000000000000000000000000000 * s ^ 12 * ((1 : ℝ) - s) ^ 3
      + (3319598601112515353804934156410189554105037934510070827989915111 : ℝ)
      / 35156250000000000000000000000000000000000000000000000000 * s ^ 13 * ((1 : ℝ) - s) ^ 2
      + (616515251573280575229472153548237015334082556046362142880379403 : ℝ)
      / 24609375000000000000000000000000000000000000000000000000 * s ^ 14 * ((1 : ℝ) - s)
      + (1285803213500106011550737901930304507926979799582151743358259 : ℝ)
      / 439453125000000000000000000000000000000000000000000000 * s ^ 15 := by
    unfold l9Sp4TripLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp4TripLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp4Trip_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp4TripLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp4TripLow s =
      (1285803213500106011550737901930304507926979799582151743358259 : ℝ)
      / 439453125000000000000000000000000000000000000000000000
      + (463559447766808474473147684073218771324580475602645321540558157 : ℝ)
      / 24609375000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (198893395894199371804632162406667457112224125563655846065744739 : ℝ)
      / 3906250000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (840906189485081250103276678741731452843881550618229122095531903 : ℝ)
      / 11535644531250000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (26036089788175465815481945779148381945247732543673178206544142489 : ℝ)
      / 421875000000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (49177189658637237524688020760786777611256632727744640110802627609 : ℝ)
      / 1476562500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (35641344191623302623538782430142405566305471578729141866634799489 : ℝ)
      / 2953125000000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (7177639744795715261856351227133654252323321174522457203736373 : ℝ)
      / 2362500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (4001277091495673686033851147344628778396889175287278433 : ℝ)
      / 7382812500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (22690594410987537542963528153437085135359660301947 : ℝ)
      / 328125000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 9
      + (8336851441854043859044251341937668116144229 : ℝ) / 1318359375000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 10 + (12233675602782378350394552788642254515751 : ℝ)
      / 29531250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 11
      + (3604046939062632019505983974142357 : ℝ) / 184570312500000000000000000000000
      * (s - (1 : ℝ)) ^ 12 + (49351912857057727283423499847 : ℝ) / 73828125000000000000000000000
      * (s - (1 : ℝ)) ^ 13 + (29598410457951028989931 : ℝ) / 1845703125000000000000000
      * (s - (1 : ℝ)) ^ 14 + (305670478022715157 : ℝ) / 1476562500000000000000 * (s - (1 : ℝ)) ^ 15
          := by
    unfold l9Sp4TripLow
    ring
  rw [key]
  positivity

private theorem l9Sp4Trip_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4TripLow s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp4Trip_iv0 hs h0
  exact l9Sp4Trip_tail h0.le

private theorem l9Sp4Trip_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4TripVal s := by
  rw [l9Sp4Trip_eq]
  exact le_trans (l9Sp4Trip_low_nonneg hs) (l9Sp4Trip_low_le hs)

private def l9Sp4TailB0 (q : ℝ) : ℝ :=
  l9Bern0 (l9T 0 ((11 : ℝ) + q)) (l9T 1 ((11 : ℝ) + q)) (l9T 2 ((11 : ℝ) + q)) (l9T 3 ((11 : ℝ) +
      q)) (l9T 4 ((11 : ℝ) + q)) (30 : ℝ)
    (((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ))

private def l9Sp4Tail0Exact (s : ℝ) : ℝ :=
  ((-939974410168578972804493775513088490255499953075343 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (74655654852766827511015418563088551515232314239 : ℝ)
    / 375000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-596508008778990550861026159128941857921801767 : ℝ) / 4921875000000000000000000000000000000000
    + (278711921575365802166146205209581848508152927243 : ℝ)
    / 2625000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-74608464965403464834205681591743285040054599 : ℝ) / 3281250000000000000000000000000000000000
    + (10194237906261446699263919669045441024981 : ℝ) / 421875000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-6572523077609351181707738739930893 : ℝ)
    / 3515625000000000000000000000000 + (3897761190380750896653094469889131002271 : ℝ)
    / 1265625000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-241884865190858333819009510448263 : ℝ) / 14062500000000000000000000000000
    + (81709192433489501029696247107 : ℝ) / 337500000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (1684449407080763227087513 : ℝ) / 187500000000000000000000 + (20440984210181019822418749737 : ℝ)
    / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 5 + ((801231169887481384280683 : ℝ)
    / 1125000000000000000000000 + (127338509101488361171 : ℝ) / 337500000000000000000 * Real.sqrt
    2) * s ^ 6 + ((14729531945623 : ℝ) / 656250000000000 + (5228384840578435187 : ℝ)
    / 787500000000000000000 * Real.sqrt 2) * s ^ 7 + ((1339048358693 : ℝ) / 5250000000000000
    + (66703351 : ℝ) / 1125000000000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (6063941 : ℝ)
    / 10125000000000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp4Tail0_eq (s : ℝ) : l9Sp4TailB0 s = l9Sp4Tail0Exact s := by
  simp only [l9Sp4TailB0, l9Sp4Tail0Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern0, bern4E0]
  ring

private def l9Sp4Tail0Low (s : ℝ) : ℝ :=
  (1158159858353865570486705795079323800256995713054116558643 : ℝ)
    / 37500000000000000000000000000000000000000000000000000
    + (22806172441187351917413300784479242263553103647519935793773 : ℝ)
    / 787500000000000000000000000000000000000000000000000000 * s
    + (1125672935552197210176874260374096514979124336698493 : ℝ)
    / 98437500000000000000000000000000000000000000000 * s ^ 2
    + (104871947679217569227218616465697772455509315671409 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (406477819796890505664978831590562831717 : ℝ) / 1250000000000000000000000000000000000 * s ^ 4
    + (1468932058731862996980334061848142353223 : ℝ) / 56250000000000000000000000000000000000
    * s ^ 5 + (14015106584984831280164599824509 : ℝ) / 11250000000000000000000000000000 * s ^ 6
    + (278549900950925926191193634591 : ℝ) / 8750000000000000000000000000000 * s ^ 7
    + (88963400783919517103 : ℝ) / 262500000000000000000000 * s ^ 8 + (285856920120383339 : ℝ)
    / 337500000000000000000000 * s ^ 9

private theorem l9Sp4Tail0_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp4Tail0Low s ≤ l9Sp4Tail0Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp4Tail0Exact s - l9Sp4Tail0Low s =
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 375000000000000000000000000000000000000000 * l9GapLo
      + (278711921575365802166146205209581848508152927243 : ℝ)
      / 2625000000000000000000000000000000000000000 * l9GapLo * s
      + (10194237906261446699263919669045441024981 : ℝ) / 421875000000000000000000000000000000
      * l9GapLo * s ^ 2 + (3897761190380750896653094469889131002271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3
      + (81709192433489501029696247107 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (20440984210181019822418749737 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (127338509101488361171 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (5228384840578435187 : ℝ) / 787500000000000000000 * l9GapLo * s ^ 7 + (66703351 : ℝ)
      / 1125000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ) / 10125000000000 * l9GapLo * s ^ 9 := by
    unfold l9Sp4Tail0Exact l9Sp4Tail0Low l9GapLo
    ring
  have hrem : 0 ≤
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 375000000000000000000000000000000000000000 * l9GapLo
      + (278711921575365802166146205209581848508152927243 : ℝ)
      / 2625000000000000000000000000000000000000000 * l9GapLo * s
      + (10194237906261446699263919669045441024981 : ℝ) / 421875000000000000000000000000000000
      * l9GapLo * s ^ 2 + (3897761190380750896653094469889131002271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3
      + (81709192433489501029696247107 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (20440984210181019822418749737 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (127338509101488361171 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (5228384840578435187 : ℝ) / 787500000000000000000 * l9GapLo * s ^ 7 + (66703351 : ℝ)
      / 1125000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ) / 10125000000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp4Tail0_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp4Tail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp4Tail0Low s =
      (1158159858353865570486705795079323800256995713054116558643 : ℝ)
      / 37500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (2416983856700679447394006960544714405121252934147479653773 : ℝ)
      / 7875000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (29639544886928854564129749484410986200626293970629431907897 : ℝ)
      / 21875000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (147137256030557133486871490209302949837008632680660806482423 : ℝ)
      / 42187500000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (324482245303580967640335762511545482989605435923060960758619 : ℝ)
      / 56250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (14901120814206611675996139887514750837271663710509406189683 : ℝ)
      / 2343750000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (78795521016750800611280503279382372152102645476031758869233 : ℝ)
      / 16875000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (72304418691301920614341499911343217377304124589700486023323 : ℝ)
      / 32812500000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (53054510466142136604257436387524981541392673684188992437079 : ℝ)
      / 87500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (694859227510139182444995316369209484185071597711634470539 : ℝ)
      / 9375000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp4Tail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp4Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp4Tail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp4Tail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp4Tail0Low s =
      (694859227510139182444995316369209484185071597711634470539 : ℝ)
      / 9375000000000000000000000000000000000000000000000000
      + (5313664644709554721122170187488615130153340523588303088197 : ℝ)
      / 87500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (173287489788261947409650152822166940111281212199863 : ℝ)
      / 8203125000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (171862385754050807605079359606960228636476815671409 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (1337565468005714487001887264271859459669 : ℝ) / 2812500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (1928063056714512497676438197253197353223 : ℝ)
      / 56250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (4157403043465051277439535633957 : ℝ) / 2812500000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (302540274285416821868393634591 : ℝ) / 8750000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (22741099806190550119 : ℝ) / 65625000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (285856920120383339 : ℝ) / 337500000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp4Tail0Low
    ring
  rw [key]
  positivity

private theorem l9Sp4Tail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4Tail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp4Tail0_iv0 hs h0
  exact l9Sp4Tail0_tail h0.le

private theorem l9Sp4Tail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4TailB0 s := by
  rw [l9Sp4Tail0_eq]
  exact le_trans (l9Sp4Tail0_low_nonneg hs) (l9Sp4Tail0_low_le hs)

private def l9Sp4TailB1 (q : ℝ) : ℝ :=
  l9Bern1 (l9T 0 ((11 : ℝ) + q)) (l9T 1 ((11 : ℝ) + q)) (l9T 2 ((11 : ℝ) + q)) (l9T 3 ((11 : ℝ) +
      q)) (l9T 4 ((11 : ℝ) + q)) (30 : ℝ)
    (((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ))

private def l9Sp4Tail1Exact (s : ℝ) : ℝ :=
  ((-939974410168578972804493775513088490255499953075343 : ℝ)
    / 937500000000000000000000000000000000000000000
    + (74655654852766827511015418563088551515232314239 : ℝ)
    / 93750000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-1668094968075022103502881937032102777560970219 : ℝ) / 3281250000000000000000000000000000000000
    + (873399663598652807830591249465190859842376781729 : ℝ)
    / 1968750000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-116084376308020540002926275180752026855128299 : ℝ) / 1093750000000000000000000000000000000000
    + (22974202143858693087046883237103164505049 : ℝ) / 210937500000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-40523175949451657840054348158258849 : ℝ)
    / 3515625000000000000000000000000 + (137757971066692581756693682754362660458791 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-95794992615192757267892801277349 : ℝ) / 146484375000000000000000000000
    + (119167958762458540627798354103 : ℝ) / 84375000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-1804313380863635422822203 : ℝ) / 125000000000000000000000
    + (69234553683535108498531776223 : ℝ) / 843750000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (228697370477346967407043 : ℝ) / 1125000000000000000000000 + (17748306891738093601 : ℝ)
    / 6250000000000000000 * Real.sqrt 2) * s ^ 6 + ((123543342289291 : ℝ) / 13125000000000000
    + (113890144393536791089 : ℝ) / 2362500000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-1059094678283 : ℝ) / 13125000000000000 + (68906473 : ℝ) / 281250000000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (88199857 : ℝ) / 35437500000000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp4Tail1_eq (s : ℝ) : l9Sp4TailB1 s = l9Sp4Tail1Exact s := by
  simp only [l9Sp4TailB1, l9Sp4Tail1Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern1, bern4E0, bern4E1]
  ring

private def l9Sp4Tail1Low (s : ℝ) : ℝ :=
  (1158159858353865570486705795079323800256995713054116558643 : ℝ)
    / 9375000000000000000000000000000000000000000000000000
    + (2603518542062190435479714668336169518589654597519389088197 : ℝ)
    / 21875000000000000000000000000000000000000000000000000 * s
    + (2357302992649884199190832840920949639425839511328097 : ℝ)
    / 49218750000000000000000000000000000000000000000 * s ^ 2
    + (441432321973678700680234706295759772506369327110927 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (3778367591182224039145461102342443730137 : ℝ) / 2812500000000000000000000000000000000 * s ^ 4
    + (2857777649435321743354107163899083117617 : ℝ) / 28125000000000000000000000000000000000
    * s ^ 5 + (23733393536247590982287655254933 : ℝ) / 5625000000000000000000000000000 * s ^ 6
    + (6110092947789657617654438724031 : ℝ) / 78750000000000000000000000000000 * s ^ 7
    + (5814167542436950523 : ℝ) / 21875000000000000000000 * s ^ 8 + (593968733183307529 : ℝ)
    / 168750000000000000000000 * s ^ 9

private theorem l9Sp4Tail1_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp4Tail1Low s ≤ l9Sp4Tail1Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp4Tail1Exact s - l9Sp4Tail1Low s =
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 93750000000000000000000000000000000000000 * l9GapLo
      + (873399663598652807830591249465190859842376781729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (22974202143858693087046883237103164505049 : ℝ) / 210937500000000000000000000000000000
      * l9GapLo * s ^ 2 + (137757971066692581756693682754362660458791 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (119167958762458540627798354103 : ℝ) / 84375000000000000000000000 * l9GapLo * s ^ 4
      + (69234553683535108498531776223 : ℝ) / 843750000000000000000000000 * l9GapLo * s ^ 5
      + (17748306891738093601 : ℝ) / 6250000000000000000 * l9GapLo * s ^ 6
      + (113890144393536791089 : ℝ) / 2362500000000000000000 * l9GapLo * s ^ 7 + (68906473 : ℝ)
      / 281250000000 * l9GapLo * s ^ 8 + (88199857 : ℝ) / 35437500000000 * l9GapLo * s ^ 9 := by
    unfold l9Sp4Tail1Exact l9Sp4Tail1Low l9GapLo
    ring
  have hrem : 0 ≤
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 93750000000000000000000000000000000000000 * l9GapLo
      + (873399663598652807830591249465190859842376781729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (22974202143858693087046883237103164505049 : ℝ) / 210937500000000000000000000000000000
      * l9GapLo * s ^ 2 + (137757971066692581756693682754362660458791 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (119167958762458540627798354103 : ℝ) / 84375000000000000000000000 * l9GapLo * s ^ 4
      + (69234553683535108498531776223 : ℝ) / 843750000000000000000000000 * l9GapLo * s ^ 5
      + (17748306891738093601 : ℝ) / 6250000000000000000 * l9GapLo * s ^ 6
      + (113890144393536791089 : ℝ) / 2362500000000000000000 * l9GapLo * s ^ 7 + (68906473 : ℝ)
      / 281250000000 * l9GapLo * s ^ 8 + (88199857 : ℝ) / 35437500000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp4Tail1_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp4Tail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp4Tail1Low s =
      (1158159858353865570486705795079323800256995713054116558643 : ℝ)
      / 9375000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (269248755674933674157005363650019693239865645716558368197 : ℝ)
      / 218750000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (268112849978649904859813092140964199222611812033905130171073 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (148239919501748113263926153595489752027511783548895644732423 : ℝ)
      / 10546875000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (327664455180922022215958317093723230518018216000116472758619 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (15080276134860444632322265452789526353196213412684839314683 : ℝ)
      / 585937500000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (79909624502447332005837796503958356219345589994861153069233 : ℝ)
      / 4218750000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (220417078836574957327537993148896064451329237936640400819969 : ℝ)
      / 24609375000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (486115106107029585622705352281668684873970394264916715933711 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (2125985341038916932555756396199904774197730663939559411617 : ℝ)
      / 7031250000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp4Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp4Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp4Tail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp4Tail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp4Tail1Low s =
      (2125985341038916932555756396199904774197730663939559411617 : ℝ)
      / 7031250000000000000000000000000000000000000000000000
      + (49633199834777481381345259560707318223857733047852255793773 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (2901500933931873609143929051220508168363876437477561 : ℝ)
      / 32812500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (714676255862788143947062741909108174328844327110927 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (3595298705632467021808172031406014359297 : ℝ) / 1875000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (3616036246037624214850910111977305617617 : ℝ)
      / 28125000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (53663930257801758191923349233897 : ℝ) / 11250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 6 + (6287519647729321359204038724031 : ℝ) / 78750000000000000000000000000000
      * (s - (1 : ℝ)) ^ 7 + (39042786386904855841 : ℝ) / 131250000000000000000000
      * (s - (1 : ℝ)) ^ 8 + (593968733183307529 : ℝ) / 168750000000000000000000 * (s - (1 : ℝ)) ^ 9
          := by
    unfold l9Sp4Tail1Low
    ring
  rw [key]
  positivity

private theorem l9Sp4Tail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4Tail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp4Tail1_iv0 hs h0
  exact l9Sp4Tail1_tail h0.le

private theorem l9Sp4Tail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4TailB1 s := by
  rw [l9Sp4Tail1_eq]
  exact le_trans (l9Sp4Tail1_low_nonneg hs) (l9Sp4Tail1_low_le hs)

private def l9Sp4TailB2 (q : ℝ) : ℝ :=
  l9Bern2 (l9T 0 ((11 : ℝ) + q)) (l9T 1 ((11 : ℝ) + q)) (l9T 2 ((11 : ℝ) + q)) (l9T 3 ((11 : ℝ) +
      q)) (l9T 4 ((11 : ℝ) + q)) (30 : ℝ)
    (((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ))

private def l9Sp4Tail2Exact (s : ℝ) : ℝ :=
  ((-939974410168578972804493775513088490255499953075343 : ℝ)
    / 625000000000000000000000000000000000000000000
    + (74655654852766827511015418563088551515232314239 : ℝ)
    / 62500000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-2618252869109104107064541174580540900995703589 : ℝ) / 3281250000000000000000000000000000000000
    + (910663562471208209162743883301636174160294781729 : ℝ)
    / 1312500000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-1784334531419640654914829209887299079867481291 : ℝ) / 9843750000000000000000000000000000000000
    + (3186034489972348328211530744648337120017 : ℝ) / 17578125000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-53935722186814093826165512770714091 : ℝ)
    / 2343750000000000000000000000000 + (82604818951182218092281729260751076426997 : ℝ)
    / 2953125000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-25222483364851754744114183096866919 : ℝ) / 14062500000000000000000000000000
    + (936898594402823425270870603819 : ℝ) / 337500000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-1373945478765543734004203 : ℝ) / 15000000000000000000000
    + (101494125164191450257767908787 : ℝ) / 562500000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-96679541909835863044189 : ℝ) / 28125000000000000000000 + (2596983548954770781747 : ℝ)
    / 337500000000000000000 * Real.sqrt 2) * s ^ 6 + ((-1337714918415871 : ℝ) / 13125000000000000
    + (66592582585859148599 : ℝ) / 295312500000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-2780292366149 : ℝ) / 1640625000000000 + (316237883 : ℝ) / 62500000000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (52940183 : ℝ) / 738281250000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp4Tail2_eq (s : ℝ) : l9Sp4TailB2 s = l9Sp4Tail2Exact s := by
  simp only [l9Sp4TailB2, l9Sp4Tail2Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern2, bern4E0, bern4E1, bern4E2]
  ring

private def l9Sp4Tail2Low (s : ℝ) : ℝ :=
  (1158159858353865570486705795079323800256995713054116558643 : ℝ)
    / 6250000000000000000000000000000000000000000000000000
    + (24057161315932075921221563245571809071060679107829067793773 : ℝ)
    / 131250000000000000000000000000000000000000000000000000 * s
    + (923595065853685721780643493350808706142811849722203 : ℝ)
    / 12304687500000000000000000000000000000000000000 * s ^ 2
    + (232675453916640635953883160230528055979216945768109 : ℝ)
    / 14062500000000000000000000000000000000000000000 * s ^ 3
    + (2665315177827483500665418535160647632189 : ℝ) / 1250000000000000000000000000000000000 * s ^ 4
    + (3067047095145665400152566551677616518173 : ℝ) / 18750000000000000000000000000000000000
    * s ^ 5 + (83751161775519377357698221402013 : ℝ) / 11250000000000000000000000000000 * s ^ 6
    + (2135918259393639847574899487321 : ℝ) / 9843750000000000000000000000000 * s ^ 7
    + (716755207163012251691 : ℝ) / 131250000000000000000000 * s ^ 8 + (356517737109284351 : ℝ)
    / 3515625000000000000000 * s ^ 9

private theorem l9Sp4Tail2_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp4Tail2Low s ≤ l9Sp4Tail2Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp4Tail2Exact s - l9Sp4Tail2Low s =
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 62500000000000000000000000000000000000000 * l9GapLo
      + (910663562471208209162743883301636174160294781729 : ℝ)
      / 1312500000000000000000000000000000000000000 * l9GapLo * s
      + (3186034489972348328211530744648337120017 : ℝ) / 17578125000000000000000000000000000
      * l9GapLo * s ^ 2 + (82604818951182218092281729260751076426997 : ℝ)
      / 2953125000000000000000000000000000000 * l9GapLo * s ^ 3
      + (936898594402823425270870603819 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (101494125164191450257767908787 : ℝ) / 562500000000000000000000000 * l9GapLo * s ^ 5
      + (2596983548954770781747 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (66592582585859148599 : ℝ) / 295312500000000000000 * l9GapLo * s ^ 7 + (316237883 : ℝ)
      / 62500000000 * l9GapLo * s ^ 8 + (52940183 : ℝ) / 738281250000 * l9GapLo * s ^ 9 := by
    unfold l9Sp4Tail2Exact l9Sp4Tail2Low l9GapLo
    ring
  have hrem : 0 ≤
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 62500000000000000000000000000000000000000 * l9GapLo
      + (910663562471208209162743883301636174160294781729 : ℝ)
      / 1312500000000000000000000000000000000000000 * l9GapLo * s
      + (3186034489972348328211530744648337120017 : ℝ) / 17578125000000000000000000000000000
      * l9GapLo * s ^ 2 + (82604818951182218092281729260751076426997 : ℝ)
      / 2953125000000000000000000000000000000 * l9GapLo * s ^ 3
      + (936898594402823425270870603819 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (101494125164191450257767908787 : ℝ) / 562500000000000000000000000 * l9GapLo * s ^ 5
      + (2596983548954770781747 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (66592582585859148599 : ℝ) / 295312500000000000000 * l9GapLo * s ^ 7 + (316237883 : ℝ)
      / 62500000000 * l9GapLo * s ^ 8 + (52940183 : ℝ) / 738281250000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp4Tail2_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp4Tail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp4Tail2Low s =
      (1158159858353865570486705795079323800256995713054116558643 : ℝ)
      / 6250000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (2429493745448126687432089585155640073196328688750570973773 : ℝ)
      / 1312500000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (808408368109063719767536713230213918821223138746436119513219 : ℝ)
      / 98437500000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (49780855526237157832641852685624103861145989805710160994141 : ℝ)
      / 2343750000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (110283023741922712241811489141942730304086060359057328252873 : ℝ)
      / 3125000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (137338297104945663062159837150445919783228341783742451957147 : ℝ)
      / 3515625000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (81028329324939307645773438417940664052931771763690547269233 : ℝ)
      / 2812500000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (671834844279548636941426895472124712364861143812538030709907 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (1484487752535016154016404186294435012884895376116397499801133 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (722668694558236043068282978790805111267388844914738470539 : ℝ)
      / 1562500000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp4Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp4Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp4Tail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp4Tail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp4Tail2Low s =
      (722668694558236043068282978790805111267388844914738470539 : ℝ)
      / 1562500000000000000000000000000000000000000000000000
      + (154524846723063191662461609603110979469542524150229351381319 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (13706782747144311528911214252925391314369435658907913 : ℝ)
      / 98437500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (377822485411030197204344525959755698314019445768109 : ℝ)
      / 14062500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (1726756316104373224883770248600085662211 : ℝ) / 562500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (3995969064853246304729944745190586518173 : ℝ)
      / 18750000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (102654552315594701175904617300581 : ℝ) / 11250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 6 + (2601908371592063061170299487321 : ℝ) / 9843750000000000000000000000000
      * (s - (1 : ℝ)) ^ 7 + (836545166831731793627 : ℝ) / 131250000000000000000000
      * (s - (1 : ℝ)) ^ 8 + (356517737109284351 : ℝ) / 3515625000000000000000 * (s - (1 : ℝ)) ^ 9 :=
          by
    unfold l9Sp4Tail2Low
    ring
  rw [key]
  positivity

private theorem l9Sp4Tail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4Tail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp4Tail2_iv0 hs h0
  exact l9Sp4Tail2_tail h0.le

private theorem l9Sp4Tail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4TailB2 s := by
  rw [l9Sp4Tail2_eq]
  exact le_trans (l9Sp4Tail2_low_nonneg hs) (l9Sp4Tail2_low_le hs)

private def l9Sp4TailB3 (q : ℝ) : ℝ :=
  l9Bern3 (l9T 0 ((11 : ℝ) + q)) (l9T 1 ((11 : ℝ) + q)) (l9T 2 ((11 : ℝ) + q)) (l9T 3 ((11 : ℝ) +
      q)) (l9T 4 ((11 : ℝ) + q)) (30 : ℝ)
    (((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ))

private def l9Sp4Tail3Exact (s : ℝ) : ℝ :=
  ((-939974410168578972804493775513088490255499953075343 : ℝ)
    / 937500000000000000000000000000000000000000000
    + (74655654852766827511015418563088551515232314239 : ℝ)
    / 93750000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-5468726572211350117749518887225855271299903699 : ℝ) / 9843750000000000000000000000000000000000
    + (105325273482640401166099613015342387608690309081 : ℝ)
    / 218750000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-1329692482107568307761117168995212855127153697 : ℝ) / 9843750000000000000000000000000000000000
    + (27930697140283174014463927498341479415223 : ℝ) / 210937500000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-33245132327523917591598249131357149 : ℝ)
    / 1757812500000000000000000000000 + (191313444125069291307615543708314145249197 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-11859752607759032370988823990075189 : ℝ) / 7031250000000000000000000000000
    + (76517035305304848473178594683 : ℝ) / 33750000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-1433808382933102337804329 : ℝ) / 14062500000000000000000 + (66629407149910446526725448583 : ℝ)
    / 421875000000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-30771967902982916598607 : ℝ)
    / 7031250000000000000000 + (17597616329791332551 : ℝ) / 2343750000000000000 * Real.sqrt
    2) * s ^ 6 + ((-310489004549971 : ℝ) / 2460937500000000 + (18743199951711980027 : ℝ)
    / 73828125000000000000 * Real.sqrt 2) * s ^ 7 + ((-2155533117131 : ℝ) / 1230468750000000
    + (104473147 : ℝ) / 17578125000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (77768519 : ℝ)
    / 1107421875000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp4Tail3_eq (s : ℝ) : l9Sp4TailB3 s = l9Sp4Tail3Exact s := by
  simp only [l9Sp4TailB3, l9Sp4Tail3Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern3, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9Sp4Tail3Low (s : ℝ) : ℝ :=
  (1158159858353865570486705795079323800256995713054116558643 : ℝ)
    / 9375000000000000000000000000000000000000000000000000
    + (24682655753304437923125694476118092474814466837983633793773 : ℝ)
    / 196875000000000000000000000000000000000000000000000000 * s
    + (2568197419984227597026397944791813760823224937190319 : ℝ)
    / 49218750000000000000000000000000000000000000000 * s ^ 2
    + (490488573403179264864662275981330269428230955961509 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (569829072931809721526006673683498485319 : ℝ) / 375000000000000000000000000000000000 * s ^ 4
    + (1707131991869431035830264001716689954057 : ℝ) / 14062500000000000000000000000000000000
    * s ^ 5 + (4388839513394113889849014911761 : ℝ) / 703125000000000000000000000000 * s ^ 6
    + (573073914580822708472998626133 : ℝ) / 2460937500000000000000000000000 * s ^ 7
    + (81867807802302274873 : ℝ) / 12304687500000000000000 * s ^ 8 + (523720449024900143 : ℝ)
    / 5273437500000000000000 * s ^ 9

private theorem l9Sp4Tail3_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp4Tail3Low s ≤ l9Sp4Tail3Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp4Tail3Exact s - l9Sp4Tail3Low s =
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 93750000000000000000000000000000000000000 * l9GapLo
      + (105325273482640401166099613015342387608690309081 : ℝ)
      / 218750000000000000000000000000000000000000 * l9GapLo * s
      + (27930697140283174014463927498341479415223 : ℝ) / 210937500000000000000000000000000000
      * l9GapLo * s ^ 2 + (191313444125069291307615543708314145249197 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (76517035305304848473178594683 : ℝ) / 33750000000000000000000000 * l9GapLo * s ^ 4
      + (66629407149910446526725448583 : ℝ) / 421875000000000000000000000 * l9GapLo * s ^ 5
      + (17597616329791332551 : ℝ) / 2343750000000000000 * l9GapLo * s ^ 6
      + (18743199951711980027 : ℝ) / 73828125000000000000 * l9GapLo * s ^ 7 + (104473147 : ℝ)
      / 17578125000 * l9GapLo * s ^ 8 + (77768519 : ℝ) / 1107421875000 * l9GapLo * s ^ 9 := by
    unfold l9Sp4Tail3Exact l9Sp4Tail3Low l9GapLo
    ring
  have hrem : 0 ≤
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 93750000000000000000000000000000000000000 * l9GapLo
      + (105325273482640401166099613015342387608690309081 : ℝ)
      / 218750000000000000000000000000000000000000 * l9GapLo * s
      + (27930697140283174014463927498341479415223 : ℝ) / 210937500000000000000000000000000000
      * l9GapLo * s ^ 2 + (191313444125069291307615543708314145249197 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (76517035305304848473178594683 : ℝ) / 33750000000000000000000000 * l9GapLo * s ^ 4
      + (66629407149910446526725448583 : ℝ) / 421875000000000000000000000 * l9GapLo * s ^ 5
      + (17597616329791332551 : ℝ) / 2343750000000000000 * l9GapLo * s ^ 6
      + (18743199951711980027 : ℝ) / 73828125000000000000 * l9GapLo * s ^ 7 + (104473147 : ℝ)
      / 17578125000 * l9GapLo * s ^ 8 + (77768519 : ℝ) / 1107421875000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp4Tail3_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp4Tail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp4Tail3Low s =
      (1158159858353865570486705795079323800256995713054116558643 : ℝ)
      / 9375000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (2435748689821850307451130897461102907233866566052116633773 : ℝ)
      / 1968750000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (270825722155473696265265182167020196959024348380385616171073 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (150445008517724089507438001835356291045099690285365321232423 : ℝ)
      / 10546875000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (334034366499045011490935110645441242444825331154227496758619 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (15439519131059480770251046458071867593082054067035705564683 : ℝ)
      / 585937500000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (82149379618632637668554841973359176614361190782519941469233 : ℝ)
      / 4218750000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (227485591452032218824089780164734924492785803771718286319969 : ℝ)
      / 24609375000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (503591847405056685821092126383406349575518256479348283933711 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (2210360189147981157759350522987045571368522405548871411617 : ℝ)
      / 7031250000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp4Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp4Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp4Tail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp4Tail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp4Tail3Low s =
      (2210360189147981157759350522987045571368522405548871411617 : ℝ)
      / 7031250000000000000000000000000000000000000000000000
      + (53418920260234565934264205409329134409349389718967311793773 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (1066279057609403946967030967865029737645053507345689 : ℝ)
      / 10937500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (803752138302637787688847528260198286443490955961509 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (4178965630122596665795168329395939062633 : ℝ) / 1875000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (2307977112996643139668825626263969954057 : ℝ)
      / 14062500000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (5671841504068521828193412164027 : ℝ) / 703125000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (712860910608124670672198626133 : ℝ) / 2460937500000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (23216484307956294469 : ℝ) / 3076171875000000000000 * (s - (1 : ℝ)) ^ 8
      + (523720449024900143 : ℝ) / 5273437500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp4Tail3Low
    ring
  rw [key]
  positivity

private theorem l9Sp4Tail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4Tail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp4Tail3_iv0 hs h0
  exact l9Sp4Tail3_tail h0.le

private theorem l9Sp4Tail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4TailB3 s := by
  rw [l9Sp4Tail3_eq]
  exact le_trans (l9Sp4Tail3_low_nonneg hs) (l9Sp4Tail3_low_le hs)

private def l9Sp4TailB4 (q : ℝ) : ℝ :=
  l9Bern4 (l9T 0 ((11 : ℝ) + q)) (l9T 1 ((11 : ℝ) + q)) (l9T 2 ((11 : ℝ) + q)) (l9T 3 ((11 : ℝ) +
      q)) (l9T 4 ((11 : ℝ) + q)) (30 : ℝ)
    (((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ))

private def l9Sp4Tail4Exact (s : ℝ) : ℝ :=
  ((-939974410168578972804493775513088490255499953075343 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (74655654852766827511015418563088551515232314239 : ℝ)
    / 375000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-95015790103408200356165923754843812343473337 : ℝ) / 656250000000000000000000000000000000000
    + (985191360216319011827049150974526802796130781729 : ℝ)
    / 7875000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-3662919425639021183700073909594521618356633 : ℝ) / 98437500000000000000000000000000000000
    + (3030146580537185525336192786056751187031 : ℝ) / 84375000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-7814933698667600440917935409988447 : ℝ)
    / 1406250000000000000000000000000 + (539726300055499625108923773911996594111 : ℝ)
    / 88593750000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-74543622295267827680121642954607 : ℝ) / 140625000000000000000000000000
    + (55846682420076805235603128079 : ℝ) / 84375000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-9534280040719013785489 : ℝ) / 281250000000000000000 + (2014196012281728312706071767 : ℝ)
    / 42187500000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-172638902686566828217 : ℝ)
    / 117187500000000000000 + (1655643518255312081 : ℝ) / 703125000000000000 * Real.sqrt 2) * s ^ 6
    + ((-9766934177573 : ℝ) / 246093750000000 + (59234827098347393 : ℝ) / 738281250000000000
    * Real.sqrt 2) * s ^ 7 + ((-23573820187 : ℝ) / 49218750000000 + (762778 : ℝ) / 439453125
    * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (775049 : ℝ) / 44296875000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp4Tail4_eq (s : ℝ) : l9Sp4TailB4 s = l9Sp4Tail4Exact s := by
  simp only [l9Sp4TailB4, l9Sp4Tail4Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern4, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9Sp4Tail4Low (s : ℝ) : ℝ :=
  (1158159858353865570486705795079323800256995713054116558643 : ℝ)
    / 37500000000000000000000000000000000000000000000000000
    + (8436050063558933308343275235554791959522751522712733264591 : ℝ)
    / 262500000000000000000000000000000000000000000000000000 * s
    + (89104490859102707200829290949664042425100650837381 : ℝ)
    / 6562500000000000000000000000000000000000000000 * s ^ 2
    + (1290225859477184884560288851198081015414401300967 : ℝ)
    / 421875000000000000000000000000000000000000000 * s ^ 3
    + (380588470163135277035310901592819608747 : ℝ) / 937500000000000000000000000000000000 * s ^ 4
    + (15759570130361546681657700981532784531 : ℝ) / 468750000000000000000000000000000000 * s ^ 5
    + (14506667798302711732723422133 : ℝ) / 7812500000000000000000000000 * s ^ 6
    + (605221036826731966603693349 : ℝ) / 8203125000000000000000000000 * s ^ 7
    + (303887659352737351 : ℝ) / 153808593750000000000 * s ^ 8 + (5219451463339553 : ℝ)
    / 210937500000000000000 * s ^ 9

private theorem l9Sp4Tail4_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp4Tail4Low s ≤ l9Sp4Tail4Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp4Tail4Exact s - l9Sp4Tail4Low s =
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 375000000000000000000000000000000000000000 * l9GapLo
      + (985191360216319011827049150974526802796130781729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (3030146580537185525336192786056751187031 : ℝ) / 84375000000000000000000000000000000
      * l9GapLo * s ^ 2 + (539726300055499625108923773911996594111 : ℝ)
      / 88593750000000000000000000000000000 * l9GapLo * s ^ 3 + (55846682420076805235603128079 : ℝ)
      / 84375000000000000000000000 * l9GapLo * s ^ 4 + (2014196012281728312706071767 : ℝ)
      / 42187500000000000000000000 * l9GapLo * s ^ 5 + (1655643518255312081 : ℝ)
      / 703125000000000000 * l9GapLo * s ^ 6 + (59234827098347393 : ℝ) / 738281250000000000
      * l9GapLo * s ^ 7 + (762778 : ℝ) / 439453125 * l9GapLo * s ^ 8 + (775049 : ℝ) / 44296875000
      * l9GapLo * s ^ 9 := by
    unfold l9Sp4Tail4Exact l9Sp4Tail4Low l9GapLo
    ring
  have hrem : 0 ≤
      (74655654852766827511015418563088551515232314239 : ℝ)
      / 375000000000000000000000000000000000000000 * l9GapLo
      + (985191360216319011827049150974526802796130781729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (3030146580537185525336192786056751187031 : ℝ) / 84375000000000000000000000000000000
      * l9GapLo * s ^ 2 + (539726300055499625108923773911996594111 : ℝ)
      / 88593750000000000000000000000000000 * l9GapLo * s ^ 3 + (55846682420076805235603128079 : ℝ)
      / 84375000000000000000000000 * l9GapLo * s ^ 4 + (2014196012281728312706071767 : ℝ)
      / 42187500000000000000000000 * l9GapLo * s ^ 5 + (1655643518255312081 : ℝ)
      / 703125000000000000 * l9GapLo * s ^ 6 + (59234827098347393 : ℝ) / 738281250000000000
      * l9GapLo * s ^ 7 + (762778 : ℝ) / 439453125 * l9GapLo * s ^ 8 + (775049 : ℝ) / 44296875000
      * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp4Tail4_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp4Tail4Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp4Tail4Low s =
      (1158159858353865570486705795079323800256995713054116558643 : ℝ)
      / 37500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (814001211398524642490057403255521913757134814451220764591 : ℝ)
      / 2625000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (30242405370667474876452436156867874586495746492069539907897 : ℝ)
      / 21875000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (151547056575062836611031783172847352952809446153600159482423 : ℝ)
      / 42187500000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (337218638342017815842526320202643263388219666231283008758619 : ℝ)
      / 56250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (46857603856051794793152285123150635277067535057633416069049 : ℝ)
      / 7031250000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (83270614376619850776601994522243774865133847051349335669233 : ℝ)
      / 16875000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (231028367977327361365813386576244878914825505439257229069969 : ℝ)
      / 98437500000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (512364597162733028093827686583705278155629787586564067933711 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (2252791430894218817158044109405680926896798276353527411617 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp4Tail4Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp4Tail4Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp4Tail4_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp4Tail4Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp4Tail4Low s =
      (2252791430894218817158044109405680926896798276353527411617 : ℝ)
      / 28125000000000000000000000000000000000000000000000000
      + (55338843422610113829999428986526315422363378054524839793773 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (167699407151060282259950518510359836546153378215841 : ℝ)
      / 6562500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (2133925390044859771072013326830791371938001300967 : ℝ)
      / 421875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (1700548917835437572769934533930642362171 : ℝ) / 2812500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (65284682166645610544319694904638353593 : ℝ)
      / 1406250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (170909179075016869167532400137 : ℝ) / 70312500000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (2226561010597725831691080047 : ℝ) / 24609375000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (5410244953294450681 : ℝ) / 2460937500000000000000 * (s - (1 : ℝ)) ^ 8
      + (5219451463339553 : ℝ) / 210937500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp4Tail4Low
    ring
  rw [key]
  positivity

private theorem l9Sp4Tail4_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4Tail4Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp4Tail4_iv0 hs h0
  exact l9Sp4Tail4_tail h0.le

private theorem l9Sp4Tail4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp4TailB4 s := by
  rw [l9Sp4Tail4_eq]
  exact le_trans (l9Sp4Tail4_low_nonneg hs) (l9Sp4Tail4_low_le hs)

private def l9Sp6TripVal (s : ℝ) : ℝ :=
  l9WPoly ((7 : ℝ) + s) (l9Qsp ((7 : ℝ) + s) (6 : ℝ)) (l9Qsp2 ((7 : ℝ) + s) (6 : ℝ))
    (l9Qsp4 ((7 : ℝ) + s) (6 : ℝ)) 0 (((7 : ℝ) + s) * ((7 : ℝ) + s - 3) + (42 : ℝ))

private def l9Sp6TripExact (s : ℝ) : ℝ :=
  ((-91402749730067875255300766203552230920187229880500636041 : ℝ)
    / 781250000000000000000000000000000000000000
    + (16157876326121305470834388201049688597096110810367860919 : ℝ)
    / 195312500000000000000000000000000000000000 * Real.sqrt 2) + (
    (-10832964730432051788082756178584917776887541948071492560561 : ℝ)
    / 31250000000000000000000000000000000000000000
    + (766006427756148280683208652797479073029973345580477190793 : ℝ)
    / 3125000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-221543459116944784725339348677482703608606074566179088526493 : ℝ)
    / 625000000000000000000000000000000000000000000
    + (822438623638277109193355835851406283739501583298277948333071 : ℝ)
    / 3281250000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-720161088053105890686909807371390897137622693284129271128261 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (31826974531705725772452347192230178102709501042804715554281 : ℝ)
    / 234375000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-205499669044233275124946829647532213836932966734743687169729 : ℝ)
    / 3150000000000000000000000000000000000000000000
    + (681144090801668351796449003676268453316307779194372252775593 : ℝ)
    / 14765625000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-3579877153351455323976975122664269757696748590840558923777789 : ℝ)
    / 236250000000000000000000000000000000000000000000
    + (474632740236928937515894939930154751539389495745047375069319 : ℝ)
    / 44296875000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-66405455191315442993692473392747211585042881957769497944667 : ℝ)
    / 26250000000000000000000000000000000000000000000
    + (1956517881691930917856347345742633972139493525501765099161 : ℝ)
    / 1093750000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 6 + (
    (-51310489313490312511587757792514238249865205987498419 : ℝ)
    / 164062500000000000000000000000000000000000
    + (15674227768849256633821728749811102167954590563643074587 : ℝ)
    / 70875000000000000000000000000000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-1228870785807216102620242219027688805847050584119 : ℝ)
    / 42187500000000000000000000000000000000
    + (506905383202462570862868256449417863799071061803 : ℝ)
    / 24609375000000000000000000000000000000 * Real.sqrt 2) * s ^ 8 + (
    (-2535442018944901219564955391652230170516839 : ℝ) / 1230468750000000000000000000000000
    + (129092548639504898735829982618130025950921437 : ℝ) / 88593750000000000000000000000000000
    * Real.sqrt 2) * s ^ 9 + ((-109016806665611898614128213407914413883 : ℝ)
    / 984375000000000000000000000000 + (14455230131723919775705210293626241263 : ℝ)
    / 184570312500000000000000000000 * Real.sqrt 2) * s ^ 10 + (
    (-41368509996623439696159555257401 : ℝ) / 9228515625000000000000000
    + (2808613019184178447728285994333769 : ℝ) / 885937500000000000000000000 * Real.sqrt 2) * s ^ 11
    + ((-328424162118574904023033319 : ℝ) / 2460937500000000000000
    + (174211196478994928282216261 : ℝ) / 1845703125000000000000 * Real.sqrt 2) * s ^ 12 + (
    (-3556983935216614279 : ℝ) / 1281738281250000 + (4347627576164938263593 : ℝ)
    / 2214843750000000000 * Real.sqrt 2) * s ^ 13 + ((-760426159889941 : ℝ) / 21093750000000
    + (156913167133271 : ℝ) / 6152343750000 * Real.sqrt 2) * s ^ 14 + ((-44952842 : ℝ) / 205078125
    + (6872359483 : ℝ) / 44296875000 * Real.sqrt 2) * s ^ 15

private theorem l9Sp6Trip_eq (s : ℝ) : l9Sp6TripVal s = l9Sp6TripExact s := by
  simp only [l9Sp6TripVal, l9Sp6TripExact, l9WPoly, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1,
    l9PA_c2, l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Qsp, l9Qsp2, l9Qsp4]
  ring

private def l9Sp6TripLow (s : ℝ) : ℝ :=
  (40698093048083847872321791815423165103627744111016569201803 : ℝ)
    / 19531250000000000000000000000000000000000000000000000
    + (20595213532688667554845623956833648980003236448745979869525941 : ℝ)
    / 312500000000000000000000000000000000000000000000000000 * s
    + (3311439083052731093586655533564553626893962251127783042343772087 : ℝ)
    / 15625000000000000000000000000000000000000000000000000000 * s ^ 2
    + (7102862369878925429097307997628855095288873200719473796961400597 : ℝ)
    / 23437500000000000000000000000000000000000000000000000000 * s ^ 3
    + (117083168622392838475687741519441076079442023517288184960307307847 : ℝ)
    / 492187500000000000000000000000000000000000000000000000000 * s ^ 4
    + (56579272269303413445399974785895464021104110628970809596790888067 : ℝ)
    / 492187500000000000000000000000000000000000000000000000000 * s ^ 5
    + (12047101002510446514729712295188064876916308101774473886732451471 : ℝ)
    / 328125000000000000000000000000000000000000000000000000000 * s ^ 6
    + (19136898508971154582342547201811252577419693504723628696216373 : ℝ)
    / 2362500000000000000000000000000000000000000000000000000 * s ^ 7
    + (1336116103221061489608026135864062795153177419245649419 : ℝ)
    / 1054687500000000000000000000000000000000000000000 * s ^ 8
    + (420257428794398186248035936009035690024806792317523 : ℝ)
    / 2953125000000000000000000000000000000000000000 * s ^ 9
    + (23680551791310502123520159280086208864645259 : ℝ) / 2050781250000000000000000000000000000000
    * s ^ 10 + (6685150037421587469765168338234358651917 : ℝ)
    / 9843750000000000000000000000000000000 * s ^ 11 + (198945142104594021780496065006291 : ℝ)
    / 6835937500000000000000000000000 * s ^ 12 + (66854743065212344499286859847 : ℝ)
    / 73828125000000000000000000000 * s ^ 13 + (5047104560125276883383 : ℝ)
    / 263671875000000000000000 * s ^ 14 + (305670478022715157 : ℝ) / 1476562500000000000000 * s ^ 15

private theorem l9Sp6Trip_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp6TripLow s ≤ l9Sp6TripExact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp6TripExact s - l9Sp6TripLow s =
      (16157876326121305470834388201049688597096110810367860919 : ℝ)
      / 195312500000000000000000000000000000000000 * l9GapLo
      + (766006427756148280683208652797479073029973345580477190793 : ℝ)
      / 3125000000000000000000000000000000000000000 * l9GapLo * s
      + (822438623638277109193355835851406283739501583298277948333071 : ℝ)
      / 3281250000000000000000000000000000000000000000 * l9GapLo * s ^ 2
      + (31826974531705725772452347192230178102709501042804715554281 : ℝ)
      / 234375000000000000000000000000000000000000000 * l9GapLo * s ^ 3
      + (681144090801668351796449003676268453316307779194372252775593 : ℝ)
      / 14765625000000000000000000000000000000000000000 * l9GapLo * s ^ 4
      + (474632740236928937515894939930154751539389495745047375069319 : ℝ)
      / 44296875000000000000000000000000000000000000000 * l9GapLo * s ^ 5
      + (1956517881691930917856347345742633972139493525501765099161 : ℝ)
      / 1093750000000000000000000000000000000000000000 * l9GapLo * s ^ 6
      + (15674227768849256633821728749811102167954590563643074587 : ℝ)
      / 70875000000000000000000000000000000000000000 * l9GapLo * s ^ 7
      + (506905383202462570862868256449417863799071061803 : ℝ)
      / 24609375000000000000000000000000000000 * l9GapLo * s ^ 8
      + (129092548639504898735829982618130025950921437 : ℝ) / 88593750000000000000000000000000000
      * l9GapLo * s ^ 9 + (14455230131723919775705210293626241263 : ℝ)
      / 184570312500000000000000000000 * l9GapLo * s ^ 10 + (2808613019184178447728285994333769 : ℝ)
      / 885937500000000000000000000 * l9GapLo * s ^ 11 + (174211196478994928282216261 : ℝ)
      / 1845703125000000000000 * l9GapLo * s ^ 12 + (4347627576164938263593 : ℝ)
      / 2214843750000000000 * l9GapLo * s ^ 13 + (156913167133271 : ℝ) / 6152343750000 * l9GapLo
      * s ^ 14 + (6872359483 : ℝ) / 44296875000 * l9GapLo * s ^ 15 := by
    unfold l9Sp6TripExact l9Sp6TripLow l9GapLo
    ring
  have hrem : 0 ≤
      (16157876326121305470834388201049688597096110810367860919 : ℝ)
      / 195312500000000000000000000000000000000000 * l9GapLo
      + (766006427756148280683208652797479073029973345580477190793 : ℝ)
      / 3125000000000000000000000000000000000000000 * l9GapLo * s
      + (822438623638277109193355835851406283739501583298277948333071 : ℝ)
      / 3281250000000000000000000000000000000000000000 * l9GapLo * s ^ 2
      + (31826974531705725772452347192230178102709501042804715554281 : ℝ)
      / 234375000000000000000000000000000000000000000 * l9GapLo * s ^ 3
      + (681144090801668351796449003676268453316307779194372252775593 : ℝ)
      / 14765625000000000000000000000000000000000000000 * l9GapLo * s ^ 4
      + (474632740236928937515894939930154751539389495745047375069319 : ℝ)
      / 44296875000000000000000000000000000000000000000 * l9GapLo * s ^ 5
      + (1956517881691930917856347345742633972139493525501765099161 : ℝ)
      / 1093750000000000000000000000000000000000000000 * l9GapLo * s ^ 6
      + (15674227768849256633821728749811102167954590563643074587 : ℝ)
      / 70875000000000000000000000000000000000000000 * l9GapLo * s ^ 7
      + (506905383202462570862868256449417863799071061803 : ℝ)
      / 24609375000000000000000000000000000000 * l9GapLo * s ^ 8
      + (129092548639504898735829982618130025950921437 : ℝ) / 88593750000000000000000000000000000
      * l9GapLo * s ^ 9 + (14455230131723919775705210293626241263 : ℝ)
      / 184570312500000000000000000000 * l9GapLo * s ^ 10 + (2808613019184178447728285994333769 : ℝ)
      / 885937500000000000000000000 * l9GapLo * s ^ 11 + (174211196478994928282216261 : ℝ)
      / 1845703125000000000000 * l9GapLo * s ^ 12 + (4347627576164938263593 : ℝ)
      / 2214843750000000000 * l9GapLo * s ^ 13 + (156913167133271 : ℝ) / 6152343750000 * l9GapLo
      * s ^ 14 + (6872359483 : ℝ) / 44296875000 * l9GapLo * s ^ 15 := by
    positivity
  linarith

private theorem l9Sp6Trip_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp6TripLow s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp6TripLow s =
      (40698093048083847872321791815423165103627744111016569201803 : ℝ)
      / 19531250000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 15
      + (30362755864228791044202853992535208604873895035389956477958661 : ℝ)
      / 312500000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 14
      + (21146728371973841603253622815843653781600958270575360763963382787 : ℝ)
      / 15625000000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 13
      + (468918831308522237508292345477496706509647948290035205032727883237 : ℝ)
      / 46875000000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 12
      + (465007584717016873037114864244193556296822918382327534468721396907 : ℝ)
      / 9843750000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 11
      + (19142891864139519947964107074137162875354436190588966913077384693121 : ℝ)
      / 123046875000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 10
      + (61497811259901357651809956599208682642335647904117381575168837706403 : ℝ)
      / 164062500000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 9
      + (143195333041865723341377845355782245600979609187390390079115731347743 : ℝ)
      / 210937500000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 8
      + (691749609973733064476499346648548518197075045674585902559259502769079 : ℝ)
      / 738281250000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s) ^ 7
      + (1460913978100104113506927061401879067238971431358660243876027421489023 : ℝ)
      / 1476562500000000000000000000000000000000000000000000000000 * s ^ 9 * ((1 : ℝ) - s) ^ 6
      + (2347595637255525553493774488095873853035716171776787380714946972146967 : ℝ)
      / 2953125000000000000000000000000000000000000000000000000000 * s ^ 10 * ((1 : ℝ) - s) ^ 5
      + (1412303701010586572998579983284704760961902255247446222804717597475179 : ℝ)
      / 2953125000000000000000000000000000000000000000000000000000 * s ^ 11 * ((1 : ℝ) - s) ^ 4
      + (77095931558226191724279734628638205628963753848371422757897925697273 : ℝ)
      / 369140625000000000000000000000000000000000000000000000000 * s ^ 12 * ((1 : ℝ) - s) ^ 3
      + (256685746313467650555084126184531360465094900413261124096875821613 : ℝ)
      / 4101562500000000000000000000000000000000000000000000000 * s ^ 13 * ((1 : ℝ) - s) ^ 2
      + (2834258466070091917461022273905178690829252531827320279443323734983 : ℝ)
      / 246093750000000000000000000000000000000000000000000000000 * s ^ 14 * ((1 : ℝ) - s)
      + (8631304223501513536046892338096546177660358781600101244098493633 : ℝ)
      / 8789062500000000000000000000000000000000000000000000000 * s ^ 15 := by
    unfold l9Sp6TripLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp6TripLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp6Trip_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp6TripLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp6TripLow s =
      (8631304223501513536046892338096546177660358781600101244098493633 : ℝ)
      / 8789062500000000000000000000000000000000000000000000000
      + (790889307800543767678672508095370703788098156444722243078043590877 : ℝ)
      / 246093750000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (548780335460610992414299605201612859308806698558740595627794144019 : ℝ)
      / 123046875000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (103546777686186909247621216018527381767501228567424725292424727311 : ℝ)
      / 29531250000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (5186173657788095344051394985497641681083385583869821311957917756427 : ℝ)
      / 2953125000000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (882204749813589405815949081358561906215189149362143713819588749543 : ℝ)
      / 1476562500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (424096632400336238722334729470825045962474393827432862522085326989 : ℝ)
      / 2953125000000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (8434980025265651850357693742384121837754665068644332669242339 : ℝ)
      / 337500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (3369648010261955022664749594695554625639665067123401919 : ℝ)
      / 1054687500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (4722213598533255340463814785249556148530841385807 : ℝ)
      / 15625000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 9
      + (6118803887779888340781187094844391924649929 : ℝ) / 288391113281250000000000000000000000000
      * (s - (1 : ℝ)) ^ 10 + (32668739425358749058542029195855601395751 : ℝ)
      / 29531250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 11
      + (7883183555360961846326088800197357 : ℝ) / 184570312500000000000000000000000
      * (s - (1 : ℝ)) ^ 12 + (88244162950522684456398219847 : ℝ) / 73828125000000000000000000000
      * (s - (1 : ℝ)) ^ 13 + (41061053383802847377431 : ℝ) / 1845703125000000000000000
      * (s - (1 : ℝ)) ^ 14 + (305670478022715157 : ℝ) / 1476562500000000000000 * (s - (1 : ℝ)) ^ 15
          := by
    unfold l9Sp6TripLow
    ring
  rw [key]
  positivity

private theorem l9Sp6Trip_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6TripLow s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp6Trip_iv0 hs h0
  exact l9Sp6Trip_tail h0.le

private theorem l9Sp6Trip_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6TripVal s := by
  rw [l9Sp6Trip_eq]
  exact le_trans (l9Sp6Trip_low_nonneg hs) (l9Sp6Trip_low_le hs)

private def l9Sp6TailB0 (q : ℝ) : ℝ :=
  l9Bern0 (l9T 0 ((13 : ℝ) + q)) (l9T 1 ((13 : ℝ) + q)) (l9T 2 ((13 : ℝ) + q)) (l9T 3 ((13 : ℝ) +
      q)) (l9T 4 ((13 : ℝ) + q)) (70 : ℝ)
    (((7 : ℝ) + q) * ((7 : ℝ) + q - 3) + (42 : ℝ))

private def l9Sp6Tail0Exact (s : ℝ) : ℝ :=
  ((-10109046636998838107645934171559811657724034003226029 : ℝ)
    / 11250000000000000000000000000000000000000000000
    + (97797331963315718193354907860237671036452002579 : ℝ)
    / 125000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-1816623652309367430242603452430273644162129361 : ℝ) / 4921875000000000000000000000000000000000
    + (8493893147389001551662478188641286626166144345187 : ℝ)
    / 23625000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-565114373581554554199330662144908331920163797 : ℝ) / 9843750000000000000000000000000000000000
    + (9649842735849540075487425626997901009841 : ℝ) / 140625000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-13140989466928975640041760010827419 : ℝ)
    / 3515625000000000000000000000000 + (9040530774236315797435850980149131002271 : ℝ)
    / 1265625000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (68634919478158239849292989551737 : ℝ) / 14062500000000000000000000000000
    + (152106246364803580138233746581 : ℝ) / 337500000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (3017806941754557995648879 : ℝ) / 187500000000000000000000 + (30716785534833741793338749737 : ℝ)
    / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 5 + ((1137335685996049384280683 : ℝ)
    / 1125000000000000000000000 + (161200445360958972293 : ℝ) / 337500000000000000000 * Real.sqrt
    2) * s ^ 6 + ((17407628663009 : ℝ) / 656250000000000 + (2015438668992811729 : ℝ)
    / 262500000000000000000 * Real.sqrt 2) * s ^ 7 + ((1339048358693 : ℝ) / 5250000000000000
    + (78831233 : ℝ) / 1125000000000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (6063941 : ℝ)
    / 10125000000000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp6Tail0_eq (s : ℝ) : l9Sp6TailB0 s = l9Sp6Tail0Exact s := by
  simp only [l9Sp6TailB0, l9Sp6Tail0Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern0, bern4E0]
  ring

private def l9Sp6Tail0Low (s : ℝ) : ℝ :=
  (23385215533521588108456176520476731170959320991230925617007 : ℝ)
    / 112500000000000000000000000000000000000000000000000000
    + (109746178509138922778985143445183511255748017236484607793773 : ℝ)
    / 787500000000000000000000000000000000000000000000000000 * s
    + (3901713194427685942943499015618909385746264756098219 : ℝ)
    / 98437500000000000000000000000000000000000000000 * s ^ 2
    + (268482834128464104990034284076376262286049315671409 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (2408421717753039237877826172681216730633 : ℝ) / 3750000000000000000000000000000000000 * s ^ 4
    + (2353345239052117788935808553390822353223 : ℝ) / 56250000000000000000000000000000000000
    * s ^ 5 + (6324139576537412711223361749049 : ℝ) / 3750000000000000000000000000000 * s ^ 6
    + (981331216501817553519180903773 : ℝ) / 26250000000000000000000000000000 * s ^ 7
    + (30988465888534961283 : ℝ) / 87500000000000000000000 * s ^ 8 + (285856920120383339 : ℝ)
    / 337500000000000000000000 * s ^ 9

private theorem l9Sp6Tail0_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp6Tail0Low s ≤ l9Sp6Tail0Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp6Tail0Exact s - l9Sp6Tail0Low s =
      (97797331963315718193354907860237671036452002579 : ℝ)
      / 125000000000000000000000000000000000000000 * l9GapLo
      + (8493893147389001551662478188641286626166144345187 : ℝ)
      / 23625000000000000000000000000000000000000000 * l9GapLo * s
      + (9649842735849540075487425626997901009841 : ℝ) / 140625000000000000000000000000000000
      * l9GapLo * s ^ 2 + (9040530774236315797435850980149131002271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3
      + (152106246364803580138233746581 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (30716785534833741793338749737 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (161200445360958972293 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (2015438668992811729 : ℝ) / 262500000000000000000 * l9GapLo * s ^ 7 + (78831233 : ℝ)
      / 1125000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ) / 10125000000000 * l9GapLo * s ^ 9 := by
    unfold l9Sp6Tail0Exact l9Sp6Tail0Low l9GapLo
    ring
  have hrem : 0 ≤
      (97797331963315718193354907860237671036452002579 : ℝ)
      / 125000000000000000000000000000000000000000 * l9GapLo
      + (8493893147389001551662478188641286626166144345187 : ℝ)
      / 23625000000000000000000000000000000000000000 * l9GapLo * s
      + (9649842735849540075487425626997901009841 : ℝ) / 140625000000000000000000000000000000
      * l9GapLo * s ^ 2 + (9040530774236315797435850980149131002271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3
      + (152106246364803580138233746581 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (30716785534833741793338749737 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (161200445360958972293 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (2015438668992811729 : ℝ) / 262500000000000000000 * l9GapLo * s ^ 7 + (78831233 : ℝ)
      / 1125000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ) / 10125000000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp6Tail0_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp6Tail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp6Tail0Low s =
      (23385215533521588108456176520476731170959320991230925617007 : ℝ)
      / 112500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (791507378560499486805862132117608787513092619842016460832607 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (242937766002713324039513772244519843579060826633244852494141 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (45661358974352496575933390344686270159418274033123356731319 : ℝ)
      / 2109375000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (217917537775593553521387791602599583307959150888004071671837 : ℝ)
      / 6250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (1052793188351374097873482638390680907543487144032681956420153 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (2260092516115731948621598451558570435669767004176258890634079 : ℝ)
      / 84375000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (606368106448648918929537915810317568672509980739016099106963 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (330472215428449503123830871011908128465167599750618825171 : ℝ)
      / 100000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (22157724682321082284678426034640657281486977722601414793773 : ℝ)
      / 56250000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp6Tail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp6Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp6Tail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp6Tail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp6Tail0Low s =
      (22157724682321082284678426034640657281486977722601414793773 : ℝ)
      / 56250000000000000000000000000000000000000000000000000
      + (3006422436085976678877993192792798504828005476375476441171 : ℝ)
      / 12500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (3102085692243092346824281292110017207752354982899041 : ℝ)
      / 49218750000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (395990871695967550916945436816835439063706815671409 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (4939098369147503829069348431849136272561 : ℝ) / 5625000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (2967799293450376509510581251475017353223 : ℝ)
      / 56250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (11014385627846376864097813979233 : ℝ) / 5625000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (150929133430091219135368700539 : ℝ) / 3750000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (47483198053223783611 : ℝ) / 131250000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (285856920120383339 : ℝ) / 337500000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp6Tail0Low
    ring
  rw [key]
  positivity

private theorem l9Sp6Tail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6Tail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp6Tail0_iv0 hs h0
  exact l9Sp6Tail0_tail h0.le

private theorem l9Sp6Tail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6TailB0 s := by
  rw [l9Sp6Tail0_eq]
  exact le_trans (l9Sp6Tail0_low_nonneg hs) (l9Sp6Tail0_low_le hs)

private def l9Sp6TailB1 (q : ℝ) : ℝ :=
  l9Bern1 (l9T 0 ((13 : ℝ) + q)) (l9T 1 ((13 : ℝ) + q)) (l9T 2 ((13 : ℝ) + q)) (l9T 3 ((13 : ℝ) +
      q)) (l9T 4 ((13 : ℝ) + q)) (70 : ℝ)
    (((7 : ℝ) + q) * ((7 : ℝ) + q - 3) + (42 : ℝ))

private def l9Sp6Tail1Exact (s : ℝ) : ℝ :=
  ((-10109046636998838107645934171559811657724034003226029 : ℝ)
    / 2812500000000000000000000000000000000000000000
    + (97797331963315718193354907860237671036452002579 : ℝ)
    / 31250000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-5079030076834905056966399487575316541422509807 : ℝ) / 3281250000000000000000000000000000000000
    + (8844410198757413081768301478320948234508830345187 : ℝ)
    / 5906250000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-2669850399923483841547790194924450260896154691 : ℝ) / 9843750000000000000000000000000000000000
    + (228754816058284606199912053989549155997067 : ℝ) / 738281250000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-9619780225989299641440912589278873 : ℝ)
    / 390625000000000000000000000000 + (326223138205417006164419288674201660458791 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-517667163955893191637104500707047 : ℝ) / 439453125000000000000000000000
    + (117263125076425923855646315163 : ℝ) / 42187500000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-2880299584792577066279479 : ℝ) / 125000000000000000000000
    + (114059697186724260538846776223 : ℝ) / 843750000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (197908945903600567407043 : ℝ) / 1125000000000000000000000 + (6183410651028382577 : ℝ)
    / 1562500000000000000 * Real.sqrt 2) * s ^ 6 + ((106597827436763 : ℝ) / 13125000000000000
    + (136849827852336791089 : ℝ) / 2362500000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-1059094678283 : ℝ) / 13125000000000000 + (35659073 : ℝ) / 123046875000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (88199857 : ℝ) / 35437500000000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp6Tail1_eq (s : ℝ) : l9Sp6TailB1 s = l9Sp6Tail1Exact s := by
  simp only [l9Sp6TailB1, l9Sp6Tail1Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern1, bern4E0, bern4E1]
  ring

private def l9Sp6Tail1Low (s : ℝ) : ℝ :=
  (23385215533521588108456176520476731170959320991230925617007 : ℝ)
    / 28125000000000000000000000000000000000000000000000000
    + (112187690531448393309122355165494525145352582569628801793773 : ℝ)
    / 196875000000000000000000000000000000000000000000000000 * s
    + (1369659814809105181880288329265892367618081883517431 : ℝ)
    / 8203125000000000000000000000000000000000000000 * s ^ 2
    + (1157964623255077701196589307873520404348552327110927 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (3871301803640181262871663631251782173877 : ℝ) / 1406250000000000000000000000000000000 * s ^ 4
    + (4728758282797696279005334397463968117617 : ℝ) / 28125000000000000000000000000000000000
    * s ^ 5 + (8117583066328205554637373494741 : ℝ) / 1406250000000000000000000000000 * s ^ 6
    + (7090749716513059988499638724031 : ℝ) / 78750000000000000000000000000000 * s ^ 7
    + (1350017734974625267 : ℝ) / 4101562500000000000000 * s ^ 8 + (593968733183307529 : ℝ)
    / 168750000000000000000000 * s ^ 9

private theorem l9Sp6Tail1_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp6Tail1Low s ≤ l9Sp6Tail1Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp6Tail1Exact s - l9Sp6Tail1Low s =
      (97797331963315718193354907860237671036452002579 : ℝ)
      / 31250000000000000000000000000000000000000 * l9GapLo
      + (8844410198757413081768301478320948234508830345187 : ℝ)
      / 5906250000000000000000000000000000000000000 * l9GapLo * s
      + (228754816058284606199912053989549155997067 : ℝ) / 738281250000000000000000000000000000
      * l9GapLo * s ^ 2 + (326223138205417006164419288674201660458791 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (117263125076425923855646315163 : ℝ) / 42187500000000000000000000 * l9GapLo * s ^ 4
      + (114059697186724260538846776223 : ℝ) / 843750000000000000000000000 * l9GapLo * s ^ 5
      + (6183410651028382577 : ℝ) / 1562500000000000000 * l9GapLo * s ^ 6
      + (136849827852336791089 : ℝ) / 2362500000000000000000 * l9GapLo * s ^ 7 + (35659073 : ℝ)
      / 123046875000 * l9GapLo * s ^ 8 + (88199857 : ℝ) / 35437500000000 * l9GapLo * s ^ 9 := by
    unfold l9Sp6Tail1Exact l9Sp6Tail1Low l9GapLo
    ring
  have hrem : 0 ≤
      (97797331963315718193354907860237671036452002579 : ℝ)
      / 31250000000000000000000000000000000000000 * l9GapLo
      + (8844410198757413081768301478320948234508830345187 : ℝ)
      / 5906250000000000000000000000000000000000000 * l9GapLo * s
      + (228754816058284606199912053989549155997067 : ℝ) / 738281250000000000000000000000000000
      * l9GapLo * s ^ 2 + (326223138205417006164419288674201660458791 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (117263125076425923855646315163 : ℝ) / 42187500000000000000000000 * l9GapLo * s ^ 4
      + (114059697186724260538846776223 : ℝ) / 843750000000000000000000000 * l9GapLo * s ^ 5
      + (6183410651028382577 : ℝ) / 1562500000000000000 * l9GapLo * s ^ 6
      + (136849827852336791089 : ℝ) / 2362500000000000000000 * l9GapLo * s ^ 7 + (35659073 : ℝ)
      / 123046875000 * l9GapLo * s ^ 8 + (88199857 : ℝ) / 35437500000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp6Tail1_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp6Tail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp6Tail1Low s =
      (23385215533521588108456176520476731170959320991230925617007 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (792728134571654222070930737977764294457894902508588557832607 : ℝ)
      / 98437500000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (243694559794801638363180794442374066895264411269701500494141 : ℝ)
      / 7031250000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (45876612729609916572113741771681011550644868005582598518819 : ℝ)
      / 527343750000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (219297970703925329759104535173071538690726041687434765671837 : ℝ)
      / 1562500000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (1061186186371623562354217114380794577334390234221146408920153 : ℝ)
      / 7031250000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (2281838754675061069270016179604149312117100011652999184634079 : ℝ)
      / 21093750000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (68134149841002608144989794926177428637065283666182984859107 : ℝ)
      / 1367187500000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (3012733397257626054360397850248211890307271177822414962539 : ℝ)
      / 225000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (22481150538894880832526558796071409034561509850417710793773 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp6Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp6Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp6Tail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp6Tail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp6Tail1Low s =
      (22481150538894880832526558796071409034561509850417710793773 : ℝ)
      / 14062500000000000000000000000000000000000000000000000
      + (28069035042904598190428327048258876333698280079716923970539 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (26341833952006565974565575426028322502751783891985661 : ℝ)
      / 98437500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (1698456505414405182367447652908613968228047327110927 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (3683356347022334799583774974038334989 : ℝ) / 1000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (5756579753784556001036203507263120617617 : ℝ)
      / 28125000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (72138421834090582168266626681959 : ℝ) / 11250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 6 + (1044013016474663142285434103433 : ℝ) / 11250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 7 + (15786116217157053749 : ℝ) / 43750000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (593968733183307529 : ℝ) / 168750000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp6Tail1Low
    ring
  rw [key]
  positivity

private theorem l9Sp6Tail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6Tail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp6Tail1_iv0 hs h0
  exact l9Sp6Tail1_tail h0.le

private theorem l9Sp6Tail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6TailB1 s := by
  rw [l9Sp6Tail1_eq]
  exact le_trans (l9Sp6Tail1_low_nonneg hs) (l9Sp6Tail1_low_le hs)

private def l9Sp6TailB2 (q : ℝ) : ℝ :=
  l9Bern2 (l9T 0 ((13 : ℝ) + q)) (l9T 1 ((13 : ℝ) + q)) (l9T 2 ((13 : ℝ) + q)) (l9T 3 ((13 : ℝ) +
      q)) (l9T 4 ((13 : ℝ) + q)) (70 : ℝ)
    (((7 : ℝ) + q) * ((7 : ℝ) + q - 3) + (42 : ℝ))

private def l9Sp6Tail2Exact (s : ℝ) : ℝ :=
  ((-10109046636998838107645934171559811657724034003226029 : ℝ)
    / 1875000000000000000000000000000000000000000000
    + (293391995889947154580064723580713013109356007737 : ℝ)
    / 62500000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-7970595621267245449928784653004855047619011977 : ℝ) / 3281250000000000000000000000000000000000
    + (9194927250125824611874124768000609842851516345187 : ℝ)
    / 3937500000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-4587550934864507544514162889462945520667481291 : ℝ) / 9843750000000000000000000000000000000000
    + (28173252204204636328504687609390335087497 : ℝ) / 54687500000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-117842803004850519784167188974869983 : ℝ)
    / 2343750000000000000000000000000 + (197369729486174572643938376614815076426997 : ℝ)
    / 2953125000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-47806681912030597708710344696866919 : ℝ) / 14062500000000000000000000000000
    + (1897228483956012845573528056541 : ℝ) / 337500000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-11623381289947408687435063 : ℝ) / 75000000000000000000000
    + (177750154259078791643617908787 : ℝ) / 562500000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-146195846390411123044189 : ℝ) / 28125000000000000000000 + (4057182812167317159331 : ℝ)
    / 337500000000000000000 * Real.sqrt 2) * s ^ 6 + ((-1693592341282943 : ℝ) / 13125000000000000
    + (95227265132909148599 : ℝ) / 295312500000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-2780292366149 : ℝ) / 1640625000000000 + (8335081399 : ℝ) / 1312500000000 * Real.sqrt
    2) * s ^ 8 + ((0 : ℝ) + (52940183 : ℝ) / 738281250000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp6Tail2_eq (s : ℝ) : l9Sp6TailB2 s = l9Sp6Tail2Exact s := by
  simp only [l9Sp6TailB2, l9Sp6Tail2Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern2, bern4E0, bern4E1, bern4E2]
  ring

private def l9Sp6Tail2Low (s : ℝ) : ℝ :=
  (23385215533521588108456176520476731170959320991230925617007 : ℝ)
    / 18750000000000000000000000000000000000000000000000000
    + (38209734184585954613086522295268513011652382634257665264591 : ℝ)
    / 43750000000000000000000000000000000000000000000000000 * s
    + (12920941152608486368573624208073186759806017760019101 : ℝ)
    / 49218750000000000000000000000000000000000000000 * s ^ 2
    + (622100078354926271973551347956457866536224945768109 : ℝ)
    / 14062500000000000000000000000000000000000000000 * s ^ 3
    + (51190862901217765723699050862839477798739 : ℝ) / 11250000000000000000000000000000000000
    * s ^ 4 + (1824459102132703118767476641786588839391 : ℝ) / 6250000000000000000000000000000000000
    * s ^ 5 + (44259697792183807820587271066383 : ℝ) / 3750000000000000000000000000000 * s ^ 6
    + (3218862072649924035391849487321 : ℝ) / 9843750000000000000000000000000 * s ^ 7
    + (956335126500451335563 : ℝ) / 131250000000000000000000 * s ^ 8 + (356517737109284351 : ℝ)
    / 3515625000000000000000 * s ^ 9

private theorem l9Sp6Tail2_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp6Tail2Low s ≤ l9Sp6Tail2Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp6Tail2Exact s - l9Sp6Tail2Low s =
      (293391995889947154580064723580713013109356007737 : ℝ)
      / 62500000000000000000000000000000000000000 * l9GapLo
      + (9194927250125824611874124768000609842851516345187 : ℝ)
      / 3937500000000000000000000000000000000000000 * l9GapLo * s
      + (28173252204204636328504687609390335087497 : ℝ) / 54687500000000000000000000000000000
      * l9GapLo * s ^ 2 + (197369729486174572643938376614815076426997 : ℝ)
      / 2953125000000000000000000000000000000 * l9GapLo * s ^ 3
      + (1897228483956012845573528056541 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (177750154259078791643617908787 : ℝ) / 562500000000000000000000000 * l9GapLo * s ^ 5
      + (4057182812167317159331 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (95227265132909148599 : ℝ) / 295312500000000000000 * l9GapLo * s ^ 7 + (8335081399 : ℝ)
      / 1312500000000 * l9GapLo * s ^ 8 + (52940183 : ℝ) / 738281250000 * l9GapLo * s ^ 9 := by
    unfold l9Sp6Tail2Exact l9Sp6Tail2Low l9GapLo
    ring
  have hrem : 0 ≤
      (293391995889947154580064723580713013109356007737 : ℝ)
      / 62500000000000000000000000000000000000000 * l9GapLo
      + (9194927250125824611874124768000609842851516345187 : ℝ)
      / 3937500000000000000000000000000000000000000 * l9GapLo * s
      + (28173252204204636328504687609390335087497 : ℝ) / 54687500000000000000000000000000000
      * l9GapLo * s ^ 2 + (197369729486174572643938376614815076426997 : ℝ)
      / 2953125000000000000000000000000000000 * l9GapLo * s ^ 3
      + (1897228483956012845573528056541 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (177750154259078791643617908787 : ℝ) / 562500000000000000000000000 * l9GapLo * s ^ 5
      + (4057182812167317159331 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (95227265132909148599 : ℝ) / 295312500000000000000 * l9GapLo * s ^ 7 + (8335081399 : ℝ)
      / 1312500000000 * l9GapLo * s ^ 8 + (52940183 : ℝ) / 738281250000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp6Tail2_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp6Tail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp6Tail2Low s =
      (23385215533521588108456176520476731170959320991230925617007 : ℝ)
      / 18750000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (264649630194269652445333114612639933800899061725053551610869 : ℝ)
      / 21875000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (733346119066192044038703144585868828434380941468474445482423 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (5121167135157515392665662836698759756281824796171315589591 : ℝ)
      / 39062500000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (5958000638409488514670207519299281493941401202145367411139599 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (1069495615899498407475561763673002713525022914409610861420153 : ℝ)
      / 4687500000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (2303351678919641760082398263772556394617253542879739478634079 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (1859918538907537233769909198476439767191882562631832885070889 : ℝ)
      / 24609375000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (3050828373988456386496930899344872584230404517889260498539 : ℝ)
      / 150000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (22801782508016576233580835431949230616936121978234006793773 : ℝ)
      / 9375000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp6Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp6Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp6Tail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp6Tail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp6Tail2Low s =
      (22801782508016576233580835431949230616936121978234006793773 : ℝ)
      / 9375000000000000000000000000000000000000000000000000
      + (29078538395741323892338675356977078076049630872054559970539 : ℝ)
      / 18750000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (41898980221018722264305365621987174759760639381168491 : ℝ)
      / 98437500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (922591000897765873980183778515198279416217445768109 : ℝ)
      / 14062500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (11622886243779494546235357169399808725543 : ℝ) / 1875000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (2312604328000320534034699345614698839391 : ℝ)
      / 6250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (160921026229086874583796609097717 : ℝ) / 11250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 6 + (546942876635830099901492783903 : ℝ) / 1406250000000000000000000000000
      * (s - (1 : ℝ)) ^ 7 + (1076125086169170877499 : ℝ) / 131250000000000000000000
      * (s - (1 : ℝ)) ^ 8 + (356517737109284351 : ℝ) / 3515625000000000000000 * (s - (1 : ℝ)) ^ 9 :=
          by
    unfold l9Sp6Tail2Low
    ring
  rw [key]
  positivity

private theorem l9Sp6Tail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6Tail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp6Tail2_iv0 hs h0
  exact l9Sp6Tail2_tail h0.le

private theorem l9Sp6Tail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6TailB2 s := by
  rw [l9Sp6Tail2_eq]
  exact le_trans (l9Sp6Tail2_low_nonneg hs) (l9Sp6Tail2_low_le hs)

private def l9Sp6TailB3 (q : ℝ) : ℝ :=
  l9Bern3 (l9T 0 ((13 : ℝ) + q)) (l9T 1 ((13 : ℝ) + q)) (l9T 2 ((13 : ℝ) + q)) (l9T 3 ((13 : ℝ) +
      q)) (l9T 4 ((13 : ℝ) + q)) (70 : ℝ)
    (((7 : ℝ) + q) * ((7 : ℝ) + q - 3) + (42 : ℝ))

private def l9Sp6Tail3Exact (s : ℝ) : ℝ :=
  ((-10109046636998838107645934171559811657724034003226029 : ℝ)
    / 2812500000000000000000000000000000000000000000
    + (97797331963315718193354907860237671036452002579 : ℝ)
    / 31250000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-16645292254564266628815940149293470566208518487 : ℝ)
    / 9843750000000000000000000000000000000000
    + (9545444301494236141979948057680271451194202345187 : ℝ)
    / 5906250000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-3426008164284781781182277842732173586327153697 : ℝ) / 9843750000000000000000000000000000000000
    + (92353352930503901285042113883949166859293 : ℝ) / 246093750000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-8121837635150126784852882821417503 : ℝ)
    / 195312500000000000000000000000 + (457781448715132542105494254860461145249197 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-22639970366857404994887791990075189 : ℝ) / 7031250000000000000000000000000
    + (261034093419903556825821589249 : ℝ) / 56250000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-2408118410991760566170897 : ℝ) / 14062500000000000000000
    + (119267943568014156016205448583 : ℝ) / 421875000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-14968622128954225532869 : ℝ) / 2343750000000000000000 + (84342207609206637689 : ℝ)
    / 7031250000000000000 * Real.sqrt 2) * s ^ 6 + ((-379466064298163 : ℝ) / 2460937500000000
    + (26618914906911980027 : ℝ) / 73828125000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-2155533117131 : ℝ) / 1230468750000000 + (886849067 : ℝ) / 123046875000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (77768519 : ℝ) / 1107421875000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp6Tail3_eq (s : ℝ) : l9Sp6TailB3 s = l9Sp6Tail3Exact s := by
  simp only [l9Sp6TailB3, l9Sp6Tail3Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern3, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9Sp6Tail3Low (s : ℝ) : ℝ :=
  (23385215533521588108456176520476731170959320991230925617007 : ℝ)
    / 28125000000000000000000000000000000000000000000000000
    + (117070714576067334369396778606116552924561713235917189793773 : ℝ)
    / 196875000000000000000000000000000000000000000000000000 * s
    + (4495716013754225674594528260299064836989545564460441 : ℝ)
    / 24609375000000000000000000000000000000000000000 * s ^ 2
    + (1328543705923415717794277551125159559065889955961509 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (18803819222052594540137654341328167096013 : ℝ) / 5625000000000000000000000000000000000
    * s ^ 4 + (3214226367337087032704665496345609954057 : ℝ)
    / 14062500000000000000000000000000000000 * s ^ 5 + (2479067583143452109900119805431 : ℝ)
    / 234375000000000000000000000000 * s ^ 6 + (97262402029566660037088736237 : ℝ)
    / 273437500000000000000000000000 * s ^ 7 + (103864066661348080879 : ℝ) / 12304687500000000000000
    * s ^ 8 + (523720449024900143 : ℝ) / 5273437500000000000000 * s ^ 9

private theorem l9Sp6Tail3_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp6Tail3Low s ≤ l9Sp6Tail3Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp6Tail3Exact s - l9Sp6Tail3Low s =
      (97797331963315718193354907860237671036452002579 : ℝ)
      / 31250000000000000000000000000000000000000 * l9GapLo
      + (9545444301494236141979948057680271451194202345187 : ℝ)
      / 5906250000000000000000000000000000000000000 * l9GapLo * s
      + (92353352930503901285042113883949166859293 : ℝ) / 246093750000000000000000000000000000
      * l9GapLo * s ^ 2 + (457781448715132542105494254860461145249197 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (261034093419903556825821589249 : ℝ) / 56250000000000000000000000 * l9GapLo * s ^ 4
      + (119267943568014156016205448583 : ℝ) / 421875000000000000000000000 * l9GapLo * s ^ 5
      + (84342207609206637689 : ℝ) / 7031250000000000000 * l9GapLo * s ^ 6
      + (26618914906911980027 : ℝ) / 73828125000000000000 * l9GapLo * s ^ 7 + (886849067 : ℝ)
      / 123046875000 * l9GapLo * s ^ 8 + (77768519 : ℝ) / 1107421875000 * l9GapLo * s ^ 9 := by
    unfold l9Sp6Tail3Exact l9Sp6Tail3Low l9GapLo
    ring
  have hrem : 0 ≤
      (97797331963315718193354907860237671036452002579 : ℝ)
      / 31250000000000000000000000000000000000000 * l9GapLo
      + (9545444301494236141979948057680271451194202345187 : ℝ)
      / 5906250000000000000000000000000000000000000 * l9GapLo * s
      + (92353352930503901285042113883949166859293 : ℝ) / 246093750000000000000000000000000000
      * l9GapLo * s ^ 2 + (457781448715132542105494254860461145249197 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (261034093419903556825821589249 : ℝ) / 56250000000000000000000000 * l9GapLo * s ^ 4
      + (119267943568014156016205448583 : ℝ) / 421875000000000000000000000 * l9GapLo * s ^ 5
      + (84342207609206637689 : ℝ) / 7031250000000000000 * l9GapLo * s ^ 6
      + (26618914906911980027 : ℝ) / 73828125000000000000 * l9GapLo * s ^ 7 + (886849067 : ℝ)
      / 123046875000 * l9GapLo * s ^ 8 + (77768519 : ℝ) / 1107421875000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp6Tail3_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp6Tail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp6Tail3Low s =
      (23385215533521588108456176520476731170959320991230925617007 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (795169646593963692601067949698075308347499467841732751832607 : ℝ)
      / 98437500000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (27244467298277828109852725944807385703072059365846088499349 : ℝ)
      / 781250000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (46302982256888727896184844123643517283639814513001082093819 : ℝ)
      / 527343750000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (1998204126041082059327399473576192693048430434576665383046533 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (1077708726131770654639684696063493435313510184598075313920153 : ℝ)
      / 7031250000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (2324574435235238462193039696788517290733977597856479772634079 : ℝ)
      / 21093750000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (626636895082780517839915875397960091574879884383908392981963 : ℝ)
      / 12304687500000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (343145481875163758125546533358531585586212046439567337171 : ℝ)
      / 25000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (23117007786956144407286809118798969868610814106050302793773 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp6Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp6Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp6Tail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp6Tail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp6Tail3Low s =
      (23117007786956144407286809118798969868610814106050302793773 : ℝ)
      / 14062500000000000000000000000000000000000000000000000
      + (3340830339516819048880301567781491538945122407154688441171 : ℝ)
      / 3125000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (29498443907534152400887100327276193523284766949572327 : ℝ)
      / 98437500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (1998555227716322976103812720730604270567989955961509 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (26198159254281211445505079554065187004127 : ℝ) / 5625000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (1406185787265953476244356153812243318019 : ℝ)
      / 4687500000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (3119991387216597340458652222853 : ℝ) / 234375000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (150048946923982170306085518019 : ℝ) / 351562500000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (57431098045435491941 : ℝ) / 6152343750000000000000 * (s - (1 : ℝ)) ^ 8
      + (523720449024900143 : ℝ) / 5273437500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp6Tail3Low
    ring
  rw [key]
  positivity

private theorem l9Sp6Tail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6Tail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp6Tail3_iv0 hs h0
  exact l9Sp6Tail3_tail h0.le

private theorem l9Sp6Tail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6TailB3 s := by
  rw [l9Sp6Tail3_eq]
  exact le_trans (l9Sp6Tail3_low_nonneg hs) (l9Sp6Tail3_low_le hs)

private def l9Sp6TailB4 (q : ℝ) : ℝ :=
  l9Bern4 (l9T 0 ((13 : ℝ) + q)) (l9T 1 ((13 : ℝ) + q)) (l9T 2 ((13 : ℝ) + q)) (l9T 3 ((13 : ℝ) +
      q)) (l9T 4 ((13 : ℝ) + q)) (70 : ℝ)
    (((7 : ℝ) + q) * ((7 : ℝ) + q - 3) + (42 : ℝ))

private def l9Sp6Tail4Exact (s : ℝ) : ℝ :=
  ((-10109046636998838107645934171559811657724034003226029 : ℝ)
    / 11250000000000000000000000000000000000000000000
    + (97797331963315718193354907860237671036452002579 : ℝ)
    / 125000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-289156554443234039296238516542953850619650217 : ℝ) / 656250000000000000000000000000000000000
    + (9895961352862647672085771347359933059536888345187 : ℝ)
    / 23625000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-3143977519207345080055248286829233315452211 : ℝ) / 32812500000000000000000000000000000000
    + (59851436583858907379132902698310522073657 : ℝ) / 590625000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-17146362196960489433611024246357007 : ℝ)
    / 1406250000000000000000000000000 + (1286116830423716197560474568291736594111 : ℝ)
    / 88593750000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-141249631284289915595518762954607 : ℝ) / 140625000000000000000000000000
    + (114018149449993701522084563419 : ℝ) / 84375000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-78554733056666508190693 : ℝ) / 1406250000000000000000 + (3591051959706188210458071767 : ℝ)
    / 42187500000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-733383212284908484651 : ℝ)
    / 351562500000000000000 + (2605835216793277321 : ℝ) / 703125000000000000 * Real.sqrt 2) * s ^ 6
    + ((-11652839792533 : ℝ) / 246093750000000 + (81594550926347393 : ℝ) / 738281250000000000
    * Real.sqrt 2) * s ^ 7 + ((-23573820187 : ℝ) / 49218750000000 + (25233029 : ℝ) / 12304687500
    * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (775049 : ℝ) / 44296875000 * Real.sqrt 2) * s ^ 9

private theorem l9Sp6Tail4_eq (s : ℝ) : l9Sp6TailB4 s = l9Sp6Tail4Exact s := by
  simp only [l9Sp6TailB4, l9Sp6Tail4Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern4, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9Sp6Tail4Low (s : ℝ) : ℝ :=
  (23385215533521588108456176520476731170959320991230925617007 : ℝ)
    / 112500000000000000000000000000000000000000000000000000
    + (119512226598376804899533990326427566814166278569061383793773 : ℝ)
    / 787500000000000000000000000000000000000000000000000000 * s
    + (935037266616301240170165112124336970803372916782903 : ℝ)
    / 19687500000000000000000000000000000000000000000 * s ^ 2
    + (3517252599852504980801785310529301015197181300967 : ℝ)
    / 421875000000000000000000000000000000000000000 * s ^ 3
    + (849958161532629993847760487648955299367 : ℝ) / 937500000000000000000000000000000000 * s ^ 4
    + (90729079763062096064160498771006353593 : ℝ) / 1406250000000000000000000000000000000 * s ^ 5
    + (221844108032060499869674001077 : ℝ) / 70312500000000000000000000000 * s ^ 6
    + (2681120038597704338223080047 : ℝ) / 24609375000000000000000000000 * s ^ 7
    + (2979143678472551873 : ℝ) / 1230468750000000000000 * s ^ 8 + (5219451463339553 : ℝ)
    / 210937500000000000000 * s ^ 9

private theorem l9Sp6Tail4_low_le {s : ℝ} (hs : 0 ≤ s) : l9Sp6Tail4Low s ≤ l9Sp6Tail4Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9Sp6Tail4Exact s - l9Sp6Tail4Low s =
      (97797331963315718193354907860237671036452002579 : ℝ)
      / 125000000000000000000000000000000000000000 * l9GapLo
      + (9895961352862647672085771347359933059536888345187 : ℝ)
      / 23625000000000000000000000000000000000000000 * l9GapLo * s
      + (59851436583858907379132902698310522073657 : ℝ) / 590625000000000000000000000000000000
      * l9GapLo * s ^ 2 + (1286116830423716197560474568291736594111 : ℝ)
      / 88593750000000000000000000000000000 * l9GapLo * s ^ 3 + (114018149449993701522084563419 : ℝ)
      / 84375000000000000000000000 * l9GapLo * s ^ 4 + (3591051959706188210458071767 : ℝ)
      / 42187500000000000000000000 * l9GapLo * s ^ 5 + (2605835216793277321 : ℝ)
      / 703125000000000000 * l9GapLo * s ^ 6 + (81594550926347393 : ℝ) / 738281250000000000
      * l9GapLo * s ^ 7 + (25233029 : ℝ) / 12304687500 * l9GapLo * s ^ 8 + (775049 : ℝ)
      / 44296875000 * l9GapLo * s ^ 9 := by
    unfold l9Sp6Tail4Exact l9Sp6Tail4Low l9GapLo
    ring
  have hrem : 0 ≤
      (97797331963315718193354907860237671036452002579 : ℝ)
      / 125000000000000000000000000000000000000000 * l9GapLo
      + (9895961352862647672085771347359933059536888345187 : ℝ)
      / 23625000000000000000000000000000000000000000 * l9GapLo * s
      + (59851436583858907379132902698310522073657 : ℝ) / 590625000000000000000000000000000000
      * l9GapLo * s ^ 2 + (1286116830423716197560474568291736594111 : ℝ)
      / 88593750000000000000000000000000000 * l9GapLo * s ^ 3 + (114018149449993701522084563419 : ℝ)
      / 84375000000000000000000000 * l9GapLo * s ^ 4 + (3591051959706188210458071767 : ℝ)
      / 42187500000000000000000000 * l9GapLo * s ^ 5 + (2605835216793277321 : ℝ)
      / 703125000000000000 * l9GapLo * s ^ 6 + (81594550926347393 : ℝ) / 738281250000000000
      * l9GapLo * s ^ 7 + (25233029 : ℝ) / 12304687500 * l9GapLo * s ^ 8 + (775049 : ℝ)
      / 44296875000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9Sp6Tail4_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9Sp6Tail4Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9Sp6Tail4Low s =
      (23385215533521588108456176520476731170959320991230925617007 : ℝ)
      / 112500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (796390402605118427866136555558230815292301750508304848832607 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (245949057782110953290501250366304652443829072679071444494141 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (46513995673136250093315160054878818338501917047960323881319 : ℝ)
      / 2109375000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (2010284520571919306625357282700886927405424476771541629046533 : ℝ)
      / 56250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (120645920004262751155057002712328317988664116087393307380017 : ℝ)
      / 3125000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (2345453542131428226548793197376757608031022176583220066634079 : ℝ)
      / 84375000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (633173942123643938417108006671030694177594643515539157606963 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (3124972274339722856959186342723575980763782878022951570539 : ℝ)
      / 900000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (23424507835743938458668817033145474629585586233866598793773 : ℝ)
      / 56250000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9Sp6Tail4Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9Sp6Tail4Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9Sp6Tail4_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9Sp6Tail4Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9Sp6Tail4Low s =
      (23424507835743938458668817033145474629585586233866598793773 : ℝ)
      / 56250000000000000000000000000000000000000000000000000
      + (31019606750925535136140413756171545737067692456729831970539 : ℝ)
      / 112500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (1548227570379699978212687309419461370154240298918283 : ℝ)
      / 19687500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (5347652571313903654548396012767879614836781300967 : ℝ)
      / 421875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (3601481658869152078208303171491129434031 : ℝ) / 2812500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (13418085145319783310975674995182928177 : ℝ)
      / 156250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (280379283330544177114935602017 : ℝ) / 70312500000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (50471503544433948579413969 : ℝ) / 390625000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (6506329760595756811 : ℝ) / 2460937500000000000000 * (s - (1 : ℝ)) ^ 8
      + (5219451463339553 : ℝ) / 210937500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9Sp6Tail4Low
    ring
  rw [key]
  positivity

private theorem l9Sp6Tail4_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6Tail4Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9Sp6Tail4_iv0 hs h0
  exact l9Sp6Tail4_tail h0.le

private theorem l9Sp6Tail4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9Sp6TailB4 s := by
  rw [l9Sp6Tail4_eq]
  exact le_trans (l9Sp6Tail4_low_nonneg hs) (l9Sp6Tail4_low_le hs)

private def l9SpRTripB0 (x : ℝ) : ℝ :=
  l9Bern0 (l9W0 (9 + x) 1 1 1 0) (l9W1 (9 + x) 1 1 1 0) (l9W2 (9 + x) 1 1 1 0) (l9W3 (9 + x) 1 1 1
      0) (l9W4 (9 + x) 1 1 1 0)
    ((9 + x) * (6 + x) + 72) ((9 + x) * (6 + x) + (8 + x) * (9 + x))

private def l9SpRTrip0Exact (s : ℝ) : ℝ :=
  ((-1134581755831584041138757756356245250886006343169421817 : ℝ)
    / 750000000000000000000000000000000000000000000
    + (200567664523172664425191232098937571024466765207308703 : ℝ)
    / 187500000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-153688545925384856520232718795581903490090019922169 : ℝ)
    / 196875000000000000000000000000000000000000
    + (869397021323176955782258522948454109674616092607191 : ℝ)
    / 1575000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-498259132475213093209613269407875090191777481 : ℝ) / 2812500000000000000000000000000000000
    + (132123134618008077579091475291893288657597931 : ℝ) / 1054687500000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-1236665319093322797781783263392009623363 : ℝ)
    / 52734375000000000000000000000000 + (41975721713334880968512636447613945434767 : ℝ)
    / 2531250000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-18845984003028349339235744356449011 : ℝ) / 9375000000000000000000000000
    + (3331851814115196013324051829595899 : ℝ) / 2343750000000000000000000000 * Real.sqrt 2) * s ^ 4
    + ((-13662181673540506124479914173 : ℝ) / 117187500000000000000000
    + (695688210010189989727373457073 : ℝ) / 8437500000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-325873699825668638528029 : ℝ) / 70312500000000000000 + (86435567082297851635279 : ℝ)
    / 26367187500000000000 * Real.sqrt 2) * s ^ 6 + ((-126618352260420241 : ℝ) / 1025390625000000
    + (12898589182767291607 : ℝ) / 147656250000000000 * Real.sqrt 2) * s ^ 7 + (
    (-2811339572939 : ℝ) / 1406250000000 + (165791236667 : ℝ) / 117187500000 * Real.sqrt 2) * s ^ 8
    + ((-775049 : ℝ) / 52734375 + (13175833 : ℝ) / 1265625000 * Real.sqrt 2) * s ^ 9

private theorem l9SpRTrip0_eq (s : ℝ) : l9SpRTripB0 s = l9SpRTrip0Exact s := by
  simp only [l9SpRTripB0, l9SpRTrip0Exact, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1, l9PA_c2,
    l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern0, bern4E0]
  ring

private def l9SpRTrip0Low (s : ℝ) : ℝ :=
  (7238365107088666482162606668188924444866114295817993430611 : ℝ)
    / 18750000000000000000000000000000000000000000000000000000
    + (469123623808152085804541857245440668534651079340518900267 : ℝ)
    / 157500000000000000000000000000000000000000000000000000 * s
    + (105140047312086431910155756469483747990993055048549 : ℝ)
    / 35156250000000000000000000000000000000000000000 * s ^ 2
    + (3332865169861300906882405091799676998317927059 : ℝ)
    / 3125000000000000000000000000000000000000000 * s ^ 3
    + (45402257171106874489323402307977233272063 : ℝ) / 234375000000000000000000000000000000000
    * s ^ 4 + (5820709413434613676956712486320104767 : ℝ) / 281250000000000000000000000000000000
    * s ^ 5 + (1190460143393742617158985295041 : ℝ) / 878906250000000000000000000000 * s ^ 6
    + (277234406932125808402400953 : ℝ) / 4921875000000000000000000000 * s ^ 7
    + (55775301494750626237 : ℝ) / 35156250000000000000000 * s ^ 8 + (358508045802269 : ℝ)
    / 14062500000000000000 * s ^ 9

private theorem l9SpRTrip0_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTrip0Low s ≤ l9SpRTrip0Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTrip0Exact s - l9SpRTrip0Low s =
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 187500000000000000000000000000000000000000000 * l9GapLo
      + (869397021323176955782258522948454109674616092607191 : ℝ)
      / 1575000000000000000000000000000000000000000 * l9GapLo * s
      + (132123134618008077579091475291893288657597931 : ℝ) / 1054687500000000000000000000000000000
      * l9GapLo * s ^ 2 + (41975721713334880968512636447613945434767 : ℝ)
      / 2531250000000000000000000000000000 * l9GapLo * s ^ 3
      + (3331851814115196013324051829595899 : ℝ) / 2343750000000000000000000000 * l9GapLo * s ^ 4
      + (695688210010189989727373457073 : ℝ) / 8437500000000000000000000 * l9GapLo * s ^ 5
      + (86435567082297851635279 : ℝ) / 26367187500000000000 * l9GapLo * s ^ 6
      + (12898589182767291607 : ℝ) / 147656250000000000 * l9GapLo * s ^ 7 + (165791236667 : ℝ)
      / 117187500000 * l9GapLo * s ^ 8 + (13175833 : ℝ) / 1265625000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTrip0Exact l9SpRTrip0Low l9GapLo
    ring
  have hrem : 0 ≤
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 187500000000000000000000000000000000000000000 * l9GapLo
      + (869397021323176955782258522948454109674616092607191 : ℝ)
      / 1575000000000000000000000000000000000000000 * l9GapLo * s
      + (132123134618008077579091475291893288657597931 : ℝ) / 1054687500000000000000000000000000000
      * l9GapLo * s ^ 2 + (41975721713334880968512636447613945434767 : ℝ)
      / 2531250000000000000000000000000000 * l9GapLo * s ^ 3
      + (3331851814115196013324051829595899 : ℝ) / 2343750000000000000000000000 * l9GapLo * s ^ 4
      + (695688210010189989727373457073 : ℝ) / 8437500000000000000000000 * l9GapLo * s ^ 5
      + (86435567082297851635279 : ℝ) / 26367187500000000000 * l9GapLo * s ^ 6
      + (12898589182767291607 : ℝ) / 147656250000000000 * l9GapLo * s ^ 7 + (165791236667 : ℝ)
      / 117187500000 * l9GapLo * s ^ 8 + (13175833 : ℝ) / 1265625000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTrip0_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTrip0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTrip0Low s =
      (7238365107088666482162606668188924444866114295817993430611 : ℝ)
      / 18750000000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (2540860064760138179640087303401308391416323300260898009052979 : ℝ)
      / 393750000000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (4008061256754360403499878064629464557127731552748132459720479 : ℝ)
      / 98437500000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (646072029001728022105668601412385650743468041629756012265331 : ℝ)
      / 4687500000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (8011063028197373953175136624663580197576705341316412961055479 : ℝ)
      / 28125000000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (1183753094528373593295586828558626085080388620887828779080331 : ℝ)
      / 3125000000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (4601978191991718893071410482804620001338974603328814087463493 : ℝ)
      / 14062500000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (17538046505775746843139610901356880558765066262600862713057979 : ℝ)
      / 98437500000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (7309589717553086027431324481968006064725151587043406787908493 : ℝ)
      / 131250000000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (47735003062092050174844521943130390960902586738749585916037 : ℝ)
      / 6250000000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTrip0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTrip0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTrip0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTrip0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTrip0Low s =
      (47735003062092050174844521943130390960902586738749585916037 : ℝ)
      / 6250000000000000000000000000000000000000000000000000000
      + (684930344472924582245716066113455130754174922632105980089 : ℝ)
      / 52500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (266519620236936831317324268322777087587829793289799 : ℝ)
      / 35156250000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (6492164413370522404409248866641389969161287059 : ℝ)
      / 3125000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (24968630773268893338808971256491667711521 : ℝ) / 78125000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (8464964952414220470419021396398824767 : ℝ)
      / 281250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (1577928030345687228277886486291 : ℝ) / 878906250000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (344219945983355099187840953 : ℝ) / 4921875000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (63841732525301678737 : ℝ) / 35156250000000000000000 * (s - (1 : ℝ)) ^ 8
      + (358508045802269 : ℝ) / 14062500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9SpRTrip0Low
    ring
  rw [key]
  positivity

private theorem l9SpRTrip0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTrip0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTrip0_iv0 hs h0
  exact l9SpRTrip0_tail h0.le

private theorem l9SpRTrip0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTripB0 s := by
  rw [l9SpRTrip0_eq]
  exact le_trans (l9SpRTrip0_low_nonneg hs) (l9SpRTrip0_low_le hs)

private def l9SpRTripB1 (x : ℝ) : ℝ :=
  l9Bern1 (l9W0 (9 + x) 1 1 1 0) (l9W1 (9 + x) 1 1 1 0) (l9W2 (9 + x) 1 1 1 0) (l9W3 (9 + x) 1 1 1
      0) (l9W4 (9 + x) 1 1 1 0)
    ((9 + x) * (6 + x) + 72) ((9 + x) * (6 + x) + (8 + x) * (9 + x))

private def l9SpRTrip1Exact (s : ℝ) : ℝ :=
  ((-1134581755831584041138757756356245250886006343169421817 : ℝ)
    / 187500000000000000000000000000000000000000000
    + (200567664523172664425191232098937571024466765207308703 : ℝ)
    / 46875000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-26149079981199249518165258121369722307083724614399 : ℝ)
    / 8203125000000000000000000000000000000000
    + (295843943591486474776878868339021285898744581287997 : ℝ)
    / 131250000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-209894939391127667872607414859718382204989907951 : ℝ)
    / 281250000000000000000000000000000000000
    + (37104980120009338043051971835015697917026866109 : ℝ) / 70312500000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-1076991038912219798388735694086038751236603 : ℝ)
    / 10546875000000000000000000000000000 + (18277748948208735742395429419813855744657251 : ℝ)
    / 253125000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-1407415726437651426386379740747927301 : ℝ) / 156250000000000000000000000000
    + (2239347899889851129103203528938751081 : ℝ) / 351562500000000000000000000000 * Real.sqrt
    2) * s ^ 4 + ((-208402098115822559396209091521 : ℝ) / 390625000000000000000000
    + (31834691160942679281584315776463 : ℝ) / 84375000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-3343982158809652051592623 : ℝ) / 156250000000000000000 + (5321489593154377836724063 : ℝ)
    / 351562500000000000000 * Real.sqrt 2) * s ^ 6 + ((-346288992860694871361 : ℝ)
    / 615234375000000000 + (5879019524022215494387 : ℝ) / 14765625000000000000 * Real.sqrt
    2) * s ^ 7 + ((-101886828692191 : ℝ) / 11718750000000 + (54073787041307 : ℝ) / 8789062500000
    * Real.sqrt 2) * s ^ 8 + ((-77241281 : ℝ) / 1318359375 + (1313101777 : ℝ) / 31640625000
    * Real.sqrt 2) * s ^ 9

private theorem l9SpRTrip1_eq (s : ℝ) : l9SpRTripB1 s = l9SpRTrip1Exact s := by
  simp only [l9SpRTripB1, l9SpRTrip1Exact, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1, l9PA_c2,
    l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern1, bern4E0, bern4E1]
  ring

private def l9SpRTrip1Low (s : ℝ) : ℝ :=
  (7238365107088666482162606668188924444866114295817993430611 : ℝ)
    / 4687500000000000000000000000000000000000000000000000000
    + (123767291742720723888536178594069678222758364828029187289 : ℝ)
    / 13125000000000000000000000000000000000000000000000000 * s
    + (63126940451910337823980092086050486287601125591071833 : ℝ)
    / 7031250000000000000000000000000000000000000000000 * s ^ 2
    + (9505758416907147525891321510279613983867015124943 : ℝ)
    / 2812500000000000000000000000000000000000000000 * s ^ 3
    + (7692880142959550955127645226337484989947399 : ℝ) / 11718750000000000000000000000000000000000
    * s ^ 4 + (206626688260821486686126107157727616577 : ℝ) / 2812500000000000000000000000000000000
    * s ^ 5 + (58763244267250991703653197676977 : ℝ) / 11718750000000000000000000000000 * s ^ 6
    + (36147951706247251920555660191 : ℝ) / 164062500000000000000000000000 * s ^ 7
    + (1892049446008827027253 : ℝ) / 292968750000000000000000 * s ^ 8 + (35728864506081461 : ℝ)
    / 351562500000000000000 * s ^ 9

private theorem l9SpRTrip1_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTrip1Low s ≤ l9SpRTrip1Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTrip1Exact s - l9SpRTrip1Low s =
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 46875000000000000000000000000000000000000000 * l9GapLo
      + (295843943591486474776878868339021285898744581287997 : ℝ)
      / 131250000000000000000000000000000000000000 * l9GapLo * s
      + (37104980120009338043051971835015697917026866109 : ℝ)
      / 70312500000000000000000000000000000000 * l9GapLo * s ^ 2
      + (18277748948208735742395429419813855744657251 : ℝ) / 253125000000000000000000000000000000
      * l9GapLo * s ^ 3 + (2239347899889851129103203528938751081 : ℝ)
      / 351562500000000000000000000000 * l9GapLo * s ^ 4 + (31834691160942679281584315776463 : ℝ)
      / 84375000000000000000000000 * l9GapLo * s ^ 5 + (5321489593154377836724063 : ℝ)
      / 351562500000000000000 * l9GapLo * s ^ 6 + (5879019524022215494387 : ℝ)
      / 14765625000000000000 * l9GapLo * s ^ 7 + (54073787041307 : ℝ) / 8789062500000 * l9GapLo
      * s ^ 8 + (1313101777 : ℝ) / 31640625000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTrip1Exact l9SpRTrip1Low l9GapLo
    ring
  have hrem : 0 ≤
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 46875000000000000000000000000000000000000000 * l9GapLo
      + (295843943591486474776878868339021285898744581287997 : ℝ)
      / 131250000000000000000000000000000000000000 * l9GapLo * s
      + (37104980120009338043051971835015697917026866109 : ℝ)
      / 70312500000000000000000000000000000000 * l9GapLo * s ^ 2
      + (18277748948208735742395429419813855744657251 : ℝ) / 253125000000000000000000000000000000
      * l9GapLo * s ^ 3 + (2239347899889851129103203528938751081 : ℝ)
      / 351562500000000000000000000000 * l9GapLo * s ^ 4 + (31834691160942679281584315776463 : ℝ)
      / 84375000000000000000000000 * l9GapLo * s ^ 5 + (5321489593154377836724063 : ℝ)
      / 351562500000000000000 * l9GapLo * s ^ 6 + (5879019524022215494387 : ℝ)
      / 14765625000000000000 * l9GapLo * s ^ 7 + (54073787041307 : ℝ) / 8789062500000 * l9GapLo
      * s ^ 8 + (1313101777 : ℝ) / 31640625000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTrip1_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTrip1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTrip1Low s =
      (7238365107088666482162606668188924444866114295817993430611 : ℝ)
      / 4687500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (765435231103387798097584666581076435583461112706606554350993 : ℝ)
      / 32812500000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (3445504672962255005840705661499928595427675013898789983220479 : ℝ)
      / 24609375000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (539032726473270511443853344580150348727896881773894218765331 : ℝ)
      / 1171875000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (2184645870450293239849948787235617993184681283479043290018493 : ℝ)
      / 2343750000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (8598828509192195673591165388159478971905471442833571936722979 : ℝ)
      / 7031250000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (3679021199061969382367546210443925459150362946024303472963493 : ℝ)
      / 3515625000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (4642022917311517409518959340632845464684975366824560522185993 : ℝ)
      / 8203125000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (5776763830342575904846222185471166420846917244584807209908493 : ℝ)
      / 32812500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (37604875226719299613311008134418092774133183740800117916037 : ℝ)
      / 1562500000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTrip1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTrip1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTrip1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTrip1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTrip1Low s =
      (37604875226719299613311008134418092774133183740800117916037 : ℝ)
      / 1562500000000000000000000000000000000000000000000000000
      + (532223035002948688827823340773541245385701792970566030489 : ℝ)
      / 13125000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (18649207092982212070694810199574491171648819492016037 : ℝ)
      / 781250000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (19261983755842206853156633956904965339986518164943 : ℝ)
      / 2812500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (38924607474042395572771903923266896005904697 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (305312203097508400953325962281334496577 : ℝ) / 2812500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 5 + (79056356320521532025254387772477 : ℝ)
      / 11718750000000000000000000000000 * (s - (1 : ℝ)) ^ 6 + (15074859382689655182483033397 : ℝ)
      / 54687500000000000000000000000 * (s - (1 : ℝ)) ^ 7 + (2160015929804437984753 : ℝ)
      / 292968750000000000000000 * (s - (1 : ℝ)) ^ 8 + (35728864506081461 : ℝ)
      / 351562500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9SpRTrip1Low
    ring
  rw [key]
  positivity

private theorem l9SpRTrip1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTrip1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTrip1_iv0 hs h0
  exact l9SpRTrip1_tail h0.le

private theorem l9SpRTrip1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTripB1 s := by
  rw [l9SpRTrip1_eq]
  exact le_trans (l9SpRTrip1_low_nonneg hs) (l9SpRTrip1_low_le hs)

private def l9SpRTripB2 (x : ℝ) : ℝ :=
  l9Bern2 (l9W0 (9 + x) 1 1 1 0) (l9W1 (9 + x) 1 1 1 0) (l9W2 (9 + x) 1 1 1 0) (l9W3 (9 + x) 1 1 1
      0) (l9W4 (9 + x) 1 1 1 0)
    ((9 + x) * (6 + x) + 72) ((9 + x) * (6 + x) + (8 + x) * (9 + x))

private def l9SpRTrip2Exact (s : ℝ) : ℝ :=
  ((-1134581755831584041138757756356245250886006343169421817 : ℝ)
    / 125000000000000000000000000000000000000000000
    + (200567664523172664425191232098937571024466765207308703 : ℝ)
    / 31250000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-160100413849006137697750378660854764194914675450619 : ℝ)
    / 32812500000000000000000000000000000000000
    + (905666640225741892879014687085673605717851395120791 : ℝ)
    / 262500000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-109069046355963410759438410883904912971134411751 : ℝ) / 93750000000000000000000000000000000000
    + (57843056142741519021735855481208598059541425927 : ℝ) / 70312500000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-565880965663191178352994695992062801028903 : ℝ)
    / 3515625000000000000000000000000000 + (9603525216529526012519824263962837022503851 : ℝ)
    / 84375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-39997837569257025260946808371367672669 : ℝ) / 2812500000000000000000000000000
    + (21213071605386492890807090865273647663 : ℝ) / 2109375000000000000000000000000 * Real.sqrt
    2) * s ^ 4 + ((-23441769686984664063933954958121 : ℝ) / 28125000000000000000000000
    + (66309454019246230456574053587197 : ℝ) / 112500000000000000000000000 * Real.sqrt 2) * s ^ 5
    + ((-182333348818961966140683379 : ℝ) / 5625000000000000000000
    + (193425180375072532003025791 : ℝ) / 8437500000000000000000 * Real.sqrt 2) * s ^ 6 + (
    (-3923212421615827826389 : ℝ) / 4921875000000000000 + (33299186408943745423369 : ℝ)
    / 59062500000000000000 * Real.sqrt 2) * s ^ 7 + ((-169601478866639 : ℝ) / 15625000000000
    + (539998382502743 : ℝ) / 70312500000000 * Real.sqrt 2) * s ^ 8 + ((-51885707 : ℝ) / 878906250
    + (882057019 : ℝ) / 21093750000 * Real.sqrt 2) * s ^ 9

private theorem l9SpRTrip2_eq (s : ℝ) : l9SpRTripB2 s = l9SpRTrip2Exact s := by
  simp only [l9SpRTripB2, l9SpRTrip2Exact, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1, l9PA_c2,
    l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern2, bern4E0, bern4E1,
    bern4E2]
  ring

private def l9SpRTrip2Low (s : ℝ) : ℝ :=
  (7238365107088666482162606668188924444866114295817993430611 : ℝ)
    / 3125000000000000000000000000000000000000000000000000000
    + (273480126648172257526675214318977400801899109627656223467 : ℝ)
    / 26250000000000000000000000000000000000000000000000000 * s
    + (7219100242630713948594203453525850074894617357217411 : ℝ)
    / 781250000000000000000000000000000000000000000000 * s ^ 2
    + (9747728725276999378972959191324473107432658456229 : ℝ)
    / 2812500000000000000000000000000000000000000000 * s ^ 3
    + (47846230691934869295637283639216154181841377 : ℝ) / 70312500000000000000000000000000000000000
    * s ^ 4 + (865043942926986044976407677714679297689 : ℝ) / 11250000000000000000000000000000000000
    * s ^ 5 + (1483005394939634003662233636569489 : ℝ) / 281250000000000000000000000000000 * s ^ 6
    + (151244178056532527167303744717 : ℝ) / 656250000000000000000000000000 * s ^ 7
    + (15546043112218477552697 : ℝ) / 2343750000000000000000000 * s ^ 8 + (24000345038364167 : ℝ)
    / 234375000000000000000 * s ^ 9

private theorem l9SpRTrip2_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTrip2Low s ≤ l9SpRTrip2Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTrip2Exact s - l9SpRTrip2Low s =
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 31250000000000000000000000000000000000000000 * l9GapLo
      + (905666640225741892879014687085673605717851395120791 : ℝ)
      / 262500000000000000000000000000000000000000 * l9GapLo * s
      + (57843056142741519021735855481208598059541425927 : ℝ)
      / 70312500000000000000000000000000000000 * l9GapLo * s ^ 2
      + (9603525216529526012519824263962837022503851 : ℝ) / 84375000000000000000000000000000000
      * l9GapLo * s ^ 3 + (21213071605386492890807090865273647663 : ℝ)
      / 2109375000000000000000000000000 * l9GapLo * s ^ 4 + (66309454019246230456574053587197 : ℝ)
      / 112500000000000000000000000 * l9GapLo * s ^ 5 + (193425180375072532003025791 : ℝ)
      / 8437500000000000000000 * l9GapLo * s ^ 6 + (33299186408943745423369 : ℝ)
      / 59062500000000000000 * l9GapLo * s ^ 7 + (539998382502743 : ℝ) / 70312500000000 * l9GapLo
      * s ^ 8 + (882057019 : ℝ) / 21093750000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTrip2Exact l9SpRTrip2Low l9GapLo
    ring
  have hrem : 0 ≤
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 31250000000000000000000000000000000000000000 * l9GapLo
      + (905666640225741892879014687085673605717851395120791 : ℝ)
      / 262500000000000000000000000000000000000000 * l9GapLo * s
      + (57843056142741519021735855481208598059541425927 : ℝ)
      / 70312500000000000000000000000000000000 * l9GapLo * s ^ 2
      + (9603525216529526012519824263962837022503851 : ℝ) / 84375000000000000000000000000000000
      * l9GapLo * s ^ 3 + (21213071605386492890807090865273647663 : ℝ)
      / 2109375000000000000000000000000 * l9GapLo * s ^ 4 + (66309454019246230456574053587197 : ℝ)
      / 112500000000000000000000000 * l9GapLo * s ^ 5 + (193425180375072532003025791 : ℝ)
      / 8437500000000000000000 * l9GapLo * s ^ 6 + (33299186408943745423369 : ℝ)
      / 59062500000000000000 * l9GapLo * s ^ 7 + (539998382502743 : ℝ) / 70312500000000 * l9GapLo
      * s ^ 8 + (882057019 : ℝ) / 21093750000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTrip2_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTrip2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTrip2Low s =
      (7238365107088666482162606668188924444866114295817993430611 : ℝ)
      / 3125000000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (2051751321860188608945420696085150222084443375978741317052979 : ℝ)
      / 65625000000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (2887052743575864245682587004406636575661978114549447506720479 : ℝ)
      / 16406250000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (3898324592199977373787663983230476963580881463762291827387979 : ℝ)
      / 7031250000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (15339377814775548448983379548332790936665573484673540337166437 : ℝ)
      / 14062500000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (6562566035966483965175232142043917741285104787676684861722979 : ℝ)
      / 4687500000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (8281701833338992516042852781173651250722683513659378575390479 : ℝ)
      / 7031250000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (30929929015625039323048731596801383709687667558539501260173937 : ℝ)
      / 49218750000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (4230567352958037140226544955577591364652540470126207631908493 : ℝ)
      / 21875000000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (81886741928835454656408805252956919748464310228551949748111 : ℝ)
      / 3125000000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTrip2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTrip2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTrip2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTrip2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTrip2Low s =
      (81886741928835454656408805252956919748464310228551949748111 : ℝ)
      / 3125000000000000000000000000000000000000000000000000000
      + (371318955423438601250883910143477831800284429709026080889 : ℝ)
      / 8750000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (172785619432867655593530710690187520474457570836674199 : ℝ)
      / 7031250000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (19886092085445390011295363295307203820749778776229 : ℝ)
      / 2812500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (27013614570238972220044684149208071994874209 : ℝ)
      / 23437500000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (1279737072288206268883754052189476657689 : ℝ) / 11250000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 5 + (1991391868746152777774806790720489 : ℝ)
      / 281250000000000000000000000000000 * (s - (1 : ℝ)) ^ 6 + (188486549407769024918945024717 : ℝ)
      / 656250000000000000000000000000 * (s - (1 : ℝ)) ^ 7 + (17706074165671252582697 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 8 + (24000345038364167 : ℝ)
      / 234375000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9SpRTrip2Low
    ring
  rw [key]
  positivity

private theorem l9SpRTrip2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTrip2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTrip2_iv0 hs h0
  exact l9SpRTrip2_tail h0.le

private theorem l9SpRTrip2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTripB2 s := by
  rw [l9SpRTrip2_eq]
  exact le_trans (l9SpRTrip2_low_nonneg hs) (l9SpRTrip2_low_le hs)

private def l9SpRTripB3 (x : ℝ) : ℝ :=
  l9Bern3 (l9W0 (9 + x) 1 1 1 0) (l9W1 (9 + x) 1 1 1 0) (l9W2 (9 + x) 1 1 1 0) (l9W3 (9 + x) 1 1 1
      0) (l9W4 (9 + x) 1 1 1 0)
    ((9 + x) * (6 + x) + 72) ((9 + x) * (6 + x) + (8 + x) * (9 + x))

private def l9SpRTrip3Exact (s : ℝ) : ℝ :=
  ((-1134581755831584041138757756356245250886006343169421817 : ℝ)
    / 187500000000000000000000000000000000000000000
    + (200567664523172664425191232098937571024466765207308703 : ℝ)
    / 46875000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-40826586952704194571627302148372798636831750803711 : ℝ)
    / 12304687500000000000000000000000000000000
    + (923801449677024361427392769154283353739469046377591 : ℝ)
    / 393750000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-224033112952482698222653528487424367288547739053 : ℝ)
    / 281250000000000000000000000000000000000
    + (118812023470771533806220566605624938030085105381 : ℝ)
    / 210937500000000000000000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-1152053287544246353454488199367602626154009 : ℝ) / 10546875000000000000000000000000000
    + (19551211562679793374643030515566533074958153 : ℝ) / 253125000000000000000000000000000000
    * Real.sqrt 2) * s ^ 3 + ((-6591076554462946937695548918518396071 : ℝ)
    / 703125000000000000000000000000 + (3495527390071865227327878019245628067 : ℝ)
    / 527343750000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-4850121556634985914737187859887 : ℝ) / 9375000000000000000000000
    + (61734411711137877519408313107653 : ℝ) / 168750000000000000000000000 * Real.sqrt 2) * s ^ 5
    + ((-4038976529040105682932230917 : ℝ) / 225000000000000000000000
    + (714034795586529418868493103 : ℝ) / 56250000000000000000000 * Real.sqrt 2) * s ^ 6 + (
    (-2329151319719315486959 : ℝ) / 6562500000000000000 + (118586478402416362872409 : ℝ)
    / 472500000000000000000 * Real.sqrt 2) * s ^ 7 + ((-3371805605137967 : ℝ) / 1125000000000000
    + (596053768649053 : ℝ) / 281250000000000 * Real.sqrt 2) * s ^ 8 + (
    (-54458383 : ℝ) / 42187500000 + (925792511 : ℝ) / 1012500000000 * Real.sqrt 2) * s ^ 9

private theorem l9SpRTrip3_eq (s : ℝ) : l9SpRTripB3 s = l9SpRTrip3Exact s := by
  simp only [l9SpRTripB3, l9SpRTrip3Exact, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1, l9PA_c2,
    l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern3, bern4E0, bern4E1,
    bern4E2, bern4E3]
  ring

private def l9SpRTrip3Low (s : ℝ) : ℝ :=
  (7238365107088666482162606668188924444866114295817993430611 : ℝ)
    / 4687500000000000000000000000000000000000000000000000000
    + (175658378068182343387741892855745766935523124771224885067 : ℝ)
    / 39375000000000000000000000000000000000000000000000000 * s
    + (24675020861290983130879991080900840878094179695537099 : ℝ)
    / 7031250000000000000000000000000000000000000000000 * s ^ 2
    + (3440573833473878463638085438905011008708808950029 : ℝ)
    / 2812500000000000000000000000000000000000000000 * s ^ 3
    + (3827560941029672607552024046067847670901293 : ℝ) / 17578125000000000000000000000000000000000
    * s ^ 4 + (115142913159956923126260553343814660587 : ℝ) / 5625000000000000000000000000000000000
    * s ^ 5 + (5355966253410230975979649740533411 : ℝ) / 5625000000000000000000000000000000 * s ^ 6
    + (257035020119863090671255788311 : ℝ) / 15750000000000000000000000000000 * s ^ 7
    - (407775925068454306439 : ℝ) / 28125000000000000000000000 * s ^ 8 + (25190366630860123 : ℝ)
    / 11250000000000000000000 * s ^ 9

private theorem l9SpRTrip3_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTrip3Low s ≤ l9SpRTrip3Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTrip3Exact s - l9SpRTrip3Low s =
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 46875000000000000000000000000000000000000000 * l9GapLo
      + (923801449677024361427392769154283353739469046377591 : ℝ)
      / 393750000000000000000000000000000000000000 * l9GapLo * s
      + (118812023470771533806220566605624938030085105381 : ℝ)
      / 210937500000000000000000000000000000000 * l9GapLo * s ^ 2
      + (19551211562679793374643030515566533074958153 : ℝ) / 253125000000000000000000000000000000
      * l9GapLo * s ^ 3 + (3495527390071865227327878019245628067 : ℝ)
      / 527343750000000000000000000000 * l9GapLo * s ^ 4 + (61734411711137877519408313107653 : ℝ)
      / 168750000000000000000000000 * l9GapLo * s ^ 5 + (714034795586529418868493103 : ℝ)
      / 56250000000000000000000 * l9GapLo * s ^ 6 + (118586478402416362872409 : ℝ)
      / 472500000000000000000 * l9GapLo * s ^ 7 + (596053768649053 : ℝ) / 281250000000000 * l9GapLo
      * s ^ 8 + (925792511 : ℝ) / 1012500000000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTrip3Exact l9SpRTrip3Low l9GapLo
    ring
  have hrem : 0 ≤
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 46875000000000000000000000000000000000000000 * l9GapLo
      + (923801449677024361427392769154283353739469046377591 : ℝ)
      / 393750000000000000000000000000000000000000 * l9GapLo * s
      + (118812023470771533806220566605624938030085105381 : ℝ)
      / 210937500000000000000000000000000000000 * l9GapLo * s ^ 2
      + (19551211562679793374643030515566533074958153 : ℝ) / 253125000000000000000000000000000000
      * l9GapLo * s ^ 3 + (3495527390071865227327878019245628067 : ℝ)
      / 527343750000000000000000000000 * l9GapLo * s ^ 4 + (61734411711137877519408313107653 : ℝ)
      / 168750000000000000000000000 * l9GapLo * s ^ 5 + (714034795586529418868493103 : ℝ)
      / 56250000000000000000000 * l9GapLo * s ^ 6 + (118586478402416362872409 : ℝ)
      / 472500000000000000000 * l9GapLo * s ^ 7 + (596053768649053 : ℝ) / 281250000000000 * l9GapLo
      * s ^ 8 + (925792511 : ℝ) / 1012500000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTrip3_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTrip3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTrip3Low s =
      (7238365107088666482162606668188924444866114295817993430611 : ℝ)
      / 4687500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (1807196950410213823598087392427071137418503413837662971052979 : ℝ)
      / 98437500000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (2332705468595188123025522093349588497830640854700105030220479 : ℝ)
      / 24609375000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (985826237223402635883226527817050864199588652686511895295993 : ℝ)
      / 3515625000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (1231983285295737363584074497582028117357965758226187896018493 : ℝ)
      / 2343750000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (4564227030516001400811746086558811614001147622519797786722979 : ℝ)
      / 7031250000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (1860082429640804490613585351019604130663694278915282243963493 : ℝ)
      / 3515625000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (6763941023700442015191825426475990880074205519719319273557979 : ℝ)
      / 24609375000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (2712469075349434424126461582432385143092021263667608053908493 : ℝ)
      / 32812500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (17151851834453225013940564681583364606967345744901181916037 : ℝ)
      / 1562500000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTrip3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTrip3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTrip3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTrip3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTrip3Low s =
      (17151851834453225013940564681583364606967345744901181916037 : ℝ)
      / 1562500000000000000000000000000000000000000000000000000
      + (211692368544890041403322056954748307049922832847486131289 : ℝ)
      / 13125000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (61207589068232586667816030382699358192160850020754599 : ℝ)
      / 7031250000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (724565753155002651877515820309976075668959607781 : ℝ)
      / 312500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (735969678364093120761130765204169227587271 : ℝ) / 2197265625000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (16578165914894917740187750377705291843 : ℝ)
      / 625000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (5997328253928001483707730811310911 : ℝ) / 5625000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 6 + (256477778453751765577609068311 : ℝ) / 15750000000000000000000000000000
      * (s - (1 : ℝ)) ^ 7 + (159007324125898461061 : ℝ) / 28125000000000000000000000
      * (s - (1 : ℝ)) ^ 8 + (25190366630860123 : ℝ) / 11250000000000000000000 * (s - (1 : ℝ)) ^ 9 :=
          by
    unfold l9SpRTrip3Low
    ring
  rw [key]
  positivity

private theorem l9SpRTrip3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTrip3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTrip3_iv0 hs h0
  exact l9SpRTrip3_tail h0.le

private theorem l9SpRTrip3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTripB3 s := by
  rw [l9SpRTrip3_eq]
  exact le_trans (l9SpRTrip3_low_nonneg hs) (l9SpRTrip3_low_le hs)

private def l9SpRTripB4 (x : ℝ) : ℝ :=
  l9Bern4 (l9W0 (9 + x) 1 1 1 0) (l9W1 (9 + x) 1 1 1 0) (l9W2 (9 + x) 1 1 1 0) (l9W3 (9 + x) 1 1 1
      0) (l9W4 (9 + x) 1 1 1 0)
    ((9 + x) * (6 + x) + 72) ((9 + x) * (6 + x) + (8 + x) * (9 + x))

private def l9SpRTrip4Exact (s : ℝ) : ℝ :=
  ((-1134581755831584041138757756356245250886006343169421817 : ℝ)
    / 750000000000000000000000000000000000000000000
    + (200567664523172664425191232098937571024466765207308703 : ℝ)
    / 187500000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-55504093924209139625089346175375874966579776993023 : ℝ)
    / 65625000000000000000000000000000000000000
    + (313978753042768943325256950407631033920362232544797 : ℝ)
    / 525000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-56895000028198824495984383754640501560956663651 : ℝ) / 281250000000000000000000000000000000000
    + (10057722826324458451450206869555859957007279909 : ℝ) / 70312500000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-284068365648228057227883152799051049631303 : ℝ)
    / 10546875000000000000000000000000000 + (4820812689966462982627723498730483208627151 : ℝ)
    / 253125000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-6101829326774493130363249329233899733 : ℝ) / 2812500000000000000000000000000
    + (1078666914234819665950248579568353997 : ℝ) / 703125000000000000000000000000 * Real.sqrt
    2) * s ^ 4 + ((-749834362536555970169870952383 : ℝ) / 7031250000000000000000000
    + (25450489290929547806336790276647 : ℝ) / 337500000000000000000000000 * Real.sqrt 2) * s ^ 5
    + ((-674121252789776273308580077 : ℝ) / 225000000000000000000000
    + (39723851203809661411858681 : ℝ) / 18750000000000000000000 * Real.sqrt 2) * s ^ 6 + (
    (-752119162707258036673 : ℝ) / 19687500000000000000 + (12764668648587622163441 : ℝ)
    / 472500000000000000000 * Real.sqrt 2) * s ^ 7 + ((-7646059963471 : ℝ) / 150000000000000
    + (4059260527867 : ℝ) / 112500000000000 * Real.sqrt 2) * s ^ 8 + ((-42451103 : ℝ) / 84375000000
    + (721668751 : ℝ) / 2025000000000 * Real.sqrt 2) * s ^ 9

private theorem l9SpRTrip4_eq (s : ℝ) : l9SpRTripB4 s = l9SpRTrip4Exact s := by
  simp only [l9SpRTripB4, l9SpRTrip4Exact, l9W0, l9W1, l9W2, l9W3, l9W4, l9PA_c0, l9PA_c1, l9PA_c2,
    l9PA_c3, l9PA_c4, l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern4, bern4E0, bern4E1,
    bern4E2, bern4E3]
  ring

private def l9SpRTrip4Low (s : ℝ) : ℝ :=
  (7238365107088666482162606668188924444866114295817993430611 : ℝ)
    / 18750000000000000000000000000000000000000000000000000000
    + (25945543162730809749602857130838044356382379971597848889 : ℝ)
    / 52500000000000000000000000000000000000000000000000000 * s
    + (1802049667107609035481100791321926893445138061942433 : ℝ)
    / 7031250000000000000000000000000000000000000000000 * s ^ 2
    + (199024872228855794362283175240442586657031265643 : ℝ)
    / 2812500000000000000000000000000000000000000000 * s ^ 3
    + (804769705629988722210258991936976459829289 : ℝ) / 70312500000000000000000000000000000000000
    * s ^ 4 + (4196915892495152655170252717018766371 : ℝ) / 3750000000000000000000000000000000000
    * s ^ 5 + (371416854235421491954781005830191 : ℝ) / 5625000000000000000000000000000000 * s ^ 6
    + (4102285250229365538751804871 : ℝ) / 1750000000000000000000000000000 * s ^ 7
    + (67959101105185861831 : ℝ) / 1250000000000000000000000 * s ^ 8 + (19636257809094443 : ℝ)
    / 22500000000000000000000 * s ^ 9

private theorem l9SpRTrip4_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTrip4Low s ≤ l9SpRTrip4Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTrip4Exact s - l9SpRTrip4Low s =
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 187500000000000000000000000000000000000000000 * l9GapLo
      + (313978753042768943325256950407631033920362232544797 : ℝ)
      / 525000000000000000000000000000000000000000 * l9GapLo * s
      + (10057722826324458451450206869555859957007279909 : ℝ)
      / 70312500000000000000000000000000000000 * l9GapLo * s ^ 2
      + (4820812689966462982627723498730483208627151 : ℝ) / 253125000000000000000000000000000000
      * l9GapLo * s ^ 3 + (1078666914234819665950248579568353997 : ℝ)
      / 703125000000000000000000000000 * l9GapLo * s ^ 4 + (25450489290929547806336790276647 : ℝ)
      / 337500000000000000000000000 * l9GapLo * s ^ 5 + (39723851203809661411858681 : ℝ)
      / 18750000000000000000000 * l9GapLo * s ^ 6 + (12764668648587622163441 : ℝ)
      / 472500000000000000000 * l9GapLo * s ^ 7 + (4059260527867 : ℝ) / 112500000000000 * l9GapLo
      * s ^ 8 + (721668751 : ℝ) / 2025000000000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTrip4Exact l9SpRTrip4Low l9GapLo
    ring
  have hrem : 0 ≤
      (200567664523172664425191232098937571024466765207308703 : ℝ)
      / 187500000000000000000000000000000000000000000 * l9GapLo
      + (313978753042768943325256950407631033920362232544797 : ℝ)
      / 525000000000000000000000000000000000000000 * l9GapLo * s
      + (10057722826324458451450206869555859957007279909 : ℝ)
      / 70312500000000000000000000000000000000 * l9GapLo * s ^ 2
      + (4820812689966462982627723498730483208627151 : ℝ) / 253125000000000000000000000000000000
      * l9GapLo * s ^ 3 + (1078666914234819665950248579568353997 : ℝ)
      / 703125000000000000000000000000 * l9GapLo * s ^ 4 + (25450489290929547806336790276647 : ℝ)
      / 337500000000000000000000000 * l9GapLo * s ^ 5 + (39723851203809661411858681 : ℝ)
      / 18750000000000000000000 * l9GapLo * s ^ 6 + (12764668648587622163441 : ℝ)
      / 472500000000000000000 * l9GapLo * s ^ 7 + (4059260527867 : ℝ) / 112500000000000 * l9GapLo
      * s ^ 8 + (721668751 : ℝ) / 2025000000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTrip4_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTrip4Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTrip4Low s =
      (7238365107088666482162606668188924444866114295817993430611 : ℝ)
      / 18750000000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (520880859653413012750251362922997350917521150565528208350993 : ℝ)
      / 131250000000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (1782462848020226637869510928328784361933663234350762553720479 : ℝ)
      / 98437500000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (225610798389239288988937491843965587380316713206308838265331 : ℝ)
      / 4687500000000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (2310052872374704759747851934795091255603912189799280597055479 : ℝ)
      / 28125000000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (2624790574352010655949870684644521130192349947362910711722979 : ℝ)
      / 28125000000000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (992919534799749339828170408702195856471887269110771629463493 : ℝ)
      / 14062500000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (3376430201603192339138797080788461118376125101092138127057979 : ℝ)
      / 98437500000000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (1274248026196461565825407214180652003115359625209008475908493 : ℝ)
      / 131250000000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (7624600554037746908296032814961599066570910746951713916037 : ℝ)
      / 6250000000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTrip4Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTrip4Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTrip4_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTrip4Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTrip4Low s =
      (7624600554037746908296032814961599066570910746951713916037 : ℝ)
      / 6250000000000000000000000000000000000000000000000000000
      + (66720591406669039937017195138836088186617002385946181689 : ℝ)
      / 52500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (3863611325987531513586028699126840744976695954264933 : ℝ)
      / 7031250000000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (363218585438493500471046314410295228012217505643 : ℝ)
      / 2812500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (1273915390090799858930752160850490369610539 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (5879015636096822280323815959534530371 : ℝ) / 3750000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 5 + (472693480518826618470402615427691 : ℝ)
      / 5625000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6 + (4918408704472911631659004871 : ℝ)
      / 1750000000000000000000000000000 * (s - (1 : ℝ)) ^ 7 + (77777230009733083331 : ℝ)
      / 1250000000000000000000000 * (s - (1 : ℝ)) ^ 8 + (19636257809094443 : ℝ)
      / 22500000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9SpRTrip4Low
    ring
  rw [key]
  positivity

private theorem l9SpRTrip4_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTrip4Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTrip4_iv0 hs h0
  exact l9SpRTrip4_tail h0.le

private theorem l9SpRTrip4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTripB4 s := by
  rw [l9SpRTrip4_eq]
  exact le_trans (l9SpRTrip4_low_nonneg hs) (l9SpRTrip4_low_le hs)

private def l9SpRTailB0 (q : ℝ) : ℝ :=
  l9Bern0 (l9T 0 (11 + q)) (l9T 1 (11 + q)) (l9T 2 (11 + q)) (l9T 3 (11 + q)) (l9T 4 (11 + q))
      (126 : ℝ)
    ((9 + q) * (6 + q) + (8 + q) * (9 + q))

private def l9SpRTail0Exact (s : ℝ) : ℝ :=
  ((-1576613940678536247922969036331574894479481777075343 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (122518769214576915054729188312313862386528314239 : ℝ)
    / 375000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-1221693171127976566909824317760290376321801767 : ℝ) / 4921875000000000000000000000000000000000
    + (549921219844096772399087192517599409971704927243 : ℝ)
    / 2625000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-174495788047092478328645496042390209840054599 : ℝ) / 3281250000000000000000000000000000000000
    + (21488294585939461069636734039461441024981 : ℝ) / 421875000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-18412892204411780621954833539930893 : ℝ)
    / 3515625000000000000000000000000 + (7661211102982883386407350321745131002271 : ℝ)
    / 1265625000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-3116635284915614537477836310448263 : ℝ) / 14062500000000000000000000000000
    + (131523993423675872958496247107 : ℝ) / 337500000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (376556151532340827087513 : ℝ) / 187500000000000000000000 + (24995193947168144543218749737 : ℝ)
    / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 5 + ((682331783019442984280683 : ℝ)
    / 1125000000000000000000000 + (127571158784688361171 : ℝ) / 337500000000000000000 * Real.sqrt
    2) * s ^ 6 + ((14729531945623 : ℝ) / 656250000000000 + (5235434830978435187 : ℝ)
    / 787500000000000000000 * Real.sqrt 2) * s ^ 7 + ((1339048358693 : ℝ) / 5250000000000000
    + (66703351 : ℝ) / 1125000000000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (6063941 : ℝ)
    / 10125000000000 * Real.sqrt 2) * s ^ 9

private theorem l9SpRTail0_eq (s : ℝ) : l9SpRTailB0 s = l9SpRTail0Exact s := by
  simp only [l9SpRTailB0, l9SpRTail0Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern0, bern4E0]
  ring

private def l9SpRTail0Low (s : ℝ) : ℝ :=
  (1560631100028108117961654528561846601523797946927268558643 : ℝ)
    / 37500000000000000000000000000000000000000000000000000
    + (37840906821096559047287766118320420937520195097641407793773 : ℝ)
    / 787500000000000000000000000000000000000000000000000000 * s
    + (1855901806902625832378710919205394794043172336698493 : ℝ)
    / 98437500000000000000000000000000000000000000000 * s ^ 2
    + (140198248414325980770722935336420863664133315671409 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (1235597427098337334415405081430088495151 : ℝ) / 3750000000000000000000000000000000000 * s ^ 4
    + (1291251587931493023721202716391342353223 : ℝ) / 56250000000000000000000000000000000000
    * s ^ 5 + (12837079927546531411537399824509 : ℝ) / 11250000000000000000000000000000 * s ^ 6
    + (278660680862462129538393634591 : ℝ) / 8750000000000000000000000000000 * s ^ 7
    + (88963400783919517103 : ℝ) / 262500000000000000000000 * s ^ 8 + (285856920120383339 : ℝ)
    / 337500000000000000000000 * s ^ 9

private theorem l9SpRTail0_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTail0Low s ≤ l9SpRTail0Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTail0Exact s - l9SpRTail0Low s =
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 375000000000000000000000000000000000000000 * l9GapLo
      + (549921219844096772399087192517599409971704927243 : ℝ)
      / 2625000000000000000000000000000000000000000 * l9GapLo * s
      + (21488294585939461069636734039461441024981 : ℝ) / 421875000000000000000000000000000000
      * l9GapLo * s ^ 2 + (7661211102982883386407350321745131002271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3
      + (131523993423675872958496247107 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (24995193947168144543218749737 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (127571158784688361171 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (5235434830978435187 : ℝ) / 787500000000000000000 * l9GapLo * s ^ 7 + (66703351 : ℝ)
      / 1125000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ) / 10125000000000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTail0Exact l9SpRTail0Low l9GapLo
    ring
  have hrem : 0 ≤
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 375000000000000000000000000000000000000000 * l9GapLo
      + (549921219844096772399087192517599409971704927243 : ℝ)
      / 2625000000000000000000000000000000000000000 * l9GapLo * s
      + (21488294585939461069636734039461441024981 : ℝ) / 421875000000000000000000000000000000
      * l9GapLo * s ^ 2 + (7661211102982883386407350321745131002271 : ℝ)
      / 1265625000000000000000000000000000000 * l9GapLo * s ^ 3
      + (131523993423675872958496247107 : ℝ) / 337500000000000000000000000 * l9GapLo * s ^ 4
      + (24995193947168144543218749737 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (127571158784688361171 : ℝ) / 337500000000000000000 * l9GapLo * s ^ 6
      + (5235434830978435187 : ℝ) / 787500000000000000000 * l9GapLo * s ^ 7 + (66703351 : ℝ)
      / 1125000000000 * l9GapLo * s ^ 8 + (6063941 : ℝ) / 10125000000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTail0_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTail0Low s =
      (1560631100028108117961654528561846601523797946927268558643 : ℝ)
      / 37500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (3328001847264089933420404720165094286255180070668951653773 : ℝ)
      / 7875000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (124784298387103601351361886657746879717041515612644519723691 : ℝ)
      / 65625000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (209948902853423259196214857819527740496072848956855878482423 : ℝ)
      / 42187500000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (469733846821251263378630315960848247203336991925572576758619 : ℝ)
      / 56250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (21840823923989773857803545423518794729551435354369118189683 : ℝ)
      / 2343750000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (116715111236853554847608185497569802692801559656582670869233 : ℝ)
      / 16875000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (36015770226724230849554821447708365318128539216171052674441 : ℝ)
      / 10937500000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (239563890361003807769862156279790167248882997653566145311237 : ℝ)
      / 262500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (350622560602554314595059274245714974499428510195376823513 : ℝ)
      / 3125000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTail0Low s =
      (350622560602554314595059274245714974499428510195376823513 : ℝ)
      / 3125000000000000000000000000000000000000000000000000
      + (25506765454527254064002655049970353472684956054138733264591 : ℝ)
      / 262500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (254687056733603923933678432053797266571649212199863 : ℝ)
      / 8203125000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (206495128199803605377229079786385319845100815671409 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (1300851972394982514532759867901459459669 : ℝ) / 2812500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (1715056741479050915810362851796397353223 : ℝ)
      / 56250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (3863145633906432767813935633957 : ℝ) / 2812500000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (302651054196953025215593634591 : ℝ) / 8750000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (22741099806190550119 : ℝ) / 65625000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (285856920120383339 : ℝ) / 337500000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9SpRTail0Low
    ring
  rw [key]
  positivity

private theorem l9SpRTail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTail0_iv0 hs h0
  exact l9SpRTail0_tail h0.le

private theorem l9SpRTail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTailB0 s := by
  rw [l9SpRTail0_eq]
  exact le_trans (l9SpRTail0_low_nonneg hs) (l9SpRTail0_low_le hs)

private def l9SpRTailB1 (q : ℝ) : ℝ :=
  l9Bern1 (l9T 0 (11 + q)) (l9T 1 (11 + q)) (l9T 2 (11 + q)) (l9T 3 (11 + q)) (l9T 4 (11 + q))
      (126 : ℝ)
    ((9 + q) * (6 + q) + (8 + q) * (9 + q))

private def l9SpRTail1Exact (s : ℝ) : ℝ :=
  ((-1576613940678536247922969036331574894479481777075343 : ℝ)
    / 937500000000000000000000000000000000000000000
    + (122518769214576915054729188312313862386528314239 : ℝ)
    / 93750000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-1222982176418644541038096200135892294783799779 : ℝ) / 1230468750000000000000000000000000000000
    + (1633714756378059691025491525565622523939882781729 : ℝ)
    / 1968750000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-395438296199598304001502822201785970485275699 : ℝ) / 1640625000000000000000000000000000000000
    + (329215995581724429831598515777974605906561 : ℝ) / 1476562500000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-117575801636601830541269455412021 : ℝ)
    / 3662109375000000000000000000 + (151061604806456896365675152378215326426997 : ℝ)
    / 4429687500000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-9089911146226387720710511225864489 : ℝ) / 3515625000000000000000000000000
    + (38097243669840491230133980451 : ℝ) / 11718750000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-1516152276402346005372733 : ℝ) / 11718750000000000000000 + (40469927025527202977982763243 : ℝ)
    / 210937500000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-2330456379280653001154323 : ℝ)
    / 562500000000000000000000 + (1081899117924188920627 : ℝ) / 168750000000000000000 * Real.sqrt
    2) * s ^ 6 + ((-99280689987091 : ℝ) / 1093750000000000 + (113484372914266179967 : ℝ)
    / 1181250000000000000000 * Real.sqrt 2) * s ^ 7 + ((-646194705979 : ℝ) / 546875000000000
    + (62633981 : ℝ) / 246093750000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (4575227 : ℝ)
    / 1771875000000 * Real.sqrt 2) * s ^ 9

private theorem l9SpRTail1_eq (s : ℝ) : l9SpRTailB1 s = l9SpRTail1Exact s := by
  simp only [l9SpRTailB1, l9SpRTail1Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern1, bern4E0, bern4E1]
  ring

private def l9SpRTail1Low (s : ℝ) : ℝ :=
  (1560631100028108117961654528561846601523797946927268558643 : ℝ)
    / 9375000000000000000000000000000000000000000000000000
    + (35365008324402120849270796863297728713365259006919423793773 : ℝ)
    / 196875000000000000000000000000000000000000000000000000 * s
    + (3656241977372607092614983206945558198858878202190319 : ℝ)
    / 49218750000000000000000000000000000000000000000 * s ^ 2
    + (340065145766833083640170619850513679853599195768109 : ℝ)
    / 21093750000000000000000000000000000000000000000 * s ^ 3
    + (7073380459814528248961044769934505768661 : ℝ) / 3515625000000000000000000000000000000 * s ^ 4
    + (998079289746084518470862742744644132197 : ℝ) / 7031250000000000000000000000000000000 * s ^ 5
    + (9232216576670355918738866044511 : ℝ) / 1875000000000000000000000000000 * s ^ 6
    + (1775599803545054432184753301393 : ℝ) / 39375000000000000000000000000000 * s ^ 7
    - (6740326409837503501 : ℝ) / 8203125000000000000000 * s ^ 8 + (30811181306292419 : ℝ)
    / 8437500000000000000000 * s ^ 9

private theorem l9SpRTail1_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTail1Low s ≤ l9SpRTail1Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTail1Exact s - l9SpRTail1Low s =
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 93750000000000000000000000000000000000000 * l9GapLo
      + (1633714756378059691025491525565622523939882781729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (329215995581724429831598515777974605906561 : ℝ) / 1476562500000000000000000000000000000
      * l9GapLo * s ^ 2 + (151061604806456896365675152378215326426997 : ℝ)
      / 4429687500000000000000000000000000000 * l9GapLo * s ^ 3
      + (38097243669840491230133980451 : ℝ) / 11718750000000000000000000 * l9GapLo * s ^ 4
      + (40469927025527202977982763243 : ℝ) / 210937500000000000000000000 * l9GapLo * s ^ 5
      + (1081899117924188920627 : ℝ) / 168750000000000000000 * l9GapLo * s ^ 6
      + (113484372914266179967 : ℝ) / 1181250000000000000000 * l9GapLo * s ^ 7 + (62633981 : ℝ)
      / 246093750000 * l9GapLo * s ^ 8 + (4575227 : ℝ) / 1771875000000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTail1Exact l9SpRTail1Low l9GapLo
    ring
  have hrem : 0 ≤
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 93750000000000000000000000000000000000000 * l9GapLo
      + (1633714756378059691025491525565622523939882781729 : ℝ)
      / 1968750000000000000000000000000000000000000 * l9GapLo * s
      + (329215995581724429831598515777974605906561 : ℝ) / 1476562500000000000000000000000000000
      * l9GapLo * s ^ 2 + (151061604806456896365675152378215326426997 : ℝ)
      / 4429687500000000000000000000000000000 * l9GapLo * s ^ 3
      + (38097243669840491230133980451 : ℝ) / 11718750000000000000000000 * l9GapLo * s ^ 4
      + (40469927025527202977982763243 : ℝ) / 210937500000000000000000000 * l9GapLo * s ^ 5
      + (1081899117924188920627 : ℝ) / 168750000000000000000 * l9GapLo * s ^ 6
      + (113484372914266179967 : ℝ) / 1181250000000000000000 * l9GapLo * s ^ 7 + (62633981 : ℝ)
      / 246093750000 * l9GapLo * s ^ 8 + (4575227 : ℝ) / 1771875000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTail1_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (64 : ℝ)) : 0 ≤ l9SpRTail1Low s := by
  have hz : 0 ≤ (64 : ℝ) - s := by linarith
  have key : (18014398509481984 : ℝ) * l9SpRTail1Low s =
      (1560631100028108117961654528561846601523797946927268558643 : ℝ)
      / 9375000000000000000000000000000000000000000000000000 * ((64 : ℝ) - s) ^ 9
      + (2558319810667048168648083705149243645343374388412096880384999 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * s * ((64 : ℝ) - s) ^ 8
      + (19797647482746982554352385920049304665524716081026486627186471 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 2 * ((64 : ℝ) - s) ^ 7
      + (141158979866045807469176546320691430159773930465247588693987943 : ℝ)
      / 21093750000000000000000000000000000000000000000000000 * s ^ 3 * ((64 : ℝ) - s) ^ 6
      + (186094976366082971254914869328122942951183887244102113755357883 : ℝ)
      / 2812500000000000000000000000000000000000000000000000 * s ^ 4 * ((64 : ℝ) - s) ^ 5
      + (1856541133226942226419272055957786067696761325928750197523863629 : ℝ)
      / 4687500000000000000000000000000000000000000000000000 * s ^ 5 * ((64 : ℝ) - s) ^ 4
      + (29139259303244431562933544075322947359485972440017902825774392359 : ℝ)
      / 21093750000000000000000000000000000000000000000000000 * s ^ 6 * ((64 : ℝ) - s) ^ 3
      + (124798380767280343063634657816126349885297079662842902434081193831 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 7 * ((64 : ℝ) - s) ^ 2
      + (391090597382035454818941514525006193675378658255916684583187995303 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * s ^ 8 * ((64 : ℝ) - s)
      + (632146537668003331823306613724764733781042721532240434564311617 : ℝ)
      / 1125000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTail1Low
    ring
  have hprod : 0 ≤ (18014398509481984 : ℝ) * l9SpRTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTail1_tail {s : ℝ} (hS : (64 : ℝ) ≤ s) : 0 ≤ l9SpRTail1Low s := by
  have hy : 0 ≤ s - (64 : ℝ) := by linarith
  have key : l9SpRTail1Low s =
      (632146537668003331823306613724764733781042721532240434564311617 : ℝ)
      / 1125000000000000000000000000000000000000000000000000
      + (9445940616329215512543225032679660344215056689958781247743793773 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * (s - (64 : ℝ))
      + (27526691311060765059200809357309441588515791793968767717 : ℝ)
      / 16406250000000000000000000000000000000000000000 * (s - (64 : ℝ)) ^ 2
      + (639400053709394381686606607111137302304884255195768109 : ℝ)
      / 21093750000000000000000000000000000000000000000 * (s - (64 : ℝ)) ^ 3
      + (1029242248674461054135463316437890366920181 : ℝ) / 3515625000000000000000000000000000000
      * (s - (64 : ℝ)) ^ 4 + (11029963695379349903215648556236964132197 : ℝ)
      / 7031250000000000000000000000000000000 * (s - (64 : ℝ)) ^ 5
      + (12712862546947621944202721884537 : ℝ) / 1125000000000000000000000000000
      * (s - (64 : ℝ)) ^ 6 + (6412610188664795529759153301393 : ℝ)
      / 39375000000000000000000000000000 * (s - (64 : ℝ)) ^ 7 + (3504645040562083713 : ℝ)
      / 2734375000000000000000 * (s - (64 : ℝ)) ^ 8 + (30811181306292419 : ℝ)
      / 8437500000000000000000 * (s - (64 : ℝ)) ^ 9 := by
    unfold l9SpRTail1Low
    ring
  rw [key]
  positivity

private theorem l9SpRTail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTail1Low s := by
  rcases le_or_gt s ((64 : ℝ)) with h0 | h0
  · exact l9SpRTail1_iv0 hs h0
  exact l9SpRTail1_tail h0.le

private theorem l9SpRTail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTailB1 s := by
  rw [l9SpRTail1_eq]
  exact le_trans (l9SpRTail1_low_nonneg hs) (l9SpRTail1_low_le hs)

private def l9SpRTailB2 (q : ℝ) : ℝ :=
  l9Bern2 (l9T 0 (11 + q)) (l9T 1 (11 + q)) (l9T 2 (11 + q)) (l9T 3 (11 + q)) (l9T 4 (11 + q))
      (126 : ℝ)
    ((9 + q) * (6 + q) + (8 + q) * (9 + q))

private def l9SpRTail2Exact (s : ℝ) : ℝ :=
  ((-1576613940678536247922969036331574894479481777075343 : ℝ)
    / 625000000000000000000000000000000000000000000
    + (122518769214576915054729188312313862386528314239 : ℝ)
    / 62500000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-408090393903104171722122694170498071081932597 : ℝ) / 273437500000000000000000000000000000000
    + (1617665853223829064853721473578446817964650781729 : ℝ)
    / 1312500000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-18943179549955483533394882479726684698069899 : ℝ) / 49218750000000000000000000000000000000
    + (85125961498760621166074394207192259365847 : ℝ) / 246093750000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-33393713122689792536136889346799107 : ℝ)
    / 585937500000000000000000000000 + (845333825552576937278393076489594094111 : ℝ)
    / 14765625000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-7557860125118423541491087226440423 : ℝ) / 1406250000000000000000000000000
    + (5244611831629188171832344871081 : ℝ) / 843750000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-31784337317540056339690769 : ℝ) / 93750000000000000000000
    + (26375425064477076963669202973 : ℝ) / 56250000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-40561042495608662964571 : ℝ) / 2812500000000000000000 + (2143373890533515436029 : ℝ)
    / 84375000000000000000 * Real.sqrt 2) * s ^ 6 + ((-1257841211312557 : ℝ) / 3281250000000000
    + (1154658395968541921 : ℝ) / 1181250000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-2501162490667 : ℝ) / 525000000000000 + (2101230601 : ℝ) / 87500000000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (650843917 : ℝ) / 2362500000000 * Real.sqrt 2) * s ^ 9

private theorem l9SpRTail2_eq (s : ℝ) : l9SpRTailB2 s = l9SpRTail2Exact s := by
  simp only [l9SpRTailB2, l9SpRTail2Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern2, bern4E0, bern4E1, bern4E2]
  ring

private def l9SpRTail2Low (s : ℝ) : ℝ :=
  (1560631100028108117961654528561846601523797946927268558643 : ℝ)
    / 6250000000000000000000000000000000000000000000000000
    + (10963036609235894217084609202758345496403440972065813264591 : ℝ)
    / 43750000000000000000000000000000000000000000000000000 * s
    + (2567039151155630473217368002155963350291398798237739 : ℝ)
    / 24609375000000000000000000000000000000000000000 * s ^ 2
    + (1685528524451367582339670064724548865085858800967 : ℝ)
    / 70312500000000000000000000000000000000000000 * s ^ 3
    + (32025390073167896894038175496195617809133 : ℝ) / 9375000000000000000000000000000000000
    * s ^ 4 + (607662714964436005006027506756830830867 : ℝ) / 1875000000000000000000000000000000000
    * s ^ 5 + (60478571678466313190960864554291 : ℝ) / 2812500000000000000000000000000 * s ^ 6
    + (39337024247019373218403103759 : ℝ) / 39375000000000000000000000000 * s ^ 7
    + (766418519546969825311 : ℝ) / 26250000000000000000000 * s ^ 8 + (4383010925749593349 : ℝ)
    / 11250000000000000000000 * s ^ 9

private theorem l9SpRTail2_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTail2Low s ≤ l9SpRTail2Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTail2Exact s - l9SpRTail2Low s =
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 62500000000000000000000000000000000000000 * l9GapLo
      + (1617665853223829064853721473578446817964650781729 : ℝ)
      / 1312500000000000000000000000000000000000000 * l9GapLo * s
      + (85125961498760621166074394207192259365847 : ℝ) / 246093750000000000000000000000000000
      * l9GapLo * s ^ 2 + (845333825552576937278393076489594094111 : ℝ)
      / 14765625000000000000000000000000000 * l9GapLo * s ^ 3
      + (5244611831629188171832344871081 : ℝ) / 843750000000000000000000000 * l9GapLo * s ^ 4
      + (26375425064477076963669202973 : ℝ) / 56250000000000000000000000 * l9GapLo * s ^ 5
      + (2143373890533515436029 : ℝ) / 84375000000000000000 * l9GapLo * s ^ 6
      + (1154658395968541921 : ℝ) / 1181250000000000000 * l9GapLo * s ^ 7 + (2101230601 : ℝ)
      / 87500000000 * l9GapLo * s ^ 8 + (650843917 : ℝ) / 2362500000000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTail2Exact l9SpRTail2Low l9GapLo
    ring
  have hrem : 0 ≤
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 62500000000000000000000000000000000000000 * l9GapLo
      + (1617665853223829064853721473578446817964650781729 : ℝ)
      / 1312500000000000000000000000000000000000000 * l9GapLo * s
      + (85125961498760621166074394207192259365847 : ℝ) / 246093750000000000000000000000000000
      * l9GapLo * s ^ 2 + (845333825552576937278393076489594094111 : ℝ)
      / 14765625000000000000000000000000000 * l9GapLo * s ^ 3
      + (5244611831629188171832344871081 : ℝ) / 843750000000000000000000000 * l9GapLo * s ^ 4
      + (26375425064477076963669202973 : ℝ) / 56250000000000000000000000 * l9GapLo * s ^ 5
      + (2143373890533515436029 : ℝ) / 84375000000000000000 * l9GapLo * s ^ 6
      + (1154658395968541921 : ℝ) / 1181250000000000000 * l9GapLo * s ^ 7 + (2101230601 : ℝ)
      / 87500000000 * l9GapLo * s ^ 8 + (650843917 : ℝ) / 2362500000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTail2_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTail2Low s =
      (1560631100028108117961654528561846601523797946927268558643 : ℝ)
      / 6250000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (1092827959110067056486688445021546813924027116284837324591 : ℝ)
      / 437500000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (1092480649286805920684650555352841095400420968597896867513219 : ℝ)
      / 98437500000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (67371978282991379609641932457430480054968591278498405494141 : ℝ)
      / 2343750000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (149477492878340823549424244858604231719016038020239676252873 : ℝ)
      / 3125000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (186437339264538494008660491917290335541739923048254303707147 : ℝ)
      / 3515625000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (110175149423576290772221684022365019947298833127012235269233 : ℝ)
      / 2812500000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (915068528056916800283374742499462888282686410510092292209907 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (2025620580764721324316813141959445435762408917011617795801133 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (2964050268017712139665341584529865163990941493597967411617 : ℝ)
      / 4687500000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTail2Low s =
      (2964050268017712139665341584529865163990941493597967411617 : ℝ)
      / 4687500000000000000000000000000000000000000000000000
      + (215201421856669053270185095945132628214742852148445567381319 : ℝ)
      / 393750000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (4929474301445332380030359746153242254426689039253089 : ℝ)
      / 24609375000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (2906978858471407922470011145906311960934973800967 : ℝ)
      / 70312500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (18970618404648682028184257096558476967803 : ℝ) / 3515625000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (892071743232949251749847068732994830867 : ℝ)
      / 1875000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (82538382590057650736424416433791 : ℝ) / 2812500000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (49086305858227459884109103759 : ℝ) / 39375000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (21461543724692782141 : ℝ) / 656250000000000000000 * (s - (1 : ℝ)) ^ 8
      + (4383010925749593349 : ℝ) / 11250000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9SpRTail2Low
    ring
  rw [key]
  positivity

private theorem l9SpRTail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTail2_iv0 hs h0
  exact l9SpRTail2_tail h0.le

private theorem l9SpRTail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTailB2 s := by
  rw [l9SpRTail2_eq]
  exact le_trans (l9SpRTail2_low_nonneg hs) (l9SpRTail2_low_le hs)

private def l9SpRTailB3 (q : ℝ) : ℝ :=
  l9Bern3 (l9T 0 (11 + q)) (l9T 1 (11 + q)) (l9T 2 (11 + q)) (l9T 3 (11 + q)) (l9T 4 (11 + q))
      (126 : ℝ)
    ((9 + q) * (6 + q) + (8 + q) * (9 + q))

private def l9SpRTail3Exact (s : ℝ) : ℝ :=
  ((-1576613940678536247922969036331574894479481777075343 : ℝ)
    / 937500000000000000000000000000000000000000000
    + (122518769214576915054729188312313862386528314239 : ℝ)
    / 93750000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-1225560186999980489294639964887096131707795803 : ℝ) / 1230468750000000000000000000000000000000
    + (177957438896622048742439046843474567998824309081 : ℝ)
    / 218750000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-1276665972477266840637324072383604464286826103 : ℝ) / 4921875000000000000000000000000000000000
    + (66939935088621323894602291940968693804043 : ℝ) / 295312500000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-16998228456426767443763865241836547 : ℝ)
    / 439453125000000000000000000000 + (163206187959808530487052813263542311217403 : ℝ)
    / 4429687500000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-12728036476805860227958916365056911 : ℝ) / 3515625000000000000000000000000
    + (402779491311946102620029054477 : ℝ) / 105468750000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-7721978883063127551821081 : ℝ) / 35156250000000000000000 + (54650339640338219177100107437 : ℝ)
    / 210937500000000000000000000 * Real.sqrt 2) * s ^ 5 + ((-4797613699742041202378477 : ℝ)
    / 562500000000000000000000 + (1903879464783478518221 : ℝ) / 168750000000000000000 * Real.sqrt
    2) * s ^ 6 + ((-382876557371857 : ℝ) / 1968750000000000 + (113968107159126816811 : ℝ)
    / 393750000000000000000 * Real.sqrt 2) * s ^ 7 + ((-19308874663703 : ℝ) / 9843750000000000
    + (661650469 : ℝ) / 196875000000 * Real.sqrt 2) * s ^ 8 + ((0 : ℝ) + (150091 : ℝ) / 221484375000
    * Real.sqrt 2) * s ^ 9

private theorem l9SpRTail3_eq (s : ℝ) : l9SpRTailB3 s = l9SpRTail3Exact s := by
  simp only [l9SpRTailB3, l9SpRTail3Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern3, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9SpRTail3Low (s : ℝ) : ℝ :=
  (1560631100028108117961654528561846601523797946927268558643 : ℝ)
    / 9375000000000000000000000000000000000000000000000000
    + (30413211331013244453236858353252344265055386825475455793773 : ℝ)
    / 196875000000000000000000000000000000000000000000000000 * s
    + (602246857261990455956388845239593678535061051955397 : ℝ)
    / 9843750000000000000000000000000000000000000000 * s ^ 2
    + (283172674450889564047952136047867446818984324618691 : ℝ)
    / 21093750000000000000000000000000000000000000000 * s ^ 3
    + (2086390277262977287610459874367929302561 : ℝ) / 1171875000000000000000000000000000000 * s ^ 4
    + (343948646767937468702023409606550003841 : ℝ) / 2343750000000000000000000000000000000 * s ^ 5
    + (4641511297377480575037578759051 : ℝ) / 625000000000000000000000000000 * s ^ 6
    + (8459993134770323606088271300207 : ℝ) / 39375000000000000000000000000000 * s ^ 7
    + (54953757353421125153 : ℝ) / 19687500000000000000000 * s ^ 8 + (1010765370427027 : ℝ)
    / 1054687500000000000000 * s ^ 9

private theorem l9SpRTail3_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTail3Low s ≤ l9SpRTail3Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTail3Exact s - l9SpRTail3Low s =
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 93750000000000000000000000000000000000000 * l9GapLo
      + (177957438896622048742439046843474567998824309081 : ℝ)
      / 218750000000000000000000000000000000000000 * l9GapLo * s
      + (66939935088621323894602291940968693804043 : ℝ) / 295312500000000000000000000000000000
      * l9GapLo * s ^ 2 + (163206187959808530487052813263542311217403 : ℝ)
      / 4429687500000000000000000000000000000 * l9GapLo * s ^ 3
      + (402779491311946102620029054477 : ℝ) / 105468750000000000000000000 * l9GapLo * s ^ 4
      + (54650339640338219177100107437 : ℝ) / 210937500000000000000000000 * l9GapLo * s ^ 5
      + (1903879464783478518221 : ℝ) / 168750000000000000000 * l9GapLo * s ^ 6
      + (113968107159126816811 : ℝ) / 393750000000000000000 * l9GapLo * s ^ 7 + (661650469 : ℝ)
      / 196875000000 * l9GapLo * s ^ 8 + (150091 : ℝ) / 221484375000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTail3Exact l9SpRTail3Low l9GapLo
    ring
  have hrem : 0 ≤
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 93750000000000000000000000000000000000000 * l9GapLo
      + (177957438896622048742439046843474567998824309081 : ℝ)
      / 218750000000000000000000000000000000000000 * l9GapLo * s
      + (66939935088621323894602291940968693804043 : ℝ) / 295312500000000000000000000000000000
      * l9GapLo * s ^ 2 + (163206187959808530487052813263542311217403 : ℝ)
      / 4429687500000000000000000000000000000 * l9GapLo * s ^ 3
      + (402779491311946102620029054477 : ℝ) / 105468750000000000000000000 * l9GapLo * s ^ 4
      + (54650339640338219177100107437 : ℝ) / 210937500000000000000000000 * l9GapLo * s ^ 5
      + (1903879464783478518221 : ℝ) / 168750000000000000000 * l9GapLo * s ^ 6
      + (113968107159126816811 : ℝ) / 393750000000000000000 * l9GapLo * s ^ 7 + (661650469 : ℝ)
      / 196875000000 * l9GapLo * s ^ 8 + (150091 : ℝ) / 221484375000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTail3_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTail3Low s =
      (1560631100028108117961654528561846601523797946927268558643 : ℝ)
      / 9375000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (3253724892363256787479895642514413519530531987947292133773 : ℝ)
      / 1968750000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (358796934853648875481008366830891664610783890879981654171073 : ℝ)
      / 49218750000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (197757893715866457028928532886293906554004436274814885482423 : ℝ)
      / 10546875000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (435837256328355839770034938731070080043177860128292254758619 : ℝ)
      / 14062500000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (60012081409562932657663100127478600308299293492573474569049 : ℝ)
      / 1757812500000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (105731720545451248928494925054009025830137730862227017469233 : ℝ)
      / 4218750000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (290959724709336956279526538108977010546645483782276409069969 : ℝ)
      / 24609375000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (213436601431735580069631573253722873501884797341819893311237 : ℝ)
      / 65625000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (2794830597037294443109044929818671085519753944517755411617 : ℝ)
      / 7031250000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTail3Low s =
      (2794830597037294443109044929818671085519753944517755411617 : ℝ)
      / 7031250000000000000000000000000000000000000000000000
      + (21329168719397153151528200851045497681774533997671561264591 : ℝ)
      / 65625000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (2798575640829315902371479504960946816480088766053911 : ℝ)
      / 24609375000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (467643096543472071479766414616186163199066324618691 : ℝ)
      / 21093750000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (2057230671844270756955584277946886208109 : ℝ) / 781250000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (1377972851322160639649677812431368761523 : ℝ)
      / 7031250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (8445612948813494848457746688611 : ℝ) / 937500000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (3113537240360971844274757100069 : ℝ) / 13125000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (55123565935652865689 : ℝ) / 19687500000000000000000 * (s - (1 : ℝ)) ^ 8
      + (1010765370427027 : ℝ) / 1054687500000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9SpRTail3Low
    ring
  rw [key]
  positivity

private theorem l9SpRTail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTail3_iv0 hs h0
  exact l9SpRTail3_tail h0.le

private theorem l9SpRTail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTailB3 s := by
  rw [l9SpRTail3_eq]
  exact le_trans (l9SpRTail3_low_nonneg hs) (l9SpRTail3_low_le hs)

private def l9SpRTailB4 (q : ℝ) : ℝ :=
  l9Bern4 (l9T 0 (11 + q)) (l9T 1 (11 + q)) (l9T 2 (11 + q)) (l9T 3 (11 + q)) (l9T 4 (11 + q))
      (126 : ℝ)
    ((9 + q) * (6 + q) + (8 + q) * (9 + q))

private def l9SpRTail4Exact (s : ℝ) : ℝ :=
  ((-1576613940678536247922969036331574894479481777075343 : ℝ)
    / 3750000000000000000000000000000000000000000000
    + (122518769214576915054729188312313862386528314239 : ℝ)
    / 375000000000000000000000000000000000000000 * Real.sqrt 2) + (
    (-245369838458129692684582369452539610033958763 : ℝ) / 984375000000000000000000000000000000000
    + (1585568046915367812510181369604095406014186781729 : ℝ)
    / 7875000000000000000000000000000000000000000 * Real.sqrt 2) * s + (
    (-613838448019749363618752093905417182351162803 : ℝ) / 9843750000000000000000000000000000000000
    + (155901741962958417128870082203098950288521 : ℝ) / 2953125000000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-10027808760667120343651143169835667 : ℝ)
    / 1171875000000000000000000000000 + (67706812480104507633568633137542901806303 : ℝ)
    / 8859375000000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-3281885133115633947429667262944369 : ℝ) / 4687500000000000000000000000000
    + (1116259221535412670602587078879 : ℝ) / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 4
    + ((-432036230641265189558809 : ℝ) / 12500000000000000000000
    + (58100063285442923787368126513 : ℝ) / 1687500000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-364540049680722068505961 : ℝ) / 375000000000000000000000 + (37958749832953863601 : ℝ)
    / 37500000000000000000 * Real.sqrt 2) * s ^ 6 + ((-6826564264321 : ℝ) / 546875000000000
    + (32732916353274113239 : ℝ) / 2362500000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-58540906463 : ℝ) / 5250000000000000 + (77155721 : ℝ) / 1575000000000 * Real.sqrt 2) * s ^ 8
    + ((0 : ℝ) + (42451103 : ℝ) / 70875000000000 * Real.sqrt 2) * s ^ 9

private theorem l9SpRTail4_eq (s : ℝ) : l9SpRTailB4 s = l9SpRTail4Exact s := by
  simp only [l9SpRTailB4, l9SpRTail4Exact, l9T, l9PA_c0, l9PA_c1, l9PA_c2, l9PA_c3, l9PA_c4,
    l9PB_c0, l9PB_c1, l9PB_c2, l9PB_c3, l9PB_c4, l9Bern4, bern4E0, bern4E1, bern4E2, bern4E3]
  ring

private def l9SpRTail4Low (s : ℝ) : ℝ :=
  (1560631100028108117961654528561846601523797946927268558643 : ℝ)
    / 37500000000000000000000000000000000000000000000000000
    + (27937312834318806255219889098229652040900450734753471793773 : ℝ)
    / 787500000000000000000000000000000000000000000000000000 * s
    + (134543790648885668838407993161978331984399932698351 : ℝ)
    / 10937500000000000000000000000000000000000000000 * s ^ 2
    + (94960277350298765201720537625612070629518444521991 : ℝ)
    / 42187500000000000000000000000000000000000000000 * s ^ 3
    + (13238342743144358430874661089987664539441 : ℝ) / 56250000000000000000000000000000000000
    * s ^ 4 + (794700211208596094073435853418085870527 : ℝ) / 56250000000000000000000000000000000000
    * s ^ 5 + (1722777385630111901242918629437 : ℝ) / 3750000000000000000000000000000 * s ^ 6
    + (560019220695209769894298973881 : ℝ) / 78750000000000000000000000000000 * s ^ 7
    + (1017248834597064653 : ℝ) / 17500000000000000000000 * s ^ 8 + (285880598096027591 : ℝ)
    / 337500000000000000000000 * s ^ 9

private theorem l9SpRTail4_low_le {s : ℝ} (hs : 0 ≤ s) : l9SpRTail4Low s ≤ l9SpRTail4Exact s := by
  have hlo := l9GapLo_nonneg
  have hhi := l9GapHi_nonneg
  have hd : l9SpRTail4Exact s - l9SpRTail4Low s =
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 375000000000000000000000000000000000000000 * l9GapLo
      + (1585568046915367812510181369604095406014186781729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (155901741962958417128870082203098950288521 : ℝ) / 2953125000000000000000000000000000000
      * l9GapLo * s ^ 2 + (67706812480104507633568633137542901806303 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (1116259221535412670602587078879 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 4
      + (58100063285442923787368126513 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (37958749832953863601 : ℝ) / 37500000000000000000 * l9GapLo * s ^ 6
      + (32732916353274113239 : ℝ) / 2362500000000000000000 * l9GapLo * s ^ 7 + (77155721 : ℝ)
      / 1575000000000 * l9GapLo * s ^ 8 + (42451103 : ℝ) / 70875000000000 * l9GapLo * s ^ 9 := by
    unfold l9SpRTail4Exact l9SpRTail4Low l9GapLo
    ring
  have hrem : 0 ≤
      (122518769214576915054729188312313862386528314239 : ℝ)
      / 375000000000000000000000000000000000000000 * l9GapLo
      + (1585568046915367812510181369604095406014186781729 : ℝ)
      / 7875000000000000000000000000000000000000000 * l9GapLo * s
      + (155901741962958417128870082203098950288521 : ℝ) / 2953125000000000000000000000000000000
      * l9GapLo * s ^ 2 + (67706812480104507633568633137542901806303 : ℝ)
      / 8859375000000000000000000000000000000 * l9GapLo * s ^ 3
      + (1116259221535412670602587078879 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 4
      + (58100063285442923787368126513 : ℝ) / 1687500000000000000000000000 * l9GapLo * s ^ 5
      + (37958749832953863601 : ℝ) / 37500000000000000000 * l9GapLo * s ^ 6
      + (32732916353274113239 : ℝ) / 2362500000000000000000 * l9GapLo * s ^ 7 + (77155721 : ℝ)
      / 1575000000000 * l9GapLo * s ^ 8 + (42451103 : ℝ) / 70875000000000 * l9GapLo * s ^ 9 := by
    positivity
  linarith

private theorem l9SpRTail4_iv0 {s : ℝ} (hs : 0 ≤ s)
    (hh : s ≤ (1 : ℝ)) : 0 ≤ l9SpRTail4Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * l9SpRTail4Low s =
      (1560631100028108117961654528561846601523797946927268558643 : ℝ)
      / 37500000000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 9
      + (3228965907396312405499725949964186597288982627040072293773 : ℝ)
      / 7875000000000000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 8
      + (353255691805629988844283827971563921745517912227331019171073 : ℝ)
      / 196875000000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 7
      + (193113250829004638354044922949438008939557898714134554482423 : ℝ)
      / 42187500000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 6
      + (422012179194212846030224964514696159935490396195865480758619 : ℝ)
      / 56250000000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 5
      + (6400415504925538772972895106282068964872918811377279396561 : ℝ)
      / 781250000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 4
      + (100582354317068389330211271728693007642036802597441799669233 : ℝ)
      / 16875000000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 3
      + (274252771731637748005017807210660072750315967394522054069969 : ℝ)
      / 98437500000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 2
      + (597875685929896068036652576445538427502355431713713427933711 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s)
      + (2584540740598159693949416672088520130235746395437543411617 : ℝ)
      / 28125000000000000000000000000000000000000000000000000 * s ^ 9 := by
    unfold l9SpRTail4Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * l9SpRTail4Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem l9SpRTail4_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ l9SpRTail4Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : l9SpRTail4Low s =
      (2584540740598159693949416672088520130235746395437543411617 : ℝ)
      / 28125000000000000000000000000000000000000000000000000
      + (53428580700840174838600424920768645317052659936547511793773 : ℝ)
      / 787500000000000000000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (253652389638725175748966431034397707208072688242387 : ℝ)
      / 12304687500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (141033822766290072172878325093594302026793944521991 : ℝ)
      / 42187500000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (489269557665328852205421958973567885891 : ℝ) / 1562500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (958339572508521799950664014675630870527 : ℝ)
      / 56250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (39912932793631677184943436543 : ℝ) / 78125000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (599041575764710729166698973881 : ℝ) / 78750000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (4314974176407040733 : ℝ) / 65625000000000000000000 * (s - (1 : ℝ)) ^ 8
      + (285880598096027591 : ℝ) / 337500000000000000000000 * (s - (1 : ℝ)) ^ 9 := by
    unfold l9SpRTail4Low
    ring
  rw [key]
  positivity

private theorem l9SpRTail4_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTail4Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact l9SpRTail4_iv0 hs h0
  exact l9SpRTail4_tail h0.le

private theorem l9SpRTail4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l9SpRTailB4 s := by
  rw [l9SpRTail4_eq]
  exact le_trans (l9SpRTail4_low_nonneg hs) (l9SpRTail4_low_le hs)

/-! ## E. Exclusion theorems: `Δ_ε < 29 / 20`, `ν < 20 / 31` -/

/-- Every scalar block (`ℓ = 0`, `Δ ≥ 29 / 20`) has nonnegative pairing with `ising3dDualAlpha9`.
Uses the exact `(k = 0, 1, 2, 3)` quadruple and the tail from `Δ + 8`. -/
theorem ising3dDualAlpha9_scalar_nonneg {Δ : ℝ} (hΔ : (29 : ℝ) / 20 ≤ Δ)
    (B : Unitary3DBlockData9 ising3dDeltaSigma Δ 0) :
    0 ≤ ∑ j : Fin 15, ising3dDualAlpha9 j * B.crossingVec j := by
  have hΔh : 1 / 2 < Δ := by linarith
  set s : ℝ := Δ - (29 : ℝ) / 20 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (29 : ℝ) / 20 + s := by linarith
  have hC2 : casimir3d Δ 0 = Δ * (Δ - 3) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_scalar ising3dDualAlpha9
  · have key : l9Qsc Δ *
        (phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 0) Δ +
          casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 0) (Δ + 2) +
          casimir3d9_b4 Δ 0 * (rhoCoord (1 / 2) ^ 2) ^ 2 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 0) (Δ + 4) +
          casimir3d9_b6 Δ * (rhoCoord (1 / 2) ^ 2) ^ 3 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 0) (Δ + 6)) =
        l9ScQuadVal s := by
      rw [show ∀ X Y Z V : ℝ, l9Qsc Δ * (X + casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 * Y +
          casimir3d9_b4 Δ 0 * (rhoCoord (1 / 2) ^ 2) ^ 2 * Z +
          casimir3d9_b6 Δ * (rhoCoord (1 / 2) ^ 2) ^ 3 * V) =
          l9Qsc Δ * X + (casimir3d_b2 Δ 0 * l9Qsc Δ) * rhoCoord (1 / 2) ^ 2 * Y +
          (casimir3d9_b4 Δ 0 * l9Qsc Δ) * (rhoCoord (1 / 2) ^ 2) ^ 2 * Z +
          (casimir3d9_b6 Δ * l9Qsc Δ) * (rhoCoord (1 / 2) ^ 2) ^ 3 * V from
          fun X Y Z V => by ring]
      rw [l9_b2_mul_Qsc hΔh, l9_b4_mul_Qsc hΔh, l9_b6_mul_Qsc hΔh, l9Quad_eq, hC2]
      unfold l9ScQuadVal
      rw [hDs]
    have hval := l9ScQuad_nonneg hs
    rw [← key] at hval
    exact nonneg_of_mul_nonneg_right hval (l9Qsc_pos hΔh)
  · intro t ht
    rw [l9Phi_eq]
    set q : ℝ := s + t with hq_def
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 8 + t = (189 : ℝ) / 20 + q := by linarith
    have hC2_lo : (-9 : ℝ) / 4 ≤ casimir3d Δ 0 := by
      rw [hC2]; nlinarith [sq_nonneg (Δ - 3 / 2)]
    have hC2_hi : casimir3d Δ 0 ≤ (29 : ℝ) / 20 * ((29 : ℝ) / 20 - 3) + q ^ 2 := by
      rw [hC2, hDs]
      have hsq : s ≤ q := by linarith
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hsq)]
    rw [hp]
    refine quartic_bernstein_nonneg (L := (-9 : ℝ) / 4)
      (U := (29 : ℝ) / 20 * ((29 : ℝ) / 20 - 3) + q ^ 2) hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_
    · exact l9ScTail0_nonneg hq
    · exact l9ScTail1_nonneg hq
    · exact l9ScTail2_nonneg hq
    · exact l9ScTail3_nonneg hq
    · exact l9ScTail4_nonneg hq

/-- Spin-`2` blocks (`Δ ≥ 3`): exact `(k = 0, 1, 2)` triple and the tail from `Δ + 6`. -/
theorem ising3dDualAlpha9_spin2_nonneg {Δ : ℝ} (hΔ : (3 : ℝ) ≤ Δ)
    (B : Unitary3DBlockData9 ising3dDeltaSigma Δ 2) :
    0 ≤ ∑ j : Fin 15, ising3dDualAlpha9 j * B.crossingVec j := by
  have hlΔ : ((2 : ℕ) : ℝ) + 1 ≤ Δ := by norm_num; linarith
  set s : ℝ := Δ - 3 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (3 : ℝ) + s := by linarith
  have hC2 : casimir3d Δ 2 = Δ * (Δ - 3) + (6 : ℝ) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_triple ising3dDualAlpha9
  · have key : l9Qsp Δ ((2 : ℕ) : ℝ) *
        (phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 2) Δ +
          casimir3d_b2 Δ 2 * rhoCoord (1 / 2) ^ 2 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 2) (Δ + 2) +
          casimir3d9_b4 Δ 2 * (rhoCoord (1 / 2) ^ 2) ^ 2 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 2) (Δ + 4)) =
        l9Sp2TripVal s := by
      rw [show ∀ X Y Z : ℝ, l9Qsp Δ ((2 : ℕ) : ℝ) * (X + casimir3d_b2 Δ 2 * rhoCoord (1 / 2) ^ 2 * Y
          +
          casimir3d9_b4 Δ 2 * (rhoCoord (1 / 2) ^ 2) ^ 2 * Z) =
          l9Qsp Δ ((2 : ℕ) : ℝ) * X + (casimir3d_b2 Δ 2 * l9Qsp Δ ((2 : ℕ) : ℝ)) * rhoCoord
              (1 / 2) ^ 2 * Y +
          (casimir3d9_b4 Δ 2 * l9Qsp Δ ((2 : ℕ) : ℝ)) * (rhoCoord (1 / 2) ^ 2) ^ 2 * Z from
          fun X Y Z => by ring]
      rw [l9_b2_mul_Qsp hlΔ, l9_b4_mul_Qsp hlΔ, l9Trip_eq, hC2]
      simp only [Nat.cast_ofNat]
      unfold l9Sp2TripVal
      rw [hDs]
    have hval := l9Sp2Trip_nonneg hs
    rw [← key] at hval
    exact nonneg_of_mul_nonneg_right hval (l9Qsp_pos hlΔ)
  · intro t ht
    rw [l9Phi_eq]
    set q : ℝ := s + t with hq_def
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 6 + t = (9 : ℝ) + q := by linarith
    have hC2_lo : (6 : ℝ) ≤ casimir3d Δ 2 := by
      rw [hC2]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 3) (by linarith : (0 : ℝ) ≤ Δ + 0)]
    have hC2_hi : casimir3d Δ 2 ≤ ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ) := by
      rw [hC2]
      have hle : Δ ≤ 3 + q := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ 3 + q + Δ - 3)]
    rw [hp]
    refine quartic_bernstein_nonneg (L := (6 : ℝ))
      (U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)) hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_
    · exact l9Sp2Tail0_nonneg hq
    · exact l9Sp2Tail1_nonneg hq
    · exact l9Sp2Tail2_nonneg hq
    · exact l9Sp2Tail3_nonneg hq
    · exact l9Sp2Tail4_nonneg hq

/-- Spin-`4` blocks (`Δ ≥ 5`): exact `(k = 0, 1, 2)` triple and the tail from `Δ + 6`. -/
theorem ising3dDualAlpha9_spin4_nonneg {Δ : ℝ} (hΔ : (5 : ℝ) ≤ Δ)
    (B : Unitary3DBlockData9 ising3dDeltaSigma Δ 4) :
    0 ≤ ∑ j : Fin 15, ising3dDualAlpha9 j * B.crossingVec j := by
  have hlΔ : ((4 : ℕ) : ℝ) + 1 ≤ Δ := by norm_num; linarith
  set s : ℝ := Δ - 5 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (5 : ℝ) + s := by linarith
  have hC2 : casimir3d Δ 4 = Δ * (Δ - 3) + (20 : ℝ) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_triple ising3dDualAlpha9
  · have key : l9Qsp Δ ((4 : ℕ) : ℝ) *
        (phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 4) Δ +
          casimir3d_b2 Δ 4 * rhoCoord (1 / 2) ^ 2 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 4) (Δ + 2) +
          casimir3d9_b4 Δ 4 * (rhoCoord (1 / 2) ^ 2) ^ 2 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 4) (Δ + 4)) =
        l9Sp4TripVal s := by
      rw [show ∀ X Y Z : ℝ, l9Qsp Δ ((4 : ℕ) : ℝ) * (X + casimir3d_b2 Δ 4 * rhoCoord (1 / 2) ^ 2 * Y
          +
          casimir3d9_b4 Δ 4 * (rhoCoord (1 / 2) ^ 2) ^ 2 * Z) =
          l9Qsp Δ ((4 : ℕ) : ℝ) * X + (casimir3d_b2 Δ 4 * l9Qsp Δ ((4 : ℕ) : ℝ)) * rhoCoord
              (1 / 2) ^ 2 * Y +
          (casimir3d9_b4 Δ 4 * l9Qsp Δ ((4 : ℕ) : ℝ)) * (rhoCoord (1 / 2) ^ 2) ^ 2 * Z from
          fun X Y Z => by ring]
      rw [l9_b2_mul_Qsp hlΔ, l9_b4_mul_Qsp hlΔ, l9Trip_eq, hC2]
      simp only [Nat.cast_ofNat]
      unfold l9Sp4TripVal
      rw [hDs]
    have hval := l9Sp4Trip_nonneg hs
    rw [← key] at hval
    exact nonneg_of_mul_nonneg_right hval (l9Qsp_pos hlΔ)
  · intro t ht
    rw [l9Phi_eq]
    set q : ℝ := s + t with hq_def
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 6 + t = (11 : ℝ) + q := by linarith
    have hC2_lo : (30 : ℝ) ≤ casimir3d Δ 4 := by
      rw [hC2]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 5) (by linarith : (0 : ℝ) ≤ Δ + 2)]
    have hC2_hi : casimir3d Δ 4 ≤ ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ) := by
      rw [hC2]
      have hle : Δ ≤ 5 + q := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ 5 + q + Δ - 3)]
    rw [hp]
    refine quartic_bernstein_nonneg (L := (30 : ℝ))
      (U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)) hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_
    · exact l9Sp4Tail0_nonneg hq
    · exact l9Sp4Tail1_nonneg hq
    · exact l9Sp4Tail2_nonneg hq
    · exact l9Sp4Tail3_nonneg hq
    · exact l9Sp4Tail4_nonneg hq

/-- Spin-`6` blocks (`Δ ≥ 7`): exact `(k = 0, 1, 2)` triple and the tail from `Δ + 6`. -/
theorem ising3dDualAlpha9_spin6_nonneg {Δ : ℝ} (hΔ : (7 : ℝ) ≤ Δ)
    (B : Unitary3DBlockData9 ising3dDeltaSigma Δ 6) :
    0 ≤ ∑ j : Fin 15, ising3dDualAlpha9 j * B.crossingVec j := by
  have hlΔ : ((6 : ℕ) : ℝ) + 1 ≤ Δ := by norm_num; linarith
  set s : ℝ := Δ - 7 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (7 : ℝ) + s := by linarith
  have hC2 : casimir3d Δ 6 = Δ * (Δ - 3) + (42 : ℝ) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_triple ising3dDualAlpha9
  · have key : l9Qsp Δ ((6 : ℕ) : ℝ) *
        (phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 6) Δ +
          casimir3d_b2 Δ 6 * rhoCoord (1 / 2) ^ 2 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 6) (Δ + 2) +
          casimir3d9_b4 Δ 6 * (rhoCoord (1 / 2) ^ 2) ^ 2 *
            phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ 6) (Δ + 4)) =
        l9Sp6TripVal s := by
      rw [show ∀ X Y Z : ℝ, l9Qsp Δ ((6 : ℕ) : ℝ) * (X + casimir3d_b2 Δ 6 * rhoCoord (1 / 2) ^ 2 * Y
          +
          casimir3d9_b4 Δ 6 * (rhoCoord (1 / 2) ^ 2) ^ 2 * Z) =
          l9Qsp Δ ((6 : ℕ) : ℝ) * X + (casimir3d_b2 Δ 6 * l9Qsp Δ ((6 : ℕ) : ℝ)) * rhoCoord
              (1 / 2) ^ 2 * Y +
          (casimir3d9_b4 Δ 6 * l9Qsp Δ ((6 : ℕ) : ℝ)) * (rhoCoord (1 / 2) ^ 2) ^ 2 * Z from
          fun X Y Z => by ring]
      rw [l9_b2_mul_Qsp hlΔ, l9_b4_mul_Qsp hlΔ, l9Trip_eq, hC2]
      simp only [Nat.cast_ofNat]
      unfold l9Sp6TripVal
      rw [hDs]
    have hval := l9Sp6Trip_nonneg hs
    rw [← key] at hval
    exact nonneg_of_mul_nonneg_right hval (l9Qsp_pos hlΔ)
  · intro t ht
    rw [l9Phi_eq]
    set q : ℝ := s + t with hq_def
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 6 + t = (13 : ℝ) + q := by linarith
    have hC2_lo : (70 : ℝ) ≤ casimir3d Δ 6 := by
      rw [hC2]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 7) (by linarith : (0 : ℝ) ≤ Δ + 4)]
    have hC2_hi : casimir3d Δ 6 ≤ ((7 : ℝ) + q) * ((7 : ℝ) + q - 3) + (42 : ℝ) := by
      rw [hC2]
      have hle : Δ ≤ 7 + q := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ 7 + q + Δ - 3)]
    rw [hp]
    refine quartic_bernstein_nonneg (L := (70 : ℝ))
      (U := ((7 : ℝ) + q) * ((7 : ℝ) + q - 3) + (42 : ℝ)) hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_
    · exact l9Sp6Tail0_nonneg hq
    · exact l9Sp6Tail1_nonneg hq
    · exact l9Sp6Tail2_nonneg hq
    · exact l9Sp6Tail3_nonneg hq
    · exact l9Sp6Tail4_nonneg hq

/-- Spin `ℓ ≥ 8` blocks (`Δ ≥ ℓ + 1`): Casimir bracketed in `x = Δ - 9`, `b_2, b_4 ≥ 1`. -/
theorem ising3dDualAlpha9_spin_ge8_nonneg {Δ : ℝ} {ℓ : ℕ} (hℓ : 8 ≤ ℓ)
    (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (B : Unitary3DBlockData9 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 15, ising3dDualAlpha9 j * B.crossingVec j := by
  have hℓr : (8 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  apply B.functional_nonneg_lowTriple ising3dDualAlpha9 (b2_lo := 1) (b4_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  · exact casimir3d9_b4_ge_one hΔ
  · have h := l9Trip_eq (casimir3d Δ ℓ) Δ 1 1 1
    rw [one_mul (phi9 ising3dDeltaSigma ising3dDualAlpha9 (casimir3d Δ ℓ) Δ)] at h
    rw [h]
    unfold l9WPoly
    set m : ℝ := (ℓ : ℝ) - 8 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set x : ℝ := m + s with hx_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hx : 0 ≤ x := by linarith
    have hDx : Δ = 9 + x := by linarith
    have hℓm : (ℓ : ℝ) = 8 + m := by linarith
    have hC2_lo : (9 + x) * (6 + x) + 72 ≤ casimir3d (9 + x) ℓ := by
      unfold casimir3d
      rw [hℓm]
      nlinarith
    have hC2_hi : casimir3d (9 + x) ℓ ≤ (9 + x) * (6 + x) + (8 + x) * (9 + x) := by
      unfold casimir3d
      rw [hℓm]
      have hmx : m ≤ x := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hmx) (by linarith : (0 : ℝ) ≤ 17 + x + m)]
    rw [hDx]
    refine quartic_bernstein_nonneg (L := (9 + x) * (6 + x) + 72)
      (U := (9 + x) * (6 + x) + (8 + x) * (9 + x)) hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_
    · exact l9SpRTrip0_nonneg hx
    · exact l9SpRTrip1_nonneg hx
    · exact l9SpRTrip2_nonneg hx
    · exact l9SpRTrip3_nonneg hx
    · exact l9SpRTrip4_nonneg hx
  · intro t ht
    rw [l9Phi_eq]
    set m : ℝ := (ℓ : ℝ) - 8 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set q : ℝ := m + s + t with hq_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = 11 + q := by linarith
    have hℓm : (ℓ : ℝ) = 8 + m := by linarith
    have hΔms : Δ = 9 + m + s := by linarith
    have hC2_lo : (126 : ℝ) ≤ casimir3d Δ ℓ := by
      unfold casimir3d
      rw [hℓm, hΔms]
      nlinarith [mul_nonneg hm hs]
    have hC2_hi : casimir3d Δ ℓ ≤ (9 + q) * (6 + q) + (8 + q) * (9 + q) := by
      unfold casimir3d
      rw [hℓm, hΔms]
      have h1 : m + s ≤ q := by linarith
      have h2 : m ≤ q := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 15 + q + m + s),
        mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 17 + q + m)]
    rw [hp]
    refine quartic_bernstein_nonneg (L := (126 : ℝ))
      (U := (9 + q) * (6 + q) + (8 + q) * (9 + q)) hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_
    · exact l9SpRTail0_nonneg hq
    · exact l9SpRTail1_nonneg hq
    · exact l9SpRTail2_nonneg hq
    · exact l9SpRTail3_nonneg hq
    · exact l9SpRTail4_nonneg hq

/-- Every unitary spinning block (`ℓ ≥ 2` even, `Δ ≥ ℓ + 1`) has nonnegative pairing with
`ising3dDualAlpha9`. -/
theorem ising3dDualAlpha9_spinning_nonneg {Δ : ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hev : Even ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (B : Unitary3DBlockData9 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 15, ising3dDualAlpha9 j * B.crossingVec j := by
  obtain ⟨k, hk⟩ := hev
  rcases (by omega : ℓ = 2 ∨ ℓ = 4 ∨ ℓ = 6 ∨ 8 ≤ ℓ) with h2 | h4 | h6 | h8
  · subst h2
    exact ising3dDualAlpha9_spin2_nonneg (by norm_num at hΔ; linarith) B
  · subst h4
    exact ising3dDualAlpha9_spin4_nonneg (by norm_num at hΔ; linarith) B
  · subst h6
    exact ising3dDualAlpha9_spin6_nonneg (by norm_num at hΔ; linarith) B
  · exact ising3dDualAlpha9_spin_ge8_nonneg h8 hΔ B

/-- **Headline `Λ = 9` 3D Ising theorem (`Δ_ε < 1.45`, `ν < 0.6452`):** every unitary 3D
`SO(4, 1)` crossing-equation solution at `Δ_σ = 51815 / 100000` whose blocks carry the exact
radial levels `c_1 = b_2 c_0`, `c_2 = b_4 c_0` and, for scalars, `c_3 = b_6 c_0` (the hypotheses
of `Unitary3DCrossingSolution9`) contains a scalar primary `ε` with
* `Δ_ε < 29 / 20` (`1.45`)
* `ν = 1 / (3 - Δ_ε) < 20 / 31` (`≈ 0.64516`). -/
theorem bootstrap3d_ising_lambda9_gap_and_nu_bound
    (S : Unitary3DCrossingSolution9 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (29 : ℝ) / 20 ∧
      1 / (3 - S.dim i) < (20 : ℝ) / 31 := by
  obtain ⟨i, hspin, hdim⟩ := S.exists_scalar_lt ising3dDualAlpha9
    ising3dDualAlpha9_identity_pos
    (fun Δ B hΔ => ising3dDualAlpha9_scalar_nonneg hΔ B)
    (fun Δ ℓ B hℓ hev hΔ => ising3dDualAlpha9_spinning_nonneg hℓ hev hΔ B)
  refine ⟨i, hspin, hdim, ?_⟩
  have hpos : 0 < 3 - S.dim i := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

/-- The `Λ = 9` bound sits below the `Λ = 7` bounds `38 / 25`, `301 / 200` and `73 / 50`. -/
theorem lambda9_gap_lt_lambda7 :
    (29 : ℝ) / 20 < 73 / 50 ∧ (73 : ℝ) / 50 < 301 / 200 ∧ (301 : ℝ) / 200 < 38 / 25 := by
  norm_num

end L9Cert

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
