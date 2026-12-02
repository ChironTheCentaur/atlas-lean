/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder

/-!
# 3D (`SO(4, 1)`) Mixed-Correlator Bootstrap Framework: `⟨σσσσ⟩`, `⟨σεσε⟩`, `⟨εεεε⟩`

This module sets up the exact algebraic and analytic framework of the five-equation 3D mixed
correlator bootstrap system for a `ℤ₂`-odd scalar `σ` and a `ℤ₂`-even scalar `ε`, at
derivative order `Λ = 3` (three crossing derivatives per equation, fifteen components in all).
Write `δ = Δ_ε - Δ_σ` and `Σ = (Δ_σ + Δ_ε) / 2`.

## Contents

1. **Section A (`MixedCrossingVectors`):** the normalized odd crossing derivatives
   `(F_{1,0}, F_{3,0}, F_{1,2}) / (2 · 4^{-a})` of `F_- = v^a g(u, v) - u^a g(v, u)` and the
   normalized even crossing derivatives `(F_{0,0}, F_{2,0}, F_{0,2}) / (2 · 4^{-a})` of
   `F_+ = v^a g(u, v) + u^a g(v, u)`, written in terms of the Taylor data `g_{i,j}` of `g` at
   `(0, 0)` in the coordinates `z, z̄ = 1/2 + x ± y`. The odd vector agrees with
   `crossing3dVec` once the equal-external Casimir relations are substituted
   (`mixedOddVec_eq_crossing3dVec`).
2. **Section B (`MixedCasimirPDE`):** a general first-order Taylor reduction of a diagonal
   Casimir equation at `x = 0` (`diagonal_pde_taylor_at_zero`) and its two unequal-external
   instances:
   * `g^{pm} = g^{(+δ/2, -δ/2)}` (the `⟨σεσε⟩` block):
     `g_{0,2} = (4 C_2 - 2 δ²) g_0 + 3 g_1 - (1/2) g_2` and
     `g_{1,2} = (4 C_2 - 2 δ² + 6) g_1 + 3 g_2 - 8 C_2 g_0 - (1/2) g_3`;
   * `G^{RP} = v^{δ/2} g^{(+δ/2, +δ/2)}` (the reflection-positive `⟨εσσε⟩` block):
     `G_{0,2} = (4 C_2 + 4 δ²) G_0 + 3 G_1 - (1/2) G_2` and
     `G_{1,2} = (4 C_2 + 4 δ² + 6) G_1 + 3 G_2 - (8 C_2 - 8 δ²) G_0 - (1/2) G_3`.
3. **Section C (`MixedRadialBasis`):** the crossing vectors of a single radial power
   `ρ(1/2 + x)^p` for the three block types, and the exact first radial coefficient
   `b₁^{RP}(Δ, ℓ; δ)` and scalar second coefficient `b₂^{RP}(Δ, 0; δ)`.
4. **Section D (`MixedIdentityAndIsolated`):** the fifteen-component identity vector, the two
   rational dual functionals of packet P9 with their exact identity values
   `53615564062303 / 10¹⁴` and `2317784724009 / 12500000000000`, and the two normalization
   factors `(4 ρ(1/2))^{-1/2} = (1 + √2) / 2` and `(4 ρ(1/2))^{-48185/100000} ≥ 25 / 21`
   relating an isolated `σ` block to an isolated `ε` block.
5. **Section E (`MixedExclusion`):** the dual-functional exclusion principle for a crossing
   system with an identity term, an isolated term, a family of `ℤ₂`-even operators entering
   through `2 × 2` quadratic forms, and a family of `ℤ₂`-odd operators with nonnegative
   weights; plus the `2 × 2` positive-semidefinite quadratic-form lemma.
6. **Section F (`MixedBlocks`):** block data for `ℤ₂`-odd operators (`MixedOddBlockData`, all
   spins, reflection-positive radial coefficients) and `ℤ₂`-even operators
   (`MixedEvenBlockData`), their termwise radial crossing series, and the two positivity
   criteria: odd blocks pair `k = 0, 2` (even `ℓ`) or `k = 1, 3` (odd `ℓ`) and are otherwise
   termwise; even blocks pair `k = 0, 1` through `b₂(Δ, ℓ)`.
7. **Section G (`MixedSolution`):** `MixedCorrelator3DSolution` (isolated `σ`, `ε` with canonical
   normalizations, gaps `Δ_{σ'}, Δ_{ε'} ≥ 3`, both continua, fifteen crossing equations) and the
   general exclusion theorem `MixedCorrelator3DSolution.exclusion`.

## Scope note

The Casimir relations here are derived from the diagonal Casimir equations stated as
hypotheses. Nothing here derives conformal invariance or the scaling limit of the lattice
`ℤ³` Ising model. The odd-block pairing inequalities `c₀ ≤ c₂`, `c₁ ≤ c₃` are hypotheses
(checked numerically, see `MixedOddBlockData`). The positivity of the two packet functionals on
the continuum and on the isolated operators is not in this module yet.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Normalized Odd and Even Crossing Derivative Vectors -/

section MixedCrossingVectors

/-- Normalized odd crossing derivatives `(F_{1,0}, F_{3,0}, F_{1,2}) / (2 · 4^{-a})` of
`F_- = v^a g(u, v) - u^a g(v, u)`, in terms of the Taylor data `g_{i,j}` of `g` at `(0, 0)`. -/
def mixedOddVec (a g00 g10 g20 g30 g02 g12 : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => g10 - 4 * a * g00
  | ⟨1, _⟩ => g30 - 12 * a * g20 + (48 * a ^ 2 - 24 * a) * g10 +
      (-64 * a ^ 3 + 96 * a ^ 2 - 32 * a) * g00
  | ⟨2, _⟩ => g12 - 4 * a * g02 - 8 * a * g10 + (32 * a ^ 2 - 32 * a) * g00

/-- Normalized even crossing derivatives `(F_{0,0}, F_{2,0}, F_{0,2}) / (2 · 4^{-a})` of
`F_+ = v^a g(u, v) + u^a g(v, u)`, in terms of the Taylor data `g_{i,j}` of `g` at `(0, 0)`. -/
def mixedEvenVec (a g00 g10 g20 g02 : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => g00
  | ⟨1, _⟩ => g20 - 8 * a * g10 + (16 * a ^ 2 - 8 * a) * g00
  | ⟨2, _⟩ => g02 - 8 * a * g00

/-- Equal-external transverse relation `g_{0,2} = 4 C_2 g_0 + 3 g_1 - (1/2) g_2`. -/
def eqTransverse02 (C2 g0 g1 g2 : ℝ) : ℝ := 4 * C2 * g0 + 3 * g1 - (1 / 2) * g2

/-- Equal-external transverse relation
`g_{1,2} = (4 C_2 + 6) g_1 + 3 g_2 - 8 C_2 g_0 - (1/2) g_3`. -/
def eqTransverse12 (C2 g0 g1 g2 g3 : ℝ) : ℝ :=
  (4 * C2 + 6) * g1 + 3 * g2 - 8 * C2 * g0 - (1 / 2) * g3

/-- `⟨σεσε⟩` (`g^{pm}`) transverse relation `g_{0,2} = (4 C_2 - 2 δ²) g_0 + 3 g_1 - g_2 / 2`. -/
def pmTransverse02 (C2 δ g0 g1 g2 : ℝ) : ℝ :=
  (4 * C2 - 2 * δ ^ 2) * g0 + 3 * g1 - (1 / 2) * g2

/-- `⟨σεσε⟩` (`g^{pm}`) transverse relation
`g_{1,2} = (4 C_2 - 2 δ² + 6) g_1 + 3 g_2 - 8 C_2 g_0 - g_3 / 2`. -/
def pmTransverse12 (C2 δ g0 g1 g2 g3 : ℝ) : ℝ :=
  (4 * C2 - 2 * δ ^ 2 + 6) * g1 + 3 * g2 - 8 * C2 * g0 - (1 / 2) * g3

/-- `⟨εσσε⟩` (`G^{RP}`) transverse relation `G_{0,2} = (4 C_2 + 4 δ²) G_0 + 3 G_1 - G_2 / 2`. -/
def rpTransverse02 (C2 δ g0 g1 g2 : ℝ) : ℝ :=
  (4 * C2 + 4 * δ ^ 2) * g0 + 3 * g1 - (1 / 2) * g2

/-- `⟨εσσε⟩` (`G^{RP}`) transverse relation
`G_{1,2} = (4 C_2 + 4 δ² + 6) G_1 + 3 G_2 - (8 C_2 - 8 δ²) G_0 - G_3 / 2`. -/
def rpTransverse12 (C2 δ g0 g1 g2 g3 : ℝ) : ℝ :=
  (4 * C2 + 4 * δ ^ 2 + 6) * g1 + 3 * g2 - (8 * C2 - 8 * δ ^ 2) * g0 - (1 / 2) * g3

/-- At `δ = 0` both unequal-external relations reduce to the equal-external ones. -/
theorem pmTransverse_zero (C2 g0 g1 g2 g3 : ℝ) :
    pmTransverse02 C2 0 g0 g1 g2 = eqTransverse02 C2 g0 g1 g2 ∧
    pmTransverse12 C2 0 g0 g1 g2 g3 = eqTransverse12 C2 g0 g1 g2 g3 := by
  constructor <;> simp only [pmTransverse02, eqTransverse02, pmTransverse12, eqTransverse12] <;>
    ring

/-- At `δ = 0` the reflection-positive relations reduce to the equal-external ones. -/
theorem rpTransverse_zero (C2 g0 g1 g2 g3 : ℝ) :
    rpTransverse02 C2 0 g0 g1 g2 = eqTransverse02 C2 g0 g1 g2 ∧
    rpTransverse12 C2 0 g0 g1 g2 g3 = eqTransverse12 C2 g0 g1 g2 g3 := by
  constructor <;> simp only [rpTransverse02, eqTransverse02, rpTransverse12, eqTransverse12] <;>
    ring

/-- Consistency with `Bootstrap3DCertificate`: after substituting the equal-external Casimir
relations, `mixedOddVec` is exactly `crossing3dVec`. -/
theorem mixedOddVec_eq_crossing3dVec (a C2 g0 g1 g2 g3 : ℝ) (j : Fin 3) :
    mixedOddVec a g0 g1 g2 g3 (eqTransverse02 C2 g0 g1 g2) (eqTransverse12 C2 g0 g1 g2 g3) j =
      crossing3dVec a C2 g0 g1 g2 g3 j := by
  fin_cases j <;> simp only [mixedOddVec, crossing3dVec, eqTransverse02, eqTransverse12] <;>
    ring

/-- Normalized even identity vector (`g ≡ 1`): `(1, 16 a² - 8 a, -8 a)`. -/
def identityEvenVec (a : ℝ) : Fin 3 → ℝ := mixedEvenVec a 1 0 0 0

@[simp] theorem identityEvenVec_0 (a : ℝ) : identityEvenVec a 0 = 1 := by
  simp [identityEvenVec, mixedEvenVec]

@[simp] theorem identityEvenVec_1 (a : ℝ) : identityEvenVec a 1 = 16 * a ^ 2 - 8 * a := by
  simp [identityEvenVec, mixedEvenVec]

@[simp] theorem identityEvenVec_2 (a : ℝ) : identityEvenVec a 2 = -8 * a := by
  simp [identityEvenVec, mixedEvenVec]

/-- The odd identity vector agrees with `identity3dCrossingVec`. -/
theorem mixedOddVec_identity (a : ℝ) (j : Fin 3) :
    mixedOddVec a 1 0 0 0 0 0 j = identity3dCrossingVec a j := by
  fin_cases j <;> simp [mixedOddVec, identity3dCrossingVec, crossing3dVec] <;> ring

end MixedCrossingVectors

/-! ## B. Unequal-External Casimir Relations at `(0, 0)` -/

section MixedCasimirPDE

/-- Derivative at `0` of a quartic polynomial in `x`. -/
theorem hasDerivAt_quartic_zero (c0 c1 c2 c3 c4 : ℝ) :
    HasDerivAt (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) c1 0 := by
  have h1 : HasDerivAt (fun x : ℝ => c1 * x) c1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c1
  have hp : ∀ n : ℕ, 2 ≤ n → ∀ c : ℝ, HasDerivAt (fun x : ℝ => c * x ^ n) 0 0 := by
    intro n hn c
    have h := (hasDerivAt_pow n (0 : ℝ)).const_mul c
    have hn1 : n - 1 ≠ 0 := by omega
    convert h using 1
    simp [zero_pow hn1]
  have h := ((((hasDerivAt_const (0 : ℝ) c0).add h1).add (hp 2 le_rfl c2)).add
    (hp 3 (by norm_num) c3)).add (hp 4 (by norm_num) c4)
  convert h using 1; ring

/-- **General first-order Taylor reduction of a diagonal Casimir equation at `x = 0`.**
If `A g_xx + B g_yy + D g_x + E g = 0` holds near `x = 0` with differentiable coefficients,
then the equation and its first derivative hold at `x = 0`. -/
theorem diagonal_pde_taylor_at_zero {A B D E g_diag g_x g_xx g_yy : ℝ → ℝ}
    {A1 B1 D1 E1 g3 g12 : ℝ}
    (hpde : ∀ᶠ x in 𝓝 (0 : ℝ), A x * g_xx x + B x * g_yy x + D x * g_x x + E x * g_diag x = 0)
    (hA : HasDerivAt A A1 0) (hB : HasDerivAt B B1 0) (hD : HasDerivAt D D1 0)
    (hE : HasDerivAt E E1 0)
    (hd0 : HasDerivAt g_diag (g_x 0) 0) (hd1 : HasDerivAt g_x (g_xx 0) 0)
    (hd2 : HasDerivAt g_xx g3 0) (hdy : HasDerivAt g_yy g12 0) :
    A 0 * g_xx 0 + B 0 * g_yy 0 + D 0 * g_x 0 + E 0 * g_diag 0 = 0 ∧
    A1 * g_xx 0 + A 0 * g3 + (B1 * g_yy 0 + B 0 * g12) + (D1 * g_x 0 + D 0 * g_xx 0) +
      (E1 * g_diag 0 + E 0 * g_x 0) = 0 := by
  refine ⟨hpde.self_of_nhds, ?_⟩
  have hL := (((hA.mul hd2).add (hB.mul hdy)).add (hD.mul hd1)).add (hE.mul hd0)
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  have hL' : HasDerivAt
      (fun x => A x * g_xx x + B x * g_yy x + D x * g_x x + E x * g_diag x) 0 0 :=
    h0.congr_of_eventuallyEq (hpde.mono fun x hx => hx)
  have := hL.unique hL'
  linarith

/-- **`⟨σεσε⟩` Casimir relations.** From the diagonal Casimir equation of
`g^{pm} = g^{(+δ/2, -δ/2)}` near `x = 0`,
`(1/2+x)²(1/2-x) g_xx + 2 (1/2+x)²(1/2-x) g_yy - 3 (1/2+x)² g_x + δ² (1/2+x) g = C_2 g`,
the transverse derivatives at `(0, 0)` are `pmTransverse02` and `pmTransverse12`. -/
theorem casimir3d_pm_pde_derivs_at_zero {C2 δ g3 g12 : ℝ}
    {g_diag g_x g_xx g_yy : ℝ → ℝ}
    (hpde : ∀ᶠ x in 𝓝 (0 : ℝ),
      (1 / 2 + x) ^ 2 * (1 / 2 - x) * g_xx x + 2 * ((1 / 2 + x) ^ 2 * (1 / 2 - x)) * g_yy x -
        3 * (1 / 2 + x) ^ 2 * g_x x + δ ^ 2 * (1 / 2 + x) * g_diag x = C2 * g_diag x)
    (hd0 : HasDerivAt g_diag (g_x 0) 0) (hd1 : HasDerivAt g_x (g_xx 0) 0)
    (hd2 : HasDerivAt g_xx g3 0) (hdy : HasDerivAt g_yy g12 0) :
    g_yy 0 = pmTransverse02 C2 δ (g_diag 0) (g_x 0) (g_xx 0) ∧
    g12 = pmTransverse12 C2 δ (g_diag 0) (g_x 0) (g_xx 0) g3 := by
  have hpde' : ∀ᶠ x in 𝓝 (0 : ℝ),
      (1 / 8 + 1 / 4 * x + (-1 / 2) * x ^ 2 + (-1) * x ^ 3 + 0 * x ^ 4) * g_xx x +
      (1 / 4 + 1 / 2 * x + (-1) * x ^ 2 + (-2) * x ^ 3 + 0 * x ^ 4) * g_yy x +
      (-3 / 4 + (-3) * x + (-3) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4) * g_x x +
      (δ ^ 2 / 2 - C2 + δ ^ 2 * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4) * g_diag x = 0 := by
    filter_upwards [hpde] with x hx
    linear_combination hx
  obtain ⟨h0, h1⟩ := diagonal_pde_taylor_at_zero hpde' (hasDerivAt_quartic_zero _ _ _ _ _)
    (hasDerivAt_quartic_zero _ _ _ _ _) (hasDerivAt_quartic_zero _ _ _ _ _)
    (hasDerivAt_quartic_zero _ _ _ _ _) hd0 hd1 hd2 hdy
  simp only [pmTransverse02, pmTransverse12]
  norm_num at h0 h1
  constructor <;> linarith

/-- **`⟨εσσε⟩` reflection-positive Casimir relations.** From the diagonal Casimir equation of
`G^{RP} = v^{δ/2} g^{(+δ/2, +δ/2)}` near `x = 0`, multiplied through by `1/2 - x`,
`(1/2-x) ((1/2+x)²(1/2-x) G_xx + 2 (1/2+x)²(1/2-x) G_yy - 3 (1/2+x)² G_x)
  - δ² (1/2+x) G = C_2 (1/2-x) G`,
the transverse derivatives at `(0, 0)` are `rpTransverse02` and `rpTransverse12`. -/
theorem casimir3d_rp_pde_derivs_at_zero {C2 δ g3 g12 : ℝ}
    {g_diag g_x g_xx g_yy : ℝ → ℝ}
    (hpde : ∀ᶠ x in 𝓝 (0 : ℝ),
      (1 / 2 - x) * ((1 / 2 + x) ^ 2 * (1 / 2 - x) * g_xx x +
        2 * ((1 / 2 + x) ^ 2 * (1 / 2 - x)) * g_yy x - 3 * (1 / 2 + x) ^ 2 * g_x x) -
        δ ^ 2 * (1 / 2 + x) * g_diag x = C2 * (1 / 2 - x) * g_diag x)
    (hd0 : HasDerivAt g_diag (g_x 0) 0) (hd1 : HasDerivAt g_x (g_xx 0) 0)
    (hd2 : HasDerivAt g_xx g3 0) (hdy : HasDerivAt g_yy g12 0) :
    g_yy 0 = rpTransverse02 C2 δ (g_diag 0) (g_x 0) (g_xx 0) ∧
    g12 = rpTransverse12 C2 δ (g_diag 0) (g_x 0) (g_xx 0) g3 := by
  have hpde' : ∀ᶠ x in 𝓝 (0 : ℝ),
      (1 / 16 + 0 * x + (-1 / 2) * x ^ 2 + 0 * x ^ 3 + 1 * x ^ 4) * g_xx x +
      (1 / 8 + 0 * x + (-1) * x ^ 2 + 0 * x ^ 3 + 2 * x ^ 4) * g_yy x +
      (-3 / 8 + (-3 / 4) * x + 3 / 2 * x ^ 2 + 3 * x ^ 3 + 0 * x ^ 4) * g_x x +
      (-(δ ^ 2 / 2) - C2 / 2 + (C2 - δ ^ 2) * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4) *
        g_diag x = 0 := by
    filter_upwards [hpde] with x hx
    linear_combination hx
  obtain ⟨h0, h1⟩ := diagonal_pde_taylor_at_zero hpde' (hasDerivAt_quartic_zero _ _ _ _ _)
    (hasDerivAt_quartic_zero _ _ _ _ _) (hasDerivAt_quartic_zero _ _ _ _ _)
    (hasDerivAt_quartic_zero _ _ _ _ _) hd0 hd1 hd2 hdy
  simp only [rpTransverse02, rpTransverse12]
  norm_num at h0 h1
  constructor <;> linarith

/-- The equal-external relations of `Bootstrap3DCertificate` are the `δ = 0` case of the
`⟨σεσε⟩` relations, recovered from the same general reduction. -/
theorem casimir3d_eq_pde_derivs_at_zero {C2 g3 g12 : ℝ}
    {g_diag g_x g_xx g_yy : ℝ → ℝ}
    (hpde : ∀ᶠ x in 𝓝 (0 : ℝ),
      (1 / 2 + x) ^ 2 * (1 / 2 - x) * g_xx x + 2 * ((1 / 2 + x) ^ 2 * (1 / 2 - x)) * g_yy x -
        3 * (1 / 2 + x) ^ 2 * g_x x = C2 * g_diag x)
    (hd0 : HasDerivAt g_diag (g_x 0) 0) (hd1 : HasDerivAt g_x (g_xx 0) 0)
    (hd2 : HasDerivAt g_xx g3 0) (hdy : HasDerivAt g_yy g12 0) :
    g_yy 0 = eqTransverse02 C2 (g_diag 0) (g_x 0) (g_xx 0) ∧
    g12 = eqTransverse12 C2 (g_diag 0) (g_x 0) (g_xx 0) g3 := by
  have hpm := casimir3d_pm_pde_derivs_at_zero (δ := 0)
    (hpde.mono fun x hx => by linear_combination hx) hd0 hd1 hd2 hdy
  obtain ⟨h02, h12⟩ := pmTransverse_zero C2 (g_diag 0) (g_x 0) (g_xx 0) g3
  exact ⟨hpm.1.trans h02, hpm.2.trans h12⟩

end MixedCasimirPDE

/-! ## C. Radial-Basis Crossing Vectors and Leading Radial Coefficients -/

section MixedRadialBasis

/-- Diagonal derivatives of `r_p(x) = ρ(1/2 + x)^p` at `0`, divided by `r_p(0)`:
`(1, 2√2 p, 8 p² - 2√2 p, 16√2 p³ - 24 p² + 14√2 p)`. -/
def radialD1 (p : ℝ) : ℝ := 2 * Real.sqrt 2 * p

/-- Second normalized radial derivative `8 p² - 2√2 p`. -/
def radialD2 (p : ℝ) : ℝ := 8 * p ^ 2 - 2 * Real.sqrt 2 * p

/-- Third normalized radial derivative `16√2 p³ - 24 p² + 14√2 p`. -/
def radialD3 (p : ℝ) : ℝ := 16 * Real.sqrt 2 * p ^ 3 - 24 * p ^ 2 + 14 * Real.sqrt 2 * p

/-- The equal-external odd radial vector agrees with `radialBasisVec3D`. -/
theorem radialBasisVec3D_eq_mixedOddVec (a C2 p : ℝ) (j : Fin 3) :
    radialBasisVec3D a C2 p j =
      mixedOddVec a 1 (radialD1 p) (radialD2 p) (radialD3 p)
        (eqTransverse02 C2 1 (radialD1 p) (radialD2 p))
        (eqTransverse12 C2 1 (radialD1 p) (radialD2 p) (radialD3 p)) j := by
  rw [mixedOddVec_eq_crossing3dVec]
  rfl

/-- Even (`F_+`) crossing vector of the radial power `ρ^p` for an equal-external block. -/
def eqEvenBasis (a C2 p : ℝ) : Fin 3 → ℝ :=
  mixedEvenVec a 1 (radialD1 p) (radialD2 p) (eqTransverse02 C2 1 (radialD1 p) (radialD2 p))

/-- Odd (`F_-`) crossing vector of `ρ^p` for a `⟨σεσε⟩` (`g^{pm}`) block. -/
def pmOddBasis (a C2 δ p : ℝ) : Fin 3 → ℝ :=
  mixedOddVec a 1 (radialD1 p) (radialD2 p) (radialD3 p)
    (pmTransverse02 C2 δ 1 (radialD1 p) (radialD2 p))
    (pmTransverse12 C2 δ 1 (radialD1 p) (radialD2 p) (radialD3 p))

/-- Odd (`F_-`) crossing vector of `ρ^p` for a reflection-positive `G^{RP}` block. -/
def rpOddBasis (a C2 δ p : ℝ) : Fin 3 → ℝ :=
  mixedOddVec a 1 (radialD1 p) (radialD2 p) (radialD3 p)
    (rpTransverse02 C2 δ 1 (radialD1 p) (radialD2 p))
    (rpTransverse12 C2 δ 1 (radialD1 p) (radialD2 p) (radialD3 p))

/-- Even (`F_+`) crossing vector of `ρ^p` for a reflection-positive `G^{RP}` block. -/
def rpEvenBasis (a C2 δ p : ℝ) : Fin 3 → ℝ :=
  mixedEvenVec a 1 (radialD1 p) (radialD2 p) (rpTransverse02 C2 δ 1 (radialD1 p) (radialD2 p))

/-- Exact first radial coefficient ratio `c₁ / c₀` of `G^{RP}` at spin `ℓ ≥ 1`:
`b₁^{RP}(Δ, ℓ; δ) = (2 δ² / (2ℓ + 1)) ((ℓ + 1) / (Δ + ℓ) + ℓ / (Δ - ℓ - 1))`. -/
def rpB1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  2 * δ ^ 2 / (2 * (ℓ : ℝ) + 1) *
    (((ℓ : ℝ) + 1) / (Δ + ℓ) + (ℓ : ℝ) / (Δ - ℓ - 1))

/-- At spin `0` the first coefficient is `2 δ² / Δ`. -/
theorem rpB1_scalar (Δ δ : ℝ) : rpB1 Δ 0 δ = 2 * δ ^ 2 / Δ := by
  simp only [rpB1, Nat.cast_zero, mul_zero, zero_add, add_zero, zero_div, sub_zero, div_one]
  ring

/-- Exact scalar second radial coefficient ratio `c₂ / c₀` of `G^{RP}`:
`b₂^{RP}(Δ, 0; δ) = 1 + (Δ - 1 + 2 δ²)² / ((Δ + 1)(2Δ - 1))`. -/
def rpB2Scalar (Δ δ : ℝ) : ℝ := 1 + (Δ - 1 + 2 * δ ^ 2) ^ 2 / ((Δ + 1) * (2 * Δ - 1))

/-- At `δ = 0`, `rpB2Scalar` is the equal-external scalar coefficient `casimir3d_b2 Δ 0`. -/
theorem rpB2Scalar_zero {Δ : ℝ} (hΔ : 1 / 2 < Δ) : rpB2Scalar Δ 0 = casimir3d_b2 Δ 0 := by
  rw [casimir3d_b2_scalar_exact hΔ]
  simp only [rpB2Scalar]
  norm_num

/-- `b₂^{RP}(Δ, 0; δ) ≥ 1` throughout `Δ > 1/2`. -/
theorem one_le_rpB2Scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) : 1 ≤ rpB2Scalar Δ δ := by
  have hden : 0 < (Δ + 1) * (2 * Δ - 1) := mul_pos (by linarith) (by linarith)
  simp only [rpB2Scalar]
  have := div_nonneg (sq_nonneg (Δ - 1 + 2 * δ ^ 2)) hden.le
  linarith

/-- For `Δ ≥ 3` the scalar coefficient obeys `b₂^{RP}(Δ, 0; δ) ≥ 1 + (2 + 2δ²)² / 20` whenever
`δ² ≤ 1/2`. -/
theorem rpB2Scalar_ge {Δ δ : ℝ} (hΔ : 3 ≤ Δ) (hδ : δ ^ 2 ≤ 1 / 2) :
    1 + (2 + 2 * δ ^ 2) ^ 2 / 20 ≤ rpB2Scalar Δ δ := by
  simp only [rpB2Scalar]
  have hden : 0 < (Δ + 1) * (2 * Δ - 1) := mul_pos (by linarith) (by linarith)
  have hδ0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  -- With `Δ = 3 + s` and `k = 2 + 2δ²`, the cross-multiplied difference is
  -- `s · k (40 - 13 k) + s² (20 - 2 k²)`, nonnegative for `s ≥ 0`, `k ∈ [2, 3]`.
  have hkey : (Δ - 1 + 2 * δ ^ 2) ^ 2 * 20 - (2 + 2 * δ ^ 2) ^ 2 * ((Δ + 1) * (2 * Δ - 1)) =
      (Δ - 3) * ((2 + 2 * δ ^ 2) * (40 - 13 * (2 + 2 * δ ^ 2))) +
        (Δ - 3) ^ 2 * (20 - 2 * (2 + 2 * δ ^ 2) ^ 2) := by ring
  have h1 : 0 ≤ (Δ - 3) * ((2 + 2 * δ ^ 2) * (40 - 13 * (2 + 2 * δ ^ 2))) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h2 : 0 ≤ (Δ - 3) ^ 2 * (20 - 2 * (2 + 2 * δ ^ 2) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have hfrac : (2 + 2 * δ ^ 2) ^ 2 / 20 ≤ (Δ - 1 + 2 * δ ^ 2) ^ 2 / ((Δ + 1) * (2 * Δ - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    linarith
  linarith

end MixedRadialBasis

/-! ## D. Identity Vector, Packet-P9 Dual Functionals, and Isolated-Block Normalizations -/

section MixedIdentityAndIsolated

/-- A fifteen-component crossing vector, indexed by equation (`Fin 5`) and derivative
(`Fin 3`). Equations 1–4 use odd derivatives `(1,0), (3,0), (1,2)`; equation 5 uses even
derivatives `(0,0), (2,0), (0,2)`. -/
abbrev MixedVec := Fin 5 → Fin 3 → ℝ

/-- Pairing `α · V = ∑_e ∑_j α_{e,j} V_{e,j}` of a dual functional with a mixed vector. -/
def mixedPair (α V : MixedVec) : ℝ := ∑ e : Fin 5, ∑ j : Fin 3, α e j * V e j

/-- The identity contribution: `F_-^{Δ_σ}` in `⟨σσσσ⟩`, `F_-^{Δ_ε}` in `⟨εεεε⟩`, nothing in
`⟨σεσε⟩`, and `F_∓^{Σ}` in the two `⟨σσεε⟩` equations, `Σ = (Δ_σ + Δ_ε) / 2`. -/
def mixedIdentityVec (ds de : ℝ) : MixedVec
  | ⟨0, _⟩ => identity3dCrossingVec ds
  | ⟨1, _⟩ => identity3dCrossingVec de
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => identity3dCrossingVec ((ds + de) / 2)
  | ⟨4, _⟩ => identityEvenVec ((ds + de) / 2)

/-- Packet-P9 certificate 1 (`Δ_σ = 51815/100000`, `Δ_ε = 1`). -/
def mixedCert1Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 73 / 100, 0]
  | ⟨1, _⟩ => ![343 / 100, 9 / 50, 1 / 100]
  | ⟨2, _⟩ => ![139 / 100, 16 / 25, -1 / 100]
  | ⟨3, _⟩ => ![61 / 25, 67 / 100, 1 / 50]
  | ⟨4, _⟩ => ![-81 / 100, -3 / 25, 0]

/-- Packet-P9 certificate 2 (`Δ_σ = 51815/100000`, `Δ_ε = 101815/100000`). -/
def mixedCert2Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 37 / 50, -1 / 50]
  | ⟨1, _⟩ => ![59 / 20, 29 / 200, 1 / 100]
  | ⟨2, _⟩ => ![32 / 25, 16 / 25, 1 / 100]
  | ⟨3, _⟩ => ![283 / 100, 129 / 200, 1 / 100]
  | ⟨4, _⟩ => ![-139 / 200, -23 / 100, 19 / 200]

/-- Exact identity value of certificate 1: `α · V_id = 53615564062303 / 10¹⁴ > 0`. -/
theorem mixedCert1Alpha_identity :
    mixedPair mixedCert1Alpha (mixedIdentityVec (51815 / 100000) 1) =
      53615564062303 / 100000000000000 := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedCert1Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

/-- Exact identity value of certificate 2: `α · V_id = 2317784724009 / 12500000000000 > 0`. -/
theorem mixedCert2Alpha_identity :
    mixedPair mixedCert2Alpha (mixedIdentityVec (51815 / 100000) (101815 / 100000)) =
      2317784724009 / 12500000000000 := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedCert2Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedCert1Alpha_identity_pos :
    0 < mixedPair mixedCert1Alpha (mixedIdentityVec (51815 / 100000) 1) := by
  rw [mixedCert1Alpha_identity]; norm_num

theorem mixedCert2Alpha_identity_pos :
    0 < mixedPair mixedCert2Alpha (mixedIdentityVec (51815 / 100000) (101815 / 100000)) := by
  rw [mixedCert2Alpha_identity]; norm_num

/-- `4 ρ(1/2) = 12 - 8√2 = 4 (√2 - 1)²`. -/
theorem four_rhoCoord_half_eq : 4 * rhoCoord (1 / 2) = 4 * (Real.sqrt 2 - 1) ^ 2 := by
  rw [rhoCoord_half_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-4 : ℝ) * hs2

/-- Exact isolated-block ratio at `Δ_ε - Δ_σ = 1/2`: `(4 ρ(1/2))^{-1/2} = (1 + √2) / 2`. -/
theorem four_rhoCoord_half_rpow_neg_half :
    (4 * rhoCoord (1 / 2)) ^ (-(1 / 2 : ℝ)) = (1 + Real.sqrt 2) / 2 := by
  have hs : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : 0 ≤ 2 * (Real.sqrt 2 - 1) := by linarith
  rw [four_rhoCoord_half_eq, show 4 * (Real.sqrt 2 - 1) ^ 2 = (2 * (Real.sqrt 2 - 1)) ^ 2 by ring,
    Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hb]
  have hne : 2 * (Real.sqrt 2 - 1) ≠ 0 := by
    have : 0 < 2 * (Real.sqrt 2 - 1) := by linarith
    exact this.ne'
  field_simp
  nlinarith [hs2, Real.sqrt_nonneg 2]

/-- `4 ρ(1/2) < 6863 / 10000`. -/
theorem four_rhoCoord_half_lt : 4 * rhoCoord (1 / 2) < 6863 / 10000 := by
  rw [rhoCoord_half_eq]
  linarith [sqrt_two_gt_14142135]

/-- `0 < 4 ρ(1/2)`. -/
theorem four_rhoCoord_half_pos : 0 < 4 * rhoCoord (1 / 2) := by
  have := rhoCoord_pos (z := (1 / 2 : ℝ)) (by norm_num)
  linarith

/-- One-sided isolated-block ratio at `Δ_ε - Δ_σ = 48185/100000`:
`(4 ρ(1/2))^{-48185/100000} ≥ 25 / 21`, via `48185/100000 ≥ 7/15` and
`(6863/10000)^7 < (21/25)^15`. -/
theorem four_rhoCoord_half_rpow_ge :
    (25 : ℝ) / 21 ≤ (4 * rhoCoord (1 / 2)) ^ (-(48185 / 100000 : ℝ)) := by
  set q := 4 * rhoCoord (1 / 2) with hq
  have hq0 : 0 < q := four_rhoCoord_half_pos
  have hq1 : q < 6863 / 10000 := four_rhoCoord_half_lt
  have hmono : q ^ (-(7 / 15 : ℝ)) ≤ q ^ (-(48185 / 100000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) (by norm_num)
  refine le_trans ?_ hmono
  -- `q^{7/15} ≤ 21/25` since `(q^{7/15})^15 = q^7 < (21/25)^15`.
  have hpow_pos : 0 < q ^ (7 / 15 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have h15 : (q ^ (7 / 15 : ℝ)) ^ (15 : ℕ) = q ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hq7 : q ^ (7 : ℕ) < ((21 : ℝ) / 25) ^ (15 : ℕ) := by
    calc q ^ (7 : ℕ) < ((6863 : ℝ) / 10000) ^ (7 : ℕ) := by gcongr
      _ < ((21 : ℝ) / 25) ^ (15 : ℕ) := by norm_num
  have hle : q ^ (7 / 15 : ℝ) ≤ 21 / 25 := by
    by_contra hcon
    push Not at hcon
    have : ((21 : ℝ) / 25) ^ (15 : ℕ) < (q ^ (7 / 15 : ℝ)) ^ (15 : ℕ) := by gcongr
    linarith
  rw [Real.rpow_neg hq0.le, le_inv_comm₀ (by norm_num) hpow_pos]
  calc q ^ (7 / 15 : ℝ) ≤ 21 / 25 := hle
    _ = (25 / 21 : ℝ)⁻¹ := by norm_num

end MixedIdentityAndIsolated

/-! ## E. Mixed-System Dual-Functional Exclusion -/

section MixedExclusion

/-- A `2 × 2` positive-semidefinite matrix gives a nonnegative quadratic form. -/
theorem quadForm_nonneg_of_psd {m11 m12 m22 : ℝ} (h11 : 0 ≤ m11) (h22 : 0 ≤ m22)
    (hdet : m12 ^ 2 ≤ m11 * m22) (x y : ℝ) :
    0 ≤ x ^ 2 * m11 + 2 * x * y * m12 + y ^ 2 * m22 := by
  rcases h11.lt_or_eq with h11p | h11z
  · have key : m11 * (x ^ 2 * m11 + 2 * x * y * m12 + y ^ 2 * m22) =
        (m11 * x + m12 * y) ^ 2 + (m11 * m22 - m12 ^ 2) * y ^ 2 := by ring
    have hR : 0 ≤ (m11 * x + m12 * y) ^ 2 + (m11 * m22 - m12 ^ 2) * y ^ 2 := by
      have : 0 ≤ m11 * m22 - m12 ^ 2 := by linarith
      positivity
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg h11p hneg
    linarith
  · subst h11z
    have hm12 : m12 = 0 := by nlinarith [sq_nonneg m12]
    subst hm12
    have : 0 ≤ y ^ 2 * m22 := mul_nonneg (sq_nonneg y) h22
    linarith

/-- Interchange of a summable `tsum` with the finite double sum over `Fin 5 × Fin 3`. -/
theorem tsum_mixed_swap {ι : Type*} (g : Fin 5 → Fin 3 → ι → ℝ)
    (hg : ∀ e j, Summable (g e j)) :
    ∑' i, ∑ e : Fin 5, ∑ j : Fin 3, g e j i = ∑ e : Fin 5, ∑ j : Fin 3, ∑' i, g e j i := by
  rw [Summable.tsum_finsetSum fun e _ => summable_sum fun j _ => hg e j]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact Summable.tsum_finsetSum fun j _ => hg e j

/-- **Mixed-system exclusion principle.** Suppose a fifteen-component crossing system
`V_id + W + ∑' i, U i + ∑' k, p k • V k = 0` holds componentwise (with summable families),
where `W` is the isolated contribution, `U i` the contribution of a `ℤ₂`-even operator, and
`p k ≥ 0` the weight of a `ℤ₂`-odd operator. A dual functional `α` with `α · V_id > 0`,
`α · W ≥ 0`, `α · U i ≥ 0` and `α · V k ≥ 0` is a contradiction. -/
theorem mixed_bootstrap_exclusion {ι κ : Type*}
    (Vid W : MixedVec) (U : ι → MixedVec) (p : κ → ℝ) (V : κ → MixedVec) (α : MixedVec)
    (hp : ∀ k, 0 ≤ p k)
    (hsummU : ∀ e j, Summable (fun i => U i e j))
    (hsummV : ∀ e j, Summable (fun k => p k * V k e j))
    (hcross : ∀ e j, Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j = 0)
    (hid : 0 < mixedPair α Vid) (hW : 0 ≤ mixedPair α W)
    (hU : ∀ i, 0 ≤ mixedPair α (U i)) (hV : ∀ k, 0 ≤ mixedPair α (V k)) : False := by
  have hsU : ∀ e j, Summable (fun i => α e j * U i e j) := fun e j => (hsummU e j).mul_left _
  have hsV : ∀ e j, Summable (fun k => α e j * (p k * V k e j)) :=
    fun e j => (hsummV e j).mul_left _
  have hU' : (∑ e : Fin 5, ∑ j : Fin 3, α e j * ∑' i, U i e j) = ∑' i, mixedPair α (U i) := by
    simp_rw [← tsum_mul_left]
    rw [← tsum_mixed_swap (fun e j i => α e j * U i e j) hsU]
    rfl
  have hV' : (∑ e : Fin 5, ∑ j : Fin 3, α e j * ∑' k, p k * V k e j) =
      ∑' k, p k * mixedPair α (V k) := by
    simp_rw [← tsum_mul_left]
    rw [← tsum_mixed_swap (fun e j k => α e j * (p k * V k e j)) hsV]
    congr 1; ext k
    simp only [mixedPair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hzero : (∑ e : Fin 5, ∑ j : Fin 3,
      α e j * (Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j)) = 0 := by
    simp [hcross]
  have hsplit : (∑ e : Fin 5, ∑ j : Fin 3,
      α e j * (Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j)) =
      mixedPair α Vid + mixedPair α W + (∑ e : Fin 5, ∑ j : Fin 3, α e j * ∑' i, U i e j) +
        (∑ e : Fin 5, ∑ j : Fin 3, α e j * ∑' k, p k * V k e j) := by
    simp only [mixedPair, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hU', hV'] at hzero
  have hUn : 0 ≤ ∑' i, mixedPair α (U i) := tsum_nonneg hU
  have hVn : 0 ≤ ∑' k, p k * mixedPair α (V k) := tsum_nonneg fun k => mul_nonneg (hp k) (hV k)
  linarith

end MixedExclusion

/-! ## F. Block Data, Radial-Series Reductions, and the Mixed Crossing Solution -/

section MixedBlocks

/-- Radial term of a `ℤ₂`-odd operator `O ∈ σ × ε`: the crossing vector of `ρ(1/2 + x)^p` in the
five equations, where `s = (-1)^{ℓ + k}` combines the `(-1)^ℓ` of `⟨σεσε⟩` with the alternating
sign of the `k`-th radial coefficient of `g^{pm}`. Equations 1, 2 get nothing, equation 3 gets
`s · F_-[g^{pm}]`, equation 4 gets `F_-[G^{RP}]` and equation 5 gets `-F_+[G^{RP}]`. -/
def oddTermVec (ds de C s p : ℝ) : MixedVec
  | ⟨0, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun _ => 0
  | ⟨2, _⟩ => fun j => s * pmOddBasis ((ds + de) / 2) C (de - ds) p j
  | ⟨3, _⟩ => rpOddBasis ((ds + de) / 2) C (de - ds) p
  | ⟨4, _⟩ => fun j => -rpEvenBasis ((ds + de) / 2) C (de - ds) p j

/-- Radial term of a `ℤ₂`-even operator `O ∈ σ × σ, ε × ε` with OPE coefficients
`x = λ_{σσO}`, `y = λ_{εεO}`: `x² F_-^{Δ_σ}`, `y² F_-^{Δ_ε}`, nothing in `⟨σεσε⟩`, and
`x y F_∓^{Σ}` in the two `⟨σσεε⟩` equations. -/
def evenTermVec (ds de C p x y : ℝ) : MixedVec
  | ⟨0, _⟩ => fun j => x ^ 2 * radialBasisVec3D ds C p j
  | ⟨1, _⟩ => fun j => y ^ 2 * radialBasisVec3D de C p j
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => fun j => x * y * radialBasisVec3D ((ds + de) / 2) C p j
  | ⟨4, _⟩ => fun j => x * y * eqEvenBasis ((ds + de) / 2) C p j

/-- Unitary `ℤ₂`-odd block of an operator `O ∈ σ × ε` of dimension `Δ` and spin `ℓ` (any parity),
through its reflection-positive radial expansion `G^{RP}(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + k}`
(so `g^{pm}(x, 0) = ∑ (-1)^k c_k ρ^{Δ + k}`).

The fields `hc02 : c 0 ≤ c 2` and `hc13 : c 1 ≤ c 3` are not consequences of the Casimir
recursion proved here: they were checked numerically on blocks for `ℓ ≤ 24` (minimum ratios
`1.27` and `1.30`). For `ℓ = 0`, `hc02` follows from `hc2_scalar` and `one_le_rpB2Scalar`. -/
structure MixedOddBlockData (ds de Δ : ℝ) (ℓ : ℕ) where
  /-- Radial coefficients `c_k` of `G^{RP}`. -/
  c : ℕ → ℝ
  /-- Unitarity: `Δ > 1/2` for scalars, `Δ > ℓ + 1` for spinning operators (`Δ_σ ≠ Δ_ε`). -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ)
  /-- Positive leading coefficient. -/
  hc0_pos : 0 < c 0
  /-- Reflection positivity of every radial coefficient. -/
  hc_nonneg : ∀ k, 0 ≤ c k
  /-- Pairing inequality for the even-`k` coefficients. -/
  hc02 : c 0 ≤ c 2
  /-- Pairing inequality for the odd-`k` coefficients. -/
  hc13 : c 1 ≤ c 3
  /-- Exact scalar first coefficient `c₁ = (2 δ² / Δ) c₀`. -/
  hc1_scalar : ℓ = 0 → c 1 = rpB1 Δ 0 (de - ds) * c 0
  /-- Exact scalar second coefficient `c₂ = b₂^{RP}(Δ, 0; δ) c₀`. -/
  hc2_scalar : ℓ = 0 → c 2 = rpB2Scalar Δ (de - ds) * c 0
  /-- Summability of the termwise crossing series. -/
  hsumm : ∀ e j, Summable (fun k : ℕ => c k * radialPow (Δ + k) 0 *
    oddTermVec ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j)

/-- The fifteen-component crossing vector of a `ℤ₂`-odd block (without its `λ²` weight). -/
def MixedOddBlockData.vec {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData ds de Δ ℓ) : MixedVec :=
  fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + k) 0 *
    oddTermVec ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j

/-- Unitary `ℤ₂`-even block (`σ × σ` and `ε × ε`), radial expansion
`g(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + 2k}` with the exact Casimir ratio `c₁ = b₂(Δ, ℓ) c₀`. -/
structure MixedEvenBlockData (ds de Δ : ℝ) (ℓ : ℕ) where
  /-- Radial coefficients. -/
  c : ℕ → ℝ
  /-- Unitarity: scalars `Δ > 1/2`, even spins `ℓ ≥ 2` with `Δ ≥ ℓ + 1`. -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)
  /-- Positive leading coefficient. -/
  hc0_pos : 0 < c 0
  /-- Exact Casimir recursion `c₁ = b₂(Δ, ℓ) c₀`. -/
  hc1_eq : c 1 = casimir3d_b2 Δ ℓ * c 0
  /-- Positivity of the higher coefficients. -/
  hck_nonneg : ∀ k, 2 ≤ k → 0 ≤ c k
  /-- Summability of the termwise crossing series, for all OPE coefficients. -/
  hsumm : ∀ x y : ℝ, ∀ e j, Summable (fun k : ℕ => c k * radialPow (Δ + 2 * k) 0 *
    evenTermVec ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y e j)

/-- Crossing vector of a `ℤ₂`-even block with OPE coefficients `(x, y) = (λ_{σσO}, λ_{εεO})`. -/
def MixedEvenBlockData.vec {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData ds de Δ ℓ)
    (x y : ℝ) : MixedVec :=
  fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + 2 * k) 0 *
    evenTermVec ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y e j

/-- Pairing with a functional commutes with a summable radial series of mixed vectors. -/
theorem mixedPair_tsum (α : MixedVec) (w : ℕ → ℝ) (T : ℕ → MixedVec)
    (h : ∀ e j, Summable (fun k => w k * T k e j)) :
    Summable (fun k => w k * mixedPair α (T k)) ∧
    mixedPair α (fun e j => ∑' k, w k * T k e j) = ∑' k, w k * mixedPair α (T k) := by
  have hs : ∀ e j, Summable (fun k => α e j * (w k * T k e j)) := fun e j => (h e j).mul_left _
  have heq : ∀ k, w k * mixedPair α (T k) = ∑ e : Fin 5, ∑ j : Fin 3, α e j * (w k * T k e j) := by
    intro k; simp only [mixedPair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    exact summable_sum fun e _ => summable_sum fun j _ => hs e j
  · simp_rw [heq]
    rw [tsum_mixed_swap (fun e j k => α e j * (w k * T k e j)) hs]
    simp only [mixedPair, tsum_mul_left]

/-- `ρ(1/2)^{q + 2} = ρ(1/2)^q · ρ(1/2)²` in the shifted radial power. -/
theorem radialPow_add_two_zero (q : ℝ) :
    radialPow (q + 2) 0 = radialPow q 0 * rhoCoord (1 / 2) ^ 2 := by
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  unfold radialPow
  rw [add_zero, Real.rpow_add hrho_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

theorem radialPow_zero_pos (q : ℝ) : 0 < radialPow q 0 := by
  unfold radialPow; rw [add_zero]; exact Real.rpow_pos_of_pos (rhoCoord_pos (by norm_num)) q

/-- Radial-term functional `Ψ_s(p) = α · oddTermVec`. -/
def oddPsi (α : MixedVec) (ds de C s p : ℝ) : ℝ := mixedPair α (oddTermVec ds de C s p)

/-- Radial-term quadratic form `E(p; x, y) = α · evenTermVec`. -/
def evenQuad (α : MixedVec) (ds de C p x y : ℝ) : ℝ := mixedPair α (evenTermVec ds de C p x y)

/-- **Odd-block positivity criterion.** If `Ψ_-(Δ + t) ≥ 0` and `Ψ_+(Δ + 2 + t) ≥ 0` for all
`t ≥ 0`, and the lowest `Ψ_+` term pairs nonnegatively with the next one of the same parity
(`k = 0, 2` for even `ℓ`, `k = 1, 3` for odd `ℓ`), then `α · B.vec ≥ 0`. For odd `ℓ` the factor
`c₁ ≥ 0` is taken out whole, so no pole of `c₁ / c₀` at `Δ = ℓ + 1` enters. -/
theorem MixedOddBlockData.pair_nonneg {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData ds de Δ ℓ)
    (α : MixedVec)
    (hminus : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi α ds de (casimir3d Δ ℓ) (-1) (Δ + t))
    (hplus : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi α ds de (casimir3d Δ ℓ) 1 (Δ + 2 + t))
    (hpairE : Even ℓ → 0 ≤ oddPsi α ds de (casimir3d Δ ℓ) 1 Δ +
      rhoCoord (1 / 2) ^ 2 * oddPsi α ds de (casimir3d Δ ℓ) 1 (Δ + 2))
    (hpairO : ¬ Even ℓ → 0 ≤ oddPsi α ds de (casimir3d Δ ℓ) 1 (Δ + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi α ds de (casimir3d Δ ℓ) 1 (Δ + 3)) :
    0 ≤ mixedPair α B.vec := by
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.c k * radialPow (Δ + k) 0 *
    oddPsi α ds de C ((-1) ^ (ℓ + k)) (Δ + k) with hf
  obtain ⟨hsf, heq⟩ := mixedPair_tsum α (fun k => B.c k * radialPow (Δ + k) 0)
    (fun k => oddTermVec ds de C ((-1) ^ (ℓ + k)) (Δ + k)) B.hsumm
  have hvec : mixedPair α B.vec = ∑' k, f k := heq
  rw [hvec]
  have hsplit := (show Summable f from hsf).sum_add_tsum_nat_add 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  -- every term with the `-1` sign, and every `+1` term at `k ≥ 2`, is nonnegative
  have hterm : ∀ k : ℕ, ((-1 : ℝ) ^ (ℓ + k) = -1 ∨ 2 ≤ k) → 0 ≤ f k := by
    intro k hk
    have hr := radialPow_zero_pos (Δ + k)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rcases neg_one_pow_eq_or ℝ (ℓ + k) with hs | hs
    · rcases hk with hk | hk
      · rw [hs] at hk; norm_num at hk
      · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have := hplus (k - 2) (by linarith)
        rw [show Δ + 2 + ((k : ℝ) - 2) = Δ + k by ring] at this
        simp only [hf, hs]
        exact mul_nonneg (mul_nonneg (B.hc_nonneg k) hr.le) this
    · simp only [hf, hs]
      exact mul_nonneg (mul_nonneg (B.hc_nonneg k) hr.le) (hminus k hk0)
  have htail : 0 ≤ ∑' k, f (k + 4) :=
    tsum_nonneg fun k => hterm (k + 4) (Or.inr (by omega))
  have hr2 : ∀ q : ℝ, radialPow (q + 2) 0 = radialPow q 0 * rhoCoord (1 / 2) ^ 2 :=
    radialPow_add_two_zero
  rcases Nat.even_or_odd ℓ with hℓ | hℓ
  · have hs0 : (-1 : ℝ) ^ ℓ = 1 := hℓ.neg_one_pow
    have hs2 : (-1 : ℝ) ^ (ℓ + 2) = 1 := (hℓ.add (by decide : Even 2)).neg_one_pow
    have hs1 : (-1 : ℝ) ^ (ℓ + 1) = -1 := (hℓ.add_odd odd_one).neg_one_pow
    have hs3 : (-1 : ℝ) ^ (ℓ + 3) = -1 := (hℓ.add_odd (by decide : Odd 3)).neg_one_pow
    have h1 := hterm 1 (Or.inl hs1)
    have h3 := hterm 3 (Or.inl hs3)
    have hpair := hpairE hℓ
    have h02 : 0 ≤ f 0 + f 2 := by
      simp only [hf, add_zero, hs0, hs2, Nat.cast_zero, Nat.cast_ofNat]
      rw [hr2 Δ]
      have hr := radialPow_zero_pos Δ
      have hp2 : 0 ≤ oddPsi α ds de C 1 (Δ + 2) := by simpa using hplus 0 le_rfl
      have e1 : 0 ≤ B.c 0 * radialPow Δ 0 * (oddPsi α ds de C 1 Δ +
          rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C 1 (Δ + 2)) :=
        mul_nonneg (mul_nonneg B.hc0_pos.le hr.le) hpair
      have e2 : 0 ≤ (B.c 2 - B.c 0) * (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
          oddPsi α ds de C 1 (Δ + 2) :=
        mul_nonneg (mul_nonneg (by linarith [B.hc02]) (mul_nonneg hr.le (sq_nonneg _))) hp2
      nlinarith [e1, e2]
    linarith
  · have hne : ¬ Even ℓ := Nat.not_even_iff_odd.mpr hℓ
    have hs0 : (-1 : ℝ) ^ ℓ = -1 := hℓ.neg_one_pow
    have hs2 : (-1 : ℝ) ^ (ℓ + 2) = -1 := (hℓ.add_even (by decide : Even 2)).neg_one_pow
    have hs1 : (-1 : ℝ) ^ (ℓ + 1) = 1 := (hℓ.add_odd odd_one).neg_one_pow
    have hs3 : (-1 : ℝ) ^ (ℓ + 3) = 1 := (hℓ.add_odd (by decide : Odd 3)).neg_one_pow
    have h0 := hterm 0 (Or.inl (by simpa using hs0))
    have h2 := hterm 2 (Or.inl hs2)
    have hpair := hpairO hne
    have h13 : 0 ≤ f 1 + f 3 := by
      simp only [hf, hs1, hs3, Nat.cast_one, Nat.cast_ofNat]
      rw [show Δ + 3 = (Δ + 1) + 2 by ring, hr2 (Δ + 1)]
      have hr := radialPow_zero_pos (Δ + 1)
      have hp3 : 0 ≤ oddPsi α ds de C 1 (Δ + 1 + 2) := by
        have := hplus 1 zero_le_one
        rwa [show Δ + 2 + 1 = Δ + 1 + 2 by ring] at this
      rw [show Δ + 1 + 2 = Δ + 3 by ring] at hp3 ⊢
      have e1 : 0 ≤ B.c 1 * radialPow (Δ + 1) 0 * (oddPsi α ds de C 1 (Δ + 1) +
          rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C 1 (Δ + 3)) :=
        mul_nonneg (mul_nonneg (B.hc_nonneg 1) hr.le) hpair
      have e2 : 0 ≤ (B.c 3 - B.c 1) * (radialPow (Δ + 1) 0 * rhoCoord (1 / 2) ^ 2) *
          oddPsi α ds de C 1 (Δ + 3) :=
        mul_nonneg (mul_nonneg (by linarith [B.hc13]) (mul_nonneg hr.le (sq_nonneg _))) hp3
      nlinarith [e1, e2]
    linarith

/-- **Even-block positivity criterion.** If `b_lo ≤ b₂(Δ, ℓ)`, the paired form
`E(Δ) + b_lo ρ(1/2)² E(Δ + 2)` and every `E(Δ + 2 + t)` are nonnegative quadratic forms, then
`α · B.vec x y ≥ 0` for all OPE coefficients `x, y`. -/
theorem MixedEvenBlockData.pair_nonneg {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData ds de Δ ℓ)
    (α : MixedVec) {b_lo : ℝ} (hb : b_lo ≤ casimir3d_b2 Δ ℓ)
    (hpair : ∀ x y : ℝ, 0 ≤ evenQuad α ds de (casimir3d Δ ℓ) Δ x y +
      b_lo * rhoCoord (1 / 2) ^ 2 * evenQuad α ds de (casimir3d Δ ℓ) (Δ + 2) x y)
    (htail : ∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ, 0 ≤ evenQuad α ds de (casimir3d Δ ℓ) (Δ + 2 + t) x y)
    (x y : ℝ) : 0 ≤ mixedPair α (B.vec x y) := by
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.c k * radialPow (Δ + 2 * k) 0 *
    evenQuad α ds de C (Δ + 2 * k) x y with hf
  obtain ⟨hsf, heq⟩ := mixedPair_tsum α (fun k => B.c k * radialPow (Δ + 2 * k) 0)
    (fun k => evenTermVec ds de C (Δ + 2 * k) x y) (B.hsumm x y)
  have hvec : mixedPair α (B.vec x y) = ∑' k, f k := heq
  rw [hvec]
  have hsplit := (show Summable f from hsf).sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  have htail_nn : 0 ≤ ∑' k, f (k + 2) := by
    refine tsum_nonneg fun k => ?_
    have hr := radialPow_zero_pos (Δ + 2 * ((k + 2 : ℕ) : ℝ))
    have := htail (2 * (k : ℝ) + 2) (by positivity) x y
    rw [show Δ + 2 + (2 * (k : ℝ) + 2) = Δ + 2 * ((k + 2 : ℕ) : ℝ) by push_cast; ring] at this
    exact mul_nonneg (mul_nonneg (B.hck_nonneg (k + 2) (by omega)) hr.le) this
  have h01 : 0 ≤ f 0 + f 1 := by
    simp only [hf, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, B.hc1_eq]
    rw [radialPow_add_two_zero Δ]
    have hr := radialPow_zero_pos Δ
    have hp2 : 0 ≤ evenQuad α ds de C (Δ + 2) x y := by simpa using htail 0 le_rfl x y
    have e1 : 0 ≤ B.c 0 * radialPow Δ 0 * (evenQuad α ds de C Δ x y +
        b_lo * rhoCoord (1 / 2) ^ 2 * evenQuad α ds de C (Δ + 2) x y) :=
      mul_nonneg (mul_nonneg B.hc0_pos.le hr.le) (hpair x y)
    have e2 : 0 ≤ (casimir3d_b2 Δ ℓ - b_lo) * B.c 0 * (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        evenQuad α ds de C (Δ + 2) x y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) B.hc0_pos.le)
        (mul_nonneg hr.le (sq_nonneg _))) hp2
    nlinarith [e1, e2]
  linarith

end MixedBlocks

/-! ## G. Mixed Crossing Solutions and the General Exclusion Theorem -/

section MixedSolution

/-- A unitary 3D `σ`/`ε` mixed-correlator crossing solution at `(Δ_σ, Δ_ε) = (ds, de)` with gaps
`Δ_{σ'} ≥ 3`, `Δ_{ε'} ≥ 3`: isolated `ε` (in `σ × σ`, `ε × ε`) and `σ` (in `σ × ε`) with the
canonical normalizations `c₀ = 4^{Δ}`, a continuum of `ℤ₂`-even operators with real OPE
coefficients `(λ_{σσO}, λ_{εεO})`, a continuum of `ℤ₂`-odd operators with weights
`λ_{σεO}² ≥ 0`, and the fifteen crossing equations. -/
structure MixedCorrelator3DSolution (ds de : ℝ) where
  /-- Index type of the `ℤ₂`-even continuum. -/
  ιE : Type*
  /-- Index type of the `ℤ₂`-odd continuum. -/
  ιO : Type*
  /-- `ℤ₂`-even dimensions, spins, blocks and OPE coefficients. -/
  ΔE : ιE → ℝ
  ℓE : ιE → ℕ
  blockE : ∀ i, MixedEvenBlockData ds de (ΔE i) (ℓE i)
  lamSS : ιE → ℝ
  lamEE : ιE → ℝ
  /-- `ℤ₂`-even scalar gap `Δ_{ε'} ≥ 3`. -/
  gapE : ∀ i, ℓE i = 0 → 3 ≤ ΔE i
  /-- `ℤ₂`-odd dimensions, spins, blocks and squared OPE coefficients. -/
  ΔO : ιO → ℝ
  ℓO : ιO → ℕ
  blockO : ∀ k, MixedOddBlockData ds de (ΔO k) (ℓO k)
  pO : ιO → ℝ
  hpO : ∀ k, 0 ≤ pO k
  /-- `ℤ₂`-odd scalar gap `Δ_{σ'} ≥ 3`. -/
  gapO : ∀ k, ℓO k = 0 → 3 ≤ ΔO k
  /-- Isolated `ε` (scalar of dimension `Δ_ε`) and its OPE coefficients. -/
  epsBlock : MixedEvenBlockData ds de de 0
  heps_norm : epsBlock.c 0 = (4 : ℝ) ^ de
  lamSSE : ℝ
  lamEEE : ℝ
  /-- Isolated `σ` in `σ × ε` (scalar of dimension `Δ_σ`), with `λ_{σεσ} = λ_{σσε}`. -/
  sigBlock : MixedOddBlockData ds de ds 0
  hsig_norm : sigBlock.c 0 = (4 : ℝ) ^ ds
  /-- Summability of the operator sums. -/
  hsummE : ∀ e j, Summable (fun i => (blockE i).vec (lamSS i) (lamEE i) e j)
  hsummO : ∀ e j, Summable (fun k => pO k * (blockO k).vec e j)
  /-- The fifteen crossing equations. -/
  hcross : ∀ e j, mixedIdentityVec ds de e j +
      (epsBlock.vec lamSSE lamEEE e j + lamSSE ^ 2 * sigBlock.vec e j) +
      ∑' i, (blockE i).vec (lamSS i) (lamEE i) e j + ∑' k, pO k * (blockO k).vec e j = 0

/-- **General mixed exclusion.** A functional that is positive on the identity, nonnegative on
the isolated `σ`, `ε` contribution for every value of their OPE coefficients, and nonnegative on
every continuum block, rules the solution out. -/
theorem MixedCorrelator3DSolution.exclusion {ds de : ℝ} (S : MixedCorrelator3DSolution ds de)
    (α : MixedVec) (hid : 0 < mixedPair α (mixedIdentityVec ds de))
    (hiso : ∀ x y : ℝ, 0 ≤ mixedPair α (S.epsBlock.vec x y) + x ^ 2 * mixedPair α S.sigBlock.vec)
    (hE : ∀ i, ∀ x y : ℝ, 0 ≤ mixedPair α ((S.blockE i).vec x y))
    (hO : ∀ k, 0 ≤ mixedPair α (S.blockO k).vec) : False := by
  refine mixed_bootstrap_exclusion (mixedIdentityVec ds de)
    (fun e j => S.epsBlock.vec S.lamSSE S.lamEEE e j + S.lamSSE ^ 2 * S.sigBlock.vec e j)
    (fun i => (S.blockE i).vec (S.lamSS i) (S.lamEE i)) S.pO (fun k => (S.blockO k).vec) α
    S.hpO S.hsummE S.hsummO S.hcross hid ?_ (fun i => hE i _ _) hO
  have hlin : mixedPair α (fun e j => S.epsBlock.vec S.lamSSE S.lamEEE e j +
      S.lamSSE ^ 2 * S.sigBlock.vec e j) =
      mixedPair α (S.epsBlock.vec S.lamSSE S.lamEEE) +
        S.lamSSE ^ 2 * mixedPair α S.sigBlock.vec := by
    simp only [mixedPair, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hlin]
  exact hiso _ _

end MixedSolution

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
