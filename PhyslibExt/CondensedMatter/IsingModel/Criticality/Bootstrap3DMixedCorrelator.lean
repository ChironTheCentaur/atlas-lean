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
8. **Section H (`MixedContinuum`):** twelve-digit `√2` bounds and the `ℚ(√2)` lower-bound
   principle, the affine dependence of every radial term on the Casimir `C`, and the reduction of
   positivity on all unitary blocks above the gaps to five odd and three even one-parameter
   families (`mixedOdd_nonneg_of_families`, `mixedEven_nonneg_of_families`).
9. **Section I (`MixedCert1Continuum`):** the 21 family conditions for the first packet
   functional, and `mixedCert1_odd_nonneg`, `mixedCert1_even_nonneg`.
10. **Section J (`MixedCert2Continuum`):** the same for the second packet functional,
   `mixedCert2_odd_nonneg`, `mixedCert2_even_nonneg`.
11. **Section K (`MixedIsolated`):** the isolated-operator criterion `mixed_isolated_nonneg`
   (exact `c₁` for `ε`, exact `c₁`, `c₂` for `σ`, normalization ratio `(4 ρ(1/2))^{Δ_σ - Δ_ε}`).
12. **Section L:** the exclusions `mixedCert1_excludes` (`(0.51815, 1)`, with the one-sided ratio
   `≥ 25/21`) and `mixedCert2_excludes` (`(0.51815, 1.01815)`, with the exact ratio
   `(1 + √2) / 2`).
13. **Section M (`MixedCombined`):** `MixedCorrelator3DSolution.ising_combined`: `Δ_ε < 42/25`,
   `ν < 25/33` (from the `⟨σσσσ⟩` equation alone), `Δ_ε ≠ 1`, `Δ_ε ≠ 1.01815`.

## Scope note

The Casimir relations here are derived from the diagonal Casimir equations stated as
hypotheses. Nothing here derives conformal invariance or the scaling limit of the lattice
`ℤ³` Ising model. The odd-block pairing inequalities `c₀ ≤ c₂`, `c₁ ≤ c₃` are hypotheses
(checked numerically, see `MixedOddBlockData`). Both exclusions and the combined corollary are
conditional on these block-data hypotheses.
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

/-! ## H. Continuum Positivity: Exact `ℚ(√2)` Bounds and Affine Reduction in the Casimir -/

section MixedContinuum

/-- Certified twelve-digit lower bound `141421356237 / 10¹¹ < √2`. -/
theorem sqrt_two_gt_141421356237 : (141421356237 : ℝ) / 100000000000 < √2 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Certified twelve-digit upper bound `√2 < 141421356238 / 10¹¹`. -/
theorem sqrt_two_lt_141421356238 : √2 < (141421356238 : ℝ) / 100000000000 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- `ℚ(√2)` lower-bound principle: `A + √2 (B⁺ - B⁻) ≥ A + q_lo B⁺ - q_hi B⁻` for `B^± ≥ 0`, with
the twelve-digit bounds `q_lo < √2 < q_hi`. -/
theorem sqrt2_lower_bound {A Bp Bm L : ℝ} (hBp : 0 ≤ Bp) (hBm : 0 ≤ Bm)
    (hL : L = A + 141421356237 / 100000000000 * Bp - 141421356238 / 100000000000 * Bm)
    (hLn : 0 ≤ L) : 0 ≤ A + √2 * (Bp - Bm) := by
  have h1 := mul_nonneg (sub_nonneg.mpr sqrt_two_gt_141421356237.le) hBp
  have h2 := mul_nonneg (sub_nonneg.mpr sqrt_two_lt_141421356238.le) hBm
  nlinarith

/-- An affine function of `C` that is nonnegative at both ends of `[a, b]` is nonnegative on it. -/
theorem nonneg_of_affine {f : ℝ → ℝ} (hf : ∀ C, f C = f 0 + C * (f 1 - f 0)) {a b C : ℝ}
    (ha : a ≤ C) (hb : C ≤ b) (hfa : 0 ≤ f a) (hfb : 0 ≤ f b) : 0 ≤ f C := by
  rw [hf] at hfa hfb ⊢
  rcases le_total 0 (f 1 - f 0) with hv | hv
  · nlinarith [mul_le_mul_of_nonneg_right ha hv]
  · nlinarith [mul_le_mul_of_nonpos_right hb hv]

/-- The odd radial-term functional is affine in the Casimir eigenvalue `C`. -/
theorem oddPsi_affine (α : MixedVec) (ds de s p C : ℝ) :
    oddPsi α ds de C s p =
      oddPsi α ds de 0 s p + C * (oddPsi α ds de 1 s p - oddPsi α ds de 0 s p) := by
  simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three, pmOddBasis,
    rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02, pmTransverse12,
    rpTransverse02, rpTransverse12]
  ring

/-- The even radial-term quadratic form is affine in the Casimir eigenvalue `C`. -/
theorem evenQuad_affine (α : MixedVec) (ds de p x y C : ℝ) :
    evenQuad α ds de C p x y =
      evenQuad α ds de 0 p x y + C * (evenQuad α ds de 1 p x y - evenQuad α ds de 0 p x y) := by
  simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
    eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02]
  ring

/-- Radial conditions for a `ℤ₂`-odd block at Casimir `C` and dimension `D`: every `Ψ₋(D + t)`
and `Ψ₊(D + 2 + t)` is nonnegative, and `Ψ₊(D + q) + ρ(1/2)² Ψ₊(D + q + 2) ≥ 0` (`q = 0` for even
spin, `q = 1` for odd spin). -/
def MixedOddRadialCond (α : MixedVec) (ds de C D q : ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi α ds de C (-1) (D + t)) ∧
  (∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi α ds de C 1 (D + 2 + t)) ∧
  0 ≤ oddPsi α ds de C 1 (D + q) + rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C 1 (D + q + 2)

/-- Radial conditions for a `ℤ₂`-even block at Casimir `C`, dimension `D` and Casimir-ratio
lower bound `b`: the paired form `E(D) + b ρ(1/2)² E(D + 2)` and every `E(D + 2 + t)` are
nonnegative quadratic forms. -/
def MixedEvenRadialCond (α : MixedVec) (ds de C D b : ℝ) : Prop :=
  (∀ x y : ℝ, 0 ≤ evenQuad α ds de C D x y +
    b * rhoCoord (1 / 2) ^ 2 * evenQuad α ds de C (D + 2) x y) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ, 0 ≤ evenQuad α ds de C (D + 2 + t) x y)

theorem MixedOddRadialCond.of_endpoints {α : MixedVec} {ds de Clo Chi C D q : ℝ}
    (hlo : Clo ≤ C) (hhi : C ≤ Chi) (h1 : MixedOddRadialCond α ds de Clo D q)
    (h2 : MixedOddRadialCond α ds de Chi D q) : MixedOddRadialCond α ds de C D q := by
  have aff := oddPsi_affine α ds de
  refine ⟨fun t ht => nonneg_of_affine (f := fun C' => oddPsi α ds de C' (-1) (D + t))
      (fun C' => aff _ _ C') hlo hhi (h1.1 t ht) (h2.1 t ht),
    fun t ht => nonneg_of_affine (f := fun C' => oddPsi α ds de C' 1 (D + 2 + t))
      (fun C' => aff _ _ C') hlo hhi (h1.2.1 t ht) (h2.2.1 t ht), ?_⟩
  refine nonneg_of_affine (f := fun C' => oddPsi α ds de C' 1 (D + q) +
    rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C' 1 (D + q + 2)) (fun C' => ?_) hlo hhi h1.2.2 h2.2.2
  rw [aff 1 (D + q) C', aff 1 (D + q + 2) C']
  ring

theorem MixedEvenRadialCond.of_endpoints {α : MixedVec} {ds de Clo Chi C D b : ℝ}
    (hlo : Clo ≤ C) (hhi : C ≤ Chi) (h1 : MixedEvenRadialCond α ds de Clo D b)
    (h2 : MixedEvenRadialCond α ds de Chi D b) : MixedEvenRadialCond α ds de C D b := by
  have aff := evenQuad_affine α ds de
  refine ⟨fun x y => ?_, fun t ht x y => nonneg_of_affine
    (f := fun C' => evenQuad α ds de C' (D + 2 + t) x y) (fun C' => aff _ _ _ C') hlo hhi
    (h1.2 t ht x y) (h2.2 t ht x y)⟩
  refine nonneg_of_affine (f := fun C' => evenQuad α ds de C' D x y +
    b * rhoCoord (1 / 2) ^ 2 * evenQuad α ds de C' (D + 2) x y) (fun C' => ?_) hlo hhi
    (h1.1 x y) (h2.1 x y)
  rw [aff D x y C', aff (D + 2) x y C']
  ring

/-- Radial conditions with the parity-matched pairing offset give `α · B.vec ≥ 0`. -/
theorem MixedOddBlockData.pair_nonneg_of_radial {ds de Δ q : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockData ds de Δ ℓ) (α : MixedVec) (hq : (Even ℓ → q = 0) ∧ (¬ Even ℓ → q = 1))
    (h : MixedOddRadialCond α ds de (casimir3d Δ ℓ) Δ q) : 0 ≤ mixedPair α B.vec := by
  obtain ⟨hm, hp, hpair⟩ := h
  refine B.pair_nonneg α hm hp (fun he => ?_) (fun ho => ?_)
  · rw [hq.1 he, add_zero] at hpair; exact hpair
  · rw [hq.2 ho, show Δ + 1 + 2 = Δ + 3 by ring] at hpair; exact hpair

/-- **Odd continuum reduction.** Radial conditions on five one-parameter families (scalars at the
gap `Δ = 3 + x`, even spins `Δ = 3 + x` at the two Casimir endpoints, odd spins `Δ = 2 + x` at the
two Casimir endpoints) give `α · B.vec ≥ 0` for every unitary `ℤ₂`-odd block above the gap. -/
theorem mixedOdd_nonneg_of_families (α : MixedVec) (ds de : ℝ)
    (hS : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCond α ds de ((3 + x) * x) (3 + x) 0)
    (hElo : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCond α ds de (6 + 3 * x + x ^ 2) (3 + x) 0)
    (hEhi : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCond α ds de (6 + 8 * x + 2 * x ^ 2) (3 + x) 0)
    (hOlo : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCond α ds de (x + x ^ 2) (2 + x) 1)
    (hOhi : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCond α ds de (4 * x + 2 * x ^ 2) (2 + x) 1)
    {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ) :
    0 ≤ mixedPair α B.vec := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  rcases Nat.even_or_odd ℓ with hℓ | hℓ
  · refine B.pair_nonneg_of_radial α ⟨fun _ => rfl, fun h => absurd hℓ h⟩ ?_
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · subst h0
      have hΔ := hgap rfl
      obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 3 + x := ⟨Δ - 3, by linarith, by ring⟩
      have hC : casimir3d (3 + x) 0 = (3 + x) * x := by unfold casimir3d; push_cast; ring
      rw [hC]; exact hS x hx
    · have hl2 : (2 : ℝ) ≤ ℓ := by
        obtain ⟨m, hm⟩ := hℓ
        have : 2 ≤ ℓ := by omega
        exact_mod_cast this
      have hΔ : (ℓ : ℝ) + 1 < Δ := by
        rcases B.hunit with ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · exact h
      obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 3 + x := ⟨Δ - 3, by linarith, by ring⟩
      have hC : casimir3d (3 + x) ℓ = (3 + x) * x + (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
        unfold casimir3d; ring
      refine MixedOddRadialCond.of_endpoints ?_ ?_ (hElo x hx) (hEhi x hx)
      · rw [hC]; nlinarith
      · rw [hC]; nlinarith
  · refine B.pair_nonneg_of_radial α ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hℓ),
      fun _ => rfl⟩ ?_
    have hl1 : (1 : ℝ) ≤ ℓ := by
      obtain ⟨m, hm⟩ := hℓ
      have : 1 ≤ ℓ := by omega
      exact_mod_cast this
    have hΔ : (ℓ : ℝ) + 1 < Δ := by
      rcases B.hunit with ⟨h, _⟩ | ⟨_, h⟩
      · subst h; norm_num at hl1
      · exact h
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 2 + x := ⟨Δ - 2, by linarith, by ring⟩
    have hC : casimir3d (2 + x) ℓ = x ^ 2 + x - 2 + (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      unfold casimir3d; ring
    refine MixedOddRadialCond.of_endpoints ?_ ?_ (hOlo x hx) (hOhi x hx)
    · rw [hC]; nlinarith
    · rw [hC]; nlinarith

/-- `b₂(Δ, 0) ≥ 6/5` above the scalar gap `Δ ≥ 3` (`3Δ² - 11Δ + 6 = (Δ - 3)(3Δ - 2) ≥ 0`). -/
theorem casimir3d_b2_scalar_ge_six_fifths {Δ : ℝ} (hΔ : 3 ≤ Δ) : 6 / 5 ≤ casimir3d_b2 Δ 0 := by
  rw [casimir3d_b2_scalar_exact (by linarith)]
  have hden : 0 < (Δ + 1) * (2 * Δ - 1) := by nlinarith
  have key : 1 / 5 ≤ (Δ - 1) ^ 2 / ((Δ + 1) * (2 * Δ - 1)) := by
    rw [le_div_iff₀ hden]; nlinarith
  linarith

/-- **Even continuum reduction.** Radial conditions on three one-parameter families (scalars at
`Δ = 3 + x` with `b = 6/5`, spins `ℓ ≥ 2` at `Δ = 3 + x` at the two Casimir endpoints with `b = 1`)
give `α · B.vec x y ≥ 0` for every unitary `ℤ₂`-even block above the gap. -/
theorem mixedEven_nonneg_of_families (α : MixedVec) (ds de : ℝ)
    (hS : ∀ x : ℝ, 0 ≤ x → MixedEvenRadialCond α ds de ((3 + x) * x) (3 + x) (6 / 5))
    (hlo : ∀ x : ℝ, 0 ≤ x → MixedEvenRadialCond α ds de (6 + 3 * x + x ^ 2) (3 + x) 1)
    (hhi : ∀ x : ℝ, 0 ≤ x → MixedEvenRadialCond α ds de (6 + 8 * x + 2 * x ^ 2) (3 + x) 1)
    {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) :
    0 ≤ mixedPair α (B.vec x y) := by
  rcases B.hunit with ⟨h0, -⟩ | ⟨hl2, -, hΔ⟩
  · subst h0
    have hΔ := hgap rfl
    have hb := casimir3d_b2_scalar_ge_six_fifths hΔ
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ Δ = 3 + u := ⟨Δ - 3, by linarith, by ring⟩
    have hC : casimir3d (3 + u) 0 = (3 + u) * u := by unfold casimir3d; push_cast; ring
    have h := hS u hu
    rw [← hC] at h
    exact B.pair_nonneg α hb h.1 h.2 x y
  · have hl2' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hl2
    have hb := casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ Δ = 3 + u := ⟨Δ - 3, by linarith, by ring⟩
    have hC : casimir3d (3 + u) ℓ = (3 + u) * u + (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      unfold casimir3d; ring
    have h : MixedEvenRadialCond α ds de (casimir3d (3 + u) ℓ) (3 + u) 1 :=
      MixedEvenRadialCond.of_endpoints (by rw [hC]; nlinarith) (by rw [hC]; nlinarith)
        (hlo u hu) (hhi u hu)
    exact B.pair_nonneg α hb h.1 h.2 x y

end MixedContinuum

/-! ## I. Certificate 1: Continuum Positivity at `(Δ_σ, Δ_ε) = (0.51815, 1)`

Each condition is an identity in `ℚ(√2)[x, t]` (checked by `ring`/`linear_combination` with
`√2² = 2`) followed by the twelve-digit `√2` bounds and a polynomial with nonnegative rational
coefficients (`positivity`). Even-sector conditions are `2 × 2` PSD statements. -/

section MixedCert1Continuum

theorem mixedCert1_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) (-1) (3 + x + t) =
      ((-1321259623619323 / 200000000000000 : ℝ) + (-1205937 / 250000 : ℝ) * x +
      (-75267 / 25000 : ℝ) * t + (-138267 / 125000 : ℝ) * x ^ 2 + (-25089 / 25000 : ℝ) * x * t +
      (-25089 / 50000 : ℝ) * t ^ 2) +
      √2 * (((92740971447 / 10000000000 : ℝ) + (95713657149 / 10000000000 : ℝ) * x +
        (74113657149 / 10000000000 : ℝ) * t + (18 / 5 : ℝ) * x ^ 2 + (126 / 25 : ℝ) * x * t +
        (54 / 25 : ℝ) * t ^ 2 + (12 / 25 : ℝ) * x ^ 3 + (24 / 25 : ℝ) * x ^ 2 * t +
        (18 / 25 : ℝ) * x * t ^ 2 + (6 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((6509255842675017364939 / 1000000000000000000000 : ℝ) +
      (8712207204414810788313 / 1000000000000000000000 : ℝ) * x +
      (7470573909695610788313 / 1000000000000000000000 : ℝ) * t +
      (996258206133 / 250000000000 : ℝ) * x ^ 2 + (7655095442931 / 1250000000000 : ℝ) * x * t +
      (3191151618399 / 1250000000000 : ℝ) * t ^ 2 + (424264068711 / 625000000000 : ℝ) * x ^ 3 +
      (424264068711 / 312500000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 1250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-628611300927133249 / 200000000000000 : ℝ) + (-313800639 / 250000 : ℝ) * x +
      (-6272991 / 5000 : ℝ) * t + (-15707659 / 125000 : ℝ) * x ^ 2 +
      (-6272991 / 25000 : ℝ) * x * t + (-6272991 / 50000 : ℝ) * t ^ 2) +
      √2 * (((5946019659279 / 2000000000 : ℝ) + (16398019659279 / 10000000000 : ℝ) * x +
        (16386019659279 / 10000000000 : ℝ) * t + (7846 / 25 : ℝ) * x ^ 2 +
        (15666 / 25 : ℝ) * x * t + (1566 / 5 : ℝ) * t ^ 2 + (524 / 25 : ℝ) * x ^ 3 +
        (1568 / 25 : ℝ) * x ^ 2 * t + (1566 / 25 : ℝ) * x * t ^ 2 + (522 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((212282863499967572573123 / 200000000000000000000 : ℝ) +
      (1063827623816224821573123 / 1000000000000000000000 : ℝ) * x +
      (1062734923541380821573123 / 1000000000000000000000 : ℝ) * t +
      (397719390517751 / 1250000000000 : ℝ) * x ^ 2 +
      (794103933404421 / 1250000000000 : ℝ) * x * t +
      (79367966933571 / 250000000000 : ℝ) * t ^ 2 + (18526197667047 / 625000000000 : ℝ) * x ^ 3 +
      (6929646455613 / 78125000000 : ℝ) * x ^ 2 * t +
      (110732921933571 / 1250000000000 : ℝ) * x * t ^ 2 +
      (36910973977857 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) 1 (3 + x + 0
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-12591989587478999241 / 100000000000000 : ℝ) + (-76808817387837 / 1250000000 : ℝ) * x +
      (-612128931 / 62500 : ℝ) * x ^ 2 + (-12576 / 25 : ℝ) * x ^ 3) +
      √2 * (((4451970552864159747 / 50000000000000 : ℝ) + (217880730293511 / 5000000000 : ℝ) * x +
        (219737977 / 31250 : ℝ) * x ^ 2 + (9432 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-17838058977837 / 500000000 : ℝ) + (-49194058977837 / 2500000000 : ℝ) *
        x +
      (-94152 / 25 : ℝ) * x ^ 2 + (-6288 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4234139286214200162792039 / 5000000000000000000000000 : ℝ) +
      (89461420881536700478107 / 500000000000000000000 : ℝ) * x +
      (469196174114712549 / 3125000000000000 : ℝ) * x ^ 2 +
      (9535779003423 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((-2046486823619323 / 200000000000000 : ℝ) + (-1205937 / 250000 : ℝ) * x +
      (-75267 / 25000 : ℝ) * t + (-138267 / 125000 : ℝ) * x ^ 2 + (-25089 / 25000 : ℝ) * x * t +
      (-25089 / 50000 : ℝ) * t ^ 2) +
      √2 * (((135940971447 / 10000000000 : ℝ) + (110113657149 / 10000000000 : ℝ) * x +
        (88513657149 / 10000000000 : ℝ) * t + (18 / 5 : ℝ) * x ^ 2 + (126 / 25 : ℝ) * x * t +
        (54 / 25 : ℝ) * t ^ 2 + (12 / 25 : ℝ) * x ^ 3 + (24 / 25 : ℝ) * x ^ 2 * t +
        (18 / 25 : ℝ) * x * t ^ 2 + (6 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8992522432113417364939 / 1000000000000000000000 : ℝ) +
      (10748674734227610788313 / 1000000000000000000000 : ℝ) * x +
      (9507041439508410788313 / 1000000000000000000000 : ℝ) * t +
      (996258206133 / 250000000000 : ℝ) * x ^ 2 + (7655095442931 / 1250000000000 : ℝ) * x * t +
      (3191151618399 / 1250000000000 : ℝ) * t ^ 2 + (424264068711 / 625000000000 : ℝ) * x ^ 3 +
      (424264068711 / 312500000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 1250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-628853043327133249 / 200000000000000 : ℝ) + (-313800639 / 250000 : ℝ) * x +
      (-6272991 / 5000 : ℝ) * t + (-15707659 / 125000 : ℝ) * x ^ 2 +
      (-6272991 / 25000 : ℝ) * x * t + (-6272991 / 50000 : ℝ) * t ^ 2) +
      √2 * (((5950819659279 / 2000000000 : ℝ) + (16402819659279 / 10000000000 : ℝ) * x +
        (16390819659279 / 10000000000 : ℝ) * t + (7846 / 25 : ℝ) * x ^ 2 +
        (15666 / 25 : ℝ) * x * t + (1566 / 5 : ℝ) * t ^ 2 + (524 / 25 : ℝ) * x ^ 3 +
        (1568 / 25 : ℝ) * x ^ 2 * t + (1566 / 25 : ℝ) * x * t ^ 2 + (522 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((212719943609905172573123 / 200000000000000000000 : ℝ) +
      (1064506446326162421573123 / 1000000000000000000000 : ℝ) * x +
      (1063413746051318421573123 / 1000000000000000000000 : ℝ) * t +
      (397719390517751 / 1250000000000 : ℝ) * x ^ 2 +
      (794103933404421 / 1250000000000 : ℝ) * x * t +
      (79367966933571 / 250000000000 : ℝ) * t ^ 2 + (18526197667047 / 625000000000 : ℝ) * x ^ 3 +
      (6929646455613 / 78125000000 : ℝ) * x ^ 2 * t +
      (110732921933571 / 1250000000000 : ℝ) * x * t ^ 2 +
      (36910973977857 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) 1 (3 +
          x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0
          + 2) =
      ((-12599925269078999241 / 100000000000000 : ℝ) + (-76823217387837 / 1250000000 : ℝ) * x +
      (-612128931 / 62500 : ℝ) * x ^ 2 + (-12576 / 25 : ℝ) * x ^ 3) +
      √2 * (((4454807780064159747 / 50000000000000 : ℝ) + (217923930293511 / 5000000000 : ℝ) * x +
        (219737977 / 31250 : ℝ) * x ^ 2 + (9432 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-17852458977837 / 500000000 : ℝ) + (-49208458977837 / 2500000000 : ℝ) *
        x +
      (-94152 / 25 : ℝ) * x ^ 2 + (-6288 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8694577862720246562792039 / 5000000000000000000000000 : ℝ) +
      (89810823470975100478107 / 500000000000000000000 : ℝ) * x +
      (469196174114712549 / 3125000000000000 : ℝ) * x ^ 2 +
      (9535779003423 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((-2046486823619323 / 200000000000000 : ℝ) + (-980691 / 125000 : ℝ) * x +
      (-75267 / 25000 : ℝ) * t + (-427623 / 250000 : ℝ) * x ^ 2 + (-25089 / 25000 : ℝ) * x * t +
      (-25089 / 50000 : ℝ) * t ^ 2) +
      √2 * (((135940971447 / 10000000000 : ℝ) + (146113657149 / 10000000000 : ℝ) * x +
        (88513657149 / 10000000000 : ℝ) * t + (138 / 25 : ℝ) * x ^ 2 + (156 / 25 : ℝ) * x * t +
        (54 / 25 : ℝ) * t ^ 2 + (18 / 25 : ℝ) * x ^ 3 + (6 / 5 : ℝ) * x ^ 2 * t +
        (18 / 25 : ℝ) * x * t ^ 2 + (6 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8992522432113417364939 / 1000000000000000000000 : ℝ) +
      (12818063558759610788313 / 1000000000000000000000 : ℝ) * x +
      (9507041439508410788313 / 1000000000000000000000 : ℝ) * t +
      (7619958580353 / 1250000000000 : ℝ) * x ^ 2 + (4888207893243 / 625000000000 : ℝ) * x * t +
      (3191151618399 / 1250000000000 : ℝ) * t ^ 2 + (1272792206133 / 1250000000000 : ℝ) * x ^ 3 +
      (424264068711 / 250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 1250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-628853043327133249 / 200000000000000 : ℝ) + (-157026227 / 125000 : ℝ) * x +
      (-6272991 / 5000 : ℝ) * t + (-31465681 / 250000 : ℝ) * x ^ 2 +
      (-6272991 / 25000 : ℝ) * x * t + (-6272991 / 50000 : ℝ) * t ^ 2) +
      √2 * (((5950819659279 / 2000000000 : ℝ) + (16422819659279 / 10000000000 : ℝ) * x +
        (16390819659279 / 10000000000 : ℝ) * t + (7866 / 25 : ℝ) * x ^ 2 +
        (15676 / 25 : ℝ) * x * t + (1566 / 5 : ℝ) * t ^ 2 + (526 / 25 : ℝ) * x ^ 3 +
        (314 / 5 : ℝ) * x ^ 2 * t + (1566 / 25 : ℝ) * x * t ^ 2 + (522 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((212719943609905172573123 / 200000000000000000000 : ℝ) +
      (1066327613450902421573123 / 1000000000000000000000 : ℝ) * x +
      (1063413746051318421573123 / 1000000000000000000000 : ℝ) * t +
      (398881789080121 / 1250000000000 : ℝ) * x ^ 2 +
      (397405520092803 / 625000000000 : ℝ) * x * t +
      (79367966933571 / 250000000000 : ℝ) * t ^ 2 +
      (37193816690331 / 1250000000000 : ℝ) * x ^ 3 +
      (22203152929209 / 250000000000 : ℝ) * x ^ 2 * t +
      (110732921933571 / 1250000000000 : ℝ) * x * t ^ 2 +
      (36910973977857 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) 1
          (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x
          + 0 + 2) =
      ((-12599925269078999241 / 100000000000000 : ℝ) + (-76905880737837 / 1250000000 : ℝ) * x +
      (-1227111129 / 125000 : ℝ) * x ^ 2 + (-12624 / 25 : ℝ) * x ^ 3) +
      √2 * (((4454807780064159747 / 50000000000000 : ℝ) + (218160365893511 / 5000000000 : ℝ) * x +
        (440517043 / 62500 : ℝ) * x ^ 2 + (9468 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-17852458977837 / 500000000 : ℝ) + (-49268458977837 / 2500000000 : ℝ) *
        x +
      (-94392 / 25 : ℝ) * x ^ 2 + (-6312 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8694577862720246562792039 / 5000000000000000000000000 : ℝ) +
      (90182526685683937678107 / 500000000000000000000 : ℝ) * x +
      (942961216572847191 / 6250000000000000 : ℝ) * x ^ 2 +
      (19144350212979 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OOlo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (x + x ^ 2) (-1) (2 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (x + x ^ 2) (-1) (2 + x + t) =
      ((-819479623619323 / 200000000000000 : ℝ) + (-652869 / 250000 : ℝ) * x +
      (-25089 / 12500 : ℝ) * t + (-138267 / 125000 : ℝ) * x ^ 2 + (-25089 / 25000 : ℝ) * x * t +
      (-25089 / 50000 : ℝ) * t ^ 2) +
      √2 * (((18913657149 / 5000000000 : ℝ) + (42913657149 / 10000000000 : ℝ) * x +
        (38113657149 / 10000000000 : ℝ) * t + (54 / 25 : ℝ) * x ^ 2 + (78 / 25 : ℝ) * x * t +
        (36 / 25 : ℝ) * t ^ 2 + (12 / 25 : ℝ) * x ^ 3 + (24 / 25 : ℝ) * x ^ 2 * t +
        (18 / 25 : ℝ) * x * t ^ 2 + (6 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((626095986364903288313 / 500000000000000000000 : ℝ) +
      (3457431595101210788313 / 1000000000000000000000 : ℝ) * x +
      (3382965085163610788313 / 1000000000000000000000 : ℝ) * t +
      (2435706618399 / 1250000000000 : ℝ) * x ^ 2 + (4260982893243 / 1250000000000 : ℝ) * x * t +
      (959179706133 / 625000000000 : ℝ) * t ^ 2 + (424264068711 / 625000000000 : ℝ) * x ^ 3 +
      (424264068711 / 312500000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 1250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-402783624927133249 / 200000000000000 : ℝ) + (-250970003 / 250000 : ℝ) * x +
      (-6272991 / 6250 : ℝ) * t + (-15707659 / 125000 : ℝ) * x ^ 2 +
      (-6272991 / 25000 : ℝ) * x * t + (-6272991 / 50000 : ℝ) * t ^ 2) +
      √2 * (((4066819659279 / 2500000000 : ℝ) + (10751619659279 / 10000000000 : ℝ) * x +
        (10748419659279 / 10000000000 : ℝ) * t + (6274 / 25 : ℝ) * x ^ 2 +
        (2506 / 5 : ℝ) * x * t + (6264 / 25 : ℝ) * t ^ 2 + (524 / 25 : ℝ) * x ^ 3 +
        (1568 / 25 : ℝ) * x ^ 2 * t + (1566 / 25 : ℝ) * x * t ^ 2 + (522 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((71655620627613860323123 / 250000000000000000000 : ℝ) +
      (516628621959628021573123 / 1000000000000000000000 : ℝ) * x +
      (516377525619669621573123 / 1000000000000000000000 : ℝ) * t +
      (286562204515469 / 1250000000000 : ℝ) * x ^ 2 +
      (114471049364961 / 250000000000 : ℝ) * x * t +
      (71526728183571 / 312500000000 : ℝ) * t ^ 2 + (18526197667047 / 625000000000 : ℝ) * x ^ 3 +
      (6929646455613 / 78125000000 : ℝ) * x ^ 2 * t +
      (110732921933571 / 1250000000000 : ℝ) * x * t ^ 2 +
      (36910973977857 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert1Alpha (51815 / 100000) 1 (x + x ^ 2) 1 (2 + x + 1 +
          2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1 (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-12591989587478999241 / 100000000000000 : ℝ) + (-76775752047837 / 1250000000 : ℝ) * x +
      (-611888931 / 62500 : ℝ) * x ^ 2 + (-12576 / 25 : ℝ) * x ^ 3) +
      √2 * (((4451970552864159747 / 50000000000000 : ℝ) + (217786156053511 / 5000000000 : ℝ) * x +
        (219647977 / 31250 : ℝ) * x ^ 2 + (9432 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-17838058977837 / 500000000 : ℝ) + (-49170058977837 / 2500000000 : ℝ) *
        x +
      (-94104 / 25 : ℝ) * x ^ 2 + (-6288 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4234139286214200162792039 / 5000000000000000000000000 : ℝ) +
      (89312739595653165598107 / 500000000000000000000 : ℝ) * x +
      (468468252053382549 / 3125000000000000 : ℝ) * x ^ 2 +
      (9535779003423 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OOhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + t) =
      ((-819479623619323 / 200000000000000 : ℝ) + (-138267 / 31250 : ℝ) * x +
      (-25089 / 12500 : ℝ) * t + (-427623 / 250000 : ℝ) * x ^ 2 + (-25089 / 25000 : ℝ) * x * t +
      (-25089 / 50000 : ℝ) * t ^ 2) +
      √2 * (((18913657149 / 5000000000 : ℝ) + (57313657149 / 10000000000 : ℝ) * x +
        (38113657149 / 10000000000 : ℝ) * t + (84 / 25 : ℝ) * x ^ 2 + (96 / 25 : ℝ) * x * t +
        (36 / 25 : ℝ) * t ^ 2 + (18 / 25 : ℝ) * x ^ 3 + (6 / 5 : ℝ) * x ^ 2 * t +
        (18 / 25 : ℝ) * x * t ^ 2 + (6 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((626095986364903288313 / 500000000000000000000 : ℝ) +
      (3680831124914010788313 / 1000000000000000000000 : ℝ) * x +
      (3382965085163610788313 / 1000000000000000000000 : ℝ) * t +
      (1900790980977 / 625000000000 : ℝ) * x ^ 2 + (345860943711 / 78125000000 : ℝ) * x * t +
      (959179706133 / 625000000000 : ℝ) * t ^ 2 + (1272792206133 / 1250000000000 : ℝ) * x ^ 3 +
      (424264068711 / 250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 1250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-402783624927133249 / 200000000000000 : ℝ) + (-62780273 / 62500 : ℝ) * x +
      (-6272991 / 6250 : ℝ) * t + (-31465681 / 250000 : ℝ) * x ^ 2 +
      (-6272991 / 25000 : ℝ) * x * t + (-6272991 / 50000 : ℝ) * t ^ 2) +
      √2 * (((4066819659279 / 2500000000 : ℝ) + (10761219659279 / 10000000000 : ℝ) * x +
        (10748419659279 / 10000000000 : ℝ) * t + (6288 / 25 : ℝ) * x ^ 2 +
        (12536 / 25 : ℝ) * x * t + (6264 / 25 : ℝ) * t ^ 2 + (526 / 25 : ℝ) * x ^ 3 +
        (314 / 5 : ℝ) * x ^ 2 * t + (1566 / 25 : ℝ) * x * t ^ 2 + (522 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((71655620627613860323123 / 250000000000000000000 : ℝ) +
      (517381910979503221573123 / 1000000000000000000000 : ℝ) * x +
      (516377525619669621573123 / 1000000000000000000000 : ℝ) * t +
      (35912542376141 / 156250000000 : ℝ) * x ^ 2 +
      (143194877723379 / 312500000000 : ℝ) * x * t +
      (71526728183571 / 312500000000 : ℝ) * t ^ 2 +
      (37193816690331 / 1250000000000 : ℝ) * x ^ 3 +
      (22203152929209 / 250000000000 : ℝ) * x ^ 2 * t +
      (110732921933571 / 1250000000000 : ℝ) * x * t ^ 2 +
      (36910973977857 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert1Alpha (51815 / 100000) 1 (4 * x + 2 * x ^ 2) 1 (2 +
          x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1
          + 2) =
      ((-12591989587478999241 / 100000000000000 : ℝ) + (-76825350057837 / 1250000000 : ℝ) * x +
      (-1226151129 / 125000 : ℝ) * x ^ 2 + (-12624 / 25 : ℝ) * x ^ 3) +
      √2 * (((4451970552864159747 / 50000000000000 : ℝ) + (217928017413511 / 5000000000 : ℝ) * x +
        (440157043 / 62500 : ℝ) * x ^ 2 + (9468 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-17838058977837 / 500000000 : ℝ) + (-49206058977837 / 2500000000 : ℝ) *
        x +
      (-94296 / 25 : ℝ) * x ^ 2 + (-6312 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4234139286214200162792039 / 5000000000000000000000000 : ℝ) +
      (89535761524478467918107 / 500000000000000000000 : ℝ) * x +
      (940049528327527191 / 6250000000000000 : ℝ) * x ^ 2 +
      (19144350212979 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) (3
          + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-4345783201676100217 / 62500000000000 : ℝ) + (-14270419124199 / 390625000 : ℝ)
      * x +
        (-1936801179 / 312500 : ℝ) * x ^ 2 + (-42048 / 125 : ℝ) * x ^ 3) +
        √2 * (((384162889845439329 / 7812500000000 : ℝ) + (162104012227977 / 6250000000 : ℝ) * x +
          (347998446 / 78125 : ℝ) * x ^ 2 + (31244 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-3058286 / 125 : ℝ) + (-55776 / 5 : ℝ) * x + (-42107 / 25 : ℝ) * x ^ 2 +
        (-10368 / 125 : ℝ) * x ^ 3) +
        √2 * (((8650209 / 500 : ℝ) + (3949567 / 500 : ℝ) * x + (150318 / 125 : ℝ) * x ^ 2 +
          (7704 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-38810204548303731843 / 1000000000000000 : ℝ) +
        (-58889587737621 / 3125000000 : ℝ) * x + (-3747677041 / 1250000 : ℝ) * x ^ 2 +
        (-19296 / 125 : ℝ) * x ^ 3) +
        √2 * (((3430417547376987141 / 125000000000000 : ℝ) +
          (667852551655883 / 50000000000 : ℝ) * x + (335456667 / 156250 : ℝ) * x ^ 2 +
          (14338 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((6546876916012503779244973 / 781250000000000000000000 : ℝ) +
        (92298662021339374842549 / 625000000000000000000 : ℝ) * x +
        (397191363344203851 / 3906250000000000 : ℝ) * x ^ 2 +
        (53442213567207 / 3125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((9888513503533 / 50000000000000 : ℝ) + (793121688899379 / 50000000000000 : ℝ) * x +
        (102337713416683 / 6250000000000 : ℝ) * x ^ 2 +
        (6588766056231 / 1562500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((390118810016086608388424639554190526583 / 1000000000000000000000000000000 : ℝ) +
      (324026970625394188729860712616997 / 781250000000000000000000 : ℝ) * x +
      (44520656519154918340659365421 / 250000000000000000000 : ℝ) * x ^ 2 +
      (19457368757289108814587 / 488281250000000 : ℝ) * x ^ 3 +
      (7697670257453644201 / 1562500000000 : ℝ) * x ^ 4 + (3126725596152 / 9765625 : ℝ) * x ^ 5 +
      (133869112 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((17240978441549908388616652611876769137 / 62500000000000000000000000000 : ℝ) +
        (7331891376347426006788954091377823 / 25000000000000000000000000 : ℝ) * x +
        (1967548894787692620958741719 / 15625000000000000000 : ℝ) * x ^ 2 +
        (440263022911240780485633 / 15625000000000000 : ℝ) * x ^ 3 +
        (340164364655736639 / 97656250000 : ℝ) * x ^ 4 + (8840640752871 / 39062500 : ℝ) * x ^ 5 +
        (94543488 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1524592599476167754577398441520646119 / 15625000000000000000000000000
          : ℝ) +
      (325042131136265743612127251999497 / 3125000000000000000000000 : ℝ) * x +
      (112059730779607384608543734279 / 2500000000000000000000 : ℝ) * x ^ 2 +
      (19690938601433514428337 / 1953125000000000 : ℝ) * x ^ 3 +
      (1962544098396195493 / 1562500000000 : ℝ) * x ^ 4 + (806537081538 / 9765625 : ℝ) * x ^ 5 +
      (35125532 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((4263216823672416912085186536631794586697 /
            3125000000000000000000000000000000000000 : ℝ) +
          (141884255971687553898667109844632045063 / 1250000000000000000000000000000000000 : ℝ) *
              x +
          (335039632390051235458069159253439 / 781250000000000000000000000000 : ℝ) * x ^ 2 +
          (493110887904967513268433035673 / 781250000000000000000000000 : ℝ) * x ^ 3 +
          (1966657816704400961097959 / 4882812500000000000000 : ℝ) * x ^ 4 +
          (217416588424893870351 / 1953125000000000000 : ℝ) * x ^ 5 +
          (64230092066101 / 6103515625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) (3 + x +
          2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-3284516811699 / 156250000 : ℝ) * X ^ 2 + (-13685596430121 / 625000000
        : ℝ) * X * Y +
      (-165402 / 25 : ℝ) * Y ^ 2 + (-9854516811699 / 781250000 : ℝ) * x * X ^ 2 +
      (-37553596430121 / 3125000000 : ℝ) * x * X * Y + (-419562 / 125 : ℝ) * x * Y ^ 2 +
      (-63072 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-287424 / 125 : ℝ) * x ^ 2 * X * Y +
      (-76752 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-21024 / 125 : ℝ) * x ^ 3 * X ^ 2 +
      (-19296 / 125 : ℝ) * x ^ 3 * X * Y + (-5184 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert1_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-16560763591746731 / 12500000000000 : ℝ) + (-3364497 / 6250 : ℝ) * x +
        (-3364497 / 6250 : ℝ) * t + (-3364497 / 62500 : ℝ) * x ^ 2 +
        (-3364497 / 31250 : ℝ) * x * t + (-3364497 / 62500 : ℝ) * t ^ 2) +
        √2 * (((364946312411 / 250000000 : ℝ) + (1094946312411 / 1250000000 : ℝ) * x +
          (1094946312411 / 1250000000 : ℝ) * t + (876 / 5 : ℝ) * x ^ 2 + (1752 / 5 : ℝ) * x * t +
          (876 / 5 : ℝ) * t ^ 2 + (292 / 25 : ℝ) * x ^ 3 + (876 / 25 : ℝ) * x ^ 2 * t +
          (876 / 25 : ℝ) * x * t ^ 2 + (292 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-13518 / 25 : ℝ) + (-5288 / 25 : ℝ) * x + (-1054 / 5 : ℝ) * t +
        (-533 / 25 : ℝ) * x ^ 2 + (-1054 / 25 : ℝ) * x * t + (-527 / 25 : ℝ) * t ^ 2) +
        √2 * (((9189 / 20 : ℝ) + (23309 / 100 : ℝ) * x + (23189 / 100 : ℝ) * t +
          (1066 / 25 : ℝ) * x ^ 2 + (2106 / 25 : ℝ) * x * t + (42 : ℝ) * t ^ 2 +
          (72 / 25 : ℝ) * x ^ 3 + (212 / 25 : ℝ) * x ^ 2 * t + (42 / 5 : ℝ) * x * t ^ 2 +
          (14 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-162920155701963849 / 200000000000000 : ℝ) + (-81277089 / 250000 : ℝ) * x +
        (-40563 / 125 : ℝ) * t + (-8162963 / 250000 : ℝ) * x ^ 2 + (-40563 / 625 : ℝ) * x * t +
        (-40563 / 1250 : ℝ) * t ^ 2) +
        √2 * (((1520621825569 / 2000000000 : ℝ) + (4172621825569 / 10000000000 : ℝ) * x +
          (4160621825569 / 10000000000 : ℝ) * t + (1996 / 25 : ℝ) * x ^ 2 +
          (3966 / 25 : ℝ) * x * t + (396 / 5 : ℝ) * t ^ 2 + (134 / 25 : ℝ) * x ^ 3 +
          (398 / 25 : ℝ) * x ^ 2 * t + (396 / 25 : ℝ) * x * t ^ 2 + (132 / 25 : ℝ) * t ^ 3)) with
              hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((18489675271362063357407 / 25000000000000000000 : ℝ) +
        (87558852507865525357407 / 125000000000000000000 : ℝ) * x +
        (87558852507865525357407 / 125000000000000000000 : ℝ) * t +
        (24242283015903 / 125000000000 : ℝ) * x ^ 2 +
        (24242283015903 / 62500000000 : ℝ) * x * t +
        (24242283015903 / 125000000000 : ℝ) * t ^ 2 +
        (10323759005301 / 625000000000 : ℝ) * x ^ 3 +
        (30971277015903 / 625000000000 : ℝ) * x ^ 2 * t +
        (30971277015903 / 625000000000 : ℝ) * x * t ^ 2 +
        (10323759005301 / 625000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((218080842461793 / 2000000000000 : ℝ) + (1181190392528233 / 10000000000000 : ℝ) * x +
        (1171419829779793 / 10000000000000 : ℝ) * t +
        (48727582874321 / 1250000000000 : ℝ) * x ^ 2 +
        (96216688117561 / 1250000000000 : ℝ) * x * t +
        (1915848480977 / 50000000000 : ℝ) * t ^ 2 + (1272792206133 / 312500000000 : ℝ) * x ^ 3 +
        (7495331880561 / 625000000000 : ℝ) * x ^ 2 * t +
        (2969848480977 / 250000000000 : ℝ) * x * t ^ 2 +
        (989949493659 / 250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((9522230259880490733042344697105199 / 40000000000000000000000000000 : ℝ) +
      (3226142069383294270707817 / 12500000000000000000 : ℝ) * x +
      (1291340455430965452951439 / 5000000000000000000 : ℝ) * t +
      (1151345776132205900811413 / 10000000000000000000 : ℝ) * x ^ 2 +
      (5758052691995325452951439 / 25000000000000000000 : ℝ) * x * t +
      (5756268815428725452951439 / 50000000000000000000 : ℝ) * t ^ 2 +
      (215564675544497 / 7812500000 : ℝ) * x ^ 3 + (64591534651089 / 781250000 : ℝ) * x ^ 2 * t +
      (516210223913997 / 6250000000 : ℝ) * x * t ^ 2 + (21492901124993 / 781250000 : ℝ) * t ^ 3 +
      (238634524448753 / 62500000000 : ℝ) * x ^ 4 +
      (237894332690247 / 15625000000 : ℝ) * x ^ 3 * t +
      (711953541690191 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (59234901124993 / 3906250000 : ℝ) * x * t ^ 3 +
      (59192901124993 / 15625000000 : ℝ) * t ^ 4 + (183408 / 625 : ℝ) * x ^ 5 +
      (912688 / 625 : ℝ) * x ^ 4 * t + (1818288 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (1813184 / 625 : ℝ) * x ^ 2 * t ^ 3 + (905136 / 625 : ℝ) * x * t ^ 4 +
      (36192 / 125 : ℝ) * t ^ 5 + (6136 / 625 : ℝ) * x ^ 6 + (36624 / 625 : ℝ) * x ^ 5 * t +
      (91144 / 625 : ℝ) * x ^ 4 * t ^ 2 + (121088 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (90592 / 625 : ℝ) * x ^ 2 * t ^ 4 + (36192 / 625 : ℝ) * x * t ^ 5 +
      (6032 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((31868556767643312182378144919 / 200000000000000000000000 : ℝ) +
        (164392987038648783446378144919 / 1000000000000000000000000 : ℝ) * x +
        (164626147146534562022378144919 / 1000000000000000000000000 : ℝ) * t +
        (41752405786080183153 / 625000000000000 : ℝ) * x ^ 2 +
        (5228285846162406023 / 39062500000000 : ℝ) * x * t +
        (8370137239208421869 / 125000000000000 : ℝ) * t ^ 2 +
        (8419976980440899849 / 625000000000000 : ℝ) * x ^ 3 +
        (5060107068782636219 / 125000000000000 : ℝ) * x ^ 2 * t +
        (25322879087208421869 / 625000000000000 : ℝ) * x * t ^ 2 +
        (8442925079736140623 / 625000000000000 : ℝ) * t ^ 3 + (422675921 / 312500 : ℝ) * x ^ 4 +
        (4233120913 / 781250 : ℝ) * x ^ 3 * t + (3177779241 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
        (2119584077 / 390625 : ℝ) * x * t ^ 3 + (8479319 / 6250 : ℝ) * t ^ 4 +
        (84415263 / 1562500 : ℝ) * x ^ 5 + (84586579 / 312500 : ℝ) * x ^ 4 * t +
        (211737302 / 390625 : ℝ) * x ^ 3 * t ^ 2 + (211901084 / 390625 : ℝ) * x ^ 2 * t ^ 3 +
        (8479319 / 31250 : ℝ) * x * t ^ 4 + (8479319 / 156250 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((370502595398944937826239 / 4000000000000000000 : ℝ) +
      (1082218286487284937826239 / 10000000000000000000 : ℝ) * x +
      (1082948325398384937826239 / 10000000000000000000 : ℝ) * t +
      (5140353626714744937826239 / 100000000000000000000 : ℝ) * x ^ 2 +
      (5141031167573944937826239 / 50000000000000000000 : ℝ) * x * t +
      (5139131245396144937826239 / 100000000000000000000 : ℝ) * t ^ 2 +
      (162247197902539 / 12500000000 : ℝ) * x ^ 3 +
      (60761480244609 / 1562500000 : ℝ) * x ^ 2 * t +
      (485557217054277 / 12500000000 : ℝ) * x * t ^ 2 +
      (20215571624993 / 1562500000 : ℝ) * t ^ 3 + (116768706674061 / 62500000000 : ℝ) * x ^ 4 +
      (232789849924047 / 31250000000 : ℝ) * x ^ 3 * t +
      (696630422923991 / 62500000000 : ℝ) * x ^ 2 * t ^ 2 +
      (57957571624993 / 7812500000 : ℝ) * x * t ^ 3 +
      (57915571624993 / 31250000000 : ℝ) * t ^ 4 + (91704 / 625 : ℝ) * x ^ 5 +
      (456344 / 625 : ℝ) * x ^ 4 * t + (909144 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (906592 / 625 : ℝ) * x ^ 2 * t ^ 3 + (452568 / 625 : ℝ) * x * t ^ 4 +
      (18096 / 125 : ℝ) * t ^ 5 + (3068 / 625 : ℝ) * x ^ 6 + (18312 / 625 : ℝ) * x ^ 5 * t +
      (45572 / 625 : ℝ) * x ^ 4 * t ^ 2 + (60544 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (45296 / 625 : ℝ) * x ^ 2 * t ^ 4 + (18096 / 625 : ℝ) * x * t ^ 5 +
      (3016 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((127110305256217361329413744968555422639 / 10000000000000000000000000000000000 : ℝ) +
          (1280228686022343943863487498276255672639 / 50000000000000000000000000000000000 : ℝ) * x +
          (1272578053459918788041367319732255672639 / 50000000000000000000000000000000000 : ℝ) * t +
          (645614624179754438379316095793 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (40076114490010678660445630569 / 976562500000000000000000 : ℝ) * x * t +
          (127675521795068656486110490589 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (266876420144641972074645295969 / 31250000000000000000000000 : ℝ) * x ^ 3 +
          (158928675020346417142019807939 / 6250000000000000000000000 : ℝ) * x ^ 2 * t +
          (790453167388033750955180615589 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (262711087303665350955726871863 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (29770930113705377401 / 15625000000000000 : ℝ) * x ^ 4 +
          (295408981407667097353 / 39062500000000000 : ℝ) * x ^ 3 * t +
          (220268038512778247321 / 19531250000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (146297278210060288837 / 19531250000000000 : ℝ) * x * t ^ 3 +
          (584279626022539039 / 312500000000000 : ℝ) * t ^ 4 +
          (16956939509676269703 / 78125000000000000 : ℝ) * x ^ 5 +
          (16836025639143635099 / 15625000000000000 : ℝ) * x ^ 4 * t +
          (20924705896246252531 / 9765625000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (10419582664052204751 / 4882812500000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1663261603522679039 / 1562500000000000 : ℝ) * x * t ^ 4 +
          (1662421603522679039 / 7812500000000000 : ℝ) * t ^ 5 + (6136 / 625 : ℝ) * x ^ 6 +
          (36624 / 625 : ℝ) * x ^ 5 * t + (91144 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (121088 / 625 : ℝ) * x ^ 3 * t ^ 3 + (90592 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (36192 / 625 : ℝ) * x * t ^ 5 + (6032 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert1Alpha (51815 / 100000) 1 ((3 + x) * x) (3 + x + 2 + t) X Y = X ^
      2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert1_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2)
          (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-362631464572320579 / 6250000000000 : ℝ) + (-4765217617233 / 156250000 : ℝ) * x +
        (-161680473 / 31250 : ℝ) * x ^ 2 + (-7008 / 25 : ℝ) * x ^ 3) +
        √2 * (((128218479505660193 / 3125000000000 : ℝ) + (13541513211699 / 625000000 : ℝ) * x +
          (58273491 / 15625 : ℝ) * x ^ 2 + (5256 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-20506 : ℝ) + (-233218 / 25 : ℝ) * x + (-35178 / 25 : ℝ) * x ^ 2 +
        (-1728 / 25 : ℝ) * x ^ 3) +
        √2 * (((362502 / 25 : ℝ) + (330381 / 50 : ℝ) * x + (5032 / 5 : ℝ) * x ^ 2 +
          (1296 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-3247042633600474641 / 100000000000000 : ℝ) + (-19684951486707 / 1250000000 :
      ℝ) * x +
        (-312986667 / 125000 : ℝ) * x ^ 2 + (-3216 / 25 : ℝ) * x ^ 3) +
        √2 * (((1147999297556251547 / 50000000000000 : ℝ) + (55833697790121 / 5000000000 : ℝ) * x +
          (112318889 / 62500 : ℝ) * x ^ 2 + (2412 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1258037720424862123173741 / 312500000000000000000000 : ℝ) +
        (8972117006526275016663 / 62500000000000000000 : ℝ) * x +
        (157092479884613367 / 1562500000000000 : ℝ) * x ^ 2 +
        (5313831047709 / 312500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((262239312487 / 1250000000000 : ℝ) + (79329094936297 / 5000000000000 : ℝ) * x +
        (1009033073073 / 62500000000 : ℝ) * x ^ 2 + (655129855197 / 156250000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((2710028884082500036037981087196775447 / 10000000000000000000000000000 : ℝ) +
      (9029768472453714304039555167813 / 31250000000000000000000 : ℝ) * x +
      (310661569271152115430674189 / 2500000000000000000 : ℝ) * x ^ 2 +
      (543672809532323590923 / 19531250000000 : ℝ) * x ^ 3 +
      (53826279838259209 / 15625000000 : ℝ) * x ^ 4 + (87563216808 / 390625 : ℝ) * x ^ 5 +
      (3755232 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((479069948812234051735382424009480373 / 2500000000000000000000000000 : ℝ) +
        (51080065934082450682459849692607 / 250000000000000000000000 : ℝ) * x +
        (54917540678900510812124151 / 625000000000000000 : ℝ) * x ^ 2 +
        (3075410217391852476897 / 156250000000000 : ℝ) * x ^ 3 +
        (9514149395216331 / 3906250000 : ℝ) * x ^ 4 + (61886335239 / 390625 : ℝ) * x ^ 5 +
        (2650752 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((169440181058699621920611298460106791 / 2500000000000000000000000000 :
          ℝ) +
      (9062318717159161047404112432813 / 125000000000000000000000 : ℝ) * x +
      (782878113810941141899264831 / 25000000000000000000 : ℝ) * x ^ 2 +
      (551391507990887020923 / 78125000000000 : ℝ) * x ^ 3 +
      (13772423092541657 / 15625000000 : ℝ) * x ^ 4 + (22716464202 / 390625 : ℝ) * x ^ 5 +
      (994032 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((104083562048922943642455349027848941613 / 125000000000000000000000000000000000000
            : ℝ) +
          (1288419284479801711756370145329033767 / 12500000000000000000000000000000000 : ℝ) * x +
          (13073856578688022637238472848031 / 31250000000000000000000000000 : ℝ) * x ^ 2 +
          (4781847050340182203349083257 / 7812500000000000000000000 : ℝ) * x ^ 3 +
          (76542517019612786838611 / 195312500000000000000 : ℝ) * x ^ 4 +
          (2136109350544064559 / 19531250000000000 : ℝ) * x ^ 5 +
          (2540066833629 / 244140625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) (3 + x
          + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-1094838937233 / 62500000 : ℝ) * X ^ 2 + (-4576265476707 / 250000000 :
        ℝ) * X * Y +
      (-27711 / 5 : ℝ) * Y ^ 2 + (-3284838937233 / 312500000 : ℝ) * x * X ^ 2 +
      (-12532265476707 / 1250000000 : ℝ) * x * X * Y + (-70071 / 25 : ℝ) * x * Y ^ 2 +
      (-10512 / 5 : ℝ) * x ^ 2 * X ^ 2 + (-47904 / 25 : ℝ) * x ^ 2 * X * Y +
      (-12792 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-3504 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-3216 / 25 : ℝ) * x ^ 3 * X * Y + (-864 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert1_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-16560763591746731 / 12500000000000 : ℝ) + (-3364497 / 6250 : ℝ) * x +
        (-3364497 / 6250 : ℝ) * t + (-3364497 / 62500 : ℝ) * x ^ 2 +
        (-3364497 / 31250 : ℝ) * x * t + (-3364497 / 62500 : ℝ) * t ^ 2) +
        √2 * (((364946312411 / 250000000 : ℝ) + (1094946312411 / 1250000000 : ℝ) * x +
          (1094946312411 / 1250000000 : ℝ) * t + (876 / 5 : ℝ) * x ^ 2 + (1752 / 5 : ℝ) * x * t +
          (876 / 5 : ℝ) * t ^ 2 + (292 / 25 : ℝ) * x ^ 3 + (876 / 25 : ℝ) * x ^ 2 * t +
          (876 / 25 : ℝ) * x * t ^ 2 + (292 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-13554 / 25 : ℝ) + (-5288 / 25 : ℝ) * x + (-1054 / 5 : ℝ) * t +
        (-533 / 25 : ℝ) * x ^ 2 + (-1054 / 25 : ℝ) * x * t + (-527 / 25 : ℝ) * t ^ 2) +
        √2 * (((9237 / 20 : ℝ) + (23357 / 100 : ℝ) * x + (23237 / 100 : ℝ) * t +
          (1066 / 25 : ℝ) * x ^ 2 + (2106 / 25 : ℝ) * x * t + (42 : ℝ) * t ^ 2 +
          (72 / 25 : ℝ) * x ^ 3 + (212 / 25 : ℝ) * x ^ 2 * t + (42 / 5 : ℝ) * x * t ^ 2 +
          (14 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-163161898101963849 / 200000000000000 : ℝ) + (-81277089 / 250000 : ℝ) * x +
        (-40563 / 125 : ℝ) * t + (-8162963 / 250000 : ℝ) * x ^ 2 + (-40563 / 625 : ℝ) * x * t +
        (-40563 / 1250 : ℝ) * t ^ 2) +
        √2 * (((1525421825569 / 2000000000 : ℝ) + (4177421825569 / 10000000000 : ℝ) * x +
          (4165421825569 / 10000000000 : ℝ) * t + (1996 / 25 : ℝ) * x ^ 2 +
          (3966 / 25 : ℝ) * x * t + (396 / 5 : ℝ) * t ^ 2 + (134 / 25 : ℝ) * x ^ 3 +
          (398 / 25 : ℝ) * x ^ 2 * t + (396 / 25 : ℝ) * x * t ^ 2 + (132 / 25 : ℝ) * t ^ 3)) with
              hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((18489675271362063357407 / 25000000000000000000 : ℝ) +
        (87558852507865525357407 / 125000000000000000000 : ℝ) * x +
        (87558852507865525357407 / 125000000000000000000 : ℝ) * t +
        (24242283015903 / 125000000000 : ℝ) * x ^ 2 +
        (24242283015903 / 62500000000 : ℝ) * x * t +
        (24242283015903 / 125000000000 : ℝ) * t ^ 2 +
        (10323759005301 / 625000000000 : ℝ) * x ^ 3 +
        (30971277015903 / 625000000000 : ℝ) * x ^ 2 * t +
        (30971277015903 / 625000000000 : ℝ) * x * t ^ 2 +
        (10323759005301 / 625000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((221989067561169 / 2000000000000 : ℝ) + (1187978617627609 / 10000000000000 : ℝ) * x +
        (1178208054879169 / 10000000000000 : ℝ) * t +
        (48727582874321 / 1250000000000 : ℝ) * x ^ 2 +
        (96216688117561 / 1250000000000 : ℝ) * x * t +
        (1915848480977 / 50000000000 : ℝ) * t ^ 2 + (1272792206133 / 312500000000 : ℝ) * x ^ 3 +
        (7495331880561 / 625000000000 : ℝ) * x ^ 2 * t +
        (2969848480977 / 250000000000 : ℝ) * x * t ^ 2 +
        (989949493659 / 250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((9507572977650169058349349497105199 / 40000000000000000000000000000 : ℝ) +
      (3227706083641157470707817 / 12500000000000000000 : ℝ) * x +
      (1292030966057605452951439 / 5000000000000000000 : ℝ) * t +
      (1152469728308537420811413 / 10000000000000000000 : ℝ) * x ^ 2 +
      (5764004002621965452951439 / 25000000000000000000 : ℝ) * x * t +
      (5762335326055365452951439 / 50000000000000000000 : ℝ) * t ^ 2 +
      (215717075544497 / 7812500000 : ℝ) * x ^ 3 + (64640014651089 / 781250000 : ℝ) * x ^ 2 * t +
      (516610543913997 / 6250000000 : ℝ) * x * t ^ 2 + (21509701124993 / 781250000 : ℝ) * t ^ 3 +
      (238692124448753 / 62500000000 : ℝ) * x ^ 4 +
      (237956732690247 / 15625000000 : ℝ) * x ^ 3 * t +
      (712150341690191 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (59251701124993 / 3906250000 : ℝ) * x * t ^ 3 +
      (59209701124993 / 15625000000 : ℝ) * t ^ 4 + (183408 / 625 : ℝ) * x ^ 5 +
      (912688 / 625 : ℝ) * x ^ 4 * t + (1818288 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (1813184 / 625 : ℝ) * x ^ 2 * t ^ 3 + (905136 / 625 : ℝ) * x * t ^ 4 +
      (36192 / 125 : ℝ) * t ^ 5 + (6136 / 625 : ℝ) * x ^ 6 + (36624 / 625 : ℝ) * x ^ 5 * t +
      (91144 / 625 : ℝ) * x ^ 4 * t ^ 2 + (121088 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (90592 / 625 : ℝ) * x ^ 2 * t ^ 4 + (36192 / 625 : ℝ) * x * t ^ 5 +
      (6032 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((31774132360969000751978144919 / 200000000000000000000000 : ℝ) +
        (164229868526374472015978144919 / 1000000000000000000000000 : ℝ) * x +
        (164468830451860250591978144919 / 1000000000000000000000000 : ℝ) * t +
        (41738679542880183153 / 625000000000000 : ℝ) * x ^ 2 +
        (5226766481462406023 / 39062500000000 : ℝ) * x * t +
        (8367778778408421869 / 125000000000000 : ℝ) * t ^ 2 +
        (8418949084440899849 / 625000000000000 : ℝ) * x ^ 3 +
        (5059587028142636219 / 125000000000000 : ℝ) * x ^ 2 * t +
        (25320520626408421869 / 625000000000000 : ℝ) * x * t ^ 2 +
        (8442138926136140623 / 625000000000000 : ℝ) * t ^ 3 + (422675921 / 312500 : ℝ) * x ^ 4 +
        (4233120913 / 781250 : ℝ) * x ^ 3 * t + (3177779241 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
        (2119584077 / 390625 : ℝ) * x * t ^ 3 + (8479319 / 6250 : ℝ) * t ^ 4 +
        (84415263 / 1562500 : ℝ) * x ^ 5 + (84586579 / 312500 : ℝ) * x ^ 4 * t +
        (211737302 / 390625 : ℝ) * x ^ 3 * t ^ 2 + (211901084 / 390625 : ℝ) * x ^ 2 * t ^ 3 +
        (8479319 / 31250 : ℝ) * x * t ^ 4 + (8479319 / 156250 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((369895524270064937826239 / 4000000000000000000 : ℝ) +
      (1082897615358404937826239 / 10000000000000000000 : ℝ) * x +
      (1083685254269504937826239 / 10000000000000000000 : ℝ) * t +
      (5146044155585864937826239 / 100000000000000000000 : ℝ) * x ^ 2 +
      (5147028896445064937826239 / 50000000000000000000 : ℝ) * x * t +
      (5145244174267264937826239 / 100000000000000000000 : ℝ) * t ^ 2 +
      (162369117902539 / 12500000000 : ℝ) * x ^ 3 +
      (60809960244609 / 1562500000 : ℝ) * x ^ 2 * t +
      (485957537054277 / 12500000000 : ℝ) * x * t ^ 2 +
      (20232371624993 / 1562500000 : ℝ) * t ^ 3 + (116797506674061 / 62500000000 : ℝ) * x ^ 4 +
      (232852249924047 / 31250000000 : ℝ) * x ^ 3 * t +
      (696827222923991 / 62500000000 : ℝ) * x ^ 2 * t ^ 2 +
      (57974371624993 / 7812500000 : ℝ) * x * t ^ 3 +
      (57932371624993 / 31250000000 : ℝ) * t ^ 4 + (91704 / 625 : ℝ) * x ^ 5 +
      (456344 / 625 : ℝ) * x ^ 4 * t + (909144 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (906592 / 625 : ℝ) * x ^ 2 * t ^ 3 + (452568 / 625 : ℝ) * x * t ^ 4 +
      (18096 / 125 : ℝ) * t ^ 5 + (3068 / 625 : ℝ) * x ^ 6 + (18312 / 625 : ℝ) * x ^ 5 * t +
      (45572 / 625 : ℝ) * x ^ 4 * t ^ 2 + (60544 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (45296 / 625 : ℝ) * x ^ 2 * t ^ 4 + (18096 / 625 : ℝ) * x * t ^ 5 +
      (3016 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((130122798525561733477141816386155422639 / 10000000000000000000000000000000000 : ℝ) +
          (1298018963670475730050864369693855672639 / 50000000000000000000000000000000000 : ℝ) * x +
          (1290607129886179025134344191149855672639 / 50000000000000000000000000000000000 : ℝ) * t +
          (650097566695488750920116095793 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (40362305215487339160095630569 / 976562500000000000000000 : ℝ) * x * t +
          (128600603985883735721310490589 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (267558703367837779698645295969 / 31250000000000000000000000 : ℝ) * x ^ 3 +
          (159353287446650255898179807939 / 6250000000000000000000000 : ℝ) * x ^ 2 * t +
          (792621535750518830190380615589 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (263438676757827044034126871863 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (29785330113705377401 / 15625000000000000 : ℝ) * x ^ 4 +
          (295564981407667097353 / 39062500000000000 : ℝ) * x ^ 3 * t +
          (220391038512778247321 / 19531250000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (146381278210060288837 / 19531250000000000 : ℝ) * x * t ^ 3 +
          (584615626022539039 / 312500000000000 : ℝ) * t ^ 4 +
          (16956939509676269703 / 78125000000000000 : ℝ) * x ^ 5 +
          (16836025639143635099 / 15625000000000000 : ℝ) * x ^ 4 * t +
          (20924705896246252531 / 9765625000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (10419582664052204751 / 4882812500000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1663261603522679039 / 1562500000000000 : ℝ) * x * t ^ 4 +
          (1662421603522679039 / 7812500000000000 : ℝ) * t ^ 5 + (6136 / 625 : ℝ) * x ^ 6 +
          (36624 / 625 : ℝ) * x ^ 5 * t + (91144 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (121088 / 625 : ℝ) * x ^ 3 * t ^ 3 + (90592 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (36192 / 625 : ℝ) * x * t ^ 5 + (6032 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y
      = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert1_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^
          2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-362631464572320579 / 6250000000000 : ℝ) + (-4765217617233 / 156250000 : ℝ) * x +
        (-161680473 / 31250 : ℝ) * x ^ 2 + (-7008 / 25 : ℝ) * x ^ 3) +
        √2 * (((128218479505660193 / 3125000000000 : ℝ) + (13541513211699 / 625000000 : ℝ) * x +
          (58273491 / 15625 : ℝ) * x ^ 2 + (5256 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-20506 : ℝ) + (-234958 / 25 : ℝ) * x + (-35766 / 25 : ℝ) * x ^ 2 +
        (-1776 / 25 : ℝ) * x ^ 3) +
        √2 * (((362502 / 25 : ℝ) + (332861 / 50 : ℝ) * x + (25588 / 25 : ℝ) * x ^ 2 +
          (1332 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-3247042633600474641 / 100000000000000 : ℝ) + (-19767614836707 / 1250000000 :
      ℝ) * x +
        (-157919967 / 62500 : ℝ) * x ^ 2 + (-3264 / 25 : ℝ) * x ^ 3) +
        √2 * (((1147999297556251547 / 50000000000000 : ℝ) + (56070133390121 / 5000000000 : ℝ) * x +
          (56679989 / 31250 : ℝ) * x ^ 2 + (2448 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1258037720424862123173741 / 312500000000000000000000 : ℝ) +
        (8972117006526275016663 / 62500000000000000000 : ℝ) * x +
        (157092479884613367 / 1562500000000000 : ℝ) * x ^ 2 +
        (5313831047709 / 312500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((262239312487 / 1250000000000 : ℝ) + (82054058404057 / 5000000000000 : ℝ) * x +
        (10522415848089 / 625000000000 : ℝ) * x ^ 2 + (2693311626921 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((2710028884082500036037981087196775447 / 10000000000000000000000000000 : ℝ) +
      (9013237291592732445147064892813 / 31250000000000000000000 : ℝ) * x +
      (1551125557213390717568371723 / 12500000000000000000 : ℝ) * x ^ 2 +
      (21763806992924847001 / 781250000000 : ℝ) * x ^ 3 +
      (13515159552215347 / 3906250000 : ℝ) * x ^ 4 + (17670093552 / 78125 : ℝ) * x ^ 5 +
      (3809088 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((479069948812234051735382424009480373 / 2500000000000000000000000000 : ℝ) +
        (50986551038511369753248610492607 / 250000000000000000000000 : ℝ) * x +
        (274201892586363495895392657 / 3125000000000000000 : ℝ) * x ^ 2 +
        (123111833489202044739 / 6250000000000 : ℝ) * x ^ 3 +
        (2388882244354473 / 976562500 : ℝ) * x ^ 4 + (12488428266 / 78125 : ℝ) * x ^ 5 +
        (2688768 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((169440181058699621920611298460106791 / 2500000000000000000000000000 :
          ℝ) +
      (9045276277781100002050239232813 / 125000000000000000000000 : ℝ) * x +
      (781724518457551306648309903 / 25000000000000000000 : ℝ) * x ^ 2 +
      (22072277957944219001 / 3125000000000 : ℝ) * x ^ 3 +
      (345837168072677 / 390625000 : ℝ) * x ^ 4 + (4584851388 / 78125 : ℝ) * x ^ 5 +
      (1008288 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((104083562048922943642455349027848941613 / 125000000000000000000000000000000000000
            : ℝ) +
          (1317754950338515071005998460393833767 / 12500000000000000000000000000000000 : ℝ) * x +
          (67698872422402613958673256827817 / 156250000000000000000000000000 : ℝ) * x ^ 2 +
          (201566675048352703933634059 / 312500000000000000000000 : ℝ) * x ^ 3 +
          (20010957948392259123713 / 48828125000000000000 : ℝ) * x ^ 4 +
          (219723135326344173 / 1953125000000000 : ℝ) * x ^ 5 +
          (1288247716143 / 122070312500 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) (3
          + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-1094838937233 / 62500000 : ℝ) * X ^ 2 + (-4576265476707 / 250000000 :
        ℝ) * X * Y +
      (-27711 / 5 : ℝ) * Y ^ 2 + (-3284838937233 / 312500000 : ℝ) * x * X ^ 2 +
      (-12592265476707 / 1250000000 : ℝ) * x * X * Y + (-70671 / 25 : ℝ) * x * Y ^ 2 +
      (-10512 / 5 : ℝ) * x ^ 2 * X ^ 2 + (-48384 / 25 : ℝ) * x ^ 2 * X * Y +
      (-13032 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-3504 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-3264 / 25 : ℝ) * x ^ 3 * X * Y + (-888 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert1_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-16560763591746731 / 12500000000000 : ℝ) + (-3364497 / 6250 : ℝ) * x +
        (-3364497 / 6250 : ℝ) * t + (-3364497 / 62500 : ℝ) * x ^ 2 +
        (-3364497 / 31250 : ℝ) * x * t + (-3364497 / 62500 : ℝ) * t ^ 2) +
        √2 * (((364946312411 / 250000000 : ℝ) + (1094946312411 / 1250000000 : ℝ) * x +
          (1094946312411 / 1250000000 : ℝ) * t + (876 / 5 : ℝ) * x ^ 2 + (1752 / 5 : ℝ) * x * t +
          (876 / 5 : ℝ) * t ^ 2 + (292 / 25 : ℝ) * x ^ 3 + (876 / 25 : ℝ) * x ^ 2 * t +
          (876 / 25 : ℝ) * x * t ^ 2 + (292 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-13554 / 25 : ℝ) + (-5318 / 25 : ℝ) * x + (-1054 / 5 : ℝ) * t +
        (-539 / 25 : ℝ) * x ^ 2 + (-1054 / 25 : ℝ) * x * t + (-527 / 25 : ℝ) * t ^ 2) +
        √2 * (((9237 / 20 : ℝ) + (23557 / 100 : ℝ) * x + (23237 / 100 : ℝ) * t +
          (1086 / 25 : ℝ) * x ^ 2 + (2116 / 25 : ℝ) * x * t + (42 : ℝ) * t ^ 2 +
          (74 / 25 : ℝ) * x ^ 3 + (214 / 25 : ℝ) * x ^ 2 * t + (42 / 5 : ℝ) * x * t ^ 2 +
          (14 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-163161898101963849 / 200000000000000 : ℝ) + (-10191113 / 31250 : ℝ) * x +
        (-40563 / 125 : ℝ) * t + (-4106663 / 125000 : ℝ) * x ^ 2 + (-40563 / 625 : ℝ) * x * t +
        (-40563 / 1250 : ℝ) * t ^ 2) +
        √2 * (((1525421825569 / 2000000000 : ℝ) + (4197421825569 / 10000000000 : ℝ) * x +
          (4165421825569 / 10000000000 : ℝ) * t + (2016 / 25 : ℝ) * x ^ 2 +
          (3976 / 25 : ℝ) * x * t + (396 / 5 : ℝ) * t ^ 2 + (136 / 25 : ℝ) * x ^ 3 +
          (16 : ℝ) * x ^ 2 * t + (396 / 25 : ℝ) * x * t ^ 2 + (132 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((18489675271362063357407 / 25000000000000000000 : ℝ) +
        (87558852507865525357407 / 125000000000000000000 : ℝ) * x +
        (87558852507865525357407 / 125000000000000000000 : ℝ) * t +
        (24242283015903 / 125000000000 : ℝ) * x ^ 2 +
        (24242283015903 / 62500000000 : ℝ) * x * t +
        (24242283015903 / 125000000000 : ℝ) * t ^ 2 +
        (10323759005301 / 625000000000 : ℝ) * x ^ 3 +
        (30971277015903 / 625000000000 : ℝ) * x ^ 2 * t +
        (30971277015903 / 625000000000 : ℝ) * x * t ^ 2 +
        (10323759005301 / 625000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((221989067561169 / 2000000000000 : ℝ) + (1204262888875009 / 10000000000000 : ℝ) * x +
        (1178208054879169 / 10000000000000 : ℝ) * t +
        (49841796436691 / 1250000000000 : ℝ) * x ^ 2 +
        (48461897449373 / 625000000000 : ℝ) * x * t + (1915848480977 / 50000000000 : ℝ) * t ^ 2 +
        (5232590180769 / 1250000000000 : ℝ) * x ^ 3 +
        (15132085117359 / 1250000000000 : ℝ) * x ^ 2 * t +
        (2969848480977 / 250000000000 : ℝ) * x * t ^ 2 +
        (989949493659 / 250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((9507572977650169058349349497105199 / 40000000000000000000000000000 : ℝ) +
      (6447507728939461069179699 / 25000000000000000000 : ℝ) * x +
      (1292030966057605452951439 / 5000000000000000000 : ℝ) * t +
      (5763757518429709555162691 / 50000000000000000000 : ℝ) * x ^ 2 +
      (5766785130232965452951439 / 25000000000000000000 : ℝ) * x * t +
      (5762335326055365452951439 / 50000000000000000000 : ℝ) * t ^ 2 +
      (216549562854779 / 7812500000 : ℝ) * x ^ 3 +
      (129618557492453 / 1562500000 : ℝ) * x ^ 2 * t +
      (32327504506517 / 390625000 : ℝ) * x * t ^ 2 + (21509701124993 / 781250000 : ℝ) * t ^ 3 +
      (60187892883499 / 15625000000 : ℝ) * x ^ 4 +
      (119676130440261 / 7812500000 : ℝ) * x ^ 3 * t +
      (357218934940233 / 15625000000 : ℝ) * x ^ 2 * t ^ 2 +
      (59321701124993 / 3906250000 : ℝ) * x * t ^ 3 +
      (59209701124993 / 15625000000 : ℝ) * t ^ 4 + (37152 / 125 : ℝ) * x ^ 5 +
      (920992 / 625 : ℝ) * x ^ 4 * t + (365632 / 125 : ℝ) * x ^ 3 * t ^ 2 +
      (1817664 / 625 : ℝ) * x ^ 2 * t ^ 3 + (905696 / 625 : ℝ) * x * t ^ 4 +
      (36192 / 125 : ℝ) * t ^ 5 + (6224 / 625 : ℝ) * x ^ 6 + (37024 / 625 : ℝ) * x ^ 5 * t +
      (91792 / 625 : ℝ) * x ^ 4 * t ^ 2 + (121536 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (90704 / 625 : ℝ) * x ^ 2 * t ^ 4 + (36192 / 625 : ℝ) * x * t ^ 5 +
      (6032 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((31774132360969000751978144919 / 200000000000000000000000 : ℝ) +
        (163831598650564841055978144919 / 1000000000000000000000000 : ℝ) * x +
        (164468830451860250591978144919 / 1000000000000000000000000 : ℝ) * t +
        (41600815743927775413 / 625000000000000 : ℝ) * x ^ 2 +
        (41772861784461146249 / 312500000000000 : ℝ) * x * t +
        (8367778778408421869 / 125000000000000 : ℝ) * t ^ 2 +
        (335555491021826363 / 25000000000000 : ℝ) * x ^ 3 +
        (25260665287817940321 / 625000000000000 : ℝ) * x ^ 2 * t +
        (25310693706408421869 / 625000000000000 : ℝ) * x * t ^ 2 +
        (8442138926136140623 / 625000000000000 : ℝ) * t ^ 3 + (1052381721 / 781250 : ℝ) * x ^ 4 +
        (2112548002 / 390625 : ℝ) * x ^ 3 * t + (3175322511 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
        (2119174622 / 390625 : ℝ) * x * t ^ 3 + (8479319 / 6250 : ℝ) * t ^ 4 +
        (8393661 / 156250 : ℝ) * x ^ 5 + (210899557 / 781250 : ℝ) * x ^ 4 * t +
        (211491629 / 390625 : ℝ) * x ^ 3 * t ^ 2 + (211819193 / 390625 : ℝ) * x ^ 2 * t ^ 3 +
        (8479319 / 31250 : ℝ) * x * t ^ 4 + (8479319 / 156250 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((369895524270064937826239 / 4000000000000000000 : ℝ) +
      (1081584883839904937826239 / 10000000000000000000 : ℝ) * x +
      (1083685254269504937826239 / 10000000000000000000 : ℝ) * t +
      (5148487766474864937826239 / 100000000000000000000 : ℝ) * x ^ 2 +
      (5150003433408064937826239 / 50000000000000000000 : ℝ) * x * t +
      (5145244174267264937826239 / 100000000000000000000 : ℝ) * t ^ 2 +
      (40764052043691 / 3125000000 : ℝ) * x ^ 3 +
      (121963283913293 / 3125000000 : ℝ) * x ^ 2 * t +
      (30411993779897 / 781250000 : ℝ) * x * t ^ 2 + (20232371624993 / 1562500000 : ℝ) * t ^ 3 +
      (14729483762267 / 7812500000 : ℝ) * x ^ 4 +
      (117126306674061 / 15625000000 : ℝ) * x ^ 3 * t +
      (349559793174033 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (58044371624993 / 7812500000 : ℝ) * x * t ^ 3 +
      (57932371624993 / 31250000000 : ℝ) * t ^ 4 + (18576 / 125 : ℝ) * x ^ 5 +
      (460496 / 625 : ℝ) * x ^ 4 * t + (182816 / 125 : ℝ) * x ^ 3 * t ^ 2 +
      (908832 / 625 : ℝ) * x ^ 2 * t ^ 3 + (452848 / 625 : ℝ) * x * t ^ 4 +
      (18096 / 125 : ℝ) * t ^ 5 + (3112 / 625 : ℝ) * x ^ 6 + (18512 / 625 : ℝ) * x ^ 5 * t +
      (45896 / 625 : ℝ) * x ^ 4 * t ^ 2 + (60768 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (45352 / 625 : ℝ) * x ^ 2 * t ^ 4 + (18096 / 625 : ℝ) * x * t ^ 5 +
      (3016 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((130122798525561733477141816386155422639 / 10000000000000000000000000000000000 : ℝ) +
          (1310372019977636904911731333933855672639 / 50000000000000000000000000000000000 : ℝ) * x +
          (1290607129886179025134344191149855672639 / 50000000000000000000000000000000000 : ℝ) * t +
          (660726557461864015964316586853 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (650453322645095339819826149369 / 15625000000000000000000000 : ℝ) * x * t +
          (128600603985883735721310490589 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (10920573740057281642398548803 / 1250000000000000000000000 : ℝ) * x ^ 3 +
          (806172377610369130088217463801 / 31250000000000000000000000 : ℝ) * x ^ 2 * t +
          (796464044878914993670380615589 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (263438676757827044034126871863 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (76055107076797237201 / 39062500000000000 : ℝ) * x ^ 4 +
          (74905312160146965881 / 9765625000000000 : ℝ) * x ^ 3 * t +
          (221994460675955413191 / 19531250000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (73380115525384751991 / 9765625000000000 : ℝ) * x * t ^ 3 +
          (584615626022539039 / 312500000000000 : ℝ) * t ^ 4 +
          (1728478538788996341 / 7812500000000000 : ℝ) * x ^ 5 +
          (42649149309533306717 / 39062500000000000 : ℝ) * x ^ 4 * t +
          (42175283496918034149 / 19531250000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (41824121224350662033 / 19531250000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1664661603522679039 / 1562500000000000 : ℝ) * x * t ^ 4 +
          (1662421603522679039 / 7812500000000000 : ℝ) * t ^ 5 + (6224 / 625 : ℝ) * x ^ 6 +
          (37024 / 625 : ℝ) * x ^ 5 * t + (91792 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (121536 / 625 : ℝ) * x ^ 3 * t ^ 3 + (90704 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (36192 / 625 : ℝ) * x * t ^ 5 + (6032 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert1Alpha (51815 / 100000) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t)
      X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

/-- Every unitary `ℤ₂`-odd block above the gap pairs nonnegatively with `mixedCert1Alpha`. -/
theorem mixedCert1_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51815 / 100000) 1 Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedCert1Alpha B.vec :=
  mixedOdd_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun _ ht => mixedCert1_OS_O1 hx ht,
      fun _ ht => mixedCert1_OS_O4 hx ht, mixedCert1_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedCert1_OElo_O1 hx ht,
      fun _ ht => mixedCert1_OElo_O4 hx ht, mixedCert1_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedCert1_OEhi_O1 hx ht,
      fun _ ht => mixedCert1_OEhi_O4 hx ht, mixedCert1_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedCert1_OOlo_O1 hx ht,
      fun _ ht => mixedCert1_OOlo_O4 hx ht, mixedCert1_OOlo_O3 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedCert1_OOhi_O1 hx ht,
      fun _ ht => mixedCert1_OOhi_O4 hx ht, mixedCert1_OOhi_O3 hx⟩)
    B hgap

/-- Every unitary `ℤ₂`-even block above the gap pairs nonnegatively with `mixedCert1Alpha`. -/
theorem mixedCert1_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51815 / 100000) 1 Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedCert1Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedCert1_ES_E1 hx X Y,
      fun _ ht X Y => mixedCert1_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedCert1_EElo_E1 hx X Y,
      fun _ ht X Y => mixedCert1_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedCert1_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedCert1_EEhi_E2 hx ht X Y⟩)
    B hgap x y

end MixedCert1Continuum

/-! ## J. Certificate 2: Continuum Positivity at `(Δ_σ, Δ_ε) = (0.51815, 1.01815)`

Same method as Section I. -/

section MixedCert2Continuum

theorem mixedCert2_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) (-1) (3 + x + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) (-1) (3 + x
      + t) =
      ((318751332502853 / 25000000000000 : ℝ) + (577983 / 62500 : ℝ) * x +
      (649233 / 62500 : ℝ) * t + (168911 / 125000 : ℝ) * x ^ 2 + (216411 / 62500 : ℝ) * x * t +
      (216411 / 125000 : ℝ) * t ^ 2) +
      √2 * (((1194420921 / 2500000000 : ℝ) + (3998140307 / 2500000000 : ℝ) * x +
        (3998140307 / 2500000000 : ℝ) * t + (18 / 25 : ℝ) * x ^ 2 + (36 / 25 : ℝ) * x * t +
        (18 / 25 : ℝ) * t ^ 2 + (2 / 25 : ℝ) * x ^ 3 + (6 / 25 : ℝ) * x ^ 2 * t +
        (6 / 25 : ℝ) * x * t ^ 2 + (2 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3356429951594196634277 / 250000000000000000000 : ℝ) +
      (2877354424641755544759 / 250000000000000000000 : ℝ) * x +
      (3162354424641755544759 / 250000000000000000000 : ℝ) * t +
      (2961902206133 / 1250000000000 : ℝ) * x ^ 2 + (3436902206133 / 625000000000 : ℝ) * x * t +
      (3436902206133 / 1250000000000 : ℝ) * t ^ 2 + (141421356237 / 1250000000000 : ℝ) * x ^ 3 +
      (424264068711 / 1250000000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1250000000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) 1 (3 + x + 2 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) 1 (3 + x + 2
      + t) =
      ((-76679946284726779 / 25000000000000 : ℝ) + (-38327787 / 31250 : ℝ) * x +
      (-15301647 / 12500 : ℝ) * t + (-15399873 / 125000 : ℝ) * x ^ 2 +
      (-15301647 / 62500 : ℝ) * x * t + (-15301647 / 125000 : ℝ) * t ^ 2) +
      √2 * (((1451679008899 / 500000000 : ℝ) + (4007679008899 / 2500000000 : ℝ) * x +
        (4001679008899 / 2500000000 : ℝ) * t + (7682 / 25 : ℝ) * x ^ 2 +
        (15312 / 25 : ℝ) * x * t + (306 : ℝ) * t ^ 2 + (514 / 25 : ℝ) * x ^ 3 +
        (1534 / 25 : ℝ) * x ^ 2 * t + (306 / 5 : ℝ) * x * t ^ 2 + (102 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((51938521689827014153063 / 50000000000000000000 : ℝ) +
      (260149104801052572153063 / 250000000000000000000 : ℝ) * x +
      (259889932663630572153063 / 250000000000000000000 : ℝ) * t +
      (389200699306317 / 1250000000000 : ℝ) * x ^ 2 +
      (97086120418809 / 156250000000 : ℝ) * x * t + (15516808704261 / 50000000000 : ℝ) * t ^ 2 +
      (36345288552909 / 1250000000000 : ℝ) * x ^ 3 +
      (108470180233779 / 1250000000000 : ℝ) * x ^ 2 * t +
      (21637467504261 / 250000000000 : ℝ) * x * t ^ 2 +
      (7212489168087 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) *
          x) 1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) 1
          (3 + x + 0 + 2) =
      ((-1536644286701941011 / 12500000000000 : ℝ) + (-18769022216697 / 312500000 : ℝ) * x +
      (-599518857 / 62500 : ℝ) * x ^ 2 + (-12336 / 25 : ℝ) * x ^ 3) +
      √2 * (((543289220811960337 / 6250000000000 : ℝ) + (53241248840091 / 1250000000 : ℝ) * x +
        (215209619 / 31250 : ℝ) * x ^ 2 + (9252 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4355037026697 / 125000000 : ℝ) + (-12023037026697 / 625000000 : ℝ) * x +
      (-92184 / 25 : ℝ) * x ^ 2 + (-6168 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((484101073346659191571869 / 625000000000000000000000 : ℝ) +
      (21840732038472358497567 / 125000000000000000000 : ℝ) * x +
      (459293344228043703 / 3125000000000000 : ℝ) * x ^ 2 +
      (18707596976181 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) (-1) (3 + x
        + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) (-1)
      (3 + x + t) =
      ((261751332502853 / 25000000000000 : ℝ) + (577983 / 62500 : ℝ) * x +
      (649233 / 62500 : ℝ) * t + (168911 / 125000 : ℝ) * x ^ 2 + (216411 / 62500 : ℝ) * x * t +
      (216411 / 125000 : ℝ) * t ^ 2) +
      √2 * (((1194420921 / 2500000000 : ℝ) + (3998140307 / 2500000000 : ℝ) * x +
        (3998140307 / 2500000000 : ℝ) * t + (18 / 25 : ℝ) * x ^ 2 + (36 / 25 : ℝ) * x * t +
        (18 / 25 : ℝ) * t ^ 2 + (2 / 25 : ℝ) * x ^ 3 + (6 / 25 : ℝ) * x ^ 2 * t +
        (6 / 25 : ℝ) * x * t ^ 2 + (2 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2786429951594196634277 / 250000000000000000000 : ℝ) +
      (2877354424641755544759 / 250000000000000000000 : ℝ) * x +
      (3162354424641755544759 / 250000000000000000000 : ℝ) * t +
      (2961902206133 / 1250000000000 : ℝ) * x ^ 2 + (3436902206133 / 625000000000 : ℝ) * x * t +
      (3436902206133 / 1250000000000 : ℝ) * t ^ 2 + (141421356237 / 1250000000000 : ℝ) * x ^ 3 +
      (424264068711 / 1250000000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1250000000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) 1 (3 + x +
        2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) 1 (3 +
      x + 2 + t) =
      ((-76797817484726779 / 25000000000000 : ℝ) + (-38327787 / 31250 : ℝ) * x +
      (-15301647 / 12500 : ℝ) * t + (-15399873 / 125000 : ℝ) * x ^ 2 +
      (-15301647 / 62500 : ℝ) * x * t + (-15301647 / 125000 : ℝ) * t ^ 2) +
      √2 * (((1454079008899 / 500000000 : ℝ) + (4010079008899 / 2500000000 : ℝ) * x +
        (4004079008899 / 2500000000 : ℝ) * t + (7682 / 25 : ℝ) * x ^ 2 +
        (15312 / 25 : ℝ) * x * t + (306 : ℝ) * t ^ 2 + (514 / 25 : ℝ) * x ^ 3 +
        (1534 / 25 : ℝ) * x ^ 2 * t + (306 / 5 : ℝ) * x * t ^ 2 + (102 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((52042190544795814153063 / 50000000000000000000 : ℝ) +
      (260488516056021372153063 / 250000000000000000000 : ℝ) * x +
      (260229343918599372153063 / 250000000000000000000 : ℝ) * t +
      (389200699306317 / 1250000000000 : ℝ) * x ^ 2 +
      (97086120418809 / 156250000000 : ℝ) * x * t + (15516808704261 / 50000000000 : ℝ) * t ^ 2 +
      (36345288552909 / 1250000000000 : ℝ) * x ^ 3 +
      (108470180233779 / 1250000000000 : ℝ) * x ^ 2 * t +
      (21637467504261 / 250000000000 : ℝ) * x * t ^ 2 +
      (7212489168087 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) 1 (3 + x +
        0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x
          + x ^ 2) 1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) 1 (3 +
      x + 0) +
      (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^
          2) 1 (3 + x + 0 + 2) =
      ((-1539145127501941011 / 12500000000000 : ℝ) + (-18776222216697 / 312500000 : ℝ) * x +
      (-599518857 / 62500 : ℝ) * x ^ 2 + (-12336 / 25 : ℝ) * x ^ 3) +
      √2 * (((544170834411960337 / 6250000000000 : ℝ) + (53262848840091 / 1250000000 : ℝ) * x +
        (215209619 / 31250 : ℝ) * x ^ 2 + (9252 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4362237026697 / 125000000 : ℝ) + (-12030237026697 / 625000000 : ℝ) * x +
      (-92184 / 25 : ℝ) * x ^ 2 + (-6168 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((121052062330682391571869 / 625000000000000000000000 : ℝ) +
      (22015433333191558497567 / 125000000000000000000 : ℝ) * x +
      (459293344228043703 / 3125000000000000 : ℝ) * x ^ 2 +
      (18707596976181 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2) (-1) (3
        + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2)
      (-1) (3 + x + t) =
      ((261751332502853 / 25000000000000 : ℝ) + (459233 / 62500 : ℝ) * x +
      (649233 / 62500 : ℝ) * t + (121411 / 125000 : ℝ) * x ^ 2 + (216411 / 62500 : ℝ) * x * t +
      (216411 / 125000 : ℝ) * t ^ 2) +
      √2 * (((1194420921 / 2500000000 : ℝ) + (3998140307 / 2500000000 : ℝ) * x +
        (3998140307 / 2500000000 : ℝ) * t + (18 / 25 : ℝ) * x ^ 2 + (36 / 25 : ℝ) * x * t +
        (18 / 25 : ℝ) * t ^ 2 + (2 / 25 : ℝ) * x ^ 3 + (6 / 25 : ℝ) * x ^ 2 * t +
        (6 / 25 : ℝ) * x * t ^ 2 + (2 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2786429951594196634277 / 250000000000000000000 : ℝ) +
      (2402354424641755544759 / 250000000000000000000 : ℝ) * x +
      (3162354424641755544759 / 250000000000000000000 : ℝ) * t +
      (2486902206133 / 1250000000000 : ℝ) * x ^ 2 + (3436902206133 / 625000000000 : ℝ) * x * t +
      (3436902206133 / 1250000000000 : ℝ) * t ^ 2 + (141421356237 / 1250000000000 : ℝ) * x ^ 3 +
      (424264068711 / 1250000000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1250000000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2) 1 (3 +
        x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2) 1
      (3 + x + 2 + t) =
      ((-76797817484726779 / 25000000000000 : ℝ) + (-76901139 / 62500 : ℝ) * x +
      (-15301647 / 12500 : ℝ) * t + (-15498099 / 125000 : ℝ) * x ^ 2 +
      (-15301647 / 62500 : ℝ) * x * t + (-15301647 / 125000 : ℝ) * t ^ 2) +
      √2 * (((1454079008899 / 500000000 : ℝ) + (4020079008899 / 2500000000 : ℝ) * x +
        (4004079008899 / 2500000000 : ℝ) * t + (7722 / 25 : ℝ) * x ^ 2 +
        (15332 / 25 : ℝ) * x * t + (306 : ℝ) * t ^ 2 + (518 / 25 : ℝ) * x ^ 3 +
        (1538 / 25 : ℝ) * x ^ 2 * t + (306 / 5 : ℝ) * x * t ^ 2 + (102 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((52042190544795814153063 / 50000000000000000000 : ℝ) +
      (260920469618391372153063 / 250000000000000000000 : ℝ) * x +
      (260229343918599372153063 / 250000000000000000000 : ℝ) * t +
      (391046866431057 / 1250000000000 : ℝ) * x ^ 2 +
      (389051588456421 / 625000000000 : ℝ) * x * t + (15516808704261 / 50000000000 : ℝ) * t ^ 2 +
      (36628131265383 / 1250000000000 : ℝ) * x ^ 3 +
      (108753022946253 / 1250000000000 : ℝ) * x ^ 2 * t +
      (21637467504261 / 250000000000 : ℝ) * x * t ^ 2 +
      (7212489168087 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2) 1 (3 +
        x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x
          + 2 * x ^ 2) 1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2) 1
      (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 *
          x ^ 2) 1 (3 + x + 0 + 2) =
      ((-1539145127501941011 / 12500000000000 : ℝ) + (-18828323066697 / 312500000 : ℝ) * x +
      (-602802891 / 62500 : ℝ) * x ^ 2 + (-12432 / 25 : ℝ) * x ^ 3) +
      √2 * (((544170834411960337 / 6250000000000 : ℝ) + (53409784440091 / 1250000000 : ℝ) * x +
        (216394297 / 31250 : ℝ) * x ^ 2 + (9324 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4362237026697 / 125000000 : ℝ) + (-12060237026697 / 625000000 : ℝ) * x +
      (-92664 / 25 : ℝ) * x ^ 2 + (-6216 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((121052062330682391571869 / 625000000000000000000000 : ℝ) +
      (21954925164688895697567 / 125000000000000000000 : ℝ) * x +
      (462630413692180389 / 3125000000000000 : ℝ) * x ^ 2 +
      (18853181388447 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OOlo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (x + x ^ 2) (-1) (2 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (x + x ^ 2) (-1) (2 + x +
      t) =
      ((102340332502853 / 25000000000000 : ℝ) + (102268 / 15625 : ℝ) * x +
      (216411 / 31250 : ℝ) * t + (168911 / 125000 : ℝ) * x ^ 2 + (216411 / 62500 : ℝ) * x * t +
      (216411 / 125000 : ℝ) * t ^ 2) +
      √2 * (((998140307 / 2500000000 : ℝ) * x + (998140307 / 2500000000 : ℝ) * t +
        (12 / 25 : ℝ) * x ^ 2 + (24 / 25 : ℝ) * x * t + (12 / 25 : ℝ) * t ^ 2 +
        (2 / 25 : ℝ) * x ^ 3 + (6 / 25 : ℝ) * x ^ 2 * t + (6 / 25 : ℝ) * x * t ^ 2 +
        (2 / 25 : ℝ) * t ^ 3) -
        ((601859693 / 1250000000 : ℝ))) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((213292924232609342533 / 62500000000000000000 : ℝ) +
      (1777446355930755544759 / 250000000000000000000 : ℝ) * x +
      (1872446355930755544759 / 250000000000000000000 : ℝ) * t +
      (1268819068711 / 625000000000 : ℝ) * x ^ 2 + (1506319068711 / 312500000000 : ℝ) * x * t +
      (1506319068711 / 625000000000 : ℝ) * t ^ 2 + (141421356237 / 1250000000000 : ℝ) * x ^ 3 +
      (424264068711 / 1250000000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1250000000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (x + x ^ 2) 1 (2 + x + 2 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (x + x ^ 2) 1 (2 + x + 2 +
      t) =
      ((-49136981684726779 / 25000000000000 : ℝ) + (-61255701 / 62500 : ℝ) * x +
      (-15301647 / 15625 : ℝ) * t + (-15399873 / 125000 : ℝ) * x ^ 2 +
      (-15301647 / 62500 : ℝ) * x * t + (-15301647 / 125000 : ℝ) * t ^ 2) +
      √2 * (((992679008899 / 625000000 : ℝ) + (2626279008899 / 2500000000 : ℝ) * x +
        (2624679008899 / 2500000000 : ℝ) * t + (1228 / 5 : ℝ) * x ^ 2 +
        (12244 / 25 : ℝ) * x * t + (1224 / 5 : ℝ) * t ^ 2 + (514 / 25 : ℝ) * x ^ 3 +
        (1534 / 25 : ℝ) * x ^ 2 * t + (306 / 5 : ℝ) * x * t ^ 2 + (102 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((17543557534680624653063 / 62500000000000000000 : ℝ) +
      (126389135295260772153063 / 250000000000000000000 : ℝ) * x +
      (126359313125281572153063 / 250000000000000000000 : ℝ) * t +
      (28016483364759 / 125000000000 : ℝ) * x ^ 2 +
      (279874301441457 / 625000000000 : ℝ) * x * t + (13986644004261 / 62500000000 : ℝ) * t ^ 2 +
      (36345288552909 / 1250000000000 : ℝ) * x ^ 3 +
      (108470180233779 / 1250000000000 : ℝ) * x ^ 2 * t +
      (21637467504261 / 250000000000 : ℝ) * x * t ^ 2 +
      (7212489168087 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (x + x ^
          2) 1 (2 + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (x + x ^ 2) 1 (2
          + x + 1 + 2) =
      ((-1536644286701941011 / 12500000000000 : ℝ) + (-18748181876697 / 312500000 : ℝ) * x +
      (-599038857 / 62500 : ℝ) * x ^ 2 + (-12336 / 25 : ℝ) * x ^ 3) +
      √2 * (((543289220811960337 / 6250000000000 : ℝ) + (53182474600091 / 1250000000 : ℝ) * x +
        (215029619 / 31250 : ℝ) * x ^ 2 + (9252 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4355037026697 / 125000000 : ℝ) + (-12011037026697 / 625000000 : ℝ) * x +
      (-92088 / 25 : ℝ) * x ^ 2 + (-6168 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((484101073346659191571869 / 625000000000000000000000 : ℝ) +
      (21864935305873423617567 / 125000000000000000000 : ℝ) * x +
      (457837500105383703 / 3125000000000000 : ℝ) * x ^ 2 +
      (18707596976181 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OOhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (4 * x + 2 * x ^ 2) (-1) (2 + x
        + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (4 * x + 2 * x ^ 2) (-1)
      (2 + x + t) =
      ((102340332502853 / 25000000000000 : ℝ) + (168911 / 31250 : ℝ) * x +
      (216411 / 31250 : ℝ) * t + (121411 / 125000 : ℝ) * x ^ 2 + (216411 / 62500 : ℝ) * x * t +
      (216411 / 125000 : ℝ) * t ^ 2) +
      √2 * (((998140307 / 2500000000 : ℝ) * x + (998140307 / 2500000000 : ℝ) * t +
        (12 / 25 : ℝ) * x ^ 2 + (24 / 25 : ℝ) * x * t + (12 / 25 : ℝ) * t ^ 2 +
        (2 / 25 : ℝ) * x ^ 3 + (6 / 25 : ℝ) * x ^ 2 * t + (6 / 25 : ℝ) * x * t ^ 2 +
        (2 / 25 : ℝ) * t ^ 3) -
        ((601859693 / 1250000000 : ℝ))) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((213292924232609342533 / 62500000000000000000 : ℝ) +
      (1492446355930755544759 / 250000000000000000000 : ℝ) * x +
      (1872446355930755544759 / 250000000000000000000 : ℝ) * t +
      (1031319068711 / 625000000000 : ℝ) * x ^ 2 + (1506319068711 / 312500000000 : ℝ) * x * t +
      (1506319068711 / 625000000000 : ℝ) * t ^ 2 + (141421356237 / 1250000000000 : ℝ) * x ^ 3 +
      (424264068711 / 1250000000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1250000000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (4 * x + 2 * x ^ 2) 1 (2 + x +
        2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (4 * x + 2 * x ^ 2) 1 (2 +
      x + 2 + t) =
      ((-49136981684726779 / 25000000000000 : ℝ) + (-3070152 / 3125 : ℝ) * x +
      (-15301647 / 15625 : ℝ) * t + (-15498099 / 125000 : ℝ) * x ^ 2 +
      (-15301647 / 62500 : ℝ) * x * t + (-15301647 / 125000 : ℝ) * t ^ 2) +
      √2 * (((992679008899 / 625000000 : ℝ) + (2631079008899 / 2500000000 : ℝ) * x +
        (2624679008899 / 2500000000 : ℝ) * t + (6168 / 25 : ℝ) * x ^ 2 +
        (12256 / 25 : ℝ) * x * t + (1224 / 5 : ℝ) * t ^ 2 + (518 / 25 : ℝ) * x ^ 3 +
        (1538 / 25 : ℝ) * x ^ 2 * t + (306 / 5 : ℝ) * x * t ^ 2 + (102 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((17543557534680624653063 / 62500000000000000000 : ℝ) +
      (126478601805198372153063 / 250000000000000000000 : ℝ) * x +
      (126359313125281572153063 / 250000000000000000000 : ℝ) * t +
      (70290618158727 / 312500000000 : ℝ) * x ^ 2 + (35037320688771 / 78125000000 : ℝ) * x * t +
      (13986644004261 / 62500000000 : ℝ) * t ^ 2 + (36628131265383 / 1250000000000 : ℝ) * x ^ 3 +
      (108753022946253 / 1250000000000 : ℝ) * x ^ 2 * t +
      (21637467504261 / 250000000000 : ℝ) * x * t ^ 2 +
      (7212489168087 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (4 * x + 2 * x ^ 2) 1 (2 + x +
        1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (4 * x + 2
          * x ^ 2) 1 (2 + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (4 * x + 2 * x ^ 2) 1 (2 +
      x + 1) +
      (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (4 * x + 2 * x ^
          2) 1 (2 + x + 1 + 2) =
      ((-1536644286701941011 / 12500000000000 : ℝ) + (-18779442386697 / 312500000 : ℝ) * x +
      (-601842891 / 62500 : ℝ) * x ^ 2 + (-12432 / 25 : ℝ) * x ^ 3) +
      √2 * (((543289220811960337 / 6250000000000 : ℝ) + (53270635960091 / 1250000000 : ℝ) * x +
        (216034297 / 31250 : ℝ) * x ^ 2 + (9324 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4355037026697 / 125000000 : ℝ) + (-12029037026697 / 625000000 : ℝ) * x +
      (-92472 / 25 : ℝ) * x ^ 2 + (-6216 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((484101073346659191571869 / 625000000000000000000000 : ℝ) +
      (21828630404771825937567 / 125000000000000000000 : ℝ) * x +
      (459718725446860389 / 3125000000000000 : ℝ) * x ^ 2 +
      (18853181388447 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000)
          ((3 + x) * x) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-2238481699445099973 / 31250000000000 : ℝ) + (-3661708619553 / 97656250 : ℝ) *
      x +
        (-988578851 / 156250 : ℝ) * x ^ 2 + (-42624 / 125 : ℝ) * x ^ 3) +
        √2 * (((197883566794783701 / 3906250000000 : ℝ) + (83188089632913 / 3125000000 : ℝ) * x +
          (355218048 / 78125 : ℝ) * x ^ 2 + (31672 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2482109125065302141 / 125000000000000 : ℝ) + (-7042603283877 / 781250000 : ℝ)
      * x +
        (-848679167 / 625000 : ℝ) * x ^ 2 + (-8352 / 125 : ℝ) * x ^ 3) +
        √2 * (((219391457815884117 / 15625000000000 : ℝ) + (79786668587621 / 12500000000 : ℝ) * x +
          (75726729 / 78125 : ℝ) * x ^ 2 + (6206 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-9607153781605760041 / 250000000000000 : ℝ) + (-28892368965177 / 1562500000 :
      ℝ) * x +
        (-3640396467 / 1250000 : ℝ) * x ^ 2 + (-18576 / 125 : ℝ) * x ^ 3) +
        √2 * (((849143649341886417 / 31250000000000 : ℝ) + (327607253562521 / 25000000000 : ℝ) * x +
          (325736829 / 156250 : ℝ) * x ^ 2 + (13803 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((3941150069540389982293137 / 390625000000000000000000 : ℝ) +
        (47104876082075933028381 / 312500000000000000000 : ℝ) * x +
        (6300590297029417 / 61035156250000 : ℝ) * x ^ 2 +
        (27087149342283 / 1562500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((273447818628904867187729 / 1562500000000000000000000 : ℝ) +
        (15373627090207089342177 / 1250000000000000000000 : ℝ) * x +
        (100887131071758773 / 7812500000000000 : ℝ) * x ^ 2 +
        (21230468403411 / 6250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-6780863432251166337862458813281645569 / 62500000000000000000000000000 : ℝ) +
      (-5953580728025806459002836357121 / 97656250000000000000000 : ℝ) * x +
      (-572506838487044578283874603 / 62500000000000000000 : ℝ) * x ^ 2 +
      (43904118997140294897 / 48828125000000 : ℝ) * x ^ 3 +
      (126581581779549613 / 312500000000 : ℝ) * x ^ 4 + (410576719356 / 9765625 : ℝ) * x ^ 5 +
      (22995118 / 15625 : ℝ) * x ^ 6) +
      √2 * (((299674660483498851847579809939001641 / 3906250000000000000000000000 : ℝ) +
        (134714624505219437696653480903889 / 3125000000000000000000000 : ℝ) * x +
        (25302471133008011666164917 / 3906250000000000000 : ℝ) * x ^ 2) -
        ((993095265661983236173 / 1562500000000000 : ℝ) * x ^ 3 +
        (5592144292827057 / 19531250000 : ℝ) * x ^ 4 + (2320814726751 / 78125000 : ℝ) * x ^ 5 +
        (16240032 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((-26421510067024955260077954587065617 / 976562500000000000000000000 :
          ℝ) +
      (-5871804278751881952246283712121 / 390625000000000000000000 : ℝ) * x +
      (-1348109617744714772785886497 / 625000000000000000000 : ℝ) * x ^ 2 +
      (12654372271189634193 / 48828125000000 : ℝ) * x ^ 3 +
      (165686969886749789 / 1562500000000 : ℝ) * x ^ 4 + (106754716089 / 9765625 : ℝ) * x ^ 5 +
      (6033623 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((463869128175676702344662019505738584917 / 390625000000000000000000000000000000000
            : ℝ) +
          (66572803747295546182322867763027705693 / 312500000000000000000000000000000000 : ℝ) * x +
          (142043233506412941544377898537329 / 390625000000000000000000000000 : ℝ) * x ^ 2 +
          (24150723697181766997039601413 / 78125000000000000000000000 : ℝ) * x ^ 3 +
          (143127975995632563934217 / 976562500000000000000 : ℝ) * x ^ 4 +
          (124304625275100338631 / 3906250000000000000 : ℝ) * x ^ 5 +
          (44132018929381 / 24414062500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 +
          x) * x) (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-1691473534731 / 78125000 : ℝ) * X ^ 2 + (-6726127811427 / 312500000 :
        ℝ) * X * Y +
      (-1673071505127 / 312500000 : ℝ) * Y ^ 2 + (-5052973534731 / 390625000 : ℝ) * x * X ^ 2 +
      (-18273127811427 / 1562500000 : ℝ) * x * X * Y +
      (-4220071505127 / 1562500000 : ℝ) * x * Y ^ 2 + (-321696 / 125 : ℝ) * x ^ 2 * X ^ 2 +
      (-277632 / 125 : ℝ) * x ^ 2 * X * Y + (-61632 / 125 : ℝ) * x ^ 2 * Y ^ 2 +
      (-21312 / 125 : ℝ) * x ^ 3 * X ^ 2 + (-18576 / 125 : ℝ) * x ^ 3 * X * Y +
      (-4176 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert2_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) (3 + x + 2 + t)
        X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-8532994987479439 / 6250000000000 : ℝ) + (-34598401 / 62500 : ℝ) * x +
        (-3465949 / 6250 : ℝ) * t + (-1722793 / 31250 : ℝ) * x ^ 2 +
        (-3465949 / 31250 : ℝ) * x * t + (-3465949 / 62500 : ℝ) * t ^ 2) +
        √2 * (((187941503859 / 125000000 : ℝ) + (561441503859 / 625000000 : ℝ) * x +
          (562941503859 / 625000000 : ℝ) * t + (4468 / 25 : ℝ) * x ^ 2 +
          (8988 / 25 : ℝ) * x * t + (180 : ℝ) * t ^ 2 + (296 / 25 : ℝ) * x ^ 3 +
          (896 / 25 : ℝ) * x ^ 2 * t + (36 : ℝ) * x * t ^ 2 + (12 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11008517840782263 / 25000000000000 : ℝ) + (-21503269 / 125000 : ℝ) * x +
        (-1070609 / 6250 : ℝ) * t + (-2171581 / 125000 : ℝ) * x ^ 2 +
        (-1070609 / 31250 : ℝ) * x * t + (-1070609 / 62500 : ℝ) * t ^ 2) +
        √2 * (((185896833903 / 500000000 : ℝ) + (468896833903 / 2500000000 : ℝ) * x +
          (465896833903 / 2500000000 : ℝ) * t + (856 / 25 : ℝ) * x ^ 2 +
          (1686 / 25 : ℝ) * x * t + (168 / 5 : ℝ) * t ^ 2 + (58 / 25 : ℝ) * x ^ 3 +
          (34 / 5 : ℝ) * x ^ 2 * t + (168 / 25 : ℝ) * x * t ^ 2 + (56 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-40708536639851963 / 50000000000000 : ℝ) + (-80909769 / 250000 : ℝ) * x +
        (-4048809 / 12500 : ℝ) * t + (-8075481 / 250000 : ℝ) * x ^ 2 +
        (-4048809 / 62500 : ℝ) * x * t + (-4048809 / 125000 : ℝ) * t ^ 2) +
        √2 * (((747347534603 / 1000000000 : ℝ) + (2030347534603 / 5000000000 : ℝ) * x +
          (2027347534603 / 5000000000 : ℝ) * t + (1928 / 25 : ℝ) * x ^ 2 +
          (3843 / 25 : ℝ) * x * t + (384 / 5 : ℝ) * t ^ 2 + (129 / 25 : ℝ) * x ^ 3 +
          (77 / 5 : ℝ) * x ^ 2 * t + (384 / 25 : ℝ) * x * t ^ 2 + (128 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((9512952394002271218583 / 12500000000000000000 : ℝ) +
        (44801417923480649218583 / 62500000000000000000 : ℝ) * x +
        (44952460957836149218583 / 62500000000000000000 : ℝ) * t +
        (123511794916729 / 625000000000 : ℝ) * x ^ 2 +
        (248454807464539 / 625000000000 : ℝ) * x * t + (995516286133 / 5000000000 : ℝ) * t ^ 2 +
        (5232590180769 / 312500000000 : ℝ) * x ^ 3 +
        (989949493659 / 19531250000 : ℝ) * x ^ 2 * t +
        (1272792206133 / 25000000000 : ℝ) * x * t ^ 2 + (424264068711 / 25000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((4272746689162056103011 / 50000000000000000000 : ℝ) +
        (23305488185797582103011 / 250000000000000000000 : ℝ) * x +
        (23063402117086582103011 / 250000000000000000000 : ℝ) * t +
        (9703132617359 / 312500000000 : ℝ) * x ^ 2 +
        (76393843307791 / 1250000000000 : ℝ) * x * t +
        (1899239480977 / 62500000000 : ℝ) * t ^ 2 + (4101219330873 / 1250000000000 : ℝ) * x ^ 3 +
        (2404163056029 / 250000000000 : ℝ) * x ^ 2 * t +
        (2969848480977 / 312500000000 : ℝ) * x * t ^ 2 +
        (989949493659 / 312500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-151838159755988205665437340706057 / 2500000000000000000000000000 : ℝ) +
      (-47343175500964695923963 / 1562500000000000000 : ℝ) * x +
      (-39158650499663383741117 / 1250000000000000000 : ℝ) * t +
      (-4044359876055152080259 / 2500000000000000000 : ℝ) * x ^ 2 +
      (-28841745513333383741117 / 6250000000000000000 : ℝ) * x * t +
      (-33272109991743383741117 / 12500000000000000000 : ℝ) * t ^ 2 +
      (7188760548469 / 3906250000 : ℝ) * x ^ 3 + (3814077900941 / 781250000 : ℝ) * x ^ 2 * t +
      (27888998600217 / 6250000000 : ℝ) * x * t ^ 2 + (1113581756349 / 781250000 : ℝ) * t ^ 3 +
      (6079295776789 / 12500000000 : ℝ) * x ^ 4 +
      (28237621105131 / 15625000000 : ℝ) * x ^ 3 * t +
      (79853275155923 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (6403581756349 / 3906250000 : ℝ) * x * t ^ 3 + (6313581756349 / 15625000000 : ℝ) * t ^ 4 +
      (30192 / 625 : ℝ) * x ^ 5 + (141684 / 625 : ℝ) * x ^ 4 * t +
      (268212 / 625 : ℝ) * x ^ 3 * t ^ 2 + (51456 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (25104 / 125 : ℝ) * x * t ^ 4 + (4992 / 125 : ℝ) * t ^ 5 + (1054 / 625 : ℝ) * x ^ 6 +
      (5916 / 625 : ℝ) * x ^ 5 * t + (13902 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (704 / 25 : ℝ) * x ^ 3 * t ^ 3 + (2544 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (4992 / 625 : ℝ) * x * t ^ 5 + (832 / 625 : ℝ) * t ^ 6) +
      √2 * (((1181711293986483342108989017 / 25000000000000000000000 : ℝ) +
        (3608541704471459858108989017 / 125000000000000000000000 : ℝ) * x +
        (3700268079697441322108989017 / 125000000000000000000000 : ℝ) * t +
        (1961653717148576533 / 312500000000000 : ℝ) * x ^ 2 +
        (2111683650476723119 / 156250000000000 : ℝ) * x * t +
        (437217677856643697 / 62500000000000 : ℝ) * t ^ 2 +
        (33002820876243531 / 62500000000000 : ℝ) * x ^ 3 +
        (623180234952313453 / 312500000000000 : ℝ) * x ^ 2 * t +
        (703504590856643697 / 312500000000000 : ℝ) * x * t ^ 2 +
        (244796159285547899 / 312500000000000 : ℝ) * t ^ 3 + (27038289 / 3125000 : ℝ) * x ^ 4 +
        (40970731 / 390625 : ℝ) * x ^ 3 * t + (90849792 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
        (286876171 / 1562500 : ℝ) * x * t ^ 3 + (742927 / 15625 : ℝ) * t ^ 4 +
        (9308589 / 3125000 : ℝ) * x ^ 4 * t + (19422451 / 1562500 : ℝ) * x ^ 3 * t ^ 2 +
        (26285537 / 1562500 : ℝ) * x ^ 2 * t ^ 3 + (742927 / 78125 : ℝ) * x * t ^ 4 +
        (742927 / 390625 : ℝ) * t ^ 5) -
        ((738903 / 3125000 : ℝ) * x ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((475350944522622139223 / 1000000000000000000 : ℝ) +
      (22587768487813622139223 / 2500000000000000000 : ℝ) * x +
      (22549977005842622139223 / 2500000000000000000 : ℝ) * t +
      (156244618785576622139223 / 25000000000000000000 : ℝ) * x ^ 2 +
      (154324064215064622139223 / 12500000000000000000 : ℝ) * x * t +
      (152448481251122622139223 / 25000000000000000000 : ℝ) * t ^ 2 +
      (113997015211181 / 62500000000 : ℝ) * x ^ 3 + (5183879858413 / 976562500 : ℝ) * x ^ 2 * t +
      (324185547849891 / 62500000000 : ℝ) * x * t ^ 2 + (1331865651533 / 781250000 : ℝ) * t ^ 3 +
      (17875459766789 / 62500000000 : ℝ) * x ^ 4 +
      (34012422372921 / 31250000000 : ℝ) * x ^ 3 * t +
      (98029272797449 / 62500000000 : ℝ) * x ^ 2 * t ^ 2 +
      (3976865651533 / 3906250000 : ℝ) * x * t ^ 3 + (3931865651533 / 15625000000 : ℝ) * t ^ 4 +
      (15096 / 625 : ℝ) * x ^ 5 + (70842 / 625 : ℝ) * x ^ 4 * t +
      (134106 / 625 : ℝ) * x ^ 3 * t ^ 2 + (25728 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (12552 / 125 : ℝ) * x * t ^ 4 + (2496 / 125 : ℝ) * t ^ 5 + (527 / 625 : ℝ) * x ^ 6 +
      (2958 / 625 : ℝ) * x ^ 5 * t + (6951 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (352 / 25 : ℝ) * x ^ 3 * t ^ 3 + (1272 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (2496 / 625 : ℝ) * x * t ^ 5 + (416 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((15281054120160490921824337947020449029 / 2500000000000000000000000000000000 : ℝ) +
          (131579457876411933001372808945077449029 / 12500000000000000000000000000000000 : ℝ) * x +
          (131710425274657918980209599913077449029 / 12500000000000000000000000000000000 : ℝ) * t +
          (226865230695814676727613886321 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (226532802010583795735720243203 / 15625000000000000000000000 : ℝ) * x * t +
          (45195861977406623020059188189 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (16169320565515536887917752847 / 6250000000000000000000000 : ℝ) * x ^ 3 +
          (240694110044688479544000556361 / 31250000000000000000000000 : ℝ) * x ^ 2 * t +
          (238935566358987341271617688189 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (79162675101730864830205896063 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (155806185920432958493 / 312500000000000000 : ℝ) * x ^ 4 +
          (76388189106868799247 / 39062500000000000 : ℝ) * x ^ 3 * t +
          (7041543421462068919 / 2441406250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (296713687428857528527 / 156250000000000000 : ℝ) * x * t ^ 3 +
          (736423919559985699 / 1562500000000000 : ℝ) * t ^ 4 +
          (7495751667805836543 / 156250000000000000 : ℝ) * x ^ 5 +
          (72158433281032819593 / 312500000000000000 : ℝ) * x ^ 4 * t +
          (69799749361866676887 / 156250000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (68037336291957844269 / 156250000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1674065743925085699 / 7812500000000000 : ℝ) * x * t ^ 4 +
          (1665065743925085699 / 39062500000000000 : ℝ) * t ^ 5 + (1054 / 625 : ℝ) * x ^ 6 +
          (5916 / 625 : ℝ) * x ^ 5 * t + (13902 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (704 / 25 : ℝ) * x ^ 3 * t ^ 3 + (2544 / 125 : ℝ) * x ^ 2 * t ^ 4 +
          (4992 / 625 : ℝ) * x * t ^ 5 + (832 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) ((3 + x) * x) (3 + x + 2
      + t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert2_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) (3 + x) X
        Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 +
          3 * x + x ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-186319137802714951 / 3125000000000 : ℝ) + (-2443658789077 / 78125000 : ℝ) * x +
        (-82525137 / 15625 : ℝ) * x ^ 2 + (-7104 / 25 : ℝ) * x ^ 3) +
        √2 * (((65877462411418317 / 1562500000000 : ℝ) + (6943777594731 / 312500000 : ℝ) * x +
          (59481758 / 15625 : ℝ) * x ^ 2 + (5328 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-208236732508840367 / 12500000000000 : ℝ) + (-2356525426709 / 312500000 : ℝ) *
      x +
        (-70904229 / 62500 : ℝ) * x ^ 2 + (-1392 / 25 : ℝ) * x ^ 3) +
        √2 * (((73624163781006789 / 6250000000000 : ℝ) + (6676263785127 / 1250000000 : ℝ) * x +
          (25349743 / 31250 : ℝ) * x ^ 2 + (1044 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-802310082120467667 / 25000000000000 : ℝ) + (-9654606028809 / 625000000 : ℝ) *
      x +
        (-304039329 / 125000 : ℝ) * x ^ 2 + (-3096 / 25 : ℝ) * x ^ 3) +
        √2 * (((283654374332215889 / 12500000000000 : ℝ) + (27378100091427 / 2500000000 : ℝ) * x +
          (109061443 / 62500 : ℝ) * x ^ 2 + (2322 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((523189539019314883993129 / 156250000000000000000000 : ℝ) +
        (4534929224151765187247 / 31250000000000000000 : ℝ) * x +
        (79738593860512323 / 781250000000000 : ℝ) * x ^ 2 +
        (2693311626921 / 156250000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((192468282975611684492993 / 625000000000000000000000 : ℝ) +
        (1556108405027489287099 / 125000000000000000000 : ℝ) * x +
        (39783585319397091 / 3125000000000000 : ℝ) * x ^ 2 +
        (2110973977857 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-45781930633042172563397872731146721 / 625000000000000000000000000 : ℝ) +
      (-160071032765398944856830960959 / 3906250000000000000000 : ℝ) * x +
      (-3780155132887459065815627 / 625000000000000000 : ℝ) * x ^ 2 +
      (1287076802039849163 / 1953125000000 : ℝ) * x ^ 3 +
      (887680424424717 / 3125000000 : ℝ) * x ^ 4 + (11495131524 / 390625 : ℝ) * x ^ 5 +
      (645048 / 625 : ℝ) * x ^ 6) +
      √2 * (((8093178479103918599577406883323539 / 156250000000000000000000000 : ℝ) +
        (905501426181755062753581599601 / 31250000000000000000000 : ℝ) * x +
        (668278636130753803110993 / 156250000000000000 : ℝ) * x ^ 2) -
        ((7277440790366027757 / 15625000000000 : ℝ) * x ^ 3 +
        (156841065057303 / 781250000 : ℝ) * x ^ 4 + (16239252159 / 781250 : ℝ) * x ^ 5 +
        (455328 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((-2857034764914766286205365768794513 / 156250000000000000000000000 : ℝ) +
      (-157556768264285545158389283459 / 15625000000000000000000 : ℝ) * x +
      (-8764713182355494244360233 / 6250000000000000000 : ℝ) * x ^ 2 +
      (1511652970754522163 / 7812500000000 : ℝ) * x ^ 3 +
      (1171719649883121 / 15625000000 : ℝ) * x ^ 4 + (3010335381 / 390625 : ℝ) * x ^ 5 +
      (170748 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((10956922818728539798224526078446562743 / 15625000000000000000000000000000000000 :
            ℝ) +
          (413552842385554087784777621318061437 / 3125000000000000000000000000000000 : ℝ) * x +
          (4992743637356255711624903813341 / 15625000000000000000000000000 : ℝ) * x ^ 2 +
          (237947558286520282153450917 / 781250000000000000000000 : ℝ) * x ^ 3 +
          (5667238200871776746943 / 39062500000000000000 : ℝ) * x ^ 4 +
          (1224620091675191079 / 39062500000000000 : ℝ) * x ^ 5 +
          (1745261044749 / 976562500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) (3 +
      x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x
          + x ^ 2) (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-562024511577 / 31250000 : ℝ) * X ^ 2 + (-2245642603809 / 125000000 :
        ℝ) * X * Y +
      (-561290501709 / 125000000 : ℝ) * Y ^ 2 + (-1682524511577 / 156250000 : ℝ) * x * X ^ 2 +
      (-6094642603809 / 625000000 : ℝ) * x * X * Y +
      (-1410290501709 / 625000000 : ℝ) * x * Y ^ 2 + (-53616 / 25 : ℝ) * x ^ 2 * X ^ 2 +
      (-46272 / 25 : ℝ) * x ^ 2 * X * Y + (-10272 / 25 : ℝ) * x ^ 2 * Y ^ 2 +
      (-3552 / 25 : ℝ) * x ^ 3 * X ^ 2 + (-3096 / 25 : ℝ) * x ^ 3 * X * Y +
      (-696 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert2_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) (3 + x +
        2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-8520777187479439 / 6250000000000 : ℝ) + (-34598401 / 62500 : ℝ) * x +
        (-3465949 / 6250 : ℝ) * t + (-1722793 / 31250 : ℝ) * x ^ 2 +
        (-3465949 / 31250 : ℝ) * x * t + (-3465949 / 62500 : ℝ) * t ^ 2) +
        √2 * (((187341503859 / 125000000 : ℝ) + (560841503859 / 625000000 : ℝ) * x +
          (562341503859 / 625000000 : ℝ) * t + (4468 / 25 : ℝ) * x ^ 2 +
          (8988 / 25 : ℝ) * x * t + (180 : ℝ) * t ^ 2 + (296 / 25 : ℝ) * x ^ 3 +
          (896 / 25 : ℝ) * x ^ 2 * t + (36 : ℝ) * x * t ^ 2 + (12 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11044953440782263 / 25000000000000 : ℝ) + (-21503269 / 125000 : ℝ) * x +
        (-1070609 / 6250 : ℝ) * t + (-2171581 / 125000 : ℝ) * x ^ 2 +
        (-1070609 / 31250 : ℝ) * x * t + (-1070609 / 62500 : ℝ) * t ^ 2) +
        √2 * (((187096833903 / 500000000 : ℝ) + (470096833903 / 2500000000 : ℝ) * x +
          (467096833903 / 2500000000 : ℝ) * t + (856 / 25 : ℝ) * x ^ 2 +
          (1686 / 25 : ℝ) * x * t + (168 / 5 : ℝ) * t ^ 2 + (58 / 25 : ℝ) * x ^ 3 +
          (34 / 5 : ℝ) * x ^ 2 * t + (168 / 25 : ℝ) * x * t ^ 2 + (56 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-40681972239851963 / 50000000000000 : ℝ) + (-80909769 / 250000 : ℝ) * x +
        (-4048809 / 12500 : ℝ) * t + (-8075481 / 250000 : ℝ) * x ^ 2 +
        (-4048809 / 62500 : ℝ) * x * t + (-4048809 / 125000 : ℝ) * t ^ 2) +
        √2 * (((748547534603 / 1000000000 : ℝ) + (2031547534603 / 5000000000 : ℝ) * x +
          (2028547534603 / 5000000000 : ℝ) * t + (1928 / 25 : ℝ) * x ^ 2 +
          (3843 / 25 : ℝ) * x * t + (384 / 5 : ℝ) * t ^ 2 + (129 / 25 : ℝ) * x ^ 3 +
          (77 / 5 : ℝ) * x ^ 2 * t + (384 / 25 : ℝ) * x * t ^ 2 + (128 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((9452535180260071218583 / 12500000000000000000 : ℝ) +
        (44716565109738449218583 / 62500000000000000000 : ℝ) * x +
        (44867608144093949218583 / 62500000000000000000 : ℝ) * t +
        (123511794916729 / 625000000000 : ℝ) * x ^ 2 +
        (248454807464539 / 625000000000 : ℝ) * x * t + (995516286133 / 5000000000 : ℝ) * t ^ 2 +
        (5232590180769 / 312500000000 : ℝ) * x ^ 3 +
        (989949493659 / 19531250000 : ℝ) * x ^ 2 * t +
        (1272792206133 / 25000000000 : ℝ) * x * t ^ 2 + (424264068711 / 25000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((4369581116646456103011 / 50000000000000000000 : ℝ) +
        (23475193813281982103011 / 250000000000000000000 : ℝ) * x +
        (23233107744570982103011 / 250000000000000000000 : ℝ) * t +
        (9703132617359 / 312500000000 : ℝ) * x ^ 2 +
        (76393843307791 / 1250000000000 : ℝ) * x * t +
        (1899239480977 / 62500000000 : ℝ) * t ^ 2 + (4101219330873 / 1250000000000 : ℝ) * x ^ 3 +
        (2404163056029 / 250000000000 : ℝ) * x ^ 2 * t +
        (2969848480977 / 312500000000 : ℝ) * x * t ^ 2 +
        (989949493659 / 312500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-146774347633747937657650940706057 / 2500000000000000000000000000 : ℝ) +
      (-45189585932588595923963 / 1562500000000000000 : ℝ) * x +
      (-37399464708299383741117 / 1250000000000000000 : ℝ) * t +
      (-3166652142224432080259 / 2500000000000000000 : ℝ) * x ^ 2 +
      (-24267359721969383741117 / 6250000000000000000 : ℝ) * x * t +
      (-28632924200379383741117 / 12500000000000000000 : ℝ) * t ^ 2 +
      (7351210548469 / 3906250000 : ℝ) * x ^ 3 + (3917757900941 / 781250000 : ℝ) * x ^ 2 * t +
      (28746518600217 / 6250000000 : ℝ) * x * t ^ 2 + (1149581756349 / 781250000 : ℝ) * t ^ 3 +
      (6103775776789 / 12500000000 : ℝ) * x ^ 4 +
      (28370821105131 / 15625000000 : ℝ) * x ^ 3 * t +
      (80274475155923 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (6439581756349 / 3906250000 : ℝ) * x * t ^ 3 + (6349581756349 / 15625000000 : ℝ) * t ^ 4 +
      (30192 / 625 : ℝ) * x ^ 5 + (141684 / 625 : ℝ) * x ^ 4 * t +
      (268212 / 625 : ℝ) * x ^ 3 * t ^ 2 + (51456 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (25104 / 125 : ℝ) * x * t ^ 4 + (4992 / 125 : ℝ) * t ^ 5 + (1054 / 625 : ℝ) * x ^ 6 +
      (5916 / 625 : ℝ) * x ^ 5 * t + (13902 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (704 / 25 : ℝ) * x ^ 3 * t ^ 3 + (2544 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (4992 / 625 : ℝ) * x * t ^ 5 + (832 / 625 : ℝ) * t ^ 6) +
      √2 * (((1145281048376090756508989017 / 25000000000000000000000 : ℝ) +
        (3491055949261067272508989017 / 125000000000000000000000 : ℝ) * x +
        (3581480802087048736508989017 / 125000000000000000000000 : ℝ) * t +
        (1901621306348576533 / 312500000000000 : ℝ) * x ^ 2 +
        (2050241257076723119 / 156250000000000 : ℝ) * x * t +
        (424864123056643697 / 62500000000000 : ℝ) * t ^ 2 +
        (32222634636243531 / 62500000000000 : ℝ) * x ^ 3 +
        (611043600552313453 / 312500000000000 : ℝ) * x ^ 2 * t +
        (691151036056643697 / 312500000000000 : ℝ) * x * t ^ 2 +
        (240678307685547899 / 312500000000000 : ℝ) * t ^ 3 + (27038289 / 3125000 : ℝ) * x ^ 4 +
        (40970731 / 390625 : ℝ) * x ^ 3 * t + (90849792 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
        (286876171 / 1562500 : ℝ) * x * t ^ 3 + (742927 / 15625 : ℝ) * t ^ 4 +
        (9308589 / 3125000 : ℝ) * x ^ 4 * t + (19422451 / 1562500 : ℝ) * x ^ 3 * t ^ 2 +
        (26285537 / 1562500 : ℝ) * x ^ 2 * t ^ 3 + (742927 / 78125 : ℝ) * x * t ^ 4 +
        (742927 / 390625 : ℝ) * t ^ 5) -
        ((738903 / 3125000 : ℝ) * x ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((492624130099422139223 / 1000000000000000000 : ℝ) +
      (23292641673390422139223 / 2500000000000000000 : ℝ) * x +
      (23287250191419422139223 / 2500000000000000000 : ℝ) * t +
      (159624291971153422139223 / 25000000000000000000 : ℝ) * x ^ 2 +
      (157876537400641422139223 / 12500000000000000000 : ℝ) * x * t +
      (156065754436699422139223 / 25000000000000000000 : ℝ) * t ^ 2 +
      (115296615211181 / 62500000000 : ℝ) * x ^ 3 + (5248679858413 / 976562500 : ℝ) * x ^ 2 * t +
      (328473147849891 / 62500000000 : ℝ) * x * t ^ 2 + (1349865651533 / 781250000 : ℝ) * t ^ 3 +
      (17936659766789 / 62500000000 : ℝ) * x ^ 4 +
      (34145622372921 / 31250000000 : ℝ) * x ^ 3 * t +
      (98450472797449 / 62500000000 : ℝ) * x ^ 2 * t ^ 2 +
      (3994865651533 / 3906250000 : ℝ) * x * t ^ 3 + (3949865651533 / 15625000000 : ℝ) * t ^ 4 +
      (15096 / 625 : ℝ) * x ^ 5 + (70842 / 625 : ℝ) * x ^ 4 * t +
      (134106 / 625 : ℝ) * x ^ 3 * t ^ 2 + (25728 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (12552 / 125 : ℝ) * x * t ^ 4 + (2496 / 125 : ℝ) * t ^ 5 + (527 / 625 : ℝ) * x ^ 6 +
      (2958 / 625 : ℝ) * x ^ 5 * t + (6951 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (352 / 25 : ℝ) * x ^ 3 * t ^ 3 + (1272 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (2496 / 625 : ℝ) * x * t ^ 5 + (416 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((15192851500132023572049621559820449029 / 2500000000000000000000000000000000 : ℝ) +
          (132193179583038824268611692557877449029 / 12500000000000000000000000000000000 : ℝ) * x +
          (132503225284935175038648483525877449029 / 12500000000000000000000000000000000 : ℝ) * t +
          (229346712415185950568013886321 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (229279499883918498099920243203 / 15625000000000000000000000 : ℝ) * x * t +
          (45768398398924521732459188189 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (16318905569337291309037752847 / 6250000000000000000000000 : ℝ) * x ^ 3 +
          (243124930747687850791200556361 / 31250000000000000000000000 : ℝ) * x ^ 2 * t +
          (241476109884823239984017688189 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (80020322943676164401005896063 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (156418185920432958493 / 312500000000000000 : ℝ) * x ^ 4 +
          (76721189106868799247 / 39062500000000000 : ℝ) * x ^ 3 * t +
          (7074449671462068919 / 2441406250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (298153687428857528527 / 156250000000000000 : ℝ) * x * t ^ 3 +
          (740023919559985699 / 1562500000000000 : ℝ) * t ^ 4 +
          (7495751667805836543 / 156250000000000000 : ℝ) * x ^ 5 +
          (72158433281032819593 / 312500000000000000 : ℝ) * x ^ 4 * t +
          (69799749361866676887 / 156250000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (68037336291957844269 / 156250000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1674065743925085699 / 7812500000000000 : ℝ) * x * t ^ 4 +
          (1665065743925085699 / 39062500000000000 : ℝ) * t ^ 5 + (1054 / 625 : ℝ) * x ^ 6 +
          (5916 / 625 : ℝ) * x ^ 5 * t + (13902 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (704 / 25 : ℝ) * x ^ 3 * t ^ 3 + (2544 / 125 : ℝ) * x ^ 2 * t ^ 4 +
          (4992 / 625 : ℝ) * x * t ^ 5 + (832 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 3 * x + x ^ 2) (3 +
      x + 2 + t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert2_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2) (3 +
        x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 +
          8 * x + 2 * x ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-186319137802714951 / 3125000000000 : ℝ) + (-2433867951577 / 78125000 : ℝ) * x +
        (-163667007 / 31250 : ℝ) * x ^ 2 + (-7008 / 25 : ℝ) * x ^ 3) +
        √2 * (((65877462411418317 / 1562500000000 : ℝ) + (6915668694731 / 312500000 : ℝ) * x +
          (58975669 / 15625 : ℝ) * x ^ 2 + (5256 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-208236732508840367 / 12500000000000 : ℝ) + (-2378357101709 / 312500000 : ℝ) *
      x +
        (-18094374 / 15625 : ℝ) * x ^ 2 + (-288 / 5 : ℝ) * x ^ 3) +
        √2 * (((73624163781006789 / 6250000000000 : ℝ) + (6738481585127 / 1250000000 : ℝ) * x +
          (12942916 / 15625 : ℝ) * x ^ 2 + (216 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-802310082120467667 / 25000000000000 : ℝ) + (-9664625203809 / 625000000 : ℝ) *
      x +
        (-38130012 / 15625 : ℝ) * x ^ 2 + (-624 / 5 : ℝ) * x ^ 3) +
        √2 * (((283654374332215889 / 12500000000000 : ℝ) + (27408817891427 / 2500000000 : ℝ) * x +
          (27360008 / 15625 : ℝ) * x ^ 2 + (468 / 5 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((523189539019314883993129 / 156250000000000000000000 : ℝ) +
        (4476065463821555887247 / 31250000000000000000 : ℝ) * x +
        (157068744964397553 / 1562500000000000 : ℝ) * x ^ 2 +
        (5313831047709 / 312500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((192468282975611684492993 / 625000000000000000000000 : ℝ) +
        (1622364063109907887099 / 125000000000000000000 : ℝ) * x +
        (5241833595391773 / 390625000000000 : ℝ) * x ^ 2 +
        (218376618399 / 62500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-45781930633042172563397872731146721 / 625000000000000000000000000 : ℝ) +
      (-152214480986719626140126173459 / 3906250000000000000000 : ℝ) * x +
      (-13502965104272940793605369 / 3125000000000000000 : ℝ) * x ^ 2 +
      (11977290057297069903 / 9765625000000 : ℝ) * x ^ 3 +
      (1456774389519939 / 3906250000 : ℝ) * x ^ 4 + (14068046304 / 390625 : ℝ) * x ^ 5 +
      (151776 / 125 : ℝ) * x ^ 6) +
      √2 * (((8093178479103918599577406883323539 / 156250000000000000000000000 : ℝ) +
        (861058118422997887790542799601 / 31250000000000000000000 : ℝ) * x +
        (2387155904561903774139771 / 781250000000000000 : ℝ) * x ^ 2) -
        ((67738767006400626117 / 78125000000000 : ℝ) * x ^ 3 +
        (257422952749401 / 976562500 : ℝ) * x ^ 4 + (9938226132 / 390625 : ℝ) * x ^ 5 +
        (107136 / 125 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((-2857034764914766286205365768794513 / 156250000000000000000000000 : ℝ) +
      (-150035954416010079736549483459 / 15625000000000000000000 : ℝ) * x +
      (-6148210282616347740213049 / 6250000000000000000 : ℝ) * x ^ 2 +
      (13025319120211059903 / 39062500000000 : ℝ) * x ^ 3 +
      (761035475505243 / 7812500000 : ℝ) * x ^ 4 + (3676851576 / 390625 : ℝ) * x ^ 5 +
      (40176 / 125 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((10956922818728539798224526078446562743 / 15625000000000000000000000000000000000 :
            ℝ) +
          (422116884016030623967334768322461437 / 3125000000000000000000000000000000 : ℝ) * x +
          (20697965483447221401117820601727 / 78125000000000000000000000000 : ℝ) * x ^ 2 +
          (1061872951296075080748166077 / 3906250000000000000000000 : ℝ) * x ^ 3 +
          (7128316693797318943281 / 48828125000000000000 : ℝ) * x ^ 4 +
          (165901526578398573 / 4882812500000000 : ℝ) * x ^ 5 +
          (102662414397 / 48828125000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2)
      (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x
          + 2 * x ^ 2) (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-562024511577 / 31250000 : ℝ) * X ^ 2 + (-2245642603809 / 125000000 :
        ℝ) * X * Y +
      (-561290501709 / 125000000 : ℝ) * Y ^ 2 + (-1675024511577 / 156250000 : ℝ) * x * X ^ 2 +
      (-6109642603809 / 625000000 : ℝ) * x * X * Y +
      (-1425290501709 / 625000000 : ℝ) * x * Y ^ 2 + (-53136 / 25 : ℝ) * x ^ 2 * X ^ 2 +
      (-46512 / 25 : ℝ) * x ^ 2 * X * Y + (-10512 / 25 : ℝ) * x ^ 2 * Y ^ 2 +
      (-3504 / 25 : ℝ) * x ^ 3 * X ^ 2 + (-624 / 5 : ℝ) * x ^ 3 * X * Y +
      (-144 / 5 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert2_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2) (3 +
        x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-8520777187479439 / 6250000000000 : ℝ) + (-17248293 / 31250 : ℝ) * x +
        (-3465949 / 6250 : ℝ) * t + (-3425223 / 62500 : ℝ) * x ^ 2 +
        (-3465949 / 31250 : ℝ) * x * t + (-3465949 / 62500 : ℝ) * t ^ 2) +
        √2 * (((187341503859 / 125000000 : ℝ) + (558341503859 / 625000000 : ℝ) * x +
          (562341503859 / 625000000 : ℝ) * t + (4428 / 25 : ℝ) * x ^ 2 +
          (8968 / 25 : ℝ) * x * t + (180 : ℝ) * t ^ 2 + (292 / 25 : ℝ) * x ^ 3 +
          (892 / 25 : ℝ) * x ^ 2 * t + (36 : ℝ) * x * t ^ 2 + (12 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11044953440782263 / 25000000000000 : ℝ) + (-5413771 / 31250 : ℝ) * x +
        (-1070609 / 6250 : ℝ) * t + (-275243 / 15625 : ℝ) * x ^ 2 +
        (-1070609 / 31250 : ℝ) * x * t + (-1070609 / 62500 : ℝ) * t ^ 2) +
        √2 * (((187096833903 / 500000000 : ℝ) + (475096833903 / 2500000000 : ℝ) * x +
          (467096833903 / 2500000000 : ℝ) * t + (876 / 25 : ℝ) * x ^ 2 +
          (1696 / 25 : ℝ) * x * t + (168 / 5 : ℝ) * t ^ 2 + (12 / 5 : ℝ) * x ^ 3 +
          (172 / 25 : ℝ) * x ^ 2 * t + (168 / 25 : ℝ) * x * t ^ 2 + (56 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-40681972239851963 / 50000000000000 : ℝ) + (-20199771 / 62500 : ℝ) * x +
        (-4048809 / 12500 : ℝ) * t + (-503334 / 15625 : ℝ) * x ^ 2 +
        (-4048809 / 62500 : ℝ) * x * t + (-4048809 / 125000 : ℝ) * t ^ 2) +
        √2 * (((748547534603 / 1000000000 : ℝ) + (2036547534603 / 5000000000 : ℝ) * x +
          (2028547534603 / 5000000000 : ℝ) * t + (1938 / 25 : ℝ) * x ^ 2 +
          (3848 / 25 : ℝ) * x * t + (384 / 5 : ℝ) * t ^ 2 + (26 / 5 : ℝ) * x ^ 3 +
          (386 / 25 : ℝ) * x ^ 2 * t + (384 / 25 : ℝ) * x * t ^ 2 + (128 / 25 : ℝ) * t ^ 3)) with
              hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((9452535180260071218583 / 12500000000000000000 : ℝ) +
        (44464826719145949218583 / 62500000000000000000 : ℝ) * x +
        (44867608144093949218583 / 62500000000000000000 : ℝ) * t +
        (122301211354359 / 625000000000 : ℝ) * x ^ 2 +
        (123873850341677 / 312500000000 : ℝ) * x * t + (995516286133 / 5000000000 : ℝ) * t ^ 2 +
        (10323759005301 / 625000000000 : ℝ) * x ^ 3 +
        (31536962440851 / 625000000000 : ℝ) * x ^ 2 * t +
        (1272792206133 / 25000000000 : ℝ) * x * t ^ 2 + (424264068711 / 25000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((4369581116646456103011 / 50000000000000000000 : ℝ) +
        (23878670594466982103011 / 250000000000000000000 : ℝ) * x +
        (23233107744570982103011 / 250000000000000000000 : ℝ) * t +
        (19961557015903 / 625000000000 : ℝ) * x ^ 2 + (4818809380561 / 78125000000 : ℝ) * x * t +
        (1899239480977 / 62500000000 : ℝ) * t ^ 2 + (424264068711 / 125000000000 : ℝ) * x ^ 3 +
        (6081118318191 / 625000000000 : ℝ) * x ^ 2 * t +
        (2969848480977 / 312500000000 : ℝ) * x * t ^ 2 +
        (989949493659 / 312500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-146774347633747937657650940706057 / 2500000000000000000000000000 : ℝ) +
      (-170360044045116825346297 / 6250000000000000000 : ℝ) * x +
      (-37399464708299383741117 / 1250000000000000000 : ℝ) * t +
      (2323141447541862938527 / 12500000000000000000 : ℝ) * x ^ 2 +
      (-16991418924619383741117 / 6250000000000000000 : ℝ) * x * t +
      (-28632924200379383741117 / 12500000000000000000 : ℝ) * t ^ 2 +
      (18643230917951 / 7812500000 : ℝ) * x ^ 3 + (9138359881617 / 1562500000 : ℝ) * x ^ 2 * t +
      (1917132042497 / 390625000 : ℝ) * x * t ^ 2 + (1149581756349 / 781250000 : ℝ) * t ^ 3 +
      (9013939535163 / 15625000000 : ℝ) * x ^ 4 + (15965957592433 / 7812500000 : ℝ) * x ^ 3 * t +
      (42876284617829 / 15625000000 : ℝ) * x ^ 2 * t ^ 2 +
      (6589581756349 / 3906250000 : ℝ) * x * t ^ 3 + (6349581756349 / 15625000000 : ℝ) * t ^ 4 +
      (35184 / 625 : ℝ) * x ^ 5 + (159408 / 625 : ℝ) * x ^ 4 * t +
      (289344 / 625 : ℝ) * x ^ 3 * t ^ 2 + (53376 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (25344 / 125 : ℝ) * x * t ^ 4 + (4992 / 125 : ℝ) * t ^ 5 + (248 / 125 : ℝ) * x ^ 6 +
      (6768 / 625 : ℝ) * x ^ 5 * t + (15288 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (3712 / 125 : ℝ) * x ^ 3 * t ^ 3 + (2592 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (4992 / 625 : ℝ) * x * t ^ 5 + (832 / 625 : ℝ) * t ^ 6) +
      √2 * (((1145281048376090756508989017 / 25000000000000000000000 : ℝ) +
        (3340347861217764832508989017 / 125000000000000000000000 : ℝ) * x +
        (3581480802087048736508989017 / 125000000000000000000000 : ℝ) * t +
        (1584307160805274093 / 312500000000000 : ℝ) * x ^ 2 +
        (1926775660065897509 / 156250000000000 : ℝ) * x * t +
        (424864123056643697 / 62500000000000 : ℝ) * t ^ 2 +
        (63597978876887411 / 312500000000000 : ℝ) * x ^ 3 +
        (459705290247983209 / 312500000000000 : ℝ) * x ^ 2 * t +
        (639677891056643697 / 312500000000000 : ℝ) * x * t ^ 2 +
        (240678307685547899 / 312500000000000 : ℝ) * t ^ 3 + (590673 / 78125 : ℝ) * x ^ 3 * t +
        (130226439 / 781250 : ℝ) * x ^ 2 * t ^ 2 + (67429614 / 390625 : ℝ) * x * t ^ 3 +
        (742927 / 15625 : ℝ) * t ^ 4 + (4563911 / 781250 : ℝ) * x ^ 3 * t ^ 2 +
        (11426997 / 781250 : ℝ) * x ^ 2 * t ^ 3 + (742927 / 78125 : ℝ) * x * t ^ 4 +
        (742927 / 390625 : ℝ) * t ^ 5) -
        ((12851498 / 390625 : ℝ) * x ^ 4 + (882461 / 390625 : ℝ) * x ^ 5 +
        (1342296 / 390625 : ℝ) * x ^ 4 * t)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((492624130099422139223 / 1000000000000000000 : ℝ) +
      (23301627476675422139223 / 2500000000000000000 : ℝ) * x +
      (23287250191419422139223 / 2500000000000000000 : ℝ) * t +
      (165183206790863422139223 / 25000000000000000000 : ℝ) * x ^ 2 +
      (160894509007211422139223 / 12500000000000000000 : ℝ) * x * t +
      (156065754436699422139223 / 25000000000000000000 : ℝ) * t ^ 2 +
      (31185893155259 / 15625000000 : ℝ) * x ^ 3 +
      (88364113537893 / 15625000000 : ℝ) * x ^ 2 * t +
      (41997766706647 / 7812500000 : ℝ) * x * t ^ 2 + (1349865651533 / 781250000 : ℝ) * t ^ 3 +
      (10143728463723 / 31250000000 : ℝ) * x ^ 4 +
      (18640459766789 / 15625000000 : ℝ) * x ^ 3 * t +
      (51751384979053 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (4069865651533 / 3906250000 : ℝ) * x * t ^ 3 + (3949865651533 / 15625000000 : ℝ) * t ^ 4 +
      (17592 / 625 : ℝ) * x ^ 5 + (79704 / 625 : ℝ) * x ^ 4 * t +
      (144672 / 625 : ℝ) * x ^ 3 * t ^ 2 + (26688 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (12672 / 125 : ℝ) * x * t ^ 4 + (2496 / 125 : ℝ) * t ^ 5 + (124 / 125 : ℝ) * x ^ 6 +
      (3384 / 625 : ℝ) * x ^ 5 * t + (7644 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (1856 / 125 : ℝ) * x ^ 3 * t ^ 3 + (1296 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (2496 / 625 : ℝ) * x * t ^ 5 + (416 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((15192851500132023572049621559820449029 / 2500000000000000000000000000000000 : ℝ) +
          (131676436746544906318550374277877449029 / 12500000000000000000000000000000000 : ℝ) * x +
          (132503225284935175038648483525877449029 / 12500000000000000000000000000000000 : ℝ) * t +
          (229862720995927368640897568041 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (230008679699411647162627413633 / 15625000000000000000000000 : ℝ) * x * t +
          (45768398398924521732459188189 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (83567036098505495716771632407 / 31250000000000000000000000 : ℝ) * x ^ 3 +
          (247779343248533515470783424533 / 31250000000000000000000000 : ℝ) * x ^ 2 * t +
          (243834678307814484619017688189 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (80020322943676164401005896063 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (5179343140264388869 / 9765625000000000 : ℝ) * x ^ 4 +
          (16049491369185577501 / 7812500000000000 : ℝ) * x ^ 3 * t +
          (232798222710439950043 / 78125000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (37715902512953701259 / 19531250000000000 : ℝ) * x * t ^ 3 +
          (740023919559985699 / 1562500000000000 : ℝ) * t ^ 4 +
          (1037100584276429141 / 19531250000000000 : ℝ) * x ^ 5 +
          (610823167450447347 / 2441406250000000 : ℝ) * x ^ 4 * t +
          (36813434483364962907 / 78125000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (34976021413456130289 / 78125000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1689065743925085699 / 7812500000000000 : ℝ) * x * t ^ 4 +
          (1665065743925085699 / 39062500000000000 : ℝ) * t ^ 5 + (248 / 125 : ℝ) * x ^ 6 +
          (6768 / 625 : ℝ) * x ^ 5 * t + (15288 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (3712 / 125 : ℝ) * x ^ 3 * t ^ 3 + (2592 / 125 : ℝ) * x ^ 2 * t ^ 4 +
          (4992 / 625 : ℝ) * x * t ^ 5 + (832 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (6 + 8 * x + 2 * x ^ 2)
      (3 + x + 2 + t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

/-- Every unitary `ℤ₂`-odd block above the gap pairs nonnegatively with `mixedCert2Alpha`. -/
theorem mixedCert2_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51815 / 100000) (101815 /
    100000) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedCert2Alpha B.vec :=
  mixedOdd_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun _ ht => mixedCert2_OS_O1 hx ht,
      fun _ ht => mixedCert2_OS_O4 hx ht, mixedCert2_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedCert2_OElo_O1 hx ht,
      fun _ ht => mixedCert2_OElo_O4 hx ht, mixedCert2_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedCert2_OEhi_O1 hx ht,
      fun _ ht => mixedCert2_OEhi_O4 hx ht, mixedCert2_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedCert2_OOlo_O1 hx ht,
      fun _ ht => mixedCert2_OOlo_O4 hx ht, mixedCert2_OOlo_O3 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedCert2_OOhi_O1 hx ht,
      fun _ ht => mixedCert2_OOhi_O4 hx ht, mixedCert2_OOhi_O3 hx⟩)
    B hgap

/-- Every unitary `ℤ₂`-even block above the gap pairs nonnegatively with `mixedCert2Alpha`. -/
theorem mixedCert2_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51815 / 100000) (101815 /
    100000) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedCert2Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedCert2_ES_E1 hx X Y,
      fun _ ht X Y => mixedCert2_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedCert2_EElo_E1 hx X Y,
      fun _ ht X Y => mixedCert2_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedCert2_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedCert2_EEhi_E2 hx ht X Y⟩)
    B hgap x y

end MixedCert2Continuum

/-! ## K. The Isolated `σ`, `ε` Step and the Two Exclusions -/

section MixedIsolated

/-- `ρ(1/2)^{q + 1} = ρ(1/2)^q · ρ(1/2)` in the shifted radial power. -/
theorem radialPow_add_one_zero (q : ℝ) :
    radialPow (q + 1) 0 = radialPow q 0 * rhoCoord (1 / 2) := by
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  unfold radialPow
  rw [add_zero, Real.rpow_add hrho_pos, Real.rpow_one]

/-- Leading part `Ψ₊(Δ_σ) + b₁^{RP} ρ Ψ₋(Δ_σ + 1) + b₂^{RP} ρ² Ψ₊(Δ_σ + 2)` of the isolated `σ`
block in `σ × ε`, in units of `c₀ ρ(1/2)^{Δ_σ}`. -/
def mixedSigmaLead (α : MixedVec) (ds de : ℝ) : ℝ :=
  oddPsi α ds de (casimir3d ds 0) 1 ds +
    rpB1 ds 0 (de - ds) * rhoCoord (1 / 2) * oddPsi α ds de (casimir3d ds 0) (-1) (ds + 1) +
    rpB2Scalar ds (de - ds) * rhoCoord (1 / 2) ^ 2 * oddPsi α ds de (casimir3d ds 0) 1 (ds + 2)

/-- **Isolated-operator criterion.** With the canonical normalizations `c₀ = 4^{Δ}`, the isolated
`ε` (exact `c₁ = b₂ c₀`) and `σ` (exact `c₁`, `c₂`) contributions are nonnegative for all OPE
coefficients if the leading `2 × 2` form, with the `σ` part weighted by any
`κ ≤ (4 ρ(1/2))^{Δ_σ - Δ_ε}`, is nonnegative and the radial tails are termwise nonnegative. -/
theorem mixed_isolated_nonneg (α : MixedVec) {ds de κ : ℝ}
    (E : MixedEvenBlockData ds de de 0) (hE0 : E.c 0 = (4 : ℝ) ^ de)
    (Sg : MixedOddBlockData ds de ds 0) (hS0 : Sg.c 0 = (4 : ℝ) ^ ds)
    (hκ : κ ≤ (4 * rhoCoord (1 / 2)) ^ (ds - de)) (hlead : 0 ≤ mixedSigmaLead α ds de)
    (hcore : ∀ x y : ℝ, 0 ≤ evenQuad α ds de (casimir3d de 0) de x y +
      casimir3d_b2 de 0 * rhoCoord (1 / 2) ^ 2 * evenQuad α ds de (casimir3d de 0) (de + 2) x y +
      x ^ 2 * (κ * mixedSigmaLead α ds de))
    (hEtail : ∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ,
      0 ≤ evenQuad α ds de (casimir3d de 0) (de + 4 + t) x y)
    (hSm : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi α ds de (casimir3d ds 0) (-1) (ds + 3 + t))
    (hSp : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi α ds de (casimir3d ds 0) 1 (ds + 4 + t))
    (x y : ℝ) : 0 ≤ mixedPair α (E.vec x y) + x ^ 2 * mixedPair α Sg.vec := by
  have hrho : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  have h4rho : 0 < 4 * rhoCoord (1 / 2) := by linarith
  have hrp : ∀ q : ℝ, radialPow q 0 = rhoCoord (1 / 2) ^ q := fun q => by
    unfold radialPow; rw [add_zero]
  -- the `ε` series
  set Ce := casimir3d de 0
  set f : ℕ → ℝ := fun k => E.c k * radialPow (de + 2 * k) 0 *
    evenQuad α ds de Ce (de + 2 * k) x y with hf
  obtain ⟨hsf, heqf⟩ := mixedPair_tsum α (fun k => E.c k * radialPow (de + 2 * k) 0)
    (fun k => evenTermVec ds de Ce (de + 2 * k) x y) (E.hsumm x y)
  have hEv : mixedPair α (E.vec x y) = ∑' k, f k := heqf
  have hsplitE := (show Summable f from hsf).sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplitE
  have htailE : 0 ≤ ∑' k, f (k + 2) := by
    refine tsum_nonneg fun k => ?_
    have hr := radialPow_zero_pos (de + 2 * ((k + 2 : ℕ) : ℝ))
    have := hEtail (2 * (k : ℝ)) (by positivity) x y
    rw [show de + 4 + 2 * (k : ℝ) = de + 2 * ((k + 2 : ℕ) : ℝ) by push_cast; ring] at this
    exact mul_nonneg (mul_nonneg (E.hck_nonneg (k + 2) (by omega)) hr.le) this
  have hf01 : f 0 + f 1 = E.c 0 * radialPow de 0 * (evenQuad α ds de Ce de x y +
      casimir3d_b2 de 0 * rhoCoord (1 / 2) ^ 2 * evenQuad α ds de Ce (de + 2) x y) := by
    simp only [hf, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, E.hc1_eq]
    rw [radialPow_add_two_zero de]
    ring
  -- the `σ` series
  set Cs := casimir3d ds 0
  set g : ℕ → ℝ := fun k => Sg.c k * radialPow (ds + k) 0 *
    oddPsi α ds de Cs ((-1) ^ (0 + k)) (ds + k) with hg
  obtain ⟨hsg, heqg⟩ := mixedPair_tsum α (fun k => Sg.c k * radialPow (ds + k) 0)
    (fun k => oddTermVec ds de Cs ((-1) ^ (0 + k)) (ds + k)) Sg.hsumm
  have hSv : mixedPair α Sg.vec = ∑' k, g k := heqg
  have hsplitS := (show Summable g from hsg).sum_add_tsum_nat_add 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplitS
  have htailS : 0 ≤ ∑' k, g (k + 3) := by
    refine tsum_nonneg fun k => ?_
    have hr := radialPow_zero_pos (ds + ((k + 3 : ℕ) : ℝ))
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rcases neg_one_pow_eq_or ℝ (0 + (k + 3)) with hs | hs
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; norm_num at hs
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
        have := hSp ((k : ℝ) - 1) (by linarith)
        rw [show ds + 4 + ((k : ℝ) - 1) = ds + ((k + 3 : ℕ) : ℝ) by push_cast; ring] at this
        simp only [hg, hs]
        exact mul_nonneg (mul_nonneg (Sg.hc_nonneg _) hr.le) this
    · have := hSm (k : ℝ) hk0
      rw [show ds + 3 + (k : ℝ) = ds + ((k + 3 : ℕ) : ℝ) by push_cast; ring] at this
      simp only [hg, hs]
      exact mul_nonneg (mul_nonneg (Sg.hc_nonneg _) hr.le) this
  have hg012 : g 0 + g 1 + g 2 = Sg.c 0 * radialPow ds 0 * mixedSigmaLead α ds de := by
    have h1 := Sg.hc1_scalar rfl
    have h2 := Sg.hc2_scalar rfl
    simp only [hg, mixedSigmaLead, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
      h1, h2]
    rw [radialPow_add_one_zero ds, radialPow_add_two_zero ds]
    norm_num
    ring
  -- assemble with `c₀ ρ^Δ = (4 ρ)^Δ`
  have hAe : E.c 0 * radialPow de 0 = (4 * rhoCoord (1 / 2)) ^ de := by
    rw [hE0, hrp, Real.mul_rpow (by norm_num) hrho.le]
  have hAs : Sg.c 0 * radialPow ds 0 =
      (4 * rhoCoord (1 / 2)) ^ de * (4 * rhoCoord (1 / 2)) ^ (ds - de) := by
    rw [hS0, hrp, ← Real.mul_rpow (by norm_num) hrho.le, ← Real.rpow_add h4rho]
    ring_nf
  have hA : 0 < (4 * rhoCoord (1 / 2)) ^ de := Real.rpow_pos_of_pos h4rho de
  have hcx := hcore x y
  have hk2 : 0 ≤ x ^ 2 * (((4 * rhoCoord (1 / 2)) ^ (ds - de) - κ) * mixedSigmaLead α ds de) :=
    mul_nonneg (sq_nonneg x) (mul_nonneg (by linarith) hlead)
  rw [hEv, hSv, ← hsplitE, ← hsplitS, hf01, hg012, hAe, hAs]
  have hmain : 0 ≤ (4 * rhoCoord (1 / 2)) ^ de * (evenQuad α ds de Ce de x y +
      casimir3d_b2 de 0 * rhoCoord (1 / 2) ^ 2 * evenQuad α ds de Ce (de + 2) x y +
      x ^ 2 * (κ * mixedSigmaLead α ds de) +
      x ^ 2 * (((4 * rhoCoord (1 / 2)) ^ (ds - de) - κ) * mixedSigmaLead α ds de)) :=
    mul_nonneg hA.le (by linarith)
  have hx2 : 0 ≤ x ^ 2 * ∑' k, g (k + 3) := mul_nonneg (sq_nonneg x) htailS
  nlinarith [hmain, hx2, htailE]

end MixedIsolated

/-! ## L. The Two Exclusions

For each certificate: the isolated-operator conditions (exact `ℚ(√2)` identities with rational
lower bounds, as in Section I), the numerical values of `C₂`, `b₂`, `b₁^{RP}`, `b₂^{RP}` and of
the normalization ratio, and the exclusion theorem. -/

section MixedCert1Exclusion

theorem mixedCert1_iso_sig :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (-514388231 / 400000000 : ℝ) 1 (51815 / 100000) +
      (92871769 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1
          (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (2035437484049 / 2024200000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 /
          100000) 1 (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (-514388231 / 400000000 : ℝ) 1 (51815 /
      100000) +
      (92871769 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1
          (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (2035437484049 / 2024200000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 /
          100000) 1 (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2) =
      ((-109969728780921431559161215752191047 / 4195356920000000000000000000000 : ℝ)) +
      √2 * (((77805196884656753371890033827003447 / 4195356920000000000000000000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-1306691163379773942912526865133621 / 209767846000000000000000000000 :
        ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((6343587622822162157789840619530208413948939 /
        419535692000000000000000000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedCert1_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (-514388231 / 400000000 : ℝ) (-1) ((51815 /
        100000) + 3 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (-514388231 / 400000000 : ℝ) (-1) ((51815
      / 100000) + 3 + t) =
      ((-300952621215323 / 40000000000000 : ℝ) + (-1765337307 / 500000000 : ℝ) * t +
      (-25089 / 50000 : ℝ) * t ^ 2) +
      √2 * (((2528356379320851 / 200000000000000 : ℝ) + (19068891921 / 2000000000 : ℝ) * t +
        (633267 / 250000 : ℝ) * t ^ 2 + (6 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((207087277606364069392997687 / 20000000000000000000000000 : ℝ) +
      (1990613634604592261277 / 200000000000000000000 : ℝ) * t +
      (77012978000136279 / 25000000000000000 : ℝ) * t ^ 2 +
      (424264068711 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert1Alpha (51815 / 100000) 1 (-514388231 / 400000000 : ℝ) 1 ((51815 /
        100000) + 4 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert1Alpha (51815 / 100000) 1 (-514388231 / 400000000 : ℝ) 1 ((51815 /
      100000) + 4 + t) =
      ((-513479697835088333 / 200000000000000 : ℝ) + (-566846285733 / 500000000 : ℝ) * t +
      (-6272991 / 50000 : ℝ) * t ^ 2) +
      √2 * (((90134691487046661 / 40000000000000 : ℝ) + (13512119673071 / 10000000000 : ℝ) * t +
        (70754229 / 250000 : ℝ) * t ^ 2 + (522 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2477376357399950456322374657 / 4000000000000000000000000 : ℝ) +
      (777209718336349866793827 / 1000000000000000000000 : ℝ) * t +
      (6869663524683276273 / 25000000000000000 : ℝ) * t ^ 2 +
      (36910973977857 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert1_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert1Alpha (51815 / 100000) 1 (-2 : ℝ) (1 + 4 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-16560763591746731 / 12500000000000 : ℝ) + (-3364497 / 6250 : ℝ) * t +
        (-3364497 / 62500 : ℝ) * t ^ 2) +
        √2 * (((364946312411 / 250000000 : ℝ) + (1094946312411 / 1250000000 : ℝ) * t +
          (876 / 5 : ℝ) * t ^ 2 + (292 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-13506 / 25 : ℝ) + (-1054 / 5 : ℝ) * t + (-527 / 25 : ℝ) * t ^ 2) +
        √2 * (((9173 / 20 : ℝ) + (23173 / 100 : ℝ) * t + (42 : ℝ) * t ^ 2 + (14 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-162839574901963849 / 200000000000000 : ℝ) + (-40563 / 125 : ℝ) * t +
        (-40563 / 1250 : ℝ) * t ^ 2) +
        √2 * (((1519021825569 / 2000000000 : ℝ) + (4159021825569 / 10000000000 : ℝ) * t +
          (396 / 5 : ℝ) * t ^ 2 + (132 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((18489675271362063357407 / 25000000000000000000 : ℝ) +
        (87558852507865525357407 / 125000000000000000000 : ℝ) * t +
        (24242283015903 / 125000000000 : ℝ) * t ^ 2 +
        (10323759005301 / 625000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((216778100762001 / 2000000000000 : ℝ) + (1169157088080001 / 10000000000000 : ℝ) * t +
        (1915848480977 / 50000000000 : ℝ) * t ^ 2 + (989949493659 / 250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((9526885247562616731273343097105199 / 40000000000000000000000000000 : ℝ) +
      (1291100045222085452951439 / 5000000000000000000 : ℝ) * t +
      (5754236405219845452951439 / 50000000000000000000 : ℝ) * t ^ 2 +
      (21487301124993 / 781250000 : ℝ) * t ^ 3 + (59187301124993 / 15625000000 : ℝ) * t ^ 4 +
      (36192 / 125 : ℝ) * t ^ 5 + (6032 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((31899515852748082659178144919 / 200000000000000000000000 : ℝ) +
        (164678070327639332499178144919 / 1000000000000000000000000 : ℝ) * t +
        (8370923392808421869 / 125000000000000 : ℝ) * t ^ 2 +
        (8443187130936140623 / 625000000000000 : ℝ) * t ^ 3 + (8479319 / 6250 : ℝ) * t ^ 4 +
        (8479319 / 156250 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((370694712441904937826239 / 4000000000000000000 : ℝ) +
      (1082692442441344937826239 / 10000000000000000000 : ℝ) * t +
      (5137083362439104937826239 / 100000000000000000000 : ℝ) * t ^ 2 +
      (20209971624993 / 1562500000 : ℝ) * t ^ 3 + (57909971624993 / 31250000000 : ℝ) * t ^ 4 +
      (18096 / 125 : ℝ) * t ^ 5 + (3016 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((126084914275046708310784387829355422639 / 10000000000000000000000000000000000 : ℝ) +
          (1266502428025104820040988362593055672639 / 50000000000000000000000000000000000 : ℝ) * t +
          (127365881064796963407710490589 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (262468557485611453262926871863 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (584167626022539039 / 312500000000000 : ℝ) * t ^ 4 +
          (1662421603522679039 / 7812500000000000 : ℝ) * t ^ 5 + (6032 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert1Alpha (51815 / 100000) 1 (-2 : ℝ) (1 + 4 + t) X Y = X ^ 2 * M11 +
      2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert1_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedCert1Alpha (51815 / 100000) 1 (-2 : ℝ) 1 X Y +
      (1 : ℝ) * (17 - 12 * √2) * evenQuad mixedCert1Alpha (51815 / 100000) 1 (-2 : ℝ) (1 + 2) X Y +
      X ^ 2 * ((25 / 21 : ℝ) * (oddPsi mixedCert1Alpha (51815 / 100000) 1 (-514388231 / 400000000
          : ℝ) 1 (51815 / 100000) +
      (92871769 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1
          (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (2035437484049 / 2024200000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 /
          100000) 1 (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-164518527519690417113864513544191047 / 3524099812800000000000000000000 : ℝ)) +
        √2 * (((116334761122413932198206792355003447 / 3524099812800000000000000000000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-34318 / 5 : ℝ)) +
        √2 * (((121337 / 25 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-990464048527354641 / 100000000000000 : ℝ)) +
        √2 * (((350180559353831547 / 50000000000000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((366943470156959388115919810925947549948939 /
          352409981280000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((643101728869 / 2500000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((9793794581861347386599836943986563344099650201 / 22025623830000000000000000000000000000
            : ℝ)) +
      √2 * ((0 : ℝ) -
        ((577104879852814194298765213464038858960850453 / 1835468652500000000000000000000000000 :
            ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((612139582901207944452927548091895688724220453 /
          5506405957500000000000000000000000000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((72737304564375026014602111588179421898764986279 /
            275320297875000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert1Alpha (51815 / 100000) 1 (-2 : ℝ) 1 X Y +
      (1 : ℝ) * (17 - 12 * √2) * evenQuad mixedCert1Alpha (51815 / 100000) 1 (-2 : ℝ) (1 + 2) X Y +
      X ^ 2 * ((25 / 21 : ℝ) * (oddPsi mixedCert1Alpha (51815 / 100000) 1 (-514388231 / 400000000
          : ℝ) 1 (51815 / 100000) +
      (92871769 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedCert1Alpha (51815 / 100000) 1
          (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (2035437484049 / 2024200000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedCert1Alpha (51815 /
          100000) 1 (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2))) = X ^ 2 * M11 + 2 * X
          * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-657744928316787514301359621711207 / 58734996880000000000000000000 : ℝ)
        * X ^ 2 +
      (-6067996430121 / 1250000000 : ℝ) * X * Y + (-42237 / 25 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert1_casimir_sigma : casimir3d (51815 / 100000) 0 = (-514388231 / 400000000 : ℝ) :=
    by unfold casimir3d; norm_num

theorem mixedCert1_casimir_eps : casimir3d 1 0 = (-2 : ℝ) := by unfold casimir3d; norm_num

theorem mixedCert1_b2_eps : casimir3d_b2 1 0 = (1 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedCert1_b1_sigma : rpB1 (51815 / 100000) 0 (1 - (51815 / 100000)) = (92871769 /
    103630000 : ℝ) := by rw [rpB1_scalar]; norm_num

theorem mixedCert1_b2_sigma : rpB2Scalar (51815 / 100000) (1 - (51815 / 100000)) = (2035437484049
    / 2024200000000 : ℝ) := by unfold rpB2Scalar; norm_num

theorem mixedCert1_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedCert1Alpha (51815 / 100000) 1 := by
  unfold mixedSigmaLead
  rw [mixedCert1_casimir_sigma, mixedCert1_b1_sigma, mixedCert1_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedCert1_iso_sig

theorem mixedCert1_kappa_le : (25 / 21 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((51815 / 100000) : ℝ) -
    1) := by
  rw [show ((51815 / 100000) : ℝ) - 1 = -(48185 / 100000 : ℝ) by norm_num]
  exact four_rhoCoord_half_rpow_ge

/-- The isolated `σ`, `ε` contribution is nonnegative against `mixedCert1Alpha`. -/
theorem mixedCert1_isolated_nonneg (S : MixedCorrelator3DSolution (51815 / 100000) 1) (x y : ℝ) :
    0 ≤ mixedPair mixedCert1Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedCert1Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedCert1Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedCert1_kappa_le mixedCert1_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedCert1_casimir_sigma, mixedCert1_casimir_eps, mixedCert1_b2_eps, mixedCert1_b1_sigma,
        mixedCert1_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedCert1_iso_core X Y
  · rw [mixedCert1_casimir_eps]; exact mixedCert1_iso_etail ht X Y
  · rw [mixedCert1_casimir_sigma]; exact mixedCert1_iso_sm ht
  · rw [mixedCert1_casimir_sigma]; exact mixedCert1_iso_sp ht

/-- **Packet P9 exclusion.** No unitary 3D mixed-correlator crossing solution with gaps
`Δ_{σ'}, Δ_{ε'} ≥ 3` exists at `(Δ_σ, Δ_ε) = ((51815 / 100000), 1)`. -/
theorem mixedCert1_excludes (S : MixedCorrelator3DSolution (51815 / 100000) 1) : False :=
  S.exclusion mixedCert1Alpha mixedCert1Alpha_identity_pos (mixedCert1_isolated_nonneg S)
    (fun i x y => mixedCert1_even_nonneg _ (S.gapE i) x y) (fun k => mixedCert1_odd_nonneg _
        (S.gapO k))

end MixedCert1Exclusion

section MixedCert2Exclusion

theorem mixedCert2_iso_sig :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-514388231 / 400000000 : ℝ) 1
        (51815 / 100000) +
      (10000 / 10363 : ℝ) * (3 - 2 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 /
          100000) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (20363 / 20242 : ℝ) * (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 /
          100000) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-514388231 / 400000000 :
      ℝ) 1 (51815 / 100000) +
      (10000 / 10363 : ℝ) * (3 - 2 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 /
          100000) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (20363 / 20242 : ℝ) * (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 /
          100000) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2) =
      ((-268035195807111298671271789 / 10488392300000000000000 : ℝ)) +
      √2 * (((13078660992985206816422463 / 723337400000000000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-31849207122603799299238071 / 5244196150000000000000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((31418124943335912181294452546600199 / 2097678460000000000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedCert2_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-514388231 / 400000000 : ℝ)
        (-1) ((51815 / 100000) + 3 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-514388231 / 400000000 :
      ℝ) (-1) ((51815 / 100000) + 3 + t) =
      ((190859385851853 / 10000000000000 : ℝ) + (15227327193 / 1250000000 : ℝ) * t +
      (216411 / 125000 : ℝ) * t ^ 2) +
      √2 * (((151085712165029 / 100000000000000 : ℝ) + (12049135921 / 5000000000 : ℝ) * t +
        (211089 / 250000 : ℝ) * t ^ 2 + (2 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((212226132174264410742435873 / 10000000000000000000000000 : ℝ) +
      (7794936020631774089277 / 500000000000000000000 : ℝ) * t +
      (73134692666712093 / 25000000000000000 : ℝ) * t ^ 2 +
      (141421356237 / 1250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-514388231 / 400000000 : ℝ) 1
        ((51815 / 100000) + 4 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-514388231 / 400000000 :
      ℝ) 1 ((51815 / 100000) + 4 + t) =
      ((-25047612573755779 / 10000000000000 : ℝ) + (-1382702727861 / 1250000000 : ℝ) * t +
      (-15301647 / 125000 : ℝ) * t ^ 2) +
      √2 * (((219990941227692453 / 100000000000000 : ℝ) + (6598915144621 / 5000000000 : ℝ) * t +
        (13825539 / 50000 : ℝ) * t ^ 2 + (102 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((6063804694518645525189379361 / 10000000000000000000000000 : ℝ) +
      (380146438300780815351177 / 500000000000000000000 : ℝ) * t +
      (1343160596087536743 / 5000000000000000 : ℝ) * t ^ 2 +
      (7212489168087 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedCert2_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-807128231 / 400000000 : ℝ)
        ((101815 / 100000) + 4 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-3440050010411939 / 2500000000000 : ℝ) + (-347853039487 / 625000000 : ℝ) * t +
        (-3465949 / 62500 : ℝ) * t ^ 2) +
        √2 * (((38038983403881073 / 25000000000000 : ℝ) + (567234447923 / 625000000 : ℝ) * t +
          (903267 / 5000 : ℝ) * t ^ 2 + (12 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-4429652684008263 / 10000000000000 : ℝ) + (-107449531067 / 625000000 : ℝ) * t +
        (-1070609 / 62500 : ℝ) * t ^ 2) +
        √2 * (((37437710270265841 / 100000000000000 : ℝ) + (937096008171 / 5000000000 : ℝ) * t +
          (2107623 / 62500 : ℝ) * t ^ 2 + (56 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-16404778951835963 / 20000000000000 : ℝ) + (-406350617667 / 1250000000 : ℝ) * t +
        (-4048809 / 125000 : ℝ) * t ^ 2) +
        √2 * (((150865421472188741 / 200000000000000 : ℝ) + (4081816940271 / 10000000000 : ℝ) * t +
          (1204356 / 15625 : ℝ) * t ^ 2 + (128 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1939474612441657073114802301 / 2500000000000000000000000 : ℝ) +
        (45433760980916607745751 / 62500000000000000000 : ℝ) * t +
        (100013652184126279 / 500000000000000 : ℝ) * t ^ 2 +
        (424264068711 / 25000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((864839076820596048753400317 / 10000000000000000000000000 : ℝ) +
        (46565763546221653812527 / 500000000000000000000 : ℝ) * t +
        (191002003096294651 / 6250000000000000 : ℝ) * t ^ 2 +
        (989949493659 / 312500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-1240153575116835319969650519229643 / 20000000000000000000000000000 : ℝ) +
      (-15952321419928565771049931259 / 500000000000000000000000 : ℝ) * t +
      (-135474038140227729645009 / 50000000000000000000 : ℝ) * t ^ 2 +
      (14055651133886889 / 9765625000000 : ℝ) * t ^ 3 + (198693925397 / 488281250 : ℝ) * t ^ 4 +
      (15656628 / 390625 : ℝ) * t ^ 5 + (832 / 625 : ℝ) * t ^ 6) +
      √2 * (((96617246431025367651364794837399 / 2000000000000000000000000000 : ℝ) +
        (120719190811021392353147769 / 4000000000000000000000 : ℝ) * t +
        (88811802532122653976319 / 12500000000000000000 : ℝ) * t ^ 2 +
        (494523389600200751 / 625000000000000 : ℝ) * t ^ 3 +
        (74562382501 / 1562500000 : ℝ) * t ^ 4 + (742927 / 390625 : ℝ) * t ^ 5) -
        (0 : ℝ)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((25103638418057586552524606073207 / 40000000000000000000000000000 : ℝ) +
      (9139745621462242980211062941 / 1000000000000000000000000 : ℝ) * t +
      (614194783387348225554327 / 100000000000000000000 : ℝ) * t ^ 2 +
      (268022868028253383 / 156250000000000 : ℝ) * t ^ 3 +
      (7908355159421 / 31250000000 : ℝ) * t ^ 4 + (7828314 / 390625 : ℝ) * t ^ 5 +
      (416 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((1262206274991702168111051477643792469507563 /
            200000000000000000000000000000000000000 : ℝ) +
          (4310414552384980656962313340850785253 / 400000000000000000000000000000000 : ℝ) * t +
          (9173034610439723242637668860951603 / 1250000000000000000000000000000 : ℝ) * t ^ 2 +
          (159892335705054821013885933987 / 62500000000000000000000000 : ℝ) * t ^ 3 +
          (74126769384593376008737 / 156250000000000000000 : ℝ) * t ^ 4 +
          (1670728543925085699 / 39062500000000000 : ℝ) * t ^ 5 + (832 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-807128231 / 400000000
      : ℝ) ((101815 / 100000) + 4 + t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert2_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-807128231 / 400000000 : ℝ)
        (101815 / 100000) X Y +
      (836695307 / 836563538 : ℝ) * (17 - 12 * √2) * evenQuad mixedCert2Alpha (51815 / 100000)
          (101815 / 100000) (-807128231 / 400000000 : ℝ) ((101815 / 100000) + 2) X Y +
      X ^ 2 * (((1 + √2) / 2) * (oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000)
          (-514388231 / 400000000 : ℝ) 1 (51815 / 100000) +
      (10000 / 10363 : ℝ) * (3 - 2 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 /
          100000) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (20363 / 20242 : ℝ) * (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 /
          100000) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-4643624740740076292004928326451 / 423342978404900000000000000 : ℝ)) +
        √2 * (((2626836778623050494296477208303 / 338674382723920000000000000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-237432998569500560099258699 / 41828176900000000000000 : ℝ)) +
        √2 * (((335786672811383545864193557 / 83656353800000000000000 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-841689411139901987766566799 / 83656353800000000000000 : ℝ)) +
        √2 * (((1190328812636290899354996857 / 167312707600000000000000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((28985755097480453337029430683352959 / 1167842699048000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((806961395522728648605247217165009 / 8365635380000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-11039567870127268150353775886508445884039845089206438135669 /
            141661319920744296214480000000000000000000000000000 : ℝ)) +
      √2 * (((487884581410972512172159219593073734336310871890108303563 /
          8853832495046518513405000000000000000000000000000 : ℝ)) -
        (0 : ℝ)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((-5519701807342397949356781357726622928772255521512854744619 /
          283322639841488592428960000000000000000000000000000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((1965345804802648376878203986134286770406837566763509372431 /
            885383249504651851340500000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedCert2Alpha (51815 / 100000) (101815 / 100000) (-807128231 / 400000000
      : ℝ) (101815 / 100000) X Y +
      (836695307 / 836563538 : ℝ) * (17 - 12 * √2) * evenQuad mixedCert2Alpha (51815 / 100000)
          (101815 / 100000) (-807128231 / 400000000 : ℝ) ((101815 / 100000) + 2) X Y +
      X ^ 2 * (((1 + √2) / 2) * (oddPsi mixedCert2Alpha (51815 / 100000) (101815 / 100000)
          (-514388231 / 400000000 : ℝ) 1 (51815 / 100000) +
      (10000 / 10363 : ℝ) * (3 - 2 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 /
          100000) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (20363 / 20242 : ℝ) * (17 - 12 * √2) * oddPsi mixedCert2Alpha (51815 / 100000) (101815 /
          100000) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2))) = X ^ 2 * M11 + 2 * X *
          Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedCert2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((3398566216516182734216500070733 / 1693371913619600000000000000 : ℝ) * X
        ^ 2 +
      (-103073593604258702055175461 / 20914088450000000000000 : ℝ) * X * Y +
      (-29244150466111281201684561 / 20914088450000000000000 : ℝ) * Y ^ 2 +
      (-31849207122603799299238071 / 10488392300000000000000 : ℝ) * X ^ 2 * √2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedCert2_casimir_sigma : casimir3d (51815 / 100000) 0 = (-514388231 / 400000000 : ℝ) :=
    by unfold casimir3d; norm_num

theorem mixedCert2_casimir_eps : casimir3d (101815 / 100000) 0 = (-807128231 / 400000000 : ℝ) :=
    by unfold casimir3d; norm_num

theorem mixedCert2_b2_eps : casimir3d_b2 (101815 / 100000) 0 = (836695307 / 836563538 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedCert2_b1_sigma : rpB1 (51815 / 100000) 0 ((101815 / 100000) - (51815 / 100000)) =
    (10000 / 10363 : ℝ) := by rw [rpB1_scalar]; norm_num

theorem mixedCert2_b2_sigma : rpB2Scalar (51815 / 100000) ((101815 / 100000) - (51815 / 100000))
    = (20363 / 20242 : ℝ) := by unfold rpB2Scalar; norm_num

theorem mixedCert2_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedCert2Alpha (51815 / 100000) (101815
    / 100000) := by
  unfold mixedSigmaLead
  rw [mixedCert2_casimir_sigma, mixedCert2_b1_sigma, mixedCert2_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedCert2_iso_sig

theorem mixedCert2_kappa_le : ((1 + √2) / 2) ≤ (4 * rhoCoord (1 / 2)) ^ (((51815 / 100000) : ℝ) -
    (101815 / 100000)) := by
  rw [show ((51815 / 100000) : ℝ) - (101815 / 100000) = -(1 / 2 : ℝ) by norm_num,
      four_rhoCoord_half_rpow_neg_half]

/-- The isolated `σ`, `ε` contribution is nonnegative against `mixedCert2Alpha`. -/
theorem mixedCert2_isolated_nonneg (S : MixedCorrelator3DSolution (51815 / 100000) (101815 /
    100000)) (x y : ℝ) :
    0 ≤ mixedPair mixedCert2Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedCert2Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedCert2Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedCert2_kappa_le mixedCert2_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedCert2_casimir_sigma, mixedCert2_casimir_eps, mixedCert2_b2_eps, mixedCert2_b1_sigma,
        mixedCert2_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedCert2_iso_core X Y
  · rw [mixedCert2_casimir_eps]; exact mixedCert2_iso_etail ht X Y
  · rw [mixedCert2_casimir_sigma]; exact mixedCert2_iso_sm ht
  · rw [mixedCert2_casimir_sigma]; exact mixedCert2_iso_sp ht

/-- **Packet P9 exclusion.** No unitary 3D mixed-correlator crossing solution with gaps
`Δ_{σ'}, Δ_{ε'} ≥ 3` exists at `(Δ_σ, Δ_ε) = ((51815 / 100000), (101815 / 100000))`. -/
theorem mixedCert2_excludes (S : MixedCorrelator3DSolution (51815 / 100000) (101815 / 100000)) :
    False :=
  S.exclusion mixedCert2Alpha mixedCert2Alpha_identity_pos (mixedCert2_isolated_nonneg S)
    (fun i x y => mixedCert2_even_nonneg _ (S.gapE i) x y) (fun k => mixedCert2_odd_nonneg _
        (S.gapO k))

end MixedCert2Exclusion

/-! ## M. Combined Corollary (Packet P9)

The `⟨σσσσ⟩` equation alone, with the `Λ = 3` single-correlator functional `ising3dDualAlpha`,
gives `Δ_ε < 42/25` for every mixed solution at `Δ_σ = 0.51815`. The two mixed certificates then
remove `Δ_ε = 1` and `Δ_ε = 1.01815`. -/

section MixedCombined

/-- The single-correlator functional `ising3dDualAlpha` placed on the `⟨σσσσ⟩` equation. -/
def mixedEq1Alpha : MixedVec := fun e j => if e = 0 then ising3dDualAlpha j else 0

theorem mixedPair_eq1Alpha (V : MixedVec) :
    mixedPair mixedEq1Alpha V = ∑ j : Fin 3, ising3dDualAlpha j * V 0 j := by
  simp [mixedPair, mixedEq1Alpha]

theorem oddPsi_eq1Alpha (ds de C s p : ℝ) : oddPsi mixedEq1Alpha ds de C s p = 0 := by
  rw [oddPsi, mixedPair_eq1Alpha]
  have h : oddTermVec ds de C s p 0 = fun _ => 0 := rfl
  simp [h]

theorem evenQuad_eq1Alpha (ds de C p x y : ℝ) :
    evenQuad mixedEq1Alpha ds de C p x y =
      x ^ 2 * ∑ j : Fin 3, ising3dDualAlpha j * radialBasisVec3D ds C p j := by
  rw [evenQuad, mixedPair_eq1Alpha, Finset.mul_sum]
  have h : evenTermVec ds de C p x y 0 = fun j => x ^ 2 * radialBasisVec3D ds C p j := rfl
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem MixedOddBlockData.eq1Alpha_nonneg {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockData ds de Δ ℓ) : 0 ≤ mixedPair mixedEq1Alpha B.vec :=
  B.pair_nonneg _ (fun _ _ => by rw [oddPsi_eq1Alpha]) (fun _ _ => by rw [oddPsi_eq1Alpha])
    (fun _ => by simp [oddPsi_eq1Alpha]) (fun _ => by simp [oddPsi_eq1Alpha])

theorem MixedEvenBlockData.eq1Alpha_nonneg {de Δ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockData (51815 / 100000) de Δ ℓ) (hsc : ℓ = 0 → (42 : ℝ) / 25 ≤ Δ)
    (x y : ℝ) : 0 ≤ mixedPair mixedEq1Alpha (B.vec x y) := by
  rcases B.hunit with ⟨hl0, -⟩ | ⟨hl2, -, hΔ⟩
  · subst hl0
    have hΔ := hsc rfl
    refine B.pair_nonneg _ (casimir3d_b2_scalar_ge_107_div_100 hΔ) (fun x y => ?_)
      (fun t ht x y => ?_) x y
    · rw [evenQuad_eq1Alpha, evenQuad_eq1Alpha]
      nlinarith [mul_nonneg (sq_nonneg x) (ising3dDualAlpha_scalar_pair_nonneg hΔ)]
    · rw [evenQuad_eq1Alpha]
      exact mul_nonneg (sq_nonneg x) (ising3dDualAlpha_scalar_tail_nonneg hΔ ht)
  · refine B.pair_nonneg _ (casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)) (fun x y => ?_)
      (fun t ht x y => ?_) x y
    · rw [evenQuad_eq1Alpha, evenQuad_eq1Alpha]
      nlinarith [mul_nonneg (sq_nonneg x) (ising3dDualAlpha_spin_pair_nonneg hl2 hΔ)]
    · rw [evenQuad_eq1Alpha]
      exact mul_nonneg (sq_nonneg x) (ising3dDualAlpha_spin_tail_nonneg hl2 hΔ ht)

/-- `⟨σσσσ⟩` projection: every mixed solution at `Δ_σ = 0.51815` has `Δ_ε < 42/25`. -/
theorem MixedCorrelator3DSolution.eps_lt {de : ℝ}
    (S : MixedCorrelator3DSolution (51815 / 100000) de) : de < 42 / 25 := by
  by_contra h
  push Not at h
  refine S.exclusion mixedEq1Alpha ?_ (fun x y => add_nonneg
      (S.epsBlock.eq1Alpha_nonneg (fun _ => h) x y)
      (mul_nonneg (sq_nonneg x) S.sigBlock.eq1Alpha_nonneg))
    (fun i x y => (S.blockE i).eq1Alpha_nonneg
      (fun h0 => le_trans (by norm_num) (S.gapE i h0)) x y)
    (fun k => (S.blockO k).eq1Alpha_nonneg)
  rw [mixedPair_eq1Alpha]
  exact ising3dDualAlpha_identity_pos

/-- **Packet P9 combined corollary.** Every unitary 3D mixed-correlator crossing solution at
`Δ_σ = 51815/100000` with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` has `Δ_ε < 42/25`, `ν = 1/(3 - Δ_ε) < 25/33`,
`Δ_ε ≠ 1` and `Δ_ε ≠ 101815/100000`. Conditional on the block data hypotheses (in particular the
numerically checked pairing inequalities `c₀ ≤ c₂`, `c₁ ≤ c₃` of `MixedOddBlockData`). -/
theorem MixedCorrelator3DSolution.ising_combined {de : ℝ}
    (S : MixedCorrelator3DSolution (51815 / 100000) de) :
    de < 42 / 25 ∧ 1 / (3 - de) < 25 / 33 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 := by
  have h := S.eps_lt
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  · rintro rfl; exact mixedCert1_excludes S
  · rintro rfl; exact mixedCert2_excludes S

end MixedCombined

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
