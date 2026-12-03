/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursionLambda5

/-!
# 3D Mixed-Correlator Bootstrap at `Λ = 5`: `⟨σσσσ⟩`, `⟨σεσε⟩`, `⟨εεεε⟩` with Thirty Components

This module extends the five-equation 3D `σ`/`ε` mixed-correlator framework of
`Bootstrap3DMixedCorrelator` from derivative order `Λ = 3` (fifteen components) to `Λ = 5`
(six crossing derivatives per equation, thirty components). It then proves a mixed-only
exclusion at `(Δ_σ, Δ_ε) = (0.51815, 1.045)`, beyond the `Λ = 3` reach. Write
`δ = Δ_ε - Δ_σ` and `Σ = (Δ_σ + Δ_ε) / 2`.

## Contents

1. **Section A (`MixedJets5`):** the radial jets `r_p^{(k)}(0) / r_p(0)` for `k ≤ 5`
   (`radialJet5`, checked against `Bootstrap3DHighOrder`), and the transverse Taylor data
   `g_{0,2}, g_{1,2}, g_{2,2}, g_{3,2}, g_{0,4}, g_{1,4}` of `g^{pm}` and `G^{RP}` (`pmTr5`,
   `rpTr5`). These are quadratic in the Casimir `C` and carry `δ⁴` terms. The odd and even crossing
   derivative vectors `mixedOddVec5`, `mixedEvenVec5` cover `(1,0), (3,0), (1,2), (5,0), (3,2),
   (1,4)` and `(0,0), (2,0), (0,2), (4,0), (2,2), (0,4)`. At `δ = 0` the order-`y²` data agree
   with the `Λ = 3` relations, and the equal-external data agree with HighOrder's
   `casimir3d_G2`, `casimir3d_G4`.
2. **Section B (`MixedBasis5`):** radial-basis vectors for the three block types. Their first
   three components are the `Λ = 3` vectors (`basis5_low`).
3. **Section C (`MixedVec5Sec`):** `MixedVec5`, `mixedPair5`, the identity vector (extending the
   `Λ = 3` one), and the dual-functional exclusion principle.
4. **Section D (`MixedBlocks5`):** block data `MixedOddBlockData5` (exact `c₁, c₂, c₃`, with
   `c₀ ≤ c₂`, `c₁ ≤ c₃` proved) and `MixedEvenBlockData5`, and their positivity criteria. Odd
   blocks use both radial pairings (`k = 0, 2` and `k = 1, 3`), and even blocks pair `k = 0, 1`
   through `b₂(Δ, ℓ)`.
5. **Section E (`MixedSolution5`):** `MixedCorrelator3DSolution5` and its general exclusion
   theorem.
6. **Section F (`MixedContinuum5`):** `QuadC`, the degree-2 Bernstein criterion in `C`, and the
   proofs that every radial functional is quadratic in `C`.
7. **Section G (`MixedFamilies5`):** reduction of positivity on all unitary blocks above the
   gaps to the scalar, even-spin and odd-spin families, with pairings on the family Casimir
   interval and tails on the swept `(C, p)` region (`mixedOdd5_nonneg_of_families`,
   `mixedEven5_nonneg_of_families`).
8. **Section H (`MixedIsolated5`):** the isolated `σ`, `ε` criterion `mixed5_isolated_nonneg`.
9. **Section I (`MixedCert5`):** the rational functional `mixedCert5Alpha` (denominators
   dividing `10⁵`), its identity value `55108108649091070923771 / 5 · 10²⁴ > 0`, and explicit
   `ℚ(√2)` forms of its radial functionals. It also holds 67 univariate polynomial conditions in
   `x ≥ 0`, each certified by twelve-digit `√2` bounds, Bernstein expansions on 81 dyadic
   intervals and a shifted-coefficient tail. These give `mixedCert5_odd_nonneg`,
   `mixedCert5_even_nonneg`, `mixedCert5_isolated_nonneg` and the headline
   `mixedCert5_excludes`: no `MixedCorrelator3DSolution5` exists at
   `(51815/100000, 209/200)`.

## Comparison

The largest `Δ_ε` excluded at `Δ_σ = 0.51815`. Each certified row excludes that single point. The
LP rows are floating-point optima in the same `(C, p)`-region reduction and are not proofs.

| quantity | `Δ_ε` | status |
|---|---|---|
| packet P9, `Λ = 3`, certified (`mixedCert2_excludes`) | `1.01815` | Lean |
| `Λ = 3` LP limit | `≈ 1.0266` | float |
| `Λ = 5` LP limit | `≈ 1.0508` | float |
| this module, `Λ = 5` (`mixedCert5_excludes`) | `1.045` | Lean |

All of these lie well below the 3D Ising value `Δ_ε ≈ 1.41263`. At
`Δ_σ = 0.6` and `0.7` the `Λ = 5` LP shows no gain over `Λ = 3`.

## Scope note

The order-`y⁴` relations in `pmTr5`, `rpTr5` with `δ ≠ 0` are definitions. They were solved
from the unequal-external Casimir equation by computer algebra (sympy) and are not derived
here from the PDE. Their `δ = 0` restriction is checked against the equal-external relations
proved in `Bootstrap3DHighOrder`. The odd blocks carry the exact radial ratios `c₁, c₂, c₃` of
`Bootstrap3DMixedRadialRecursion` (the same fields as `MixedOddBlockDataExact`), so the pairing
inequalities `c₀ ≤ c₂`, `c₁ ≤ c₃` are theorems, not hypotheses. The ratio fields themselves are
hypotheses with exact closed-form values; deriving them from the Casimir PDE inside Lean is
separate work (packet P40). Reflection positivity `c_k ≥ 0` and summability remain hypotheses.
Nothing here derives conformal invariance or the scaling limit of the lattice Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Radial Jets and Unequal-External Transverse Data at Order `y⁴` -/

section MixedJets5

/-- Fourth normalized radial derivative `r_p^{(4)}(0) / r_p(0)`. -/
def radialD4 (p : ℝ) : ℝ :=
  64 * p ^ 4 - 96 * Real.sqrt 2 * p ^ 3 + 248 * p ^ 2 - 54 * Real.sqrt 2 * p

/-- Fifth normalized radial derivative `r_p^{(5)}(0) / r_p(0)`. -/
def radialD5 (p : ℝ) : ℝ :=
  128 * Real.sqrt 2 * p ^ 5 - 640 * p ^ 4 + 1360 * Real.sqrt 2 * p ^ 3 - 1640 * p ^ 2 +
    642 * Real.sqrt 2 * p

/-- The diagonal jet `(r_p^{(k)}(0) / r_p(0))_{k ≤ 5}` of the radial power `r_p = ρ(1/2 + x)^p`. -/
def radialJet5 (p : ℝ) : Fin 6 → ℝ :=
  ![1, radialD1 p, radialD2 p, radialD3 p, radialD4 p, radialD5 p]

/-- The jet entries are the exact derivatives computed in `Bootstrap3DHighOrder`. -/
theorem radialJet5_eq (p : ℝ) (k : Fin 6) :
    radialJet5 p k = radialPowDerivCoeff (Fin.castLE (by norm_num) k) p := by
  fin_cases k <;> rfl

/-- **Exact jet of every radial power:** `∂_x^k r_p(0) = radialJet5 p k · r_p(0)` for `k ≤ 5`. -/
theorem iteratedDeriv_radialPow_zero_jet5 (p : ℝ) (k : Fin 6) :
    iteratedDeriv k (radialPow p) 0 = radialJet5 p k * radialPow p 0 := by
  rw [radialJet5_eq]
  exact iteratedDeriv_radialPow_zero p (Fin.castLE (by norm_num) k)

/-- Transverse Taylor data of a `⟨σεσε⟩` (`g^{pm}`) block at `(0, 0)` from its diagonal
data `g k = ∂_x^k g(0, 0)` (`k ≤ 5`), solved from the `y⁰` and `y²` Taylor coefficients of the
Casimir equation: entries `g_{0,2}, g_{1,2}, g_{2,2}, g_{3,2}, g_{0,4}, g_{1,4}`. -/
def pmTr5 (C δ : ℝ) (g : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => 4 * C * g 0 - 2 * δ ^ 2 * g 0 + 3 * g 1 - (1 / 2) * g 2
  | ⟨1, _⟩ => -8 * C * g 0 + 4 * C * g 1 - 2 * δ ^ 2 * g 1 + 6 * g 1 + 3 * g 2 - (1 / 2) * g 3
  | ⟨2, _⟩ => 64 * C * g 0 - 16 * C * g 1 + 4 * C * g 2 - 16 * δ ^ 2 * g 0 - 2 * δ ^ 2 * g 2 +
    24 * g 1 + 12 * g 2 + 3 * g 3 - (1 / 2) * g 4
  | ⟨3, _⟩ => -384 * C * g 0 + 192 * C * g 1 - 24 * C * g 2 + 4 * C * g 3 - 48 * δ ^ 2 * g 1 -
    2 * δ ^ 2 * g 3 + 144 * g 1 + 72 * g 2 + 18 * g 3 + 3 * g 4 - (1 / 2) * g 5
  | ⟨4, _⟩ => 24 * C ^ 2 * g 0 - 24 * C * δ ^ 2 * g 0 + 108 * C * g 0 + 24 * C * g 1 - 6 * C * g 2 +
    6 * δ ^ 4 * g 0 - 60 * δ ^ 2 * g 0 - 6 * δ ^ 2 * g 1 + 3 * δ ^ 2 * g 2 + 93 * g 1 -
    (51 / 2) * g 2 - (3 / 2) * g 3 + (3 / 8) * g 4
  | ⟨5, _⟩ => -96 * C ^ 2 * g 0 + 24 * C ^ 2 * g 1 + 48 * C * δ ^ 2 * g 0 - 24 * C * δ ^ 2 * g 1 -
    456 * C * g 0 + 204 * C * g 1 + 36 * C * g 2 - 6 * C * g 3 + 6 * δ ^ 4 * g 1 +
    24 * δ ^ 2 * g 0 - 144 * δ ^ 2 * g 1 - 6 * δ ^ 2 * g 2 + 3 * δ ^ 2 * g 3 + 318 * g 1 +
    207 * g 2 - (105 / 2) * g 3 - (3 / 2) * g 4 + (3 / 8) * g 5

/-- Transverse Taylor data of a reflection-positive `G^{RP}` block at `(0, 0)` from its diagonal
data `g k = ∂_x^k g(0, 0)` (`k ≤ 5`), solved from the `y⁰` and `y²` Taylor coefficients of the
Casimir equation: entries `g_{0,2}, g_{1,2}, g_{2,2}, g_{3,2}, g_{0,4}, g_{1,4}`. -/
def rpTr5 (C δ : ℝ) (g : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => 4 * C * g 0 + 4 * δ ^ 2 * g 0 + 3 * g 1 - (1 / 2) * g 2
  | ⟨1, _⟩ => -8 * C * g 0 + 4 * C * g 1 + 8 * δ ^ 2 * g 0 + 4 * δ ^ 2 * g 1 + 6 * g 1 + 3 * g 2 -
    (1 / 2) * g 3
  | ⟨2, _⟩ => 64 * C * g 0 - 16 * C * g 1 + 4 * C * g 2 + 64 * δ ^ 2 * g 0 + 16 * δ ^ 2 * g 1 +
    4 * δ ^ 2 * g 2 + 24 * g 1 + 12 * g 2 + 3 * g 3 - (1 / 2) * g 4
  | ⟨3, _⟩ => -384 * C * g 0 + 192 * C * g 1 - 24 * C * g 2 + 4 * C * g 3 + 384 * δ ^ 2 * g 0 +
    192 * δ ^ 2 * g 1 + 24 * δ ^ 2 * g 2 + 4 * δ ^ 2 * g 3 + 144 * g 1 + 72 * g 2 + 18 * g 3 +
    3 * g 4 - (1 / 2) * g 5
  | ⟨4, _⟩ => 24 * C ^ 2 * g 0 + 48 * C * δ ^ 2 * g 0 + 108 * C * g 0 + 24 * C * g 1 - 6 * C * g 2 +
    24 * δ ^ 4 * g 0 + 180 * δ ^ 2 * g 0 - 6 * δ ^ 2 * g 2 + 93 * g 1 - (51 / 2) * g 2 -
    (3 / 2) * g 3 + (3 / 8) * g 4
  | ⟨5, _⟩ => -96 * C ^ 2 * g 0 + 24 * C ^ 2 * g 1 + 48 * C * δ ^ 2 * g 1 - 456 * C * g 0 +
    204 * C * g 1 + 36 * C * g 2 - 6 * C * g 3 + 96 * δ ^ 4 * g 0 + 24 * δ ^ 4 * g 1 +
    648 * δ ^ 2 * g 0 + 324 * δ ^ 2 * g 1 - 12 * δ ^ 2 * g 2 - 6 * δ ^ 2 * g 3 + 318 * g 1 +
    207 * g 2 - (105 / 2) * g 3 - (3 / 2) * g 4 + (3 / 8) * g 5

/-- Normalized odd (`F_-`) derivatives `(1,0), (3,0), (1,2), (5,0), (3,2), (1,4)` of
`v^a g(u, v) ∓ u^a g(v, u)`, divided by `2 · 4^{-a}`, from the diagonal data `g` and transverse
data `h` of `g` at `(0, 0)`. -/
def mixedOddVec5 (a : ℝ) (g h : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => -4 * a * g 0 + g 1
  | ⟨1, _⟩ => -64 * a ^ 3 * g 0 + 96 * a ^ 2 * g 0 + 48 * a ^ 2 * g 1 - 32 * a * g 0 -
    24 * a * g 1 - 12 * a * g 2 + g 3
  | ⟨2, _⟩ => 32 * a ^ 2 * g 0 - 32 * a * g 0 - 8 * a * g 1 - 4 * a * h 0 + h 1
  | ⟨3, _⟩ => -1024 * a ^ 5 * g 0 + 5120 * a ^ 4 * g 0 + 1280 * a ^ 4 * g 1 - 8960 * a ^ 3 * g 0 -
    3840 * a ^ 3 * g 1 - 640 * a ^ 3 * g 2 + 6400 * a ^ 2 * g 0 + 3520 * a ^ 2 * g 1 +
    960 * a ^ 2 * g 2 + 160 * a ^ 2 * g 3 - 1536 * a * g 0 - 960 * a * g 1 - 320 * a * g 2 -
    80 * a * g 3 - 20 * a * g 4 + g 5
  | ⟨4, _⟩ => 512 * a ^ 4 * g 0 - 2304 * a ^ 3 * g 0 - 384 * a ^ 3 * g 1 - 64 * a ^ 3 * h 0 +
    3328 * a ^ 2 * g 0 + 960 * a ^ 2 * g 1 + 96 * a ^ 2 * g 2 + 96 * a ^ 2 * h 0 +
    48 * a ^ 2 * h 1 - 1536 * a * g 0 - 576 * a * g 1 - 96 * a * g 2 - 8 * a * g 3 - 32 * a * h 0 -
    24 * a * h 1 - 12 * a * h 2 + h 3
  | ⟨5, _⟩ => -768 * a ^ 3 * g 0 + 2304 * a ^ 2 * g 0 + 192 * a ^ 2 * g 1 + 192 * a ^ 2 * h 0 -
    1536 * a * g 0 - 192 * a * g 1 - 192 * a * h 0 - 48 * a * h 1 - 4 * a * h 4 + h 5

/-- Normalized even (`F_+`) derivatives `(0,0), (2,0), (0,2), (4,0), (2,2), (0,4)` of
`v^a g(u, v) ∓ u^a g(v, u)`, divided by `2 · 4^{-a}`, from the diagonal data `g` and transverse
data `h` of `g` at `(0, 0)`. -/
def mixedEvenVec5 (a : ℝ) (g h : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => g 0
  | ⟨1, _⟩ => 16 * a ^ 2 * g 0 - 8 * a * g 0 - 8 * a * g 1 + g 2
  | ⟨2, _⟩ => -8 * a * g 0 + h 0
  | ⟨3, _⟩ => 256 * a ^ 4 * g 0 - 768 * a ^ 3 * g 0 - 256 * a ^ 3 * g 1 + 704 * a ^ 2 * g 0 +
    384 * a ^ 2 * g 1 + 96 * a ^ 2 * g 2 - 192 * a * g 0 - 128 * a * g 1 - 48 * a * g 2 -
    16 * a * g 3 + g 4
  | ⟨4, _⟩ => -128 * a ^ 3 * g 0 + 320 * a ^ 2 * g 0 + 64 * a ^ 2 * g 1 + 16 * a ^ 2 * h 0 -
    192 * a * g 0 - 64 * a * g 1 - 8 * a * g 2 - 8 * a * h 0 - 8 * a * h 1 + h 2
  | ⟨5, _⟩ => 192 * a ^ 2 * g 0 - 192 * a * g 0 - 48 * a * h 0 + h 4
/-- The `g^{pm}` relations at order `y²` and `x ≤ 1` are those of `Bootstrap3DMixedCorrelator`
(proved there from the diagonal Casimir equation). -/
theorem pmTr5_low (C δ : ℝ) (g : Fin 6 → ℝ) :
    pmTr5 C δ g 0 = pmTransverse02 C δ (g 0) (g 1) (g 2) ∧
    pmTr5 C δ g 1 = pmTransverse12 C δ (g 0) (g 1) (g 2) (g 3) := by
  constructor <;> simp only [pmTr5, pmTransverse02, pmTransverse12] <;> ring

/-- The `G^{RP}` relations at order `y²` and `x ≤ 1` are those of `Bootstrap3DMixedCorrelator`. -/
theorem rpTr5_low (C δ : ℝ) (g : Fin 6 → ℝ) :
    rpTr5 C δ g 0 = rpTransverse02 C δ (g 0) (g 1) (g 2) ∧
    rpTr5 C δ g 1 = rpTransverse12 C δ (g 0) (g 1) (g 2) (g 3) := by
  constructor <;> simp only [rpTr5, rpTransverse02, rpTransverse12] <;> ring

/-- At `δ = 0` both unequal-external jets reduce to the same equal-external jet. -/
theorem rpTr5_zero (C : ℝ) (g : Fin 6 → ℝ) : rpTr5 C 0 g = pmTr5 C 0 g := by
  funext i; fin_cases i <;> simp only [rpTr5, pmTr5] <;> ring

/-- Extension of a six-term diagonal jet by zeros, as input for `Bootstrap3DHighOrder`. -/
def jet8 (g : Fin 6 → ℝ) : Fin 8 → ℝ := fun r => if h : r.val < 6 then g ⟨r.val, h⟩ else 0

/-- **Consistency with the `2D` Casimir PDE.** At `δ = 0` the order-`y²` entries are
`2 G₂^{(i)}(0)` and the order-`y⁴` entries are `24 G₄^{(i)}(0)`, where `casimir3d_G2` and
`casimir3d_G4` are the transverse derivatives proved in `Bootstrap3DHighOrder` from the `2D`
Casimir PDE (`casimir3d_pde7_derivs_at_zero`). -/
theorem pmTr5_zero_eq_highOrder (C : ℝ) (g : Fin 6 → ℝ) :
    (∀ i : Fin 4, pmTr5 C 0 g (Fin.castLE (by norm_num) i) =
      2 * casimir3d_G2 C (jet8 g) (Fin.castLE (by norm_num) i)) ∧
    pmTr5 C 0 g 4 = 24 * casimir3d_G4 C (jet8 g) 0 ∧
    pmTr5 C 0 g 5 = 24 * casimir3d_G4 C (jet8 g) 1 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [pmTr5, casimir3d_G2, casimir3d_G2_0, casimir3d_G2_1, casimir3d_G2_2,
        casimir3d_G2_3, jet8] <;> ring
  · simp [pmTr5, casimir3d_G4, casimir3d_G4_0, casimir3d_G2_0, casimir3d_G2_1, casimir3d_G2_2,
      jet8]
    ring
  · simp [pmTr5, casimir3d_G4, casimir3d_G4_1, casimir3d_G4_0, casimir3d_G2_0, casimir3d_G2_1,
      casimir3d_G2_2, casimir3d_G2_3, jet8]
    ring

/-- The first three odd components are the `Λ = 3` vector `mixedOddVec`. -/
theorem mixedOddVec5_low (a : ℝ) (g h : Fin 6 → ℝ) (j : Fin 3) :
    mixedOddVec5 a g h (Fin.castLE (by norm_num) j) =
      mixedOddVec a (g 0) (g 1) (g 2) (g 3) (h 0) (h 1) j := by
  fin_cases j <;> simp [mixedOddVec5, mixedOddVec] <;> ring

/-- The first three even components are the `Λ = 3` vector `mixedEvenVec`. -/
theorem mixedEvenVec5_low (a : ℝ) (g h : Fin 6 → ℝ) (j : Fin 3) :
    mixedEvenVec5 a g h (Fin.castLE (by norm_num) j) =
      mixedEvenVec a (g 0) (g 1) (g 2) (h 0) j := by
  fin_cases j <;> simp [mixedEvenVec5, mixedEvenVec] <;> ring

end MixedJets5

/-! ## B. Radial-Basis Crossing Vectors at `Λ = 5` -/

section MixedBasis5

/-- Odd crossing vector of `ρ^p` for an equal-external block. -/
def eqOdd5 (a C p : ℝ) : Fin 6 → ℝ := mixedOddVec5 a (radialJet5 p) (pmTr5 C 0 (radialJet5 p))

/-- Even crossing vector of `ρ^p` for an equal-external block. -/
def eqEven5 (a C p : ℝ) : Fin 6 → ℝ := mixedEvenVec5 a (radialJet5 p) (pmTr5 C 0 (radialJet5 p))

/-- Odd crossing vector of `ρ^p` for a `⟨σεσε⟩` (`g^{pm}`) block. -/
def pmOdd5 (a C δ p : ℝ) : Fin 6 → ℝ := mixedOddVec5 a (radialJet5 p) (pmTr5 C δ (radialJet5 p))

/-- Odd crossing vector of `ρ^p` for a reflection-positive `G^{RP}` block. -/
def rpOdd5 (a C δ p : ℝ) : Fin 6 → ℝ := mixedOddVec5 a (radialJet5 p) (rpTr5 C δ (radialJet5 p))

/-- Even crossing vector of `ρ^p` for a reflection-positive `G^{RP}` block. -/
def rpEven5 (a C δ p : ℝ) : Fin 6 → ℝ :=
  mixedEvenVec5 a (radialJet5 p) (rpTr5 C δ (radialJet5 p))

/-- The `Λ = 5` basis vectors extend the `Λ = 3` ones of `Bootstrap3DMixedCorrelator`. -/
theorem basis5_low (a C δ p : ℝ) (j : Fin 3) :
    eqOdd5 a C p (Fin.castLE (by norm_num) j) = radialBasisVec3D a C p j ∧
    eqEven5 a C p (Fin.castLE (by norm_num) j) = eqEvenBasis a C p j ∧
    pmOdd5 a C δ p (Fin.castLE (by norm_num) j) = pmOddBasis a C δ p j ∧
    rpOdd5 a C δ p (Fin.castLE (by norm_num) j) = rpOddBasis a C δ p j ∧
    rpEven5 a C δ p (Fin.castLE (by norm_num) j) = rpEvenBasis a C δ p j := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [radialBasisVec3D_eq_mixedOddVec]
    fin_cases j <;> simp [eqOdd5, mixedOddVec5, mixedOddVec, pmTr5, eqTransverse02,
      eqTransverse12, radialJet5] <;> ring
  · fin_cases j <;> simp [eqEven5, eqEvenBasis, mixedEvenVec5, mixedEvenVec, pmTr5,
      eqTransverse02, radialJet5] <;> ring
  · fin_cases j <;> simp [pmOdd5, pmOddBasis, mixedOddVec5, mixedOddVec, pmTr5, pmTransverse02,
      pmTransverse12, radialJet5] <;> ring
  · fin_cases j <;> simp [rpOdd5, rpOddBasis, mixedOddVec5, mixedOddVec, rpTr5, rpTransverse02,
      rpTransverse12, radialJet5] <;> ring
  · fin_cases j <;> simp [rpEven5, rpEvenBasis, mixedEvenVec5, mixedEvenVec, rpTr5,
      rpTransverse02, radialJet5] <;> ring

end MixedBasis5

/-! ## C. Thirty-Component Mixed Vectors, Identity, and the Exclusion Principle -/

section MixedVec5Sec

/-- A thirty-component crossing vector, indexed by equation (`Fin 5`) and derivative (`Fin 6`).
Equations 1–4 use the odd derivatives `(1,0), (3,0), (1,2), (5,0), (3,2), (1,4)`; equation 5 uses
the even derivatives `(0,0), (2,0), (0,2), (4,0), (2,2), (0,4)`. -/
abbrev MixedVec5 := Fin 5 → Fin 6 → ℝ

/-- Pairing `α · V = ∑_e ∑_j α_{e,j} V_{e,j}`. -/
def mixedPair5 (α V : MixedVec5) : ℝ := ∑ e : Fin 5, ∑ j : Fin 6, α e j * V e j

/-- Diagonal jet of the identity block `g ≡ 1`. -/
def unitJet5 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

/-- Odd identity vector `F_-` of `g ≡ 1`. -/
def identityOdd5 (a : ℝ) : Fin 6 → ℝ := mixedOddVec5 a unitJet5 0

/-- Even identity vector `F_+` of `g ≡ 1`. -/
def identityEven5 (a : ℝ) : Fin 6 → ℝ := mixedEvenVec5 a unitJet5 0

/-- The identity contribution: `F_-^{Δ_σ}` in `⟨σσσσ⟩`, `F_-^{Δ_ε}` in `⟨εεεε⟩`, nothing in
`⟨σεσε⟩`, and `F_∓^{Σ}` in the two `⟨σσεε⟩` equations, `Σ = (Δ_σ + Δ_ε) / 2`. -/
def mixedIdentityVec5 (ds de : ℝ) : MixedVec5
  | ⟨0, _⟩ => identityOdd5 ds
  | ⟨1, _⟩ => identityOdd5 de
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => identityOdd5 ((ds + de) / 2)
  | ⟨4, _⟩ => identityEven5 ((ds + de) / 2)

/-- The `Λ = 5` identity vector extends the `Λ = 3` one. -/
theorem mixedIdentityVec5_low (ds de : ℝ) (e : Fin 5) (j : Fin 3) :
    mixedIdentityVec5 ds de e (Fin.castLE (by norm_num) j) = mixedIdentityVec ds de e j := by
  fin_cases e <;> fin_cases j <;>
    simp [mixedIdentityVec5, mixedIdentityVec, identityOdd5, identityEven5, mixedOddVec5,
      mixedEvenVec5, unitJet5, identity3dCrossingVec, crossing3dVec, identityEvenVec,
      mixedEvenVec] <;> ring

/-- Interchange of a summable `tsum` with the finite double sum over `Fin 5 × Fin 6`. -/
theorem tsum_mixed5_swap {ι : Type*} (g : Fin 5 → Fin 6 → ι → ℝ)
    (hg : ∀ e j, Summable (g e j)) :
    ∑' i, ∑ e : Fin 5, ∑ j : Fin 6, g e j i = ∑ e : Fin 5, ∑ j : Fin 6, ∑' i, g e j i := by
  rw [Summable.tsum_finsetSum fun e _ => summable_sum fun j _ => hg e j]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact Summable.tsum_finsetSum fun j _ => hg e j

/-- **Mixed-system exclusion principle.** Suppose a thirty-component crossing system
`V_id + W + ∑' i, U i + ∑' k, p k • V k = 0` holds componentwise (with summable families),
where `W` is the isolated contribution, `U i` the contribution of a `ℤ₂`-even operator, and
`p k ≥ 0` the weight of a `ℤ₂`-odd operator. A dual functional `α` with `α · V_id > 0`,
`α · W ≥ 0`, `α · U i ≥ 0` and `α · V k ≥ 0` is a contradiction. -/
theorem mixed5_bootstrap_exclusion {ι κ : Type*}
    (Vid W : MixedVec5) (U : ι → MixedVec5) (p : κ → ℝ) (V : κ → MixedVec5) (α : MixedVec5)
    (hp : ∀ k, 0 ≤ p k)
    (hsummU : ∀ e j, Summable (fun i => U i e j))
    (hsummV : ∀ e j, Summable (fun k => p k * V k e j))
    (hcross : ∀ e j, Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j = 0)
    (hid : 0 < mixedPair5 α Vid) (hW : 0 ≤ mixedPair5 α W)
    (hU : ∀ i, 0 ≤ mixedPair5 α (U i)) (hV : ∀ k, 0 ≤ mixedPair5 α (V k)) : False := by
  have hsU : ∀ e j, Summable (fun i => α e j * U i e j) := fun e j => (hsummU e j).mul_left _
  have hsV : ∀ e j, Summable (fun k => α e j * (p k * V k e j)) :=
    fun e j => (hsummV e j).mul_left _
  have hU' : (∑ e : Fin 5, ∑ j : Fin 6, α e j * ∑' i, U i e j) = ∑' i, mixedPair5 α (U i) := by
    simp_rw [← tsum_mul_left]
    rw [← tsum_mixed5_swap (fun e j i => α e j * U i e j) hsU]
    rfl
  have hV' : (∑ e : Fin 5, ∑ j : Fin 6, α e j * ∑' k, p k * V k e j) =
      ∑' k, p k * mixedPair5 α (V k) := by
    simp_rw [← tsum_mul_left]
    rw [← tsum_mixed5_swap (fun e j k => α e j * (p k * V k e j)) hsV]
    congr 1; ext k
    simp only [mixedPair5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hzero : (∑ e : Fin 5, ∑ j : Fin 6,
      α e j * (Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j)) = 0 := by
    simp [hcross]
  have hsplit : (∑ e : Fin 5, ∑ j : Fin 6,
      α e j * (Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j)) =
      mixedPair5 α Vid + mixedPair5 α W + (∑ e : Fin 5, ∑ j : Fin 6, α e j * ∑' i, U i e j) +
        (∑ e : Fin 5, ∑ j : Fin 6, α e j * ∑' k, p k * V k e j) := by
    simp only [mixedPair5, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hU', hV'] at hzero
  have hUn : 0 ≤ ∑' i, mixedPair5 α (U i) := tsum_nonneg hU
  have hVn : 0 ≤ ∑' k, p k * mixedPair5 α (V k) := tsum_nonneg fun k => mul_nonneg (hp k) (hV k)
  linarith

end MixedVec5Sec

/-! ## D. Block Data, Radial-Series Reductions, and the Mixed Crossing Solution -/

section MixedBlocks5

/-- Radial term of a `ℤ₂`-odd operator `O ∈ σ × ε`: the crossing vector of `ρ(1/2 + x)^p` in the
five equations, where `s = (-1)^{ℓ + k}` combines the `(-1)^ℓ` of `⟨σεσε⟩` with the alternating
sign of the `k`-th radial coefficient of `g^{pm}`. Equations 1, 2 get nothing, equation 3 gets
`s · F_-[g^{pm}]`, equation 4 gets `F_-[G^{RP}]` and equation 5 gets `-F_+[G^{RP}]`. -/
def oddTermVec5 (ds de C s p : ℝ) : MixedVec5
  | ⟨0, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun _ => 0
  | ⟨2, _⟩ => fun j => s * pmOdd5 ((ds + de) / 2) C (de - ds) p j
  | ⟨3, _⟩ => rpOdd5 ((ds + de) / 2) C (de - ds) p
  | ⟨4, _⟩ => fun j => -rpEven5 ((ds + de) / 2) C (de - ds) p j

/-- Radial term of a `ℤ₂`-even operator `O ∈ σ × σ, ε × ε` with OPE coefficients
`x = λ_{σσO}`, `y = λ_{εεO}`: `x² F_-^{Δ_σ}`, `y² F_-^{Δ_ε}`, nothing in `⟨σεσε⟩`, and
`x y F_∓^{Σ}` in the two `⟨σσεε⟩` equations. -/
def evenTermVec5 (ds de C p x y : ℝ) : MixedVec5
  | ⟨0, _⟩ => fun j => x ^ 2 * eqOdd5 ds C p j
  | ⟨1, _⟩ => fun j => y ^ 2 * eqOdd5 de C p j
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => fun j => x * y * eqOdd5 ((ds + de) / 2) C p j
  | ⟨4, _⟩ => fun j => x * y * eqEven5 ((ds + de) / 2) C p j

/-- Unitary `ℤ₂`-odd block of an operator `O ∈ σ × ε` of dimension `Δ` and spin `ℓ` (any parity),
through its reflection-positive radial expansion `G^{RP}(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + k}`
(so `g^{pm}(x, 0) = ∑ (-1)^k c_k ρ^{Δ + k}`).

The first three radial ratios are the exact unequal-external ratios of
`Bootstrap3DMixedRadialRecursion` (`rpB1` at every spin; `rpB2Scalar`, `rpB3Scalar` at spin `0`;
`rpB2`, `rpB3` at spin `ℓ ≥ 1`), exactly as in `MixedOddBlockDataExact`. The pairing
inequalities `c₀ ≤ c₂`, `c₁ ≤ c₃` are theorems (`MixedOddBlockData5.c0_le_c2`,
`MixedOddBlockData5.c1_le_c3`). -/
structure MixedOddBlockData5 (ds de Δ : ℝ) (ℓ : ℕ) where
  /-- Radial coefficients `c_k` of `G^{RP}`. -/
  c : ℕ → ℝ
  /-- Unitarity: `Δ > 1/2` for scalars, `Δ > ℓ + 1` for spinning operators (`Δ_σ ≠ Δ_ε`). -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ)
  /-- Positive leading coefficient. -/
  hc0_pos : 0 < c 0
  /-- Reflection positivity of every radial coefficient. -/
  hc_nonneg : ∀ k, 0 ≤ c k
  /-- Exact first coefficient `c₁ = b₁^{RP} c₀`. -/
  hc1_eq : c 1 = rpB1 Δ ℓ (de - ds) * c 0
  /-- Exact scalar second coefficient `c₂ = b₂^{RP}(Δ, 0; δ) c₀`. -/
  hc2_scalar : ℓ = 0 → c 2 = rpB2Scalar Δ (de - ds) * c 0
  /-- Exact spinning second coefficient. -/
  hc2_spin : 1 ≤ ℓ → c 2 = rpB2 Δ ℓ (de - ds) * c 0
  /-- Exact scalar third coefficient. -/
  hc3_scalar : ℓ = 0 → c 3 = rpB3Scalar Δ (de - ds) * c 0
  /-- Exact spinning third coefficient. -/
  hc3_spin : 1 ≤ ℓ → c 3 = rpB3 Δ ℓ (de - ds) * c 0
  /-- Summability of the termwise crossing series. -/
  hsumm : ∀ e j, Summable (fun k : ℕ => c k * radialPow (Δ + k) 0 *
    oddTermVec5 ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j)

/-- **`c₀ ≤ c₂`**, from the exact second ratio. -/
theorem MixedOddBlockData5.c0_le_c2 {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData5 ds de Δ ℓ) :
    B.c 0 ≤ B.c 2 := by
  rcases B.hunit with ⟨h0, hΔ⟩ | ⟨hl, hΔ⟩
  · rw [B.hc2_scalar h0]
    nlinarith [one_le_rpB2Scalar hΔ (de - ds), B.hc0_pos]
  · rw [B.hc2_spin hl]
    nlinarith [one_le_rpB2 hl hΔ (de - ds), B.hc0_pos]

/-- **`c₁ ≤ c₃`**, from the exact first and third ratios. -/
theorem MixedOddBlockData5.c1_le_c3 {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData5 ds de Δ ℓ) :
    B.c 1 ≤ B.c 3 := by
  rw [B.hc1_eq]
  rcases B.hunit with ⟨h0, hΔ⟩ | ⟨hl, hΔ⟩
  · subst h0
    rw [B.hc3_scalar rfl]
    nlinarith [rpB1_le_rpB3Scalar hΔ (de - ds), B.hc0_pos]
  · rw [B.hc3_spin hl]
    nlinarith [rpB1_le_rpB3 hl hΔ (de - ds), B.hc0_pos]

/-- The thirty-component crossing vector of a `ℤ₂`-odd block (without its `λ²` weight). -/
def MixedOddBlockData5.vec {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData5 ds de Δ ℓ) : MixedVec5 :=
  fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + k) 0 *
    oddTermVec5 ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j

/-- Unitary `ℤ₂`-even block (`σ × σ` and `ε × ε`), radial expansion
`g(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + 2k}` with the exact Casimir ratio `c₁ = b₂(Δ, ℓ) c₀`. -/
structure MixedEvenBlockData5 (ds de Δ : ℝ) (ℓ : ℕ) where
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
    evenTermVec5 ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y e j)

/-- Crossing vector of a `ℤ₂`-even block with OPE coefficients `(x, y) = (λ_{σσO}, λ_{εεO})`. -/
def MixedEvenBlockData5.vec {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData5 ds de Δ ℓ)
    (x y : ℝ) : MixedVec5 :=
  fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + 2 * k) 0 *
    evenTermVec5 ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y e j

/-- Pairing with a functional commutes with a summable radial series of mixed vectors. -/
theorem mixedPair5_tsum (α : MixedVec5) (w : ℕ → ℝ) (T : ℕ → MixedVec5)
    (h : ∀ e j, Summable (fun k => w k * T k e j)) :
    Summable (fun k => w k * mixedPair5 α (T k)) ∧
    mixedPair5 α (fun e j => ∑' k, w k * T k e j) = ∑' k, w k * mixedPair5 α (T k) := by
  have hs : ∀ e j, Summable (fun k => α e j * (w k * T k e j)) := fun e j => (h e j).mul_left _
  have heq : ∀ k, w k * mixedPair5 α (T k) = ∑ e : Fin 5, ∑ j : Fin 6, α e j * (w k * T k e j) := by
    intro k; simp only [mixedPair5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    exact summable_sum fun e _ => summable_sum fun j _ => hs e j
  · simp_rw [heq]
    rw [tsum_mixed5_swap (fun e j k => α e j * (w k * T k e j)) hs]
    simp only [mixedPair5, tsum_mul_left]

/-- Radial-term functional `Ψ_s(p) = α · oddTermVec5`. -/
def oddPsi5 (α : MixedVec5) (ds de C s p : ℝ) : ℝ := mixedPair5 α (oddTermVec5 ds de C s p)

/-- Radial-term quadratic form `E(p; x, y) = α · evenTermVec5`. -/
def evenQuad5 (α : MixedVec5) (ds de C p x y : ℝ) : ℝ := mixedPair5 α (evenTermVec5 ds de C p x y)


/-- **Odd-block positivity criterion, both pairings.** Write `s₀ = (-1)^ℓ`, the sign of the
`k = 0` radial term. If the `k = 0, 2` terms pair nonnegatively (`c₀ ≤ c₂`), the `k = 1, 3` terms
pair nonnegatively (`c₁ ≤ c₃`), and every later term of either parity is nonnegative, then
`α · B.vec ≥ 0`. -/
theorem MixedOddBlockData5.pair_nonneg {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData5 ds de Δ ℓ)
    (α : MixedVec5)
    (hpair0 : 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) ((-1) ^ ℓ) Δ +
      rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de (casimir3d Δ ℓ) ((-1) ^ ℓ) (Δ + 2))
    (htail0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) ((-1) ^ ℓ) (Δ + 2 + t))
    (hpair1 : 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) (-(-1) ^ ℓ) (Δ + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de (casimir3d Δ ℓ) (-(-1) ^ ℓ) (Δ + 3))
    (htail1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) (-(-1) ^ ℓ) (Δ + 3 + t)) :
    0 ≤ mixedPair5 α B.vec := by
  set C := casimir3d Δ ℓ
  set s0 : ℝ := (-1) ^ ℓ with hs0
  set f : ℕ → ℝ := fun k => B.c k * radialPow (Δ + k) 0 *
    oddPsi5 α ds de C ((-1) ^ (ℓ + k)) (Δ + k) with hf
  obtain ⟨hsf, heq⟩ := mixedPair5_tsum α (fun k => B.c k * radialPow (Δ + k) 0)
    (fun k => oddTermVec5 ds de C ((-1) ^ (ℓ + k)) (Δ + k)) B.hsumm
  have hvec : mixedPair5 α B.vec = ∑' k, f k := heq
  rw [hvec]
  have hsplit := (show Summable f from hsf).sum_add_tsum_nat_add 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  have hsgn : ∀ k : ℕ, (-1 : ℝ) ^ (ℓ + k) = s0 * (-1) ^ k := fun k => by rw [pow_add]
  have hev : ∀ k : ℕ, Even k → (-1 : ℝ) ^ (ℓ + k) = s0 := fun k hk => by
    rw [hsgn, hk.neg_one_pow, mul_one]
  have hod : ∀ k : ℕ, Odd k → (-1 : ℝ) ^ (ℓ + k) = -s0 := fun k hk => by
    rw [hsgn, hk.neg_one_pow]; ring
  have hterm : ∀ k : ℕ, 2 ≤ k → 0 ≤ f k := by
    intro k hk
    have hr := radialPow_zero_pos (Δ + k)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rcases Nat.even_or_odd k with he | ho
    · have := htail0 (k - 2) (by linarith)
      rw [show Δ + 2 + ((k : ℝ) - 2) = Δ + k by ring] at this
      simp only [hf, hev k he]
      exact mul_nonneg (mul_nonneg (B.hc_nonneg k) hr.le) this
    · have hk3 : (3 : ℝ) ≤ k := by
        obtain ⟨m, rfl⟩ := ho
        have : 1 ≤ m := by omega
        push_cast; have : (1 : ℝ) ≤ m := by exact_mod_cast this
        linarith
      have := htail1 (k - 3) (by linarith)
      rw [show Δ + 3 + ((k : ℝ) - 3) = Δ + k by ring] at this
      simp only [hf, hod k ho]
      exact mul_nonneg (mul_nonneg (B.hc_nonneg k) hr.le) this
  have htail : 0 ≤ ∑' k, f (k + 4) := tsum_nonneg fun k => hterm (k + 4) (by omega)
  have hr2 : ∀ q : ℝ, radialPow (q + 2) 0 = radialPow q 0 * rhoCoord (1 / 2) ^ 2 :=
    radialPow_add_two_zero
  have h02 : 0 ≤ f 0 + f 2 := by
    simp only [hf, add_zero, Nat.cast_zero, Nat.cast_ofNat,
      hev 2 (by decide)]
    rw [hr2 Δ]
    have hr := radialPow_zero_pos Δ
    have hp2 : 0 ≤ oddPsi5 α ds de C s0 (Δ + 2) := by simpa using htail0 0 le_rfl
    have e1 : 0 ≤ B.c 0 * radialPow Δ 0 * (oddPsi5 α ds de C s0 Δ +
        rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C s0 (Δ + 2)) :=
      mul_nonneg (mul_nonneg B.hc0_pos.le hr.le) hpair0
    have e2 : 0 ≤ (B.c 2 - B.c 0) * (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        oddPsi5 α ds de C s0 (Δ + 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr B.c0_le_c2) (mul_nonneg hr.le (sq_nonneg _))) hp2
    nlinarith [e1, e2]
  have h13 : 0 ≤ f 1 + f 3 := by
    simp only [hf, Nat.cast_one, Nat.cast_ofNat, hod 1 odd_one, hod 3 (by decide)]
    rw [show Δ + 3 = (Δ + 1) + 2 by ring, hr2 (Δ + 1)]
    have hr := radialPow_zero_pos (Δ + 1)
    have hp3 : 0 ≤ oddPsi5 α ds de C (-s0) (Δ + 1 + 2) := by
      have h := htail1 0 le_rfl
      rw [show Δ + 3 + 0 = Δ + 1 + 2 by ring] at h
      exact h
    have hpair1' : 0 ≤ oddPsi5 α ds de C (-s0) (Δ + 1) +
        rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C (-s0) (Δ + 1 + 2) := by
      rw [show Δ + 1 + 2 = Δ + 3 by ring]
      exact hpair1
    have e1 : 0 ≤ B.c 1 * radialPow (Δ + 1) 0 * (oddPsi5 α ds de C (-s0) (Δ + 1) +
        rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C (-s0) (Δ + 1 + 2)) :=
      mul_nonneg (mul_nonneg (B.hc_nonneg 1) hr.le) hpair1'
    have e2 : 0 ≤ (B.c 3 - B.c 1) * (radialPow (Δ + 1) 0 * rhoCoord (1 / 2) ^ 2) *
        oddPsi5 α ds de C (-s0) (Δ + 1 + 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr B.c1_le_c3) (mul_nonneg hr.le (sq_nonneg _))) hp3
    nlinarith [e1, e2]
  linarith


/-- **Even-block positivity criterion.** If `b_lo ≤ b₂(Δ, ℓ)`, the paired form
`E(Δ) + b_lo ρ(1/2)² E(Δ + 2)` and every `E(Δ + 2 + t)` are nonnegative quadratic forms, then
`α · B.vec x y ≥ 0` for all OPE coefficients `x, y`. -/
theorem MixedEvenBlockData5.pair_nonneg {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData5 ds de Δ ℓ)
    (α : MixedVec5) {b_lo : ℝ} (hb : b_lo ≤ casimir3d_b2 Δ ℓ)
    (hpair : ∀ x y : ℝ, 0 ≤ evenQuad5 α ds de (casimir3d Δ ℓ) Δ x y +
      b_lo * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de (casimir3d Δ ℓ) (Δ + 2) x y)
    (htail : ∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ, 0 ≤ evenQuad5 α ds de (casimir3d Δ ℓ) (Δ + 2 + t) x y)
    (x y : ℝ) : 0 ≤ mixedPair5 α (B.vec x y) := by
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.c k * radialPow (Δ + 2 * k) 0 *
    evenQuad5 α ds de C (Δ + 2 * k) x y with hf
  obtain ⟨hsf, heq⟩ := mixedPair5_tsum α (fun k => B.c k * radialPow (Δ + 2 * k) 0)
    (fun k => evenTermVec5 ds de C (Δ + 2 * k) x y) (B.hsumm x y)
  have hvec : mixedPair5 α (B.vec x y) = ∑' k, f k := heq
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
    have hp2 : 0 ≤ evenQuad5 α ds de C (Δ + 2) x y := by simpa using htail 0 le_rfl x y
    have e1 : 0 ≤ B.c 0 * radialPow Δ 0 * (evenQuad5 α ds de C Δ x y +
        b_lo * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de C (Δ + 2) x y) :=
      mul_nonneg (mul_nonneg B.hc0_pos.le hr.le) (hpair x y)
    have e2 : 0 ≤ (casimir3d_b2 Δ ℓ - b_lo) * B.c 0 * (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        evenQuad5 α ds de C (Δ + 2) x y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) B.hc0_pos.le)
        (mul_nonneg hr.le (sq_nonneg _))) hp2
    nlinarith [e1, e2]
  linarith

end MixedBlocks5

/-! ## E. Mixed Crossing Solutions at `Λ = 5` -/

section MixedSolution5

/-- A unitary 3D `σ`/`ε` mixed-correlator crossing solution at `(Δ_σ, Δ_ε) = (ds, de)` with gaps
`Δ_{σ'} ≥ 3`, `Δ_{ε'} ≥ 3`: isolated `ε` (in `σ × σ`, `ε × ε`) and `σ` (in `σ × ε`) with the
canonical normalizations `c₀ = 4^{Δ}`, a continuum of `ℤ₂`-even operators with real OPE
coefficients `(λ_{σσO}, λ_{εεO})`, a continuum of `ℤ₂`-odd operators with weights
`λ_{σεO}² ≥ 0`, and the thirty crossing equations. -/
structure MixedCorrelator3DSolution5 (ds de : ℝ) where
  /-- Index type of the `ℤ₂`-even continuum. -/
  ιE : Type*
  /-- Index type of the `ℤ₂`-odd continuum. -/
  ιO : Type*
  /-- `ℤ₂`-even dimensions, spins, blocks and OPE coefficients. -/
  ΔE : ιE → ℝ
  ℓE : ιE → ℕ
  blockE : ∀ i, MixedEvenBlockData5 ds de (ΔE i) (ℓE i)
  lamSS : ιE → ℝ
  lamEE : ιE → ℝ
  /-- `ℤ₂`-even scalar gap `Δ_{ε'} ≥ 3`. -/
  gapE : ∀ i, ℓE i = 0 → 3 ≤ ΔE i
  /-- `ℤ₂`-odd dimensions, spins, blocks and squared OPE coefficients. -/
  ΔO : ιO → ℝ
  ℓO : ιO → ℕ
  blockO : ∀ k, MixedOddBlockData5 ds de (ΔO k) (ℓO k)
  pO : ιO → ℝ
  hpO : ∀ k, 0 ≤ pO k
  /-- `ℤ₂`-odd scalar gap `Δ_{σ'} ≥ 3`. -/
  gapO : ∀ k, ℓO k = 0 → 3 ≤ ΔO k
  /-- Isolated `ε` (scalar of dimension `Δ_ε`) and its OPE coefficients. -/
  epsBlock : MixedEvenBlockData5 ds de de 0
  heps_norm : epsBlock.c 0 = (4 : ℝ) ^ de
  lamSSE : ℝ
  lamEEE : ℝ
  /-- Isolated `σ` in `σ × ε` (scalar of dimension `Δ_σ`), with `λ_{σεσ} = λ_{σσε}`. -/
  sigBlock : MixedOddBlockData5 ds de ds 0
  hsig_norm : sigBlock.c 0 = (4 : ℝ) ^ ds
  /-- Summability of the operator sums. -/
  hsummE : ∀ e j, Summable (fun i => (blockE i).vec (lamSS i) (lamEE i) e j)
  hsummO : ∀ e j, Summable (fun k => pO k * (blockO k).vec e j)
  /-- The thirty crossing equations. -/
  hcross : ∀ e j, mixedIdentityVec5 ds de e j +
      (epsBlock.vec lamSSE lamEEE e j + lamSSE ^ 2 * sigBlock.vec e j) +
      ∑' i, (blockE i).vec (lamSS i) (lamEE i) e j + ∑' k, pO k * (blockO k).vec e j = 0

/-- **General mixed exclusion.** A functional that is positive on the identity, nonnegative on
the isolated `σ`, `ε` contribution for every value of their OPE coefficients, and nonnegative on
every continuum block, rules the solution out. -/
theorem MixedCorrelator3DSolution5.exclusion {ds de : ℝ} (S : MixedCorrelator3DSolution5 ds de)
    (α : MixedVec5) (hid : 0 < mixedPair5 α (mixedIdentityVec5 ds de))
    (hiso : ∀ x y : ℝ, 0 ≤ mixedPair5 α (S.epsBlock.vec x y) + x ^ 2 * mixedPair5 α S.sigBlock.vec)
    (hE : ∀ i, ∀ x y : ℝ, 0 ≤ mixedPair5 α ((S.blockE i).vec x y))
    (hO : ∀ k, 0 ≤ mixedPair5 α (S.blockO k).vec) : False := by
  refine mixed5_bootstrap_exclusion (mixedIdentityVec5 ds de)
    (fun e j => S.epsBlock.vec S.lamSSE S.lamEEE e j + S.lamSSE ^ 2 * S.sigBlock.vec e j)
    (fun i => (S.blockE i).vec (S.lamSS i) (S.lamEE i)) S.pO (fun k => (S.blockO k).vec) α
    S.hpO S.hsummE S.hsummO S.hcross hid ?_ (fun i => hE i _ _) hO
  have hlin : mixedPair5 α (fun e j => S.epsBlock.vec S.lamSSE S.lamEEE e j +
      S.lamSSE ^ 2 * S.sigBlock.vec e j) =
      mixedPair5 α (S.epsBlock.vec S.lamSSE S.lamEEE) +
        S.lamSSE ^ 2 * mixedPair5 α S.sigBlock.vec := by
    simp only [mixedPair5, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hlin]
  exact hiso _ _

end MixedSolution5

/-! ## F. Quadratic Dependence on the Casimir and Reduction to Univariate Conditions -/

section MixedContinuum5

/-- `f` is a quadratic polynomial in the Casimir `C`. -/
def QuadC (f : ℝ → ℝ) : Prop := ∃ A B D : ℝ, ∀ C, f C = A + B * C + D * C ^ 2

/-- **Degree-2 Bernstein criterion.** A quadratic `f` is nonnegative on `[lo, hi]` when its three
Bernstein coefficients `f(lo)`, `2 f((lo + hi) / 2) - (f(lo) + f(hi)) / 2`, `f(hi)` are. -/
theorem QuadC.nonneg_of_bern {f : ℝ → ℝ} (hf : QuadC f) {lo hi C : ℝ} (hlo : lo ≤ C)
    (hhi : C ≤ hi) (h0 : 0 ≤ f lo) (h1 : 0 ≤ 2 * f ((lo + hi) / 2) - (f lo + f hi) / 2)
    (h2 : 0 ≤ f hi) : 0 ≤ f C := by
  obtain ⟨A, B, D, hABD⟩ := hf
  have key : (hi - lo) ^ 2 * f C = f lo * (hi - C) ^ 2 +
      2 * (2 * f ((lo + hi) / 2) - (f lo + f hi) / 2) * ((C - lo) * (hi - C)) +
      f hi * (C - lo) ^ 2 := by
    rw [hABD C, hABD lo, hABD hi, hABD ((lo + hi) / 2)]; ring
  have hR : 0 ≤ f lo * (hi - C) ^ 2 +
      2 * (2 * f ((lo + hi) / 2) - (f lo + f hi) / 2) * ((C - lo) * (hi - C)) +
      f hi * (C - lo) ^ 2 := by
    have : 0 ≤ (C - lo) * (hi - C) := mul_nonneg (by linarith) (by linarith)
    positivity
  rcases eq_or_lt_of_le (le_trans hlo hhi) with heq | hlt
  · have : C = lo := le_antisymm (heq ▸ hhi) hlo
    rw [this]; exact h0
  · have hpos : 0 < (hi - lo) ^ 2 := by
      have : 0 < hi - lo := by linarith
      positivity
    rw [← key] at hR
    exact (mul_nonneg_iff_of_pos_left hpos).mp hR

/-- Each transverse entry is quadratic in `C`. -/
theorem pmTr5_quadC (δ : ℝ) (g : Fin 6 → ℝ) (i : Fin 6) : QuadC fun C => pmTr5 C δ g i :=
  ⟨pmTr5 0 δ g i, (pmTr5 1 δ g i - pmTr5 (-1) δ g i) / 2,
    (pmTr5 1 δ g i + pmTr5 (-1) δ g i) / 2 - pmTr5 0 δ g i, fun C => by
      fin_cases i <;> simp only [pmTr5] <;> ring⟩

theorem rpTr5_quadC (δ : ℝ) (g : Fin 6 → ℝ) (i : Fin 6) : QuadC fun C => rpTr5 C δ g i :=
  ⟨rpTr5 0 δ g i, (rpTr5 1 δ g i - rpTr5 (-1) δ g i) / 2,
    (rpTr5 1 δ g i + rpTr5 (-1) δ g i) / 2 - rpTr5 0 δ g i, fun C => by
      fin_cases i <;> simp only [rpTr5] <;> ring⟩

theorem mixedOddVec5_quadC (a : ℝ) (g : Fin 6 → ℝ) (h : ℝ → Fin 6 → ℝ)
    (hh : ∀ i, QuadC fun C => h C i) (j : Fin 6) : QuadC fun C => mixedOddVec5 a g (h C) j := by
  choose A B D hABD using hh
  refine ⟨mixedOddVec5 a g A j, mixedOddVec5 a 0 B j, mixedOddVec5 a 0 D j, fun C => ?_⟩
  have : h C = fun i => A i + B i * C + D i * C ^ 2 := funext fun i => hABD i C
  beta_reduce
  rw [this]
  fin_cases j <;> simp only [mixedOddVec5, Pi.zero_apply] <;> ring

theorem mixedEvenVec5_quadC (a : ℝ) (g : Fin 6 → ℝ) (h : ℝ → Fin 6 → ℝ)
    (hh : ∀ i, QuadC fun C => h C i) (j : Fin 6) : QuadC fun C => mixedEvenVec5 a g (h C) j := by
  choose A B D hABD using hh
  refine ⟨mixedEvenVec5 a g A j, mixedEvenVec5 a 0 B j, mixedEvenVec5 a 0 D j, fun C => ?_⟩
  have : h C = fun i => A i + B i * C + D i * C ^ 2 := funext fun i => hABD i C
  beta_reduce
  rw [this]
  fin_cases j <;> simp only [mixedEvenVec5, Pi.zero_apply] <;> ring

theorem QuadC.const (c : ℝ) : QuadC fun _ => c := ⟨c, 0, 0, fun _ => by ring⟩

theorem QuadC.mul_left {f : ℝ → ℝ} (hf : QuadC f) (c : ℝ) : QuadC fun C => c * f C := by
  obtain ⟨A, B, D, h⟩ := hf
  exact ⟨c * A, c * B, c * D, fun C => by beta_reduce; rw [h C]; ring⟩

theorem QuadC.neg {f : ℝ → ℝ} (hf : QuadC f) : QuadC fun C => -f C := by
  simpa using hf.mul_left (-1)

theorem QuadC.add {f g : ℝ → ℝ} (hf : QuadC f) (hg : QuadC g) : QuadC fun C => f C + g C := by
  obtain ⟨A, B, D, h⟩ := hf
  obtain ⟨A', B', D', h'⟩ := hg
  exact ⟨A + A', B + B', D + D', fun C => by beta_reduce; rw [h C, h' C]; ring⟩

/-- A functional pairing of a componentwise-quadratic family of vectors is quadratic. -/
theorem mixedPair5_quadC (α : MixedVec5) (V : ℝ → MixedVec5)
    (hV : ∀ e j, QuadC fun C => V C e j) : QuadC fun C => mixedPair5 α (V C) := by
  have h : ∀ e j, QuadC fun C => α e j * V C e j := fun e j => (hV e j).mul_left _
  have ht : ∀ (e : Fin 5) (t : Finset (Fin 6)), QuadC fun C => ∑ j ∈ t, α e j * V C e j := by
    intro e t
    induction t using Finset.induction_on with
    | empty => simpa using QuadC.const 0
    | insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h e j).add ih
  have hs : ∀ s : Finset (Fin 5),
      QuadC fun C => ∑ e ∈ s, ∑ j ∈ (Finset.univ : Finset (Fin 6)), α e j * V C e j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using QuadC.const 0
    | insert e s he ih =>
      simp only [Finset.sum_insert he]
      exact (ht e _).add ih
  exact hs Finset.univ

theorem oddPsi5_quadC (α : MixedVec5) (ds de s p : ℝ) :
    QuadC fun C => oddPsi5 α ds de C s p := by
  refine mixedPair5_quadC α _ fun e j => ?_
  have hpm := mixedOddVec5_quadC ((ds + de) / 2) (radialJet5 p)
    (fun C => pmTr5 C (de - ds) (radialJet5 p)) (fun i => pmTr5_quadC _ _ i) j
  have hrp := mixedOddVec5_quadC ((ds + de) / 2) (radialJet5 p)
    (fun C => rpTr5 C (de - ds) (radialJet5 p)) (fun i => rpTr5_quadC _ _ i) j
  have hre := mixedEvenVec5_quadC ((ds + de) / 2) (radialJet5 p)
    (fun C => rpTr5 C (de - ds) (radialJet5 p)) (fun i => rpTr5_quadC _ _ i) j
  fin_cases e
  · exact QuadC.const 0
  · exact QuadC.const 0
  · exact hpm.mul_left s
  · exact hrp
  · exact hre.neg

theorem evenQuad5_quadC (α : MixedVec5) (ds de p x y : ℝ) :
    QuadC fun C => evenQuad5 α ds de C p x y := by
  refine mixedPair5_quadC α _ fun e j => ?_
  have hq : ∀ a : ℝ, QuadC fun C => eqOdd5 a C p j := fun a =>
    mixedOddVec5_quadC a (radialJet5 p) (fun C => pmTr5 C 0 (radialJet5 p))
      (fun i => pmTr5_quadC _ _ i) j
  have he := mixedEvenVec5_quadC ((ds + de) / 2) (radialJet5 p)
    (fun C => pmTr5 C 0 (radialJet5 p)) (fun i => pmTr5_quadC _ _ i) j
  fin_cases e
  · exact (hq ds).mul_left _
  · exact (hq de).mul_left _
  · exact QuadC.const 0
  · exact (hq _).mul_left _
  · exact he.mul_left _

end MixedContinuum5


/-! ## G. Family Reduction of the Continuum Conditions

Every unitary block above the gaps falls in one of three families (scalars, even spins, odd spins),
parametrized by `x ≥ 0` through its dimension. The pairing conditions are imposed on the Casimir
interval of the family at that dimension, and the tail conditions on the `(C, p)` region swept by
all blocks below `p`. -/

section MixedFamilies5

/-- Sign-explicit form of the odd-block criterion. -/
theorem MixedOddBlockData5.pair_nonneg_of_sign {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockData5 ds de Δ ℓ) (α : MixedVec5) {s0 s1 : ℝ} (hs0 : (-1 : ℝ) ^ ℓ = s0)
    (hs1 : -(-1 : ℝ) ^ ℓ = s1)
    (hpair0 : 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) s0 Δ +
      rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de (casimir3d Δ ℓ) s0 (Δ + 2))
    (htail0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) s0 (Δ + 2 + t))
    (hpair1 : 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) s1 (Δ + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de (casimir3d Δ ℓ) s1 (Δ + 3))
    (htail1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) s1 (Δ + 3 + t)) :
    0 ≤ mixedPair5 α B.vec := by
  subst hs0 hs1
  exact B.pair_nonneg α hpair0 htail0 hpair1 htail1

/-- **Odd continuum reduction at `Λ = 5`.** Scalars `Δ = 3 + x` (Casimir `(3 + x) x`), even spins
`Δ = 3 + x` (Casimir in `[6 + 3x + x², 6 + 8x + 2x²]`) and odd spins `Δ = 2 + x` (Casimir in
`[x + x², 4x + 2x²]`): both radial pairings on the family interval, and both tails on the region
`{(C, p)}` swept below `p`, give `α · B.vec ≥ 0` for every unitary `ℤ₂`-odd block above the gap. -/
theorem mixedOdd5_nonneg_of_families (α : MixedVec5) (ds de : ℝ)
    (hSp0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ oddPsi5 α ds de ((3 + x) * x) 1 (3 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de ((3 + x) * x) 1 (5 + x))
    (hSp1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ oddPsi5 α ds de ((3 + x) * x) (-1) (4 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de ((3 + x) * x) (-1) (6 + x))
    (hSt0 : ∀ x C : ℝ, 0 ≤ x → 0 ≤ C → C ≤ (3 + x) * x → 0 ≤ oddPsi5 α ds de C 1 (5 + x))
    (hSt1 : ∀ x C : ℝ, 0 ≤ x → 0 ≤ C → C ≤ (3 + x) * x → 0 ≤ oddPsi5 α ds de C (-1) (6 + x))
    (hEp0 : ∀ x C : ℝ, 0 ≤ x → 6 + 3 * x + x ^ 2 ≤ C → C ≤ 6 + 8 * x + 2 * x ^ 2 →
      0 ≤ oddPsi5 α ds de C 1 (3 + x) + rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C 1 (5 + x))
    (hEp1 : ∀ x C : ℝ, 0 ≤ x → 6 + 3 * x + x ^ 2 ≤ C → C ≤ 6 + 8 * x + 2 * x ^ 2 →
      0 ≤ oddPsi5 α ds de C (-1) (4 + x) + rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C (-1) (6 + x))
    (hEt0 : ∀ x C : ℝ, 0 ≤ x → 6 ≤ C → C ≤ 6 + 8 * x + 2 * x ^ 2 →
      0 ≤ oddPsi5 α ds de C 1 (5 + x))
    (hEt1 : ∀ x C : ℝ, 0 ≤ x → 6 ≤ C → C ≤ 6 + 8 * x + 2 * x ^ 2 →
      0 ≤ oddPsi5 α ds de C (-1) (6 + x))
    (hOp0 : ∀ x C : ℝ, 0 ≤ x → x + x ^ 2 ≤ C → C ≤ 4 * x + 2 * x ^ 2 →
      0 ≤ oddPsi5 α ds de C (-1) (2 + x) + rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C (-1) (4 + x))
    (hOp1 : ∀ x C : ℝ, 0 ≤ x → x + x ^ 2 ≤ C → C ≤ 4 * x + 2 * x ^ 2 →
      0 ≤ oddPsi5 α ds de C 1 (3 + x) + rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C 1 (5 + x))
    (hOt0 : ∀ x C : ℝ, 0 ≤ x → 0 ≤ C → C ≤ 4 * x + 2 * x ^ 2 →
      0 ≤ oddPsi5 α ds de C (-1) (4 + x))
    (hOt1 : ∀ x C : ℝ, 0 ≤ x → 0 ≤ C → C ≤ 4 * x + 2 * x ^ 2 →
      0 ≤ oddPsi5 α ds de C 1 (5 + x))
    {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData5 ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ) :
    0 ≤ mixedPair5 α B.vec := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  rcases Nat.even_or_odd ℓ with hℓ | hℓ
  · have hs0 : (-1 : ℝ) ^ ℓ = 1 := hℓ.neg_one_pow
    have hs1 : -(-1 : ℝ) ^ ℓ = -1 := by rw [hs0]
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · subst h0
      have hΔ := hgap rfl
      obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 3 + x := ⟨Δ - 3, by linarith, by ring⟩
      have hC : casimir3d (3 + x) 0 = (3 + x) * x := by unfold casimir3d; push_cast; ring
      refine B.pair_nonneg_of_sign α hs0 hs1 ?_ ?_ ?_ ?_ <;> rw [hC]
      · rw [show 3 + x + 2 = 5 + x by ring]; exact hSp0 x hx
      · intro t ht
        rw [show 3 + x + 2 + t = 5 + (x + t) by ring]
        exact hSt0 (x + t) _ (by positivity) (by positivity) (by nlinarith)
      · rw [show 3 + x + 1 = 4 + x by ring, show 3 + x + 3 = 6 + x by ring]; exact hSp1 x hx
      · intro t ht
        rw [show 3 + x + 3 + t = 6 + (x + t) by ring]
        exact hSt1 (x + t) _ (by positivity) (by positivity) (by nlinarith)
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
      have hlo : 6 + 3 * x + x ^ 2 ≤ casimir3d (3 + x) ℓ := by rw [hC]; nlinarith
      have hhi : casimir3d (3 + x) ℓ ≤ 6 + 8 * x + 2 * x ^ 2 := by rw [hC]; nlinarith
      refine B.pair_nonneg_of_sign α hs0 hs1 ?_ ?_ ?_ ?_
      · rw [show 3 + x + 2 = 5 + x by ring]; exact hEp0 x _ hx hlo hhi
      · intro t ht
        rw [show 3 + x + 2 + t = 5 + (x + t) by ring]
        exact hEt0 (x + t) _ (by positivity) (by nlinarith) (by nlinarith)
      · rw [show 3 + x + 1 = 4 + x by ring, show 3 + x + 3 = 6 + x by ring]
        exact hEp1 x _ hx hlo hhi
      · intro t ht
        rw [show 3 + x + 3 + t = 6 + (x + t) by ring]
        exact hEt1 (x + t) _ (by positivity) (by nlinarith) (by nlinarith)
  · have hs0 : (-1 : ℝ) ^ ℓ = -1 := hℓ.neg_one_pow
    have hs1 : -(-1 : ℝ) ^ ℓ = 1 := by rw [hs0]; norm_num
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
    have hlo : x + x ^ 2 ≤ casimir3d (2 + x) ℓ := by rw [hC]; nlinarith
    have hhi : casimir3d (2 + x) ℓ ≤ 4 * x + 2 * x ^ 2 := by rw [hC]; nlinarith
    refine B.pair_nonneg_of_sign α hs0 hs1 ?_ ?_ ?_ ?_
    · rw [show 2 + x + 2 = 4 + x by ring]; exact hOp0 x _ hx hlo hhi
    · intro t ht
      rw [show 2 + x + 2 + t = 4 + (x + t) by ring]
      exact hOt0 (x + t) _ (by positivity) (by nlinarith) (by nlinarith)
    · rw [show 2 + x + 1 = 3 + x by ring, show 2 + x + 3 = 5 + x by ring]
      exact hOp1 x _ hx hlo hhi
    · intro t ht
      rw [show 2 + x + 3 + t = 5 + (x + t) by ring]
      exact hOt1 (x + t) _ (by positivity) (by nlinarith) (by nlinarith)

/-- **Even continuum reduction at `Λ = 5`.** Scalars `Δ = 3 + x` with `b = 6/5`, and spins `ℓ ≥ 2`
at `Δ = 3 + x` with Casimir in `[6 + 3x + x², 6 + 8x + 2x²]` and `b = 1`; tails on the swept
`(C, p)` region. -/
theorem mixedEven5_nonneg_of_families (α : MixedVec5) (ds de : ℝ)
    (hSp : ∀ x : ℝ, 0 ≤ x → ∀ X Y : ℝ, 0 ≤ evenQuad5 α ds de ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de ((3 + x) * x) (5 + x) X Y)
    (hSt : ∀ x C : ℝ, 0 ≤ x → 0 ≤ C → C ≤ (3 + x) * x → ∀ X Y : ℝ,
      0 ≤ evenQuad5 α ds de C (5 + x) X Y)
    (hEp : ∀ x C : ℝ, 0 ≤ x → 6 + 3 * x + x ^ 2 ≤ C → C ≤ 6 + 8 * x + 2 * x ^ 2 → ∀ X Y : ℝ,
      0 ≤ evenQuad5 α ds de C (3 + x) X Y +
        1 * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de C (5 + x) X Y)
    (hEt : ∀ x C : ℝ, 0 ≤ x → 6 ≤ C → C ≤ 6 + 8 * x + 2 * x ^ 2 → ∀ X Y : ℝ,
      0 ≤ evenQuad5 α ds de C (5 + x) X Y)
    {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData5 ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ) (X Y : ℝ) :
    0 ≤ mixedPair5 α (B.vec X Y) := by
  rcases B.hunit with ⟨h0, -⟩ | ⟨hl2, -, hΔ⟩
  · subst h0
    have hΔ := hgap rfl
    have hb := casimir3d_b2_scalar_ge_six_fifths hΔ
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 3 + x := ⟨Δ - 3, by linarith, by ring⟩
    have hC : casimir3d (3 + x) 0 = (3 + x) * x := by unfold casimir3d; push_cast; ring
    refine B.pair_nonneg α hb (fun X Y => ?_) (fun t ht X Y => ?_) X Y <;> rw [hC]
    · rw [show 3 + x + 2 = 5 + x by ring]; exact hSp x hx X Y
    · rw [show 3 + x + 2 + t = 5 + (x + t) by ring]
      exact hSt (x + t) _ (by positivity) (by positivity) (by nlinarith) X Y
  · have hl2' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hl2
    have hb := casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 3 + x := ⟨Δ - 3, by linarith, by ring⟩
    have hC : casimir3d (3 + x) ℓ = (3 + x) * x + (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      unfold casimir3d; ring
    have hlo : 6 + 3 * x + x ^ 2 ≤ casimir3d (3 + x) ℓ := by rw [hC]; nlinarith
    have hhi : casimir3d (3 + x) ℓ ≤ 6 + 8 * x + 2 * x ^ 2 := by rw [hC]; nlinarith
    refine B.pair_nonneg α hb (fun X Y => ?_) (fun t ht X Y => ?_) X Y
    · rw [show 3 + x + 2 = 5 + x by ring]; exact hEp x _ hx hlo hhi X Y
    · rw [show 3 + x + 2 + t = 5 + (x + t) by ring]
      exact hEt (x + t) _ (by positivity) (by nlinarith) (by nlinarith) X Y

end MixedFamilies5

/-! ## H. The Isolated `σ`, `ε` Step at `Λ = 5` -/

section MixedIsolated5

/-- Leading part `Ψ₊(Δ_σ) + b₁^{RP} ρ Ψ₋(Δ_σ + 1) + b₂^{RP} ρ² Ψ₊(Δ_σ + 2)` of the isolated `σ`
block in `σ × ε`, in units of `c₀ ρ(1/2)^{Δ_σ}`. -/
def mixedSigmaLead5 (α : MixedVec5) (ds de : ℝ) : ℝ :=
  oddPsi5 α ds de (casimir3d ds 0) 1 ds +
    rpB1 ds 0 (de - ds) * rhoCoord (1 / 2) * oddPsi5 α ds de (casimir3d ds 0) (-1) (ds + 1) +
    rpB2Scalar ds (de - ds) * rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de (casimir3d ds 0) 1 (ds + 2)

/-- **Isolated-operator criterion.** With the canonical normalizations `c₀ = 4^{Δ}`, the isolated
`ε` (exact `c₁ = b₂ c₀`) and `σ` (exact `c₁`, `c₂`) contributions are nonnegative for all OPE
coefficients if the leading `2 × 2` form, with the `σ` part weighted by any
`κ ≤ (4 ρ(1/2))^{Δ_σ - Δ_ε}`, is nonnegative and the radial tails are termwise nonnegative. -/
theorem mixed5_isolated_nonneg (α : MixedVec5) {ds de κ : ℝ}
    (E : MixedEvenBlockData5 ds de de 0) (hE0 : E.c 0 = (4 : ℝ) ^ de)
    (Sg : MixedOddBlockData5 ds de ds 0) (hS0 : Sg.c 0 = (4 : ℝ) ^ ds)
    (hκ : κ ≤ (4 * rhoCoord (1 / 2)) ^ (ds - de)) (hlead : 0 ≤ mixedSigmaLead5 α ds de)
    (hcore : ∀ x y : ℝ, 0 ≤ evenQuad5 α ds de (casimir3d de 0) de x y +
      casimir3d_b2 de 0 * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de (casimir3d de 0) (de + 2) x y +
      x ^ 2 * (κ * mixedSigmaLead5 α ds de))
    (hEtail : ∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ,
      0 ≤ evenQuad5 α ds de (casimir3d de 0) (de + 4 + t) x y)
    (hSm : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi5 α ds de (casimir3d ds 0) (-1) (ds + 3 + t))
    (hSp : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi5 α ds de (casimir3d ds 0) 1 (ds + 4 + t))
    (x y : ℝ) : 0 ≤ mixedPair5 α (E.vec x y) + x ^ 2 * mixedPair5 α Sg.vec := by
  have hrho : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  have h4rho : 0 < 4 * rhoCoord (1 / 2) := by linarith
  have hrp : ∀ q : ℝ, radialPow q 0 = rhoCoord (1 / 2) ^ q := fun q => by
    unfold radialPow; rw [add_zero]
  -- the `ε` series
  set Ce := casimir3d de 0
  set f : ℕ → ℝ := fun k => E.c k * radialPow (de + 2 * k) 0 *
    evenQuad5 α ds de Ce (de + 2 * k) x y with hf
  obtain ⟨hsf, heqf⟩ := mixedPair5_tsum α (fun k => E.c k * radialPow (de + 2 * k) 0)
    (fun k => evenTermVec5 ds de Ce (de + 2 * k) x y) (E.hsumm x y)
  have hEv : mixedPair5 α (E.vec x y) = ∑' k, f k := heqf
  have hsplitE := (show Summable f from hsf).sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplitE
  have htailE : 0 ≤ ∑' k, f (k + 2) := by
    refine tsum_nonneg fun k => ?_
    have hr := radialPow_zero_pos (de + 2 * ((k + 2 : ℕ) : ℝ))
    have := hEtail (2 * (k : ℝ)) (by positivity) x y
    rw [show de + 4 + 2 * (k : ℝ) = de + 2 * ((k + 2 : ℕ) : ℝ) by push_cast; ring] at this
    exact mul_nonneg (mul_nonneg (E.hck_nonneg (k + 2) (by omega)) hr.le) this
  have hf01 : f 0 + f 1 = E.c 0 * radialPow de 0 * (evenQuad5 α ds de Ce de x y +
      casimir3d_b2 de 0 * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de Ce (de + 2) x y) := by
    simp only [hf, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, E.hc1_eq]
    rw [radialPow_add_two_zero de]
    ring
  -- the `σ` series
  set Cs := casimir3d ds 0
  set g : ℕ → ℝ := fun k => Sg.c k * radialPow (ds + k) 0 *
    oddPsi5 α ds de Cs ((-1) ^ (0 + k)) (ds + k) with hg
  obtain ⟨hsg, heqg⟩ := mixedPair5_tsum α (fun k => Sg.c k * radialPow (ds + k) 0)
    (fun k => oddTermVec5 ds de Cs ((-1) ^ (0 + k)) (ds + k)) Sg.hsumm
  have hSv : mixedPair5 α Sg.vec = ∑' k, g k := heqg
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
  have hg012 : g 0 + g 1 + g 2 = Sg.c 0 * radialPow ds 0 * mixedSigmaLead5 α ds de := by
    have h1 := Sg.hc1_eq
    have h2 := Sg.hc2_scalar rfl
    simp only [hg, mixedSigmaLead5, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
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
  have hk2 : 0 ≤ x ^ 2 * (((4 * rhoCoord (1 / 2)) ^ (ds - de) - κ) * mixedSigmaLead5 α ds de) :=
    mul_nonneg (sq_nonneg x) (mul_nonneg (by linarith) hlead)
  rw [hEv, hSv, ← hsplitE, ← hsplitS, hf01, hg012, hAe, hAs]
  have hmain : 0 ≤ (4 * rhoCoord (1 / 2)) ^ de * (evenQuad5 α ds de Ce de x y +
      casimir3d_b2 de 0 * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de Ce (de + 2) x y +
      x ^ 2 * (κ * mixedSigmaLead5 α ds de) +
      x ^ 2 * (((4 * rhoCoord (1 / 2)) ^ (ds - de) - κ) * mixedSigmaLead5 α ds de)) :=
    mul_nonneg hA.le (by linarith)
  have hx2 : 0 ≤ x ^ 2 * ∑' k, g (k + 3) := mul_nonneg (sq_nonneg x) htailS
  nlinarith [hmain, hx2, htailE]

end MixedIsolated5

/-! ## I. The Certificate at `(Δ_σ, Δ_ε) = (51815/100000, 209/200)` -/

section MixedCert5

/-- The `Λ = 5` dual functional (rows: the five crossing equations; columns: the six derivative
components). -/
def mixedCert5Alpha : MixedVec5
  | ⟨0, _⟩ => ![-499993 / 50000, 46283 / 50000, 5479 / 6250,
      377 / 20000, -39 / 25000, -4759 / 100000]
  | ⟨1, _⟩ => ![30497 / 20000, 1771 / 25000, -501 / 100000,
      19 / 100000, -1 / 100000, -21 / 50000]
  | ⟨2, _⟩ => ![-33243 / 100000, 4339 / 5000, -4681 / 100000,
      -21 / 25000, 7 / 50000, 183 / 100000]
  | ⟨3, _⟩ => ![538673 / 100000, 12731 / 20000, 297 / 10000,
      43 / 50000, -7 / 50000, -183 / 100000]
  | ⟨4, _⟩ => ![-10, -30017 / 50000, -73157 / 100000,
      -71 / 12500, 14 / 3125, -2929 / 100000]

/-- Exact identity value: `α · V_id = 55108108649091070923771 / 5000000000000000000000000`. -/
theorem mixedCert5Alpha_identity :
    mixedPair5 mixedCert5Alpha (mixedIdentityVec5 (51815 / 100000) (209 / 200)) =
      55108108649091070923771 / 5000000000000000000000000 := by
  simp only [mixedPair5, Fin.sum_univ_five, Fin.sum_univ_six, mixedCert5Alpha, mixedIdentityVec5,
    identityOdd5, identityEven5, mixedOddVec5, mixedEvenVec5, unitJet5]
  norm_num

/-- Explicit `g^{pm}` part of the odd radial functional (coefficient of `s`). -/
def c5Pm (C p : ℝ) : ℝ :=
  (549 / 6250) * C ^ 2 * p * √2 - (39123387 / 125000000) * C ^ 2 - (521 / 3125) * C * p ^ 3 * √2 +
    (12285459 / 12500000) * C * p ^ 2 - (348762522077 / 500000000000) * C * p * √2 -
    (13431224058210713 / 50000000000000000) * C - (179 / 6250) * p ^ 5 * √2 +
    (92432477 / 125000000) * p ^ 4 + (29278195448213 / 2500000000000) * p ^ 3 * √2 -
    (4050596979068913419 / 50000000000000000) * p ^ 2 +
    (176019475875368404410781 / 4000000000000000000000) * p * √2 +
    (295036497425692797847688397 / 80000000000000000000000000)

/-- Explicit `G^{RP}` part of the odd radial functional. -/
def c5Rest (C p : ℝ) : ℝ :=
  -(549 / 6250) * C ^ 2 * p * √2 + (126993387 / 125000000) * C ^ 2 + (521 / 3125) * C * p ^ 3 * √2 -
    (31651459 / 12500000) * C * p ^ 2 + (3310240923321 / 1250000000000) * C * p * √2 +
    (56719756199514061 / 25000000000000000) * C + (39 / 1250) * p ^ 5 * √2 +
    (54696483 / 125000000) * p ^ 4 + (10674713953027 / 1250000000000) * p ^ 3 * √2 -
    (1490999414308788953 / 25000000000000000) * p ^ 2 +
    (40434764872433555297747 / 1000000000000000000000) * p * √2 -
    (27156077428910292194547937 / 4000000000000000000000000)

/-- Explicit `σσσσ` entry of the even radial quadratic form. -/
def c5M11 (C p : ℝ) : ℝ :=
  -(14277 / 6250) * C ^ 2 * p * √2 + (433492551 / 62500000) * C ^ 2 +
    (2793 / 625) * C * p ^ 3 * √2 - (766677783 / 31250000) * C * p ^ 2 +
    (361429724951 / 39062500000) * C * p * √2 + (14806822748868733 / 781250000000000) * C +
    (1427 / 6250) * p ^ 5 * √2 - (91469437 / 12500000) * p ^ 4 +
    (3766085535423 / 78125000000) * p ^ 3 * √2 - (34817129261857927 / 195312500000000) * p ^ 2 +
    (70873206842378329897 / 1250000000000000000) * p * √2 +
    (1745620710654868479095789 / 62500000000000000000000)

/-- Explicit `εεεε` entry of the even radial quadratic form. -/
def c5M22 (C p : ℝ) : ℝ :=
  -(63 / 3125) * C ^ 2 * p * √2 + (25767 / 312500) * C ^ 2 + (124 / 3125) * C * p ^ 3 * √2 -
    (4044 / 15625) * C * p ^ 2 + (3620957 / 31250000) * C * p * √2 + (1048075629 / 3125000000) * C +
    (3 / 625) * p ^ 5 * √2 - (63007 / 312500) * p ^ 4 + (59898823 / 31250000) * p ^ 3 * √2 -
    (34431181049 / 3125000000) * p ^ 2 + (340275021357 / 31250000000) * p * √2 -
    (203573849488031 / 31250000000000)

/-- Explicit off-diagonal entry of the even radial quadratic form. -/
def c5M12 (C p : ℝ) : ℝ :=
  -(549 / 12500) * C ^ 2 * p * √2 - (48746613 / 250000000) * C ^ 2 + (521 / 6250) * C * p ^ 3 * √2 +
    (7080541 / 25000000) * C * p ^ 2 - (1015268731049 / 1250000000000) * C * p * √2 -
    (5479966767700871 / 25000000000000000) * C + (39 / 2500) * p ^ 5 * √2 -
    (247763517 / 250000000) * p ^ 4 + (10425091286389 / 1250000000000) * p ^ 3 * √2 -
    (986265460480773549 / 25000000000000000) * p ^ 2 +
    (2765121562482337413123 / 100000000000000000000) * p * √2 -
    (107022732825655427256739349 / 10000000000000000000000000)

/-- The odd radial functional of the certificate in explicit form. -/
theorem mixedCert5_oddPsi5 (C s p : ℝ) :
    oddPsi5 mixedCert5Alpha (51815 / 100000) (209 / 200) C s p = s * c5Pm C p + c5Rest C p := by
  simp only [oddPsi5, mixedPair5, oddTermVec5, pmOdd5, rpOdd5, rpEven5, c5Pm, c5Rest,
    Fin.sum_univ_five, Fin.sum_univ_six, mixedCert5Alpha, mixedOddVec5, mixedEvenVec5, pmTr5,
    rpTr5, radialJet5, radialD1, radialD2, radialD3, radialD4, radialD5, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The even radial quadratic form of the certificate in explicit form. -/
theorem mixedCert5_evenQuad5 (C p X Y : ℝ) :
    evenQuad5 mixedCert5Alpha (51815 / 100000) (209 / 200) C p X Y =
      X ^ 2 * c5M11 C p + 2 * X * Y * c5M12 C p + Y ^ 2 * c5M22 C p := by
  simp only [evenQuad5, mixedPair5, evenTermVec5, eqOdd5, eqEven5, c5M11, c5M12, c5M22,
    Fin.sum_univ_five, Fin.sum_univ_six, mixedCert5Alpha, mixedOddVec5, mixedEvenVec5, pmTr5,
    radialJet5, radialD1, radialD2, radialD3, radialD4, radialD5, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The explicit odd radial functional `s · Ψ^{pm} + Ψ^{RP}`. -/
def c5Psi (s C p : ℝ) : ℝ := s * c5Pm C p + c5Rest C p

/-- The explicit paired odd functional `Ψ(p) + ρ(1/2)² Ψ(p + 2)`. -/
def c5OPair (s C p : ℝ) : ℝ := c5Psi s C p + (17 - 12 * √2) * c5Psi s C (p + 2)

/-- An explicit paired even entry `m(p) + b ρ(1/2)² m(p + 2)`. -/
def c5EPair (b : ℝ) (m : ℝ → ℝ → ℝ) (C p : ℝ) : ℝ := m C p + b * (17 - 12 * √2) * m C (p + 2)

/-- The middle degree-2 Bernstein coefficient of `f` on `[lo, hi]`. -/
def bern2Mid (f : ℝ → ℝ) (lo hi : ℝ) : ℝ := 2 * f ((lo + hi) / 2) - (f lo + f hi) / 2

/-- Gap between `√2` and its twelve-digit lower bound. -/
def c5GapLo : ℝ := √2 - 141421356237 / 100000000000

/-- Gap between the twelve-digit upper bound of `√2` and `√2`. -/
def c5GapHi : ℝ := 141421356238 / 100000000000 - √2

theorem c5GapLo_nonneg : 0 ≤ c5GapLo := by
  unfold c5GapLo; linarith [sqrt_two_gt_141421356237]

theorem c5GapHi_nonneg : 0 ≤ c5GapHi := by
  unfold c5GapHi; linarith [sqrt_two_lt_141421356238]

theorem mixedCert5_oddPair (s C p : ℝ) :
    oddPsi5 mixedCert5Alpha (51815 / 100000) (209 / 200) C s p +
      rhoCoord (1 / 2) ^ 2 *
        oddPsi5 mixedCert5Alpha (51815 / 100000) (209 / 200) C s (p + 2) =
      c5OPair s C p := by
  rw [mixedCert5_oddPsi5, mixedCert5_oddPsi5, rhoCoord_half_sq_eq]; rfl

theorem mixedCert5_evenPair (b C p X Y : ℝ) :
    evenQuad5 mixedCert5Alpha (51815 / 100000) (209 / 200) C p X Y +
      b * rhoCoord (1 / 2) ^ 2 *
        evenQuad5 mixedCert5Alpha (51815 / 100000) (209 / 200) C (p + 2) X Y =
      X ^ 2 * c5EPair b c5M11 C p + 2 * X * Y * c5EPair b c5M12 C p +
        Y ^ 2 * c5EPair b c5M22 C p := by
  rw [mixedCert5_evenQuad5, mixedCert5_evenQuad5, rhoCoord_half_sq_eq]
  unfold c5EPair
  ring

theorem c5Psi_quadC (s p : ℝ) : QuadC fun C => c5Psi s C p :=
  ⟨c5Psi s 0 p, (c5Psi s 1 p - c5Psi s (-1) p) / 2,
    (c5Psi s 1 p + c5Psi s (-1) p) / 2 - c5Psi s 0 p, fun C => by
      simp only [c5Psi, c5Pm, c5Rest]; ring⟩

theorem c5OPair_quadC (s p : ℝ) : QuadC fun C => c5OPair s C p :=
  (c5Psi_quadC s p).add ((c5Psi_quadC s (p + 2)).mul_left _)

theorem c5M11_quadC (p : ℝ) : QuadC fun C => c5M11 C p :=
  ⟨c5M11 0 p, (c5M11 1 p - c5M11 (-1) p) / 2, (c5M11 1 p + c5M11 (-1) p) / 2 - c5M11 0 p,
    fun C => by simp only [c5M11]; ring⟩

theorem c5M12_quadC (p : ℝ) : QuadC fun C => c5M12 C p :=
  ⟨c5M12 0 p, (c5M12 1 p - c5M12 (-1) p) / 2, (c5M12 1 p + c5M12 (-1) p) / 2 - c5M12 0 p,
    fun C => by simp only [c5M12]; ring⟩

theorem c5M22_quadC (p : ℝ) : QuadC fun C => c5M22 C p :=
  ⟨c5M22 0 p, (c5M22 1 p - c5M22 (-1) p) / 2, (c5M22 1 p + c5M22 (-1) p) / 2 - c5M22 0 p,
    fun C => by simp only [c5M22]; ring⟩

theorem c5EPair_quadC {m : ℝ → ℝ → ℝ} (hm : ∀ p, QuadC fun C => m C p) (b p : ℝ) :
    QuadC fun C => c5EPair b m C p :=
  (hm p).add ((hm (p + 2)).mul_left (b * (17 - 12 * √2)))

/-- **Bernstein PSD criterion.** If the three Bernstein coefficient matrices of a 2 × 2 form whose
entries are quadratic in `C` are positive semidefinite, the form is nonnegative on `[lo, hi]`. -/
theorem QuadC.psd_of_bern {m11 m12 m22 : ℝ → ℝ} (h11 : QuadC m11) (h12 : QuadC m12)
    (h22 : QuadC m22) {lo hi C : ℝ} (hlo : lo ≤ C) (hhi : C ≤ hi)
    (a11 : 0 ≤ m11 lo) (a22 : 0 ≤ m22 lo) (ad : 0 ≤ m11 lo * m22 lo - m12 lo ^ 2)
    (b11 : 0 ≤ bern2Mid m11 lo hi) (b22 : 0 ≤ bern2Mid m22 lo hi)
    (bd : 0 ≤ bern2Mid m11 lo hi * bern2Mid m22 lo hi - bern2Mid m12 lo hi ^ 2)
    (c11 : 0 ≤ m11 hi) (c22 : 0 ≤ m22 hi) (cd : 0 ≤ m11 hi * m22 hi - m12 hi ^ 2) (X Y : ℝ) :
    0 ≤ X ^ 2 * m11 C + 2 * X * Y * m12 C + Y ^ 2 * m22 C := by
  have hf : QuadC fun C => X ^ 2 * m11 C + 2 * X * Y * m12 C + Y ^ 2 * m22 C :=
    ((h11.mul_left _).add (h12.mul_left _)).add (h22.mul_left _)
  refine hf.nonneg_of_bern hlo hhi ?_ ?_ ?_
  · exact quadForm_nonneg_of_psd a11 a22 (by linarith) X Y
  · have e : 2 * (X ^ 2 * m11 ((lo + hi) / 2) + 2 * X * Y * m12 ((lo + hi) / 2) +
        Y ^ 2 * m22 ((lo + hi) / 2)) - ((X ^ 2 * m11 lo + 2 * X * Y * m12 lo + Y ^ 2 * m22 lo) +
        (X ^ 2 * m11 hi + 2 * X * Y * m12 hi + Y ^ 2 * m22 hi)) / 2 =
        X ^ 2 * bern2Mid m11 lo hi + 2 * X * Y * bern2Mid m12 lo hi +
          Y ^ 2 * bern2Mid m22 lo hi := by
      unfold bern2Mid; ring
    change 0 ≤ 2 * (X ^ 2 * m11 ((lo + hi) / 2) + 2 * X * Y * m12 ((lo + hi) / 2) +
        Y ^ 2 * m22 ((lo + hi) / 2)) - ((X ^ 2 * m11 lo + 2 * X * Y * m12 lo + Y ^ 2 * m22 lo) +
        (X ^ 2 * m11 hi + 2 * X * Y * m12 hi + Y ^ 2 * m22 hi)) / 2
    rw [e]
    exact quadForm_nonneg_of_psd b11 b22 (by linarith) X Y
  · exact quadForm_nonneg_of_psd c11 c22 (by linarith) X Y

/-- Scalar version of the Bernstein criterion, phrased with `bern2Mid`. -/
theorem QuadC.nonneg_of_bern2Mid {f : ℝ → ℝ} (hf : QuadC f) {lo hi C : ℝ} (hlo : lo ≤ C)
    (hhi : C ≤ hi) (h0 : 0 ≤ f lo) (h1 : 0 ≤ bern2Mid f lo hi) (h2 : 0 ≤ f hi) : 0 ≤ f C :=
  hf.nonneg_of_bern hlo hhi h0 h1 h2

private def mixedCert5_OSp0Exact (x : ℝ) : ℝ :=
    ((-4783014146688861556176512233087 / 40000000000000000000000000 : ℝ) +
      1691052360903542325402908171029 / 20000000000000000000000000 * √2) +
    ((-27952341273746115207945307 / 500000000000000000000 : ℝ) + 79354357228472290521455921 /
      2000000000000000000000 * √2) * x +
    ((-53431092578771426311 / 6250000000000000 : ℝ) + 19281662935852982937 / 3125000000000000 * √2)
      * x ^ 2 +
    ((-32367248242893 / 78125000000 : ℝ) + 99790082328679 / 312500000000 * √2) * x ^ 3 +
    (3450633 / 781250 + (-1110211 / 390625 : ℝ) * √2) * x ^ 4 +
    ((-192 / 3125 : ℝ) + 144 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OSp0_eq (x : ℝ) :
    c5OPair 1 ((3 + x) * x) (3 + x) = mixedCert5_OSp0Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OSp0Exact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(96 / 3125) * x ^ 5 - (96 / 125) * x ^ 4 -
    (42828219442893 / 156250000000) * x ^ 3 - (2419283112612183 / 625000000000) * x ^ 2 -
    (19686340198641931876805307 / 1000000000000000000000) * x -
    (7107790408607347876805307 / 200000000000000000000)) * hs2

private def mixedCert5_OSp0Low (x : ℝ) : ℝ :=
    211012316672587186439356540331857873 / 2000000000000000000000000000000000000 +
    41464313067489713940053495633929277 / 200000000000000000000000000000000 * x +
    55284293954452663842559528069 / 312500000000000000000000000 * x ^ 2 +
    1165549484766471380620923 / 31250000000000000000000 * x ^ 3 +
    7762052334826891 / 19531250000000000 * x ^ 4 + 72792206133 / 19531250000000 * x ^ 5

private theorem mixedCert5_OSp0_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OSp0Low x ≤ mixedCert5_OSp0Exact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OSp0Exact x - mixedCert5_OSp0Low x =
      1691052360903542325402908171029 / 20000000000000000000000000 * c5GapLo +
      79354357228472290521455921 / 2000000000000000000000 * c5GapLo * x +
      19281662935852982937 / 3125000000000000 * c5GapLo * x ^ 2 +
      99790082328679 / 312500000000 * c5GapLo * x ^ 3 + 1110211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OSp0Exact mixedCert5_OSp0Low c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      1691052360903542325402908171029 / 20000000000000000000000000 * c5GapLo +
      79354357228472290521455921 / 2000000000000000000000 * c5GapLo * x +
      19281662935852982937 / 3125000000000000 * c5GapLo * x ^ 2 +
      99790082328679 / 312500000000 * c5GapLo * x ^ 3 + 1110211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OSp0_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OSp0Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OSp0Low x =
      211012316672587186439356540331857873 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      83139638451652015066546347808190411873 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      201450212717481147805891437040208965873 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      362602251816665402240448531436387519873 / 200000000000000000000000000000000000 * x ^ 3 * (1 -
        x) ^ 2 +
      574214239283527449933871538196726073873 / 400000000000000000000000000000000000 * x ^ 4 * (1 -
        x) +
      844071079406115236377494364521224627873 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OSp0Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OSp0Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OSp0_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OSp0Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OSp0Low x =
      844071079406115236377494364521224627873 / 2000000000000000000000000000000000000 +
      134928420061293893221811413162249277 / 200000000000000000000000000000000 * (x - 1) +
      91007582274571466797187218069 / 312500000000000000000000000 * (x - 1) ^ 2 +
      1216391295007491483020923 / 31250000000000000000000 * (x - 1) ^ 3 +
      8126013365491891 / 19531250000000000 * (x - 1) ^ 4 +
      72792206133 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OSp0Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_OSp0_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OSp0Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OSp0_iv0 hx h0
  exact mixedCert5_OSp0_tail h0.le

/-- Odd family `S`, pairing `k = 0, 2`, at the scalar Casimir. -/
theorem mixedCert5_OSp0 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5OPair 1 ((3 + x) * x) (3 + x) := by
  rw [mixedCert5_OSp0_eq]
  exact le_trans (mixedCert5_OSp0_low_nonneg hx) (mixedCert5_OSp0_low_le hx)

private def mixedCert5_OSt0_loExact (x : ℝ) : ℝ :=
    ((-222700333358612166046043270343 / 80000000000000000000000000 : ℝ) + 2369263469535782625601769
      / 800000000000000000000 * √2) +
    ((-163600664307459653 / 200000000000000 : ℝ) + 6445073337877142625601769 /
      4000000000000000000000 * √2) * x +
    (71805671692540347 / 2000000000000000 + 153482870062801 / 500000000000 * √2) * x ^ 2 +
    (1839112 / 78125 + 52227623354267 / 2500000000000 * √2) * x ^ 3 +
    (459778 / 390625 + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OSt0_lo_eq (x : ℝ) :
    (c5Psi 1 (0) (5 + x)) = mixedCert5_OSt0_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OSt0_loExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OSt0_loLow (x : ℝ) : ℝ :=
    112364119785918345667779699903383253 / 80000000000000000000000000000000 +
    584269683874594746594885290246383253 / 400000000000000000000000000000000 * x +
    23500897435742071458039837 / 50000000000000000000000 * x ^ 2 +
    13271259727795654261013279 / 250000000000000000000000 * x ^ 3 +
    1980533356237 / 1562500000000 * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OSt0_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OSt0_loLow x ≤ mixedCert5_OSt0_loExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OSt0_loExact x - mixedCert5_OSt0_loLow x =
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6445073337877142625601769 / 4000000000000000000000 * c5GapLo * x +
      153482870062801 / 500000000000 * c5GapLo * x ^ 2 +
      52227623354267 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OSt0_loExact mixedCert5_OSt0_loLow c5GapLo
    ring
  have hrem : 0 ≤
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6445073337877142625601769 / 4000000000000000000000 * c5GapLo * x +
      153482870062801 / 500000000000 * c5GapLo * x ^ 2 +
      52227623354267 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OSt0_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OSt0_loLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OSt0_loLow x =
      112364119785918345667779699903383253 / 80000000000000000000000000000000 * (1 - x) ^ 5 +
      1696686339261276694144688893915482289 / 200000000000000000000000000000000 * x * (1 - x) ^ 4 +
      4071645952140116420716422426077347831 / 200000000000000000000000000000000 * x ^ 2 * (1 - x) ^
        3 +
      1213634955820721065596109258880932771 / 50000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      5753178316272290108702232239370114337 / 400000000000000000000000000000000 * x ^ 4 * (1 - x) +
      677919971274240316147861866081649759 / 200000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OSt0_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OSt0_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OSt0_lo_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OSt0_loLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OSt0_loLow x =
      677919971274240316147861866081649759 / 200000000000000000000000000000000 +
      1026021396470113052776386421446383253 / 400000000000000000000000000000000 * (x - 1) +
      79614314675442004036619511 / 125000000000000000000000 * (x - 1) ^ 2 +
      14547852042586502261013279 / 250000000000000000000000 * (x - 1) ^ 3 +
      5022044068711 / 3906250000000 * (x - 1) ^ 4 +
      141421356237 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OSt0_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OSt0_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OSt0_loLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OSt0_lo_iv0 hx h0
  exact mixedCert5_OSt0_lo_tail h0.le

/-- Odd family `S`, tail of parity `0`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OSt0_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi 1 (0) (5 + x)) := by
  rw [mixedCert5_OSt0_lo_eq]
  exact le_trans (mixedCert5_OSt0_lo_low_nonneg hx) (mixedCert5_OSt0_lo_low_le hx)

private def mixedCert5_OSt0_midExact (x : ℝ) : ℝ :=
    ((-222700333358612166046043270343 / 80000000000000000000000000 : ℝ) + 2369263469535782625601769
      / 800000000000000000000 * √2) +
    ((-87310107288707374273 / 100000000000000000 : ℝ) + 6503593368712226625601769 /
      4000000000000000000000 * √2) * x +
    ((-570228127032165241 / 100000000000000000 : ℝ) + 786921027259033 / 2500000000000 * √2) * x ^ 2
      +
    (4209473 / 312500 + 109331915944791 / 5000000000000 * √2) * x ^ 3 +
    (628737 / 1562500 + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OSt0_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5Psi 1 C (5 + x)) (0) ((3 + x) * x) = mixedCert5_OSt0_midExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OSt0_midExact, c5Psi, bern2Mid, c5Pm, c5Rest]
  ring

private def mixedCert5_OSt0_midLow (x : ℝ) : ℝ :=
    112364119785918345667779699903383253 / 80000000000000000000000000000000 +
    570506565462413194464704198246383253 / 400000000000000000000000000000000 * x +
    109861868608805280466638821 / 250000000000000000000000 * x ^ 2 +
    22197024632902028435511467 / 500000000000000000000000 * x ^ 3 +
    770158356237 / 1562500000000 * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OSt0_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OSt0_midLow x ≤ mixedCert5_OSt0_midExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OSt0_midExact x - mixedCert5_OSt0_midLow x =
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6503593368712226625601769 / 4000000000000000000000 * c5GapLo * x +
      786921027259033 / 2500000000000 * c5GapLo * x ^ 2 +
      109331915944791 / 5000000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OSt0_midExact mixedCert5_OSt0_midLow c5GapLo
    ring
  have hrem : 0 ≤
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6503593368712226625601769 / 4000000000000000000000 * c5GapLo * x +
      786921027259033 / 2500000000000 * c5GapLo * x ^ 2 +
      109331915944791 / 5000000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OSt0_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OSt0_midLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OSt0_midLow x =
      112364119785918345667779699903383253 / 80000000000000000000000000000000 * (1 - x) ^ 5 +
      1689804780055185918079598347915482289 / 200000000000000000000000000000000 * x * (1 - x) ^ 4 +
      4038005620459829254997211950877347831 / 200000000000000000000000000000000 * x ^ 2 * (1 - x) ^
        3 +
      1198292496387372927395685712380932771 / 50000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      5654178625771716683289993978570114337 / 400000000000000000000000000000000 * x ^ 4 * (1 - x) +
      663031191283149766589316992481649759 / 200000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OSt0_midLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OSt0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OSt0_mid_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OSt0_midLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OSt0_midLow x =
      663031191283149766589316992481649759 / 200000000000000000000000000000000 +
      976133287059780982603175946246383253 / 400000000000000000000000000000000 * (x - 1) +
      287811617093890022239812043 / 500000000000000000000000 * (x - 1) ^ 2 +
      23200929262483724435511467 / 500000000000000000000000 * (x - 1) ^ 3 +
      1996106568711 / 3906250000000 * (x - 1) ^ 4 +
      141421356237 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OSt0_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OSt0_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OSt0_midLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OSt0_mid_iv0 hx h0
  exact mixedCert5_OSt0_mid_tail h0.le

/-- Odd family `S`, tail of parity `0`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OSt0_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5Psi 1 C (5 + x)) (0) ((3 + x) * x) := by
  rw [mixedCert5_OSt0_mid_eq]
  exact le_trans (mixedCert5_OSt0_mid_low_nonneg hx) (mixedCert5_OSt0_mid_low_le hx)

private def mixedCert5_OSt0_hiExact (x : ℝ) : ℝ :=
    ((-222700333358612166046043270343 / 80000000000000000000000000 : ℝ) + 2369263469535782625601769
      / 800000000000000000000 * √2) +
    ((-46409941211842461023 / 50000000000000000 : ℝ) + 6562113399547310625601769 /
      4000000000000000000000 * √2) * x +
    ((-512259479836418479 / 12500000000000000 : ℝ) + 806427704204061 / 2500000000000 * √2) * x ^ 2 +
    (595137 / 78125 + 14276073147631 / 625000000000 * √2) * x ^ 3 +
    (516737 / 1562500 + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OSt0_hi_eq (x : ℝ) :
    (c5Psi 1 ((3 + x) * x) (5 + x)) = mixedCert5_OSt0_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OSt0_hiExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OSt0_hiLow (x : ℝ) : ℝ :=
    112364119785918345667779699903383253 / 80000000000000000000000000000000 +
    556743447050231642334523106246383253 / 400000000000000000000000000000000 * x +
    103800910038900203643078457 / 250000000000000000000000 * x ^ 2 +
    2495051226276593543624547 / 62500000000000000000000 * x ^ 3 +
    658158356237 / 1562500000000 * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OSt0_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OSt0_hiLow x ≤ mixedCert5_OSt0_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OSt0_hiExact x - mixedCert5_OSt0_hiLow x =
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6562113399547310625601769 / 4000000000000000000000 * c5GapLo * x +
      806427704204061 / 2500000000000 * c5GapLo * x ^ 2 +
      14276073147631 / 625000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OSt0_hiExact mixedCert5_OSt0_hiLow c5GapLo
    ring
  have hrem : 0 ≤
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6562113399547310625601769 / 4000000000000000000000 * c5GapLo * x +
      806427704204061 / 2500000000000 * c5GapLo * x ^ 2 +
      14276073147631 / 625000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OSt0_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OSt0_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OSt0_hiLow x =
      112364119785918345667779699903383253 / 80000000000000000000000000000000 * (1 - x) ^ 5 +
      1682923220849095142014507801915482289 / 200000000000000000000000000000000 * x * (1 - x) ^ 4 +
      4005630616779542089278001475677347831 / 200000000000000000000000000000000 * x ^ 2 * (1 - x) ^
        3 +
      1184109920954024789195262165880932771 / 50000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      5566426295271143257877755717770114337 / 400000000000000000000000000000000 * x ^ 4 * (1 - x) +
      650391883292059217030772118881649759 / 200000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OSt0_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OSt0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OSt0_hi_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OSt0_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OSt0_hiLow x =
      650391883292059217030772118881649759 / 200000000000000000000000000000000 +
      937492537649448912429965471046383253 / 400000000000000000000000000000000 * (x - 1) +
      134382407743006014166573021 / 250000000000000000000000 * (x - 1) ^ 2 +
      2602619304974305543624547 / 62500000000000000000000 * (x - 1) ^ 3 +
      1716106568711 / 3906250000000 * (x - 1) ^ 4 +
      141421356237 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OSt0_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OSt0_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OSt0_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OSt0_hi_iv0 hx h0
  exact mixedCert5_OSt0_hi_tail h0.le

/-- Odd family `S`, tail of parity `0`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OSt0_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi 1 ((3 + x) * x) (5 + x)) := by
  rw [mixedCert5_OSt0_hi_eq]
  exact le_trans (mixedCert5_OSt0_hi_low_nonneg hx) (mixedCert5_OSt0_hi_low_le hx)

private def mixedCert5_OSp1Exact (x : ℝ) : ℝ :=
    (491685429617825193792054095767 / 40000000000000000000000000 + (-173350773854333389827674348589
      / 20000000000000000000000000 : ℝ) * √2) +
    ((-7048403179255264391880621 / 500000000000000000000 : ℝ) + 19893533244908799873741863 /
      2000000000000000000000 * √2) * x +
    ((-71769684641918567717 / 6250000000000000 : ℝ) + 25356593537615766739 / 3125000000000000 * √2)
      * x ^ 2 +
    ((-199010327526151 / 78125000000 : ℝ) + 565310362918453 / 312500000000 * √2) * x ^ 3 +
    ((-32082039 / 156250 : ℝ) + 11563613 / 78125 * √2) * x ^ 4 +
    ((-3264 / 625 : ℝ) + 2448 / 625 * √2) * x ^ 5

private theorem mixedCert5_OSp1_eq (x : ℝ) :
    c5OPair (-1) ((3 + x) * x) (4 + x) = mixedCert5_OSp1Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OSp1Exact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(1632 / 625) * x ^ 5 - (250848 / 3125) * x ^ 4 -
    (127178045186151 / 156250000000) * x ^ 3 - (2046372103063143 / 625000000000) * x ^ 2 -
    (3815548538075004650340621 / 1000000000000000000000) * x +
    (1446901801325933248978137 / 500000000000000000000)) * hs2

private def mixedCert5_OSp1Low (x : ℝ) : ℝ :=
    34384968752300523382522652745219175909 / 1000000000000000000000000000000000000 +
    (-5990819861255803231659770496950469 / 200000000000000000000000000000000 : ℝ) * x +
    (-2520384455956978225985198857 / 312500000000000000000000000 : ℝ) * x ^ 2 +
    342827208297896693941361 / 31250000000000000000000 * x ^ 3 +
    31239883459804281 / 7812500000000000 * x ^ 4 + 1237467504261 / 3906250000000 * x ^ 5

private theorem mixedCert5_OSp1_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OSp1Low x ≤ mixedCert5_OSp1Exact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OSp1Exact x - mixedCert5_OSp1Low x =
      173350773854333389827674348589 / 20000000000000000000000000 * c5GapHi +
      19893533244908799873741863 / 2000000000000000000000 * c5GapLo * x +
      25356593537615766739 / 3125000000000000 * c5GapLo * x ^ 2 +
      565310362918453 / 312500000000 * c5GapLo * x ^ 3 + 11563613 / 78125 * c5GapLo * x ^ 4 +
      2448 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OSp1Exact mixedCert5_OSp1Low c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      173350773854333389827674348589 / 20000000000000000000000000 * c5GapHi +
      19893533244908799873741863 / 2000000000000000000000 * c5GapLo * x +
      25356593537615766739 / 3125000000000000 * c5GapLo * x ^ 2 +
      565310362918453 / 312500000000 * c5GapLo * x ^ 3 + 11563613 / 78125 * c5GapLo * x ^ 4 +
      2448 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OSp1_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OSp1Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OSp1Low x =
      34384968752300523382522652745219175909 / 1000000000000000000000000000000000000 * (1 - x) ^ 5 +
      28394148891044720150862882248268706909 / 200000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      21596806003882683886887848117078237909 / 100000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      15089987157367684011209905551647768909 / 100000000000000000000000000000000000 * x ^ 3 * (1 -
        x) ^ 2 +
      10770480434623979538041409751977299909 / 200000000000000000000000000000000000 * x ^ 4 * (1 -
        x) +
      11651606616437635075194715918066830909 / 1000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OSp1Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OSp1Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OSp1_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OSp1Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OSp1Low x =
      11651606616437635075194715918066830909 / 1000000000000000000000000000000000000 +
      881126181813655537153306166089531 / 200000000000000000000000000000000 * (x - 1) +
      16251977826741750032255631143 / 312500000000000000000000000 * (x - 1) ^ 2 +
      941662743995645189941361 / 31250000000000000000000 * (x - 1) ^ 3 +
      43614558502414281 / 7812500000000000 * (x - 1) ^ 4 +
      1237467504261 / 3906250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OSp1Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_OSp1_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OSp1Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OSp1_iv0 hx h0
  exact mixedCert5_OSp1_tail h0.le

/-- Odd family `S`, pairing `k = 1, 3`, at the scalar Casimir. -/
theorem mixedCert5_OSp1 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5OPair (-1) ((3 + x) * x) (4 + x) := by
  rw [mixedCert5_OSp1_eq]
  exact le_trans (mixedCert5_OSp1_low_nonneg hx) (mixedCert5_OSp1_low_le hx)

private def mixedCert5_OSt1_loExact (x : ℝ) : ℝ :=
    (29413352556633026907061352863 / 80000000000000000000000000 + (-482300600441977749659379 /
      2000000000000000000000 : ℝ) * √2) +
    ((-54595430245993461 / 12500000000000000 : ℝ) + 166681352329290616780207 /
      4000000000000000000000 * √2) * x +
    ((-2191791731148664487 / 50000000000000000 : ℝ) + 90209092120569 / 1250000000000 * √2) * x ^ 2 +
    ((-56603991 / 7812500 : ℝ) + 45927232457841 / 2500000000000 * √2) * x ^ 3 +
    ((-18867997 / 62500000 : ℝ) + 1122 / 625 * √2) * x ^ 4 + (0 + 187 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OSt1_lo_eq (x : ℝ) :
    (c5Psi (-1) (0) (6 + x)) = mixedCert5_OSt1_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OSt1_loExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OSt1_loLow (x : ℝ) : ℝ :=
    2662888181338165841902380720321899 / 100000000000000000000000000000000 +
    21825249137953727293175104077601059 / 400000000000000000000000000000000 * x +
    7278012824727677086638853 / 125000000000000000000000 * x ^ 2 +
    4683763790399841144904317 / 250000000000000000000000 * x ^ 3 +
    69903382348957 / 31250000000000 * x ^ 4 + 26445793616319 / 312500000000000 * x ^ 5

private theorem mixedCert5_OSt1_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OSt1_loLow x ≤ mixedCert5_OSt1_loExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OSt1_loExact x - mixedCert5_OSt1_loLow x =
      482300600441977749659379 / 2000000000000000000000 * c5GapHi +
      166681352329290616780207 / 4000000000000000000000 * c5GapLo * x +
      90209092120569 / 1250000000000 * c5GapLo * x ^ 2 +
      45927232457841 / 2500000000000 * c5GapLo * x ^ 3 + 1122 / 625 * c5GapLo * x ^ 4 +
      187 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OSt1_loExact mixedCert5_OSt1_loLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      482300600441977749659379 / 2000000000000000000000 * c5GapHi +
      166681352329290616780207 / 4000000000000000000000 * c5GapLo * x +
      90209092120569 / 1250000000000 * c5GapLo * x ^ 2 +
      45927232457841 / 2500000000000 * c5GapLo * x ^ 3 + 1122 / 625 * c5GapLo * x ^ 4 +
      187 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OSt1_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OSt1_loLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OSt1_loLow x =
      2662888181338165841902380720321899 / 100000000000000000000000000000000 * (1 - x) ^ 5 +
      75083012764717044131222718484039039 / 400000000000000000000000000000000 * x * (1 - x) ^ 4 +
      54276541211117527381509993680820049 / 100000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3
        +
      157414983631637221649362874639241157 / 200000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      28288811339913758413271854239605277 / 50000000000000000000000000000000 * x ^ 4 * (1 - x) +
      12837815775394048217975172751777731 / 80000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OSt1_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OSt1_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OSt1_lo_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OSt1_loLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OSt1_loLow x =
      12837815775394048217975172751777731 / 80000000000000000000000000000000 +
      94634903665541138143204484877601059 / 400000000000000000000000000000000 * (x - 1) +
      32174245722335365607990657 / 250000000000000000000000 * (x - 1) ^ 2 +
      7132238374497017144904317 / 250000000000000000000000 * (x - 1) ^ 3 +
      166252558314233 / 62500000000000 * (x - 1) ^ 4 +
      26445793616319 / 312500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OSt1_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OSt1_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OSt1_loLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OSt1_lo_iv0 hx h0
  exact mixedCert5_OSt1_lo_tail h0.le

/-- Odd family `S`, tail of parity `1`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OSt1_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi (-1) (0) (6 + x)) := by
  rw [mixedCert5_OSt1_lo_eq]
  exact le_trans (mixedCert5_OSt1_lo_low_nonneg hx) (mixedCert5_OSt1_lo_low_le hx)

private def mixedCert5_OSt1_midExact (x : ℝ) : ℝ :=
    (29413352556633026907061352863 / 80000000000000000000000000 + (-482300600441977749659379 /
      2000000000000000000000 : ℝ) * √2) +
    ((-19036899808596231183 / 100000000000000000 : ℝ) + 719265432510479416780207 /
      4000000000000000000000 * √2) * x +
    ((-16910545109840090139 / 100000000000000000 : ℝ) + 886259018595519 / 5000000000000 * √2) * x ^
      2 +
    ((-2100466353 / 62500000 : ℝ) + 235261959372709 / 5000000000000 * √2) * x ^ 3 +
    ((-32177573 / 15625000 : ℝ) + 16551 / 3125 * √2) * x ^ 4 + (0 + 708 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OSt1_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5Psi (-1) C (6 + x)) (0) ((3 + x) * x) = mixedCert5_OSt1_midExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OSt1_midExact, c5Psi, bern2Mid, c5Pm, c5Rest]
  ring

private def mixedCert5_OSt1_midLow (x : ℝ) : ℝ :=
    2662888181338165841902380720321899 / 100000000000000000000000000000000 +
    25571893725639466104129649677601059 / 400000000000000000000000000000000 * x +
    40783226837850449215902003 / 500000000000000000000000 * x ^ 2 +
    16467334541462500544736033 / 500000000000000000000000 * x ^ 3 +
    1697113407078587 / 312500000000000 * x ^ 4 + 25031580053949 / 78125000000000 * x ^ 5

private theorem mixedCert5_OSt1_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OSt1_midLow x ≤ mixedCert5_OSt1_midExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OSt1_midExact x - mixedCert5_OSt1_midLow x =
      482300600441977749659379 / 2000000000000000000000 * c5GapHi +
      719265432510479416780207 / 4000000000000000000000 * c5GapLo * x +
      886259018595519 / 5000000000000 * c5GapLo * x ^ 2 +
      235261959372709 / 5000000000000 * c5GapLo * x ^ 3 + 16551 / 3125 * c5GapLo * x ^ 4 +
      708 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OSt1_midExact mixedCert5_OSt1_midLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      482300600441977749659379 / 2000000000000000000000 * c5GapHi +
      719265432510479416780207 / 4000000000000000000000 * c5GapLo * x +
      886259018595519 / 5000000000000 * c5GapLo * x ^ 2 +
      235261959372709 / 5000000000000 * c5GapLo * x ^ 3 + 16551 / 3125 * c5GapLo * x ^ 4 +
      708 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OSt1_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OSt1_midLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OSt1_midLow x =
      2662888181338165841902380720321899 / 100000000000000000000000000000000 * (1 - x) ^ 5 +
      78829657352402782942177264084039039 / 400000000000000000000000000000000 * x * (1 - x) ^ 4 +
      60357420906591214366333857480820049 / 100000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3
        +
      185500250825687254427413380239241157 / 200000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      35243140420945356450538584139605277 / 50000000000000000000000000000000 * x ^ 4 * (1 - x) +
      16864872481075859904049920271777731 / 80000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OSt1_midLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OSt1_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OSt1_mid_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OSt1_midLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OSt1_midLow x =
      16864872481075859904049920271777731 / 80000000000000000000000000000000 +
      139676688659333645996939333677601059 / 400000000000000000000000000000000 * (x - 1) +
      54039770146822561025055051 / 250000000000000000000000 * (x - 1) ^ 2 +
      28930881470218193344736033 / 500000000000000000000000 * (x - 1) ^ 3 +
      2197745008157567 / 312500000000000 * (x - 1) ^ 4 +
      25031580053949 / 78125000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OSt1_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OSt1_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OSt1_midLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OSt1_mid_iv0 hx h0
  exact mixedCert5_OSt1_mid_tail h0.le

/-- Odd family `S`, tail of parity `1`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OSt1_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5Psi (-1) C (6 + x)) (0) ((3 + x) * x) := by
  rw [mixedCert5_OSt1_mid_eq]
  exact le_trans (mixedCert5_OSt1_mid_low_nonneg hx) (mixedCert5_OSt1_mid_low_le hx)

private def mixedCert5_OSt1_hiExact (x : ℝ) : ℝ :=
    (29413352556633026907061352863 / 80000000000000000000000000 + (-482300600441977749659379 /
      2000000000000000000000 : ℝ) * √2) +
    ((-18818518087612257339 / 50000000000000000 : ℝ) + 1271849512691668216780207 /
      4000000000000000000000 * √2) * x +
    ((-3530183248072856413 / 12500000000000000 : ℝ) + 682124034354381 / 2500000000000 * √2) * x ^ 2
      +
    ((-406218807 / 7812500 : ℝ) + 42392681728717 / 625000000000 * √2) * x ^ 3 +
    ((-777471 / 312500 : ℝ) + 20904 / 3125 * √2) * x ^ 4 + (0 + 136 / 625 * √2) * x ^ 5

private theorem mixedCert5_OSt1_hi_eq (x : ℝ) :
    (c5Psi (-1) ((3 + x) * x) (6 + x)) = mixedCert5_OSt1_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OSt1_hiExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OSt1_hiLow (x : ℝ) : ℝ :=
    2662888181338165841902380720321899 / 100000000000000000000000000000000 +
    29318538313325204915084195277601059 / 400000000000000000000000000000000 * x +
    25863241098793413442624297 / 250000000000000000000000 * x ^ 2 +
    2745480088598647849957929 / 62500000000000000000000 * x ^ 3 +
    272350128847281 / 39062500000000 * x ^ 4 + 2404163056029 / 7812500000000 * x ^ 5

private theorem mixedCert5_OSt1_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OSt1_hiLow x ≤ mixedCert5_OSt1_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OSt1_hiExact x - mixedCert5_OSt1_hiLow x =
      482300600441977749659379 / 2000000000000000000000 * c5GapHi +
      1271849512691668216780207 / 4000000000000000000000 * c5GapLo * x +
      682124034354381 / 2500000000000 * c5GapLo * x ^ 2 +
      42392681728717 / 625000000000 * c5GapLo * x ^ 3 + 20904 / 3125 * c5GapLo * x ^ 4 +
      136 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OSt1_hiExact mixedCert5_OSt1_hiLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      482300600441977749659379 / 2000000000000000000000 * c5GapHi +
      1271849512691668216780207 / 4000000000000000000000 * c5GapLo * x +
      682124034354381 / 2500000000000 * c5GapLo * x ^ 2 +
      42392681728717 / 625000000000 * c5GapLo * x ^ 3 + 20904 / 3125 * c5GapLo * x ^ 4 +
      136 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OSt1_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OSt1_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OSt1_hiLow x =
      2662888181338165841902380720321899 / 100000000000000000000000000000000 * (1 - x) ^ 5 +
      82576301940088521753131809684039039 / 400000000000000000000000000000000 * x * (1 - x) ^ 4 +
      66292716566224228711157721280820049 / 100000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3
        +
      212070693487358796965463885839241157 / 200000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      41575810575966421367805314039605277 / 50000000000000000000000000000000 * x ^ 4 * (1 - x) +
      20366861566328703654124667791777731 / 80000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OSt1_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OSt1_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OSt1_hi_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OSt1_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OSt1_hiLow x =
      20366861566328703654124667791777731 / 80000000000000000000000000000000 +
      176565054550486220410674182477601059 / 400000000000000000000000000000000 * (x - 1) +
      14007315857528411608423889 / 50000000000000000000000 * (x - 1) ^ 2 +
      4680853957703566249957929 / 62500000000000000000000 * (x - 1) ^ 3 +
      166227102624003 / 19531250000000 * (x - 1) ^ 4 +
      2404163056029 / 7812500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OSt1_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OSt1_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OSt1_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OSt1_hi_iv0 hx h0
  exact mixedCert5_OSt1_hi_tail h0.le

/-- Odd family `S`, tail of parity `1`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OSt1_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi (-1) ((3 + x) * x) (6 + x)) := by
  rw [mixedCert5_OSt1_hi_eq]
  exact le_trans (mixedCert5_OSt1_hi_low_nonneg hx) (mixedCert5_OSt1_hi_low_le hx)

private def mixedCert5_OEp0_loExact (x : ℝ) : ℝ :=
    ((-4973704941777895572038912233087 / 40000000000000000000000000 : ℝ) +
      1758471678653276352023708171029 / 20000000000000000000000000 * √2) +
    ((-28683050147750316807945307 / 500000000000000000000 : ℝ) + 81399307210484895321455921 /
      2000000000000000000000 * √2) * x +
    ((-53527860578771426311 / 6250000000000000 : ℝ) + 19313918935852982937 / 3125000000000000 * √2)
      * x ^ 2 +
    ((-32367248242893 / 78125000000 : ℝ) + 99790082328679 / 312500000000 * √2) * x ^ 3 +
    (3450633 / 781250 + (-1110211 / 390625 : ℝ) * √2) * x ^ 4 +
    ((-192 / 3125 : ℝ) + 144 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEp0_lo_eq (x : ℝ) :
    (c5OPair 1 (6 + 3 * x + x ^ 2) (3 + x)) = mixedCert5_OEp0_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEp0_loExact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(96 / 3125) * x ^ 5 - (96 / 125) * x ^ 4 -
    (42828219442893 / 156250000000) * x ^ 3 - (2419283112612183 / 625000000000) * x ^ 2 -
    (19826788272646133476805307 / 1000000000000000000000) * x -
    (7248238482611549476805307 / 200000000000000000000)) * hs2

private def mixedCert5_OEp0_loLow (x : ℝ) : ℝ :=
    202610605604784807037470469931857873 / 2000000000000000000000000000000000000 +
    38380363358860399585149633233929277 / 200000000000000000000000000000000 * x +
    55007581221233335842559528069 / 312500000000000000000000000 * x ^ 2 +
    1165549484766471380620923 / 31250000000000000000000 * x ^ 3 +
    7762052334826891 / 19531250000000000 * x ^ 4 + 72792206133 / 19531250000000 * x ^ 5

private theorem mixedCert5_OEp0_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEp0_loLow x ≤ mixedCert5_OEp0_loExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OEp0_loExact x - mixedCert5_OEp0_loLow x =
      1758471678653276352023708171029 / 20000000000000000000000000 * c5GapLo +
      81399307210484895321455921 / 2000000000000000000000 * c5GapLo * x +
      19313918935852982937 / 3125000000000000 * c5GapLo * x ^ 2 +
      99790082328679 / 312500000000 * c5GapLo * x ^ 3 + 1110211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEp0_loExact mixedCert5_OEp0_loLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      1758471678653276352023708171029 / 20000000000000000000000000 * c5GapLo +
      81399307210484895321455921 / 2000000000000000000000 * c5GapLo * x +
      19313918935852982937 / 3125000000000000 * c5GapLo * x ^ 2 +
      99790082328679 / 312500000000 * c5GapLo * x ^ 3 + 1110211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEp0_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEp0_loLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEp0_loLow x =
      202610605604784807037470469931857873 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      76963337323325583977336736937790411873 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      188928916022635718086874101369808965873 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      343558863406040603971623470965987519873 / 200000000000000000000000000000000000 * x ^ 3 * (1 -
        x) ^ 2 +
      548471663007862913195238752926326073873 / 400000000000000000000000000000000000 * x ^ 4 * (1 -
        x) +
      811452219116150591249053854450824627873 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEp0_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEp0_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEp0_lo_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEp0_loLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEp0_loLow x =
      811452219116150591249053854450824627873 / 2000000000000000000000000000000000000 +
      131490278054143839026907550762249277 / 200000000000000000000000000000000 * (x - 1) +
      90730869541352138797187218069 / 312500000000000000000000000 * (x - 1) ^ 2 +
      1216391295007491483020923 / 31250000000000000000000 * (x - 1) ^ 3 +
      8126013365491891 / 19531250000000000 * (x - 1) ^ 4 +
      72792206133 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEp0_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEp0_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEp0_loLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEp0_lo_iv0 hx h0
  exact mixedCert5_OEp0_lo_tail h0.le

/-- Odd family `E`, pairing `k = 0, 2`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OEp0_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5OPair 1 (6 + 3 * x + x ^ 2) (3 + x)) := by
  rw [mixedCert5_OEp0_lo_eq]
  exact le_trans (mixedCert5_OEp0_lo_low_nonneg hx) (mixedCert5_OEp0_lo_low_le hx)

private def mixedCert5_OEp0_midExact (x : ℝ) : ℝ :=
    ((-4973704941777895572038912233087 / 40000000000000000000000000 : ℝ) +
      1758471678653276352023708171029 / 20000000000000000000000000 * √2) +
    ((-29581331772172368973895307 / 500000000000000000000 : ℝ) + 83955379850057146430655921 /
      2000000000000000000000 * √2) * x +
    ((-476634720202120853807 / 50000000000000000 : ℝ) + 171552314242070141269 / 25000000000000000 *
      √2) * x ^ 2 +
    ((-67817098730383 / 125000000000 : ℝ) + 204417656351149 / 500000000000 * √2) * x ^ 3 +
    (2442633 / 781250 + (-774211 / 390625 : ℝ) * √2) * x ^ 4 +
    ((-192 / 3125 : ℝ) + 144 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEp0_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5OPair 1 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) =
      mixedCert5_OEp0_midExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEp0_midExact, c5Psi, c5OPair, bern2Mid, c5Pm, c5Rest]
  linear_combination (-(96 / 3125) * x ^ 5 - (96 / 125) * x ^ 4 -
    (71451152650383 / 250000000000) * x ^ 3 - (1246216575578019 / 312500000000) * x ^ 2 -
    (20119388426821553476805307 / 1000000000000000000000) * x -
    (7248238482611549476805307 / 200000000000000000000)) * hs2

private def mixedCert5_OEp0_midLow (x : ℝ) : ℝ :=
    202610605604784807037470469931857873 / 2000000000000000000000000000000000000 +
    40550972918635760619341221314329277 / 200000000000000000000000000000000 * x +
    429424935603527410394164244753 / 2500000000000000000000000000 * x ^ 2 +
    1782182707815288293266313 / 50000000000000000000000 * x ^ 3 +
    6320840182810891 / 19531250000000000 * x ^ 4 + 72792206133 / 19531250000000 * x ^ 5

private theorem mixedCert5_OEp0_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEp0_midLow x ≤ mixedCert5_OEp0_midExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OEp0_midExact x - mixedCert5_OEp0_midLow x =
      1758471678653276352023708171029 / 20000000000000000000000000 * c5GapLo +
      83955379850057146430655921 / 2000000000000000000000 * c5GapLo * x +
      171552314242070141269 / 25000000000000000 * c5GapLo * x ^ 2 +
      204417656351149 / 500000000000 * c5GapLo * x ^ 3 + 774211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEp0_midExact mixedCert5_OEp0_midLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      1758471678653276352023708171029 / 20000000000000000000000000 * c5GapLo +
      83955379850057146430655921 / 2000000000000000000000 * c5GapLo * x +
      171552314242070141269 / 25000000000000000 * c5GapLo * x ^ 2 +
      204417656351149 / 500000000000 * c5GapLo * x ^ 3 + 774211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEp0_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEp0_midLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEp0_midLow x =
      202610605604784807037470469931857873 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      81304556442876306045719913098590411873 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      196760497128430020115935495307488965873 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      353699163493527080190749469096627519873 / 200000000000000000000000000000000000 * x ^ 3 * (1 -
        x) ^ 2 +
      559378737176372606490907086466006073873 / 400000000000000000000000000000000000 * x ^ 4 * (1 -
        x) +
      821194304544023705484833599415624627873 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEp0_midLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEp0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEp0_mid_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEp0_midLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEp0_midLow x =
      821194304544023705484833599415624627873 / 2000000000000000000000000000000000000 +
      130907783683825549496963256474809277 / 200000000000000000000000000000000 * (x - 1) +
      701699921060069658672111194753 / 2500000000000000000000000000 * (x - 1) ^ 2 +
      1848771591764276617106313 / 50000000000000000000000 * (x - 1) ^ 3 +
      6684801213475891 / 19531250000000000 * (x - 1) ^ 4 +
      72792206133 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEp0_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEp0_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEp0_midLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEp0_mid_iv0 hx h0
  exact mixedCert5_OEp0_mid_tail h0.le

/-- Odd family `E`, pairing `k = 0, 2`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OEp0_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5OPair 1 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) := by
  rw [mixedCert5_OEp0_mid_eq]
  exact le_trans (mixedCert5_OEp0_mid_low_nonneg hx) (mixedCert5_OEp0_mid_low_le hx)

private def mixedCert5_OEp0_hiExact (x : ℝ) : ℝ :=
    ((-4973704941777895572038912233087 / 40000000000000000000000000 : ℝ) +
      1758471678653276352023708171029 / 20000000000000000000000000 * √2) +
    ((-30479613396594421139845307 / 500000000000000000000 : ℝ) + 86511452489629397539855921 /
      2000000000000000000000 * √2) * x +
    ((-254614977887035148563 / 25000000000000000 : ℝ) + 91660538498658209521 / 12500000000000000 *
      √2) * x ^ 2 +
    ((-170075000680343 / 312500000000 : ℝ) + 517483952441029 / 1250000000000 * √2) * x ^ 3 +
    (5660004 / 390625 + (-3733336 / 390625 : ℝ) * √2) * x ^ 4 +
    ((-192 / 3125 : ℝ) + 144 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEp0_hi_eq (x : ℝ) :
    (c5OPair 1 (6 + 8 * x + 2 * x ^ 2) (3 + x)) = mixedCert5_OEp0_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEp0_hiExact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(96 / 3125) * x ^ 5 - (96 / 125) * x ^ 4 -
    (185942885480343 / 625000000000) * x ^ 3 - (2565583189699893 / 625000000000) * x ^ 2 -
    (20411988580996973476805307 / 1000000000000000000000) * x -
    (7248238482611549476805307 / 200000000000000000000)) * hs2

private def mixedCert5_OEp0_hiLow (x : ℝ) : ℝ :=
    202610605604784807037470469931857873 / 2000000000000000000000000000000000000 +
    42721582478411121653532809394729277 / 200000000000000000000000000000000 * x +
    232008773542238367023926132477 / 1250000000000000000000000000 * x ^ 2 +
    5153282112956327943847873 / 125000000000000000000000 * x ^ 3 +
    2376684974240627 / 2441406250000000 * x ^ 4 + 72792206133 / 19531250000000 * x ^ 5

private theorem mixedCert5_OEp0_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEp0_hiLow x ≤ mixedCert5_OEp0_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OEp0_hiExact x - mixedCert5_OEp0_hiLow x =
      1758471678653276352023708171029 / 20000000000000000000000000 * c5GapLo +
      86511452489629397539855921 / 2000000000000000000000 * c5GapLo * x +
      91660538498658209521 / 12500000000000000 * c5GapLo * x ^ 2 +
      517483952441029 / 1250000000000 * c5GapLo * x ^ 3 + 3733336 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEp0_hiExact mixedCert5_OEp0_hiLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      1758471678653276352023708171029 / 20000000000000000000000000 * c5GapLo +
      86511452489629397539855921 / 2000000000000000000000 * c5GapLo * x +
      91660538498658209521 / 12500000000000000 * c5GapLo * x ^ 2 +
      517483952441029 / 1250000000000 * c5GapLo * x ^ 3 + 3733336 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEp0_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEp0_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEp0_hiLow x =
      202610605604784807037470469931857873 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      85645775562427028114103089259390411873 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      208210344286007410144996889245168965873 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      376141568157076055609875467227267519873 / 200000000000000000000000000000000000 * x ^ 3 * (1 -
        x) ^ 2 +
      598074094622542673546575420005686073873 / 400000000000000000000000000000000000 * x ^ 4 * (1 -
        x) +
      883039421117404576520613344380424627873 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEp0_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEp0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEp0_hi_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEp0_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEp0_hiLow x =
      883039421117404576520613344380424627873 / 2000000000000000000000000000000000000 +
      142482663247430951487018962187369277 / 200000000000000000000000000000000 * (x - 1) +
      393955000183720531483362322477 / 1250000000000000000000000000 * (x - 1) ^ 2 +
      5644685896873320353447873 / 125000000000000000000000 * (x - 1) ^ 3 +
      302772512884219 / 305175781250000 * (x - 1) ^ 4 +
      72792206133 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEp0_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEp0_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEp0_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEp0_hi_iv0 hx h0
  exact mixedCert5_OEp0_hi_tail h0.le

/-- Odd family `E`, pairing `k = 0, 2`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OEp0_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5OPair 1 (6 + 8 * x + 2 * x ^ 2) (3 + x)) := by
  rw [mixedCert5_OEp0_hi_eq]
  exact le_trans (mixedCert5_OEp0_hi_low_nonneg hx) (mixedCert5_OEp0_hi_low_le hx)

private def mixedCert5_OEt0_loExact (x : ℝ) : ℝ :=
    ((-238307088990540318919643270343 / 80000000000000000000000000 : ℝ) + 2416079494203849825601769
      / 800000000000000000000 * √2) +
    ((-182192024307459653 / 200000000000000 : ℝ) + 6491889362545209825601769 /
      4000000000000000000000 * √2) * x +
    (53214311692540347 / 2000000000000000 + 153482870062801 / 500000000000 * √2) * x ^ 2 +
    (1839112 / 78125 + 52227623354267 / 2500000000000 * √2) * x ^ 3 +
    (459778 / 390625 + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEt0_lo_eq (x : ℝ) :
    (c5Psi 1 (6) (5 + x)) = mixedCert5_OEt0_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEt0_loExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OEt0_loLow (x : ℝ) : ℝ :=
    103378149856173103963634826303383253 / 80000000000000000000000000000000 +
    553707749576777657764340416646383253 / 400000000000000000000000000000000 * x +
    23036113435742071458039837 / 50000000000000000000000 * x ^ 2 +
    13271259727795654261013279 / 250000000000000000000000 * x ^ 3 +
    1980533356237 / 1562500000000 * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OEt0_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEt0_loLow x ≤ mixedCert5_OEt0_loExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEt0_loExact x - mixedCert5_OEt0_loLow x =
      2416079494203849825601769 / 800000000000000000000 * c5GapLo +
      6491889362545209825601769 / 4000000000000000000000 * c5GapLo * x +
      153482870062801 / 500000000000 * c5GapLo * x ^ 2 +
      52227623354267 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEt0_loExact mixedCert5_OEt0_loLow c5GapLo
    ring
  have hrem : 0 ≤
      2416079494203849825601769 / 800000000000000000000 * c5GapLo +
      6491889362545209825601769 / 4000000000000000000000 * c5GapLo * x +
      153482870062801 / 500000000000 * c5GapLo * x ^ 2 +
      52227623354267 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEt0_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEt0_loLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEt0_loLow x =
      103378149856173103963634826303383253 / 80000000000000000000000000000000 * (1 - x) ^ 5 +
      1569080747990552628427605537115482289 / 200000000000000000000000000000000 * x * (1 - x) ^ 4 +
      3784013699300851200451710838877347831 / 200000000000000000000000000000000 * x ^ 2 * (1 - x) ^
        3 +
      1133156841036450488322295143680932771 / 50000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      5395126514837390710776430904970114337 / 400000000000000000000000000000000 * x ^ 4 * (1 - x) +
      638314943300968667472227245281649759 / 200000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEt0_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEt0_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEt0_lo_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEt0_loLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEt0_loLow x =
      638314943300968667472227245281649759 / 200000000000000000000000000000000 +
      988022918172295963945841547846383253 / 400000000000000000000000000000000 * (x - 1) +
      78452354675442004036619511 / 125000000000000000000000 * (x - 1) ^ 2 +
      14547852042586502261013279 / 250000000000000000000000 * (x - 1) ^ 3 +
      5022044068711 / 3906250000000 * (x - 1) ^ 4 +
      141421356237 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEt0_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEt0_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEt0_loLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEt0_lo_iv0 hx h0
  exact mixedCert5_OEt0_lo_tail h0.le

/-- Odd family `E`, tail of parity `0`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OEt0_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi 1 (6) (5 + x)) := by
  rw [mixedCert5_OEt0_lo_eq]
  exact le_trans (mixedCert5_OEt0_lo_low_nonneg hx) (mixedCert5_OEt0_lo_low_le hx)

private def mixedCert5_OEt0_midExact (x : ℝ) : ℝ :=
    ((-238307088990540318919643270343 / 80000000000000000000000000 : ℝ) + 2416079494203849825601769
      / 800000000000000000000 * √2) +
    ((-25603634461750821807 / 25000000000000000 : ℝ) + 6647942778105433825601769 /
      4000000000000000000000 * √2) * x +
    ((-795754479836418479 / 12500000000000000 : ℝ) + 405652186720159 / 1250000000000 * √2) * x ^ 2 +
    (144587 / 78125 + 14276073147631 / 625000000000 * √2) * x ^ 3 +
    ((-290819 / 781250 : ℝ) + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEt0_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5Psi 1 C (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) = mixedCert5_OEt0_midExact x
      := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEt0_midExact, c5Psi, bern2Mid, c5Pm, c5Rest]
  ring

private def mixedCert5_OEt0_midLow (x : ℝ) : ℝ :=
    103378149856173103963634826303383253 / 80000000000000000000000000000000 +
    530502932477626852083857504646383253 / 400000000000000000000000000000000 * x +
    49410337608105461778281683 / 125000000000000000000000 * x ^ 2 +
    2134611226276593543624547 / 62500000000000000000000 * x ^ 3 +
    (-440216643763 / 1562500000000 : ℝ) * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OEt0_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEt0_midLow x ≤ mixedCert5_OEt0_midExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEt0_midExact x - mixedCert5_OEt0_midLow x =
      2416079494203849825601769 / 800000000000000000000 * c5GapLo +
      6647942778105433825601769 / 4000000000000000000000 * c5GapLo * x +
      405652186720159 / 1250000000000 * c5GapLo * x ^ 2 +
      14276073147631 / 625000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEt0_midExact mixedCert5_OEt0_midLow c5GapLo
    ring
  have hrem : 0 ≤
      2416079494203849825601769 / 800000000000000000000 * c5GapLo +
      6647942778105433825601769 / 4000000000000000000000 * c5GapLo * x +
      405652186720159 / 1250000000000 * c5GapLo * x ^ 2 +
      14276073147631 / 625000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEt0_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 16) : 0 ≤ mixedCert5_OEt0_midLow x := by
  have hz : 0 ≤ 16 - x := by linarith
  have key : 1048576 * mixedCert5_OEt0_midLow x =
      103378149856173103963634826303383253 / 80000000000000000000000000000000 * (16 - x) ^ 5 +
      11072500666046357232432590731926713373 / 400000000000000000000000000000000 * x * (16 - x) ^ 4
        +
      39799021869968384010158488163068845421 / 200000000000000000000000000000000 * x ^ 2 * (16 - x)
        ^ 3 +
      116742793623222974827264225389410977469 / 200000000000000000000000000000000 * x ^ 3 * (16 - x)
        ^ 2 +
      262496982471655792770745464849353109517 / 400000000000000000000000000000000 * x ^ 4 * (16 - x)
        +
      99572329298365820986799573796259048313 / 400000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEt0_midLow
    ring
  have hprod : 0 ≤ 1048576 * mixedCert5_OEt0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEt0_mid_tail {x : ℝ} (hS : 16 ≤ x) : 0 ≤ mixedCert5_OEt0_midLow x := by
  have hy : 0 ≤ x - 16 := by linarith
  have key : mixedCert5_OEt0_midLow x =
      99572329298365820986799573796259048313 / 400000000000000000000000000000000 +
      14710291501260832010203275258246383253 / 400000000000000000000000000000000 * (x - 16) +
      43755114829951413193247639 / 25000000000000000000000 * (x - 16) ^ 2 +
      1586918493390065543624547 / 62500000000000000000000 * (x - 16) ^ 3 +
      61658480977 / 7812500000000 * (x - 16) ^ 4 +
      141421356237 / 39062500000000 * (x - 16) ^ 5 := by
    unfold mixedCert5_OEt0_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEt0_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEt0_midLow x := by
  rcases le_or_gt x (16) with h0 | h0
  · exact mixedCert5_OEt0_mid_iv0 hx h0
  exact mixedCert5_OEt0_mid_tail h0.le

/-- Odd family `E`, tail of parity `0`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OEt0_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5Psi 1 C (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) := by
  rw [mixedCert5_OEt0_mid_eq]
  exact le_trans (mixedCert5_OEt0_mid_low_nonneg hx) (mixedCert5_OEt0_mid_low_le hx)

private def mixedCert5_OEt0_hiExact (x : ℝ) : ℝ :=
    ((-238307088990540318919643270343 / 80000000000000000000000000 : ℝ) + 2416079494203849825601769
      / 800000000000000000000 * √2) +
    ((-28433265885069186989 / 25000000000000000 : ℝ) + 6803996193665657825601769 /
      4000000000000000000000 * √2) * x +
    ((-5446921631004856507 / 50000000000000000 : ℝ) + 855194396566631 / 2500000000000 * √2) * x ^ 2
      +
    (207462 / 78125 + 61980961826781 / 2500000000000 * √2) * x ^ 3 +
    (347778 / 390625 + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEt0_hi_eq (x : ℝ) :
    (c5Psi 1 (6 + 8 * x + 2 * x ^ 2) (5 + x)) = mixedCert5_OEt0_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEt0_hiExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OEt0_hiLow (x : ℝ) : ℝ :=
    103378149856173103963634826303383253 / 80000000000000000000000000000000 +
    507298115378476046403374592646383253 / 400000000000000000000000000000000 * x +
    93708143253711489822927547 / 250000000000000000000000 * x ^ 2 +
    9429310082417094087983097 / 250000000000000000000000 * x ^ 3 +
    1532533356237 / 1562500000000 * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OEt0_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEt0_hiLow x ≤ mixedCert5_OEt0_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEt0_hiExact x - mixedCert5_OEt0_hiLow x =
      2416079494203849825601769 / 800000000000000000000 * c5GapLo +
      6803996193665657825601769 / 4000000000000000000000 * c5GapLo * x +
      855194396566631 / 2500000000000 * c5GapLo * x ^ 2 +
      61980961826781 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEt0_hiExact mixedCert5_OEt0_hiLow c5GapLo
    ring
  have hrem : 0 ≤
      2416079494203849825601769 / 800000000000000000000 * c5GapLo +
      6803996193665657825601769 / 4000000000000000000000 * c5GapLo * x +
      855194396566631 / 2500000000000 * c5GapLo * x ^ 2 +
      61980961826781 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEt0_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEt0_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEt0_hiLow x =
      103378149856173103963634826303383253 / 80000000000000000000000000000000 * (1 - x) ^ 5 +
      1545875930891401822747122625115482289 / 200000000000000000000000000000000 * x * (1 - x) ^ 4 +
      3674016491764248883755961880477347831 / 200000000000000000000000000000000 * x ^ 2 * (1 - x) ^
        3 +
      1084697771103649247286601756480932771 / 50000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      5094011416338978308935967164170114337 / 400000000000000000000000000000000 * x ^ 4 * (1 - x) +
      594801283345515919679502877281649759 / 200000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEt0_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEt0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEt0_hi_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEt0_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEt0_hiLow x =
      594801283345515919679502877281649759 / 200000000000000000000000000000000 +
      854001417116180887859061608646383253 / 400000000000000000000000000000000 * (x - 1) +
      61738178244874730043438419 / 125000000000000000000000 * (x - 1) ^ 2 +
      10419182397207942087983097 / 250000000000000000000000 * (x - 1) ^ 3 +
      3902044068711 / 3906250000000 * (x - 1) ^ 4 +
      141421356237 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEt0_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEt0_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEt0_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEt0_hi_iv0 hx h0
  exact mixedCert5_OEt0_hi_tail h0.le

/-- Odd family `E`, tail of parity `0`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OEt0_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi 1 (6 + 8 * x + 2 * x ^ 2) (5 + x)) := by
  rw [mixedCert5_OEt0_hi_eq]
  exact le_trans (mixedCert5_OEt0_hi_low_nonneg hx) (mixedCert5_OEt0_hi_low_le hx)

private def mixedCert5_OEp1_loExact (x : ℝ) : ℝ :=
    ((-486732459146370618863945904233 / 40000000000000000000000000 : ℝ) +
      172365997243771507724325651411 / 20000000000000000000000000 * √2) +
    ((-11155803689249641991880621 / 500000000000000000000 : ℝ) + 31511789168427932673741863 /
      2000000000000000000000 * √2) * x +
    ((-74903929054718567717 / 6250000000000000 : ℝ) + 26483493675215766739 / 3125000000000000 * √2)
      * x ^ 2 +
    ((-198808727526151 / 78125000000 : ℝ) + 564705562918453 / 312500000000 * √2) * x ^ 3 +
    ((-32082039 / 156250 : ℝ) + 11563613 / 78125 * √2) * x ^ 4 +
    ((-3264 / 625 : ℝ) + 2448 / 625 * √2) * x ^ 5

private theorem mixedCert5_OEp1_lo_eq (x : ℝ) :
    (c5OPair (-1) (6 + 3 * x + x ^ 2) (4 + x)) = mixedCert5_OEp1_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEp1_loExact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(1632 / 625) * x ^ 5 - (250848 / 3125) * x ^ 4 -
    (126976445186151 / 156250000000) * x ^ 3 - (2174157703063143 / 625000000000) * x ^ 2 -
    (6118013338437382250340621 / 1000000000000000000000) * x -
    (1640921399761199551021863 / 500000000000000000000)) * hs2

private def mixedCert5_OEp1_loLow (x : ℝ) : ℝ :=
    39610142038639580115159927142112700407 / 2000000000000000000000000000000000000 +
    (-5881514046372136837548496896950469 / 200000000000000000000000000000000 : ℝ) * x +
    135140707096939985214801143 / 312500000000000000000000000 * x ^ 2 +
    337935572045759093941361 / 31250000000000000000000 * x ^ 3 +
    31239883459804281 / 7812500000000000 * x ^ 4 + 1237467504261 / 3906250000000 * x ^ 5

private theorem mixedCert5_OEp1_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEp1_loLow x ≤ mixedCert5_OEp1_loExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEp1_loExact x - mixedCert5_OEp1_loLow x =
      172365997243771507724325651411 / 20000000000000000000000000 * c5GapLo +
      31511789168427932673741863 / 2000000000000000000000 * c5GapLo * x +
      26483493675215766739 / 3125000000000000 * c5GapLo * x ^ 2 +
      564705562918453 / 312500000000 * c5GapLo * x ^ 3 + 11563613 / 78125 * c5GapLo * x ^ 4 +
      2448 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEp1_loExact mixedCert5_OEp1_loLow c5GapLo
    ring
  have hrem : 0 ≤
      172365997243771507724325651411 / 20000000000000000000000000 * c5GapLo +
      31511789168427932673741863 / 2000000000000000000000 * c5GapLo * x +
      26483493675215766739 / 3125000000000000 * c5GapLo * x ^ 2 +
      564705562918453 / 312500000000 * c5GapLo * x ^ 3 + 11563613 / 78125 * c5GapLo * x ^ 4 +
      2448 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEp1_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEp1_loLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEp1_loLow x =
      39610142038639580115159927142112700407 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      27847113945895306440062933348211762407 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      16170575905693074355503412285830824407 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      6743315579125742062706074354969886407 / 200000000000000000000000000000000000 * x ^ 3 * (1 - x)
        ^ 2 +
      3327602660428146950095629955628948407 / 400000000000000000000000000000000000 * x ^ 4 * (1 - x)
        +
      11918772239158737593296789487808010407 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEp1_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEp1_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEp1_lo_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEp1_loLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEp1_loLow x =
      11918772239158737593296789487808010407 / 2000000000000000000000000000000000000 +
      4295584789365295321600579766089531 / 200000000000000000000000000000000 * (x - 1) +
      18760753902231540243455631143 / 312500000000000000000000000 * (x - 1) ^ 2 +
      936771107743507589941361 / 31250000000000000000000 * (x - 1) ^ 3 +
      43614558502414281 / 7812500000000000 * (x - 1) ^ 4 +
      1237467504261 / 3906250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEp1_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEp1_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEp1_loLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEp1_lo_iv0 hx h0
  exact mixedCert5_OEp1_lo_tail h0.le

/-- Odd family `E`, pairing `k = 1, 3`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OEp1_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5OPair (-1) (6 + 3 * x + x ^ 2) (4 + x)) := by
  rw [mixedCert5_OEp1_lo_eq]
  exact le_trans (mixedCert5_OEp1_lo_low_nonneg hx) (mixedCert5_OEp1_lo_low_le hx)

private def mixedCert5_OEp1_midExact (x : ℝ) : ℝ :=
    ((-486732459146370618863945904233 / 40000000000000000000000000 : ℝ) +
      172365997243771507724325651411 / 20000000000000000000000000 * √2) +
    ((-15882589677309828516130621 / 500000000000000000000 : ℝ) + 44879575921728970071741863 /
      2000000000000000000000 * √2) * x +
    ((-861746600115384672221 / 50000000000000000 : ℝ) + 304613325886640877407 / 25000000000000000 *
      √2) * x ^ 2 +
    ((-2141011957200289 / 625000000000 : ℝ) + 6079796074580867 / 2500000000000 * √2) * x ^ 3 +
    ((-1922185743 / 7812500 : ℝ) + 692416081 / 3906250 * √2) * x ^ 4 +
    ((-15648 / 3125 : ℝ) + 11736 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEp1_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5OPair (-1) C (4 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) =
      mixedCert5_OEp1_midExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEp1_midExact, c5Psi, c5OPair, bern2Mid, c5Pm, c5Rest]
  linear_combination (-(7824 / 3125) * x ^ 5 - (302412 / 3125) * x ^ 4 -
    (1354234044860289 / 1250000000000) * x ^ 3 - (6103850723208177 / 1250000000000) * x ^ 2 -
    (8501464939343326250340621 / 1000000000000000000000) * x -
    (1640921399761199551021863 / 500000000000000000000)) * hs2

private def mixedCert5_OEp1_midLow (x : ℝ) : ℝ :=
    39610142038639580115159927142112700407 / 2000000000000000000000000000000000000 +
    (-6105376731611100973330945570950469 / 200000000000000000000000000000000 : ℝ) * x +
    (-8500331017220207988408162541 / 2500000000000000000000000000 : ℝ) * x ^ 2 +
    3408223631499412471317479 / 250000000000000000000000 * x ^ 3 +
    1813134105328447197 / 390625000000000000 * x ^ 4 + 11865129599679 / 39062500000000 * x ^ 5

private theorem mixedCert5_OEp1_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEp1_midLow x ≤ mixedCert5_OEp1_midExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEp1_midExact x - mixedCert5_OEp1_midLow x =
      172365997243771507724325651411 / 20000000000000000000000000 * c5GapLo +
      44879575921728970071741863 / 2000000000000000000000 * c5GapLo * x +
      304613325886640877407 / 25000000000000000 * c5GapLo * x ^ 2 +
      6079796074580867 / 2500000000000 * c5GapLo * x ^ 3 + 692416081 / 3906250 * c5GapLo * x ^ 4 +
      11736 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEp1_midExact mixedCert5_OEp1_midLow c5GapLo
    ring
  have hrem : 0 ≤
      172365997243771507724325651411 / 20000000000000000000000000 * c5GapLo +
      44879575921728970071741863 / 2000000000000000000000 * c5GapLo * x +
      304613325886640877407 / 25000000000000000 * c5GapLo * x ^ 2 +
      6079796074580867 / 2500000000000 * c5GapLo * x ^ 3 + 692416081 / 3906250 * c5GapLo * x ^ 4 +
      11736 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEp1_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1 / 2) : 0 ≤ mixedCert5_OEp1_midLow x := by
  have hz : 0 ≤ 1 / 2 - x := by linarith
  have key : 1 / 32 * mixedCert5_OEp1_midLow x =
      39610142038639580115159927142112700407 / 2000000000000000000000000000000000000 * (1 / 2 - x) ^
        5 +
      33504765307028479141828981571162231407 / 400000000000000000000000000000000000 * x * (1 / 2 -
        x) ^ 4 +
      27229381955072974008729872749391762407 / 200000000000000000000000000000000000 * x ^ 2 * (1 / 2
        - x) ^ 3 +
      21124814345923005962994348576801293407 / 200000000000000000000000000000000000 * x ^ 3 * (1 / 2
        - x) ^ 2 +
      15647925425469536872362156953390824407 / 400000000000000000000000000000000000 * x ^ 4 * (1 / 2
        - x) +
      11390602929704035625181045779160355407 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEp1_midLow
    ring
  have hprod : 0 ≤ 1 / 32 * mixedCert5_OEp1_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEp1_mid_iv1 {x : ℝ} (hl : 1 / 2 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEp1_midLow x := by
  have hy : 0 ≤ x - 1 / 2 := by linarith
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 / 32 * mixedCert5_OEp1_midLow x =
      11390602929704035625181045779160355407 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      7133280433938534377999934604929886407 / 400000000000000000000000000000000000 * (x - 1 / 2) *
        (1 - x) ^ 4 +
      4095524362861000974269903879879417407 / 200000000000000000000000000000000000 * (x - 1 / 2) ^ 2
        * (1 - x) ^ 3 +
      2869222452462904302338701504008948407 / 200000000000000000000000000000000000 * (x - 1 / 2) ^ 3
        * (1 - x) ^ 2 +
      4181287228836220271162075377318479407 / 400000000000000000000000000000000000 * (x - 1 / 2) ^ 4
        * (1 - x) +
      8912640215532918210303773399808010407 / 2000000000000000000000000000000000000 * (x - 1 / 2) ^
        5 := by
    unfold mixedCert5_OEp1_midLow
    ring
  have hprod : 0 ≤ 1 / 32 * mixedCert5_OEp1_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEp1_mid_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEp1_midLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEp1_midLow x =
      8912640215532918210303773399808010407 / 2000000000000000000000000000000000000 +
      4731352986696697939141698022489531 / 200000000000000000000000000000000 * (x - 1) +
      170964410516169098515916207459 / 2500000000000000000000000000 * (x - 1) ^ 2 +
      8809215235519693295637479 / 250000000000000000000000 * (x - 1) ^ 3 +
      2406390585312397197 / 390625000000000000 * (x - 1) ^ 4 +
      11865129599679 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEp1_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEp1_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEp1_midLow x := by
  rcases le_or_gt x (1 / 2) with h0 | h0
  · exact mixedCert5_OEp1_mid_iv0 hx h0
  rcases le_or_gt x (1) with h1 | h1
  · exact mixedCert5_OEp1_mid_iv1 h0.le h1
  exact mixedCert5_OEp1_mid_tail h1.le

/-- Odd family `E`, pairing `k = 1, 3`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OEp1_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5OPair (-1) C (4 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) := by
  rw [mixedCert5_OEp1_mid_eq]
  exact le_trans (mixedCert5_OEp1_mid_low_nonneg hx) (mixedCert5_OEp1_mid_low_le hx)

private def mixedCert5_OEp1_hiExact (x : ℝ) : ℝ :=
    ((-486732459146370618863945904233 / 40000000000000000000000000 : ℝ) +
      172365997243771507724325651411 / 20000000000000000000000000 * √2) +
    ((-20609375665370015040380621 / 500000000000000000000 : ℝ) + 58247362675030007469741863 /
      2000000000000000000000 * √2) * x +
    ((-531369174236510401353 / 25000000000000000 : ℝ) + 187876447965777810451 / 12500000000000000 *
      √2) * x ^ 2 +
    ((-231805699759137 / 62500000000 : ℝ) + 658007538821411 / 250000000000 * √2) * x ^ 3 +
    ((-6105392661 / 31250000 : ℝ) + 2192360887 / 15625000 * √2) * x ^ 4 +
    ((-72 / 125 : ℝ) + 54 / 125 * √2) * x ^ 5

private theorem mixedCert5_OEp1_hi_eq (x : ℝ) :
    (c5OPair (-1) (6 + 8 * x + 2 * x ^ 2) (4 + x)) = mixedCert5_OEp1_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEp1_hiExact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(36 / 125) * x ^ 5 - (248568 / 3125) * x ^ 4 -
    (146866452823137 / 125000000000) * x ^ 3 - (1866026510072517 / 312500000000) * x ^ 2 -
    (10884916540249270250340621 / 1000000000000000000000) * x -
    (1640921399761199551021863 / 500000000000000000000)) * hs2

private def mixedCert5_OEp1_hiLow (x : ℝ) : ℝ :=
    39610142038639580115159927142112700407 / 2000000000000000000000000000000000000 +
    (-6329239416850065109113394244950469 / 200000000000000000000000000000000 : ℝ) * x +
    1283364484937648930732632887 / 1250000000000000000000000000 * x ^ 2 +
    334038650639572153990407 / 25000000000000000000000 * x ^ 3 +
    4777016950492302219 / 1562500000000000000 * x ^ 4 + 218376618399 / 6250000000000 * x ^ 5

private theorem mixedCert5_OEp1_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEp1_hiLow x ≤ mixedCert5_OEp1_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEp1_hiExact x - mixedCert5_OEp1_hiLow x =
      172365997243771507724325651411 / 20000000000000000000000000 * c5GapLo +
      58247362675030007469741863 / 2000000000000000000000 * c5GapLo * x +
      187876447965777810451 / 12500000000000000 * c5GapLo * x ^ 2 +
      658007538821411 / 250000000000 * c5GapLo * x ^ 3 + 2192360887 / 15625000 * c5GapLo * x ^ 4 +
      54 / 125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEp1_hiExact mixedCert5_OEp1_hiLow c5GapLo
    ring
  have hrem : 0 ≤
      172365997243771507724325651411 / 20000000000000000000000000 * c5GapLo +
      58247362675030007469741863 / 2000000000000000000000 * c5GapLo * x +
      187876447965777810451 / 12500000000000000 * c5GapLo * x ^ 2 +
      658007538821411 / 250000000000 * c5GapLo * x ^ 3 + 2192360887 / 15625000 * c5GapLo * x ^ 4 +
      54 / 125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEp1_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEp1_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEp1_hiLow x =
      39610142038639580115159927142112700407 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      26951663204939449896933138652211762407 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      14498522688829343507623571424230824407 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      4923029695425838179154481458169886407 / 200000000000000000000000000000000000 * x ^ 3 * (1 - x)
        ^ 2 +
      2120409769171540511513124754028948407 / 400000000000000000000000000000000000 * x ^ 4 * (1 - x)
        +
      11278685311722766472750757311808010407 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEp1_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEp1_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEp1_hi_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEp1_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEp1_hiLow x =
      11278685311722766472750757311808010407 / 2000000000000000000000000000000000000 +
      4579137771275612980618816278889531 / 200000000000000000000000000000000 * (x - 1) +
      74755596680034522680493682887 / 1250000000000000000000000000 * (x - 1) ^ 2 +
      648502800207039496006407 / 25000000000000000000000 * (x - 1) ^ 3 +
      5049987723491052219 / 1562500000000000000 * (x - 1) ^ 4 +
      218376618399 / 6250000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEp1_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEp1_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEp1_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEp1_hi_iv0 hx h0
  exact mixedCert5_OEp1_hi_tail h0.le

/-- Odd family `E`, pairing `k = 1, 3`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OEp1_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5OPair (-1) (6 + 8 * x + 2 * x ^ 2) (4 + x)) := by
  rw [mixedCert5_OEp1_hi_eq]
  exact le_trans (mixedCert5_OEp1_hi_low_nonneg hx) (mixedCert5_OEp1_hi_low_le hx)

private def mixedCert5_OEt1_loExact (x : ℝ) : ℝ :=
    ((-26279753343617480276938647137 / 80000000000000000000000000 : ℝ) + 546973799920399850340621 /
      2000000000000000000000 * √2) +
    ((-3218053526245993461 / 12500000000000000 : ℝ) + 1085957139116749816780207 /
      4000000000000000000000 * √2) * x +
    ((-3246277763148664487 / 50000000000000000 : ℝ) + 135223492120569 / 1250000000000 * √2) * x ^ 2
      +
    ((-56603991 / 7812500 : ℝ) + 50928832457841 / 2500000000000 * √2) * x ^ 3 +
    ((-18867997 / 62500000 : ℝ) + 1122 / 625 * √2) * x ^ 4 + (0 + 187 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEt1_lo_eq (x : ℝ) :
    (c5Psi (-1) (6) (6 + x)) = mixedCert5_OEt1_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEt1_loExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OEt1_loLow (x : ℝ) : ℝ :=
    11654393251804728786155830390303177 / 200000000000000000000000000000000 +
    50599818589271452620478134477601059 / 400000000000000000000000000000000 * x +
    11007795242922489886638853 / 125000000000000000000000 * x ^ 2 +
    5391096845754820344904317 / 250000000000000000000000 * x ^ 3 +
    69903382348957 / 31250000000000 * x ^ 4 + 26445793616319 / 312500000000000 * x ^ 5

private theorem mixedCert5_OEt1_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEt1_loLow x ≤ mixedCert5_OEt1_loExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEt1_loExact x - mixedCert5_OEt1_loLow x =
      546973799920399850340621 / 2000000000000000000000 * c5GapLo +
      1085957139116749816780207 / 4000000000000000000000 * c5GapLo * x +
      135223492120569 / 1250000000000 * c5GapLo * x ^ 2 +
      50928832457841 / 2500000000000 * c5GapLo * x ^ 3 + 1122 / 625 * c5GapLo * x ^ 4 +
      187 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEt1_loExact mixedCert5_OEt1_loLow c5GapLo
    ring
  have hrem : 0 ≤
      546973799920399850340621 / 2000000000000000000000 * c5GapLo +
      1085957139116749816780207 / 4000000000000000000000 * c5GapLo * x +
      135223492120569 / 1250000000000 * c5GapLo * x ^ 2 +
      50928832457841 / 2500000000000 * c5GapLo * x ^ 3 + 1122 / 625 * c5GapLo * x ^ 4 +
      187 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEt1_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEt1_loLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEt1_loLow x =
      11654393251804728786155830390303177 / 200000000000000000000000000000000 * (1 - x) ^ 5 +
      167143751107318740482036438380632829 / 400000000000000000000000000000000 * x * (1 - x) ^ 4 +
      7354876315164568028785523051819809 / 6250000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      325493682928493453454782655335834947 / 200000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      221382157203835537979448822506718003 / 200000000000000000000000000000000 * x ^ 4 * (1 - x) +
      118687918733336128301881032058207413 / 400000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEt1_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEt1_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEt1_lo_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEt1_loLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEt1_loLow x =
      118687918733336128301881032058207413 / 400000000000000000000000000000000 +
      150675279259009565550507515277601059 / 400000000000000000000000000000000 * (x - 1) +
      41755809724789928807990657 / 250000000000000000000000 * (x - 1) ^ 2 +
      7839571429851996344904317 / 250000000000000000000000 * (x - 1) ^ 3 +
      166252558314233 / 62500000000000 * (x - 1) ^ 4 +
      26445793616319 / 312500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEt1_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEt1_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEt1_loLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEt1_lo_iv0 hx h0
  exact mixedCert5_OEt1_lo_tail h0.le

/-- Odd family `E`, tail of parity `1`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OEt1_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi (-1) (6) (6 + x)) := by
  rw [mixedCert5_OEt1_lo_eq]
  exact le_trans (mixedCert5_OEt1_lo_low_nonneg hx) (mixedCert5_OEt1_lo_low_le hx)

private def mixedCert5_OEt1_midExact (x : ℝ) : ℝ :=
    ((-26279753343617480276938647137 / 80000000000000000000000000 : ℝ) + 546973799920399850340621 /
      2000000000000000000000 * √2) +
    ((-4310369233294377313 / 6250000000000000 : ℝ) + 2357131326266586616780207 /
      4000000000000000000000 * √2) * x +
    ((-4271212739872856413 / 12500000000000000 : ℝ) + 52597420550713 / 156250000000 * √2) * x ^ 2 +
    ((-495973171 / 7812500 : ℝ) + 51017681728717 / 625000000000 * √2) * x ^ 3 +
    ((-238552587 / 62500000 : ℝ) + 28534 / 3125 * √2) * x ^ 4 + (0 + 1229 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OEt1_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5Psi (-1) C (6 + x)) (6) (6 + 8 * x + 2 * x ^ 2) = mixedCert5_OEt1_midExact
      x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEt1_midExact, c5Psi, bern2Mid, c5Pm, c5Rest]
  ring

private def mixedCert5_OEt1_midLow (x : ℝ) : ℝ :=
    11654393251804728786155830390303177 / 200000000000000000000000000000000 +
    57485078058499073129690256077601059 / 400000000000000000000000000000000 * x +
    2099382624008617381096981 / 15625000000000000000000 * x ^ 2 +
    3247204374142772849957929 / 62500000000000000000000 * x ^ 3 +
    1421277021933279 / 156250000000000 * x ^ 4 + 173806846815273 / 312500000000000 * x ^ 5

private theorem mixedCert5_OEt1_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEt1_midLow x ≤ mixedCert5_OEt1_midExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEt1_midExact x - mixedCert5_OEt1_midLow x =
      546973799920399850340621 / 2000000000000000000000 * c5GapLo +
      2357131326266586616780207 / 4000000000000000000000 * c5GapLo * x +
      52597420550713 / 156250000000 * c5GapLo * x ^ 2 +
      51017681728717 / 625000000000 * c5GapLo * x ^ 3 + 28534 / 3125 * c5GapLo * x ^ 4 +
      1229 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEt1_midExact mixedCert5_OEt1_midLow c5GapLo
    ring
  have hrem : 0 ≤
      546973799920399850340621 / 2000000000000000000000 * c5GapLo +
      2357131326266586616780207 / 4000000000000000000000 * c5GapLo * x +
      52597420550713 / 156250000000 * c5GapLo * x ^ 2 +
      51017681728717 / 625000000000 * c5GapLo * x ^ 3 + 28534 / 3125 * c5GapLo * x ^ 4 +
      1229 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEt1_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEt1_midLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEt1_midLow x =
      11654393251804728786155830390303177 / 200000000000000000000000000000000 * (1 - x) ^ 5 +
      174029010576546360991248559980632829 / 400000000000000000000000000000000 * x * (1 - x) ^ 4 +
      8074568319448616768718130401819809 / 6250000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      380006513452732287804618515335834947 / 200000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      276459757720541040984014480106718003 / 200000000000000000000000000000000 * x ^ 4 * (1 - x) +
      159181109671315625577815376058207413 / 400000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEt1_midLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEt1_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEt1_mid_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEt1_midLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEt1_midLow x =
      159181109671315625577815376058207413 / 400000000000000000000000000000000 +
      242986032915496045921047920077601059 / 400000000000000000000000000000000 * (x - 1) +
      21897822164733203674261711 / 62500000000000000000000 * (x - 1) ^ 2 +
      5868861302866565249957929 / 62500000000000000000000 * (x - 1) ^ 3 +
      3711588277942923 / 312500000000000 * (x - 1) ^ 4 +
      173806846815273 / 312500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEt1_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEt1_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEt1_midLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEt1_mid_iv0 hx h0
  exact mixedCert5_OEt1_mid_tail h0.le

/-- Odd family `E`, tail of parity `1`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OEt1_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5Psi (-1) C (6 + x)) (6) (6 + 8 * x + 2 * x ^ 2) := by
  rw [mixedCert5_OEt1_mid_eq]
  exact le_trans (mixedCert5_OEt1_mid_low_nonneg hx) (mixedCert5_OEt1_mid_low_le hx)

private def mixedCert5_OEt1_hiExact (x : ℝ) : ℝ :=
    ((-26279753343617480276938647137 / 80000000000000000000000000 : ℝ) + 546973799920399850340621 /
      2000000000000000000000 * √2) +
    ((-14023423406931515791 / 12500000000000000 : ℝ) + 3628305513416423416780207 /
      4000000000000000000000 * √2) * x +
    ((-26670834741434186817 / 50000000000000000 : ℝ) + 622008836690839 / 1250000000000 * √2) * x ^ 2
      +
    ((-603108803 / 7812500 : ℝ) + 48955484274379 / 500000000000 * √2) * x ^ 3 +
    ((-126003629 / 62500000 : ℝ) + 20714 / 3125 * √2) * x ^ 4 + (0 + 3 / 125 * √2) * x ^ 5

private theorem mixedCert5_OEt1_hi_eq (x : ℝ) :
    (c5Psi (-1) (6 + 8 * x + 2 * x ^ 2) (6 + x)) = mixedCert5_OEt1_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OEt1_hiExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OEt1_hiLow (x : ℝ) : ℝ :=
    11654393251804728786155830390303177 / 200000000000000000000000000000000 +
    64370337527726693638902377677601059 / 400000000000000000000000000000000 * x +
    21288246422631631410912843 / 125000000000000000000000 * x ^ 2 +
    3063454642121804010951823 / 50000000000000000000000 * x ^ 3 +
    1149691914046609 / 156250000000000 * x ^ 4 + 424264068711 / 12500000000000 * x ^ 5

private theorem mixedCert5_OEt1_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OEt1_hiLow x ≤ mixedCert5_OEt1_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OEt1_hiExact x - mixedCert5_OEt1_hiLow x =
      546973799920399850340621 / 2000000000000000000000 * c5GapLo +
      3628305513416423416780207 / 4000000000000000000000 * c5GapLo * x +
      622008836690839 / 1250000000000 * c5GapLo * x ^ 2 +
      48955484274379 / 500000000000 * c5GapLo * x ^ 3 + 20714 / 3125 * c5GapLo * x ^ 4 +
      3 / 125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OEt1_hiExact mixedCert5_OEt1_hiLow c5GapLo
    ring
  have hrem : 0 ≤
      546973799920399850340621 / 2000000000000000000000 * c5GapLo +
      3628305513416423416780207 / 4000000000000000000000 * c5GapLo * x +
      622008836690839 / 1250000000000 * c5GapLo * x ^ 2 +
      48955484274379 / 500000000000 * c5GapLo * x ^ 3 + 20714 / 3125 * c5GapLo * x ^ 4 +
      3 / 125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OEt1_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OEt1_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OEt1_hiLow x =
      11654393251804728786155830390303177 / 200000000000000000000000000000000 * (1 - x) ^ 5 +
      180914270045773981500460681580632829 / 400000000000000000000000000000000 * x * (1 - x) ^ 4 +
      8729556307803477668650737751819809 / 6250000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      424092346498346415594454375335834947 / 200000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      315175466930062953588580137706718003 / 200000000000000000000000000000000 * x ^ 4 * (1 - x) +
      183265937470889874853749720058207413 / 400000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OEt1_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OEt1_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OEt1_hi_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OEt1_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OEt1_hiLow x =
      183265937470889874853749720058207413 / 400000000000000000000000000000000 +
      285978753494323467091588324877601059 / 400000000000000000000000000000000 * (x - 1) +
      99650207665679969386103031 / 250000000000000000000000 * (x - 1) ^ 2 +
      4552030854849903530951823 / 50000000000000000000000 * (x - 1) ^ 3 +
      2352416836682093 / 312500000000000 * (x - 1) ^ 4 +
      424264068711 / 12500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OEt1_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OEt1_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OEt1_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OEt1_hi_iv0 hx h0
  exact mixedCert5_OEt1_hi_tail h0.le

/-- Odd family `E`, tail of parity `1`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OEt1_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi (-1) (6 + 8 * x + 2 * x ^ 2) (6 + x)) := by
  rw [mixedCert5_OEt1_hi_eq]
  exact le_trans (mixedCert5_OEt1_hi_low_nonneg hx) (mixedCert5_OEt1_hi_low_le hx)

private def mixedCert5_OOp0_loExact (x : ℝ) : ℝ :=
    (325398663478488193385753455767 / 40000000000000000000000000 + (-114651255590392947600111608589
      / 20000000000000000000000000 : ℝ) * √2) +
    (905882694985590458159379 / 500000000000000000000 + (-2527200350987920259698137 /
      2000000000000000000000 : ℝ) * √2) * x +
    ((-17465708861809327717 / 6250000000000000 : ℝ) + 6158486936274801739 / 3125000000000000 * √2) *
      x ^ 2 +
    ((-99079923246151 / 78125000000 : ℝ) + 278853284838453 / 312500000000 * √2) * x ^ 3 +
    ((-23787639 / 156250 : ℝ) + 8453213 / 78125 * √2) * x ^ 4 +
    ((-3264 / 625 : ℝ) + 2448 / 625 * √2) * x ^ 5

private theorem mixedCert5_OOp0_lo_eq (x : ℝ) :
    (c5OPair (-1) (x + x ^ 2) (2 + x)) = mixedCert5_OOp0_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOp0_loExact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(1632 / 625) * x ^ 5 - (167904 / 3125) * x ^ 4 -
    (52826045186151 / 156250000000) * x ^ 3 - (402079985337681 / 625000000000) * x ^ 2 +
    (533810517295417749659379 / 1000000000000000000000) * x +
    (467942116394713749659379 / 250000000000000000000)) * hs2

private def mixedCert5_OOp0_loLow (x : ℝ) : ℝ :=
    27898556970729808164710910762905235909 / 1000000000000000000000000000000000000 +
    2476488436187438491121946489035697 / 100000000000000000000000000000000 * x +
    (-2343868194636931392333903857 / 312500000000000000000000000 : ℝ) * x ^ 2 +
    (-196159565463907291018639 / 31250000000000000000000 : ℝ) * x ^ 3 +
    6082897020239481 / 7812500000000000 * x ^ 4 + 1237467504261 / 3906250000000 * x ^ 5

private theorem mixedCert5_OOp0_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOp0_loLow x ≤ mixedCert5_OOp0_loExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOp0_loExact x - mixedCert5_OOp0_loLow x =
      114651255590392947600111608589 / 20000000000000000000000000 * c5GapHi +
      2527200350987920259698137 / 2000000000000000000000 * c5GapHi * x +
      6158486936274801739 / 3125000000000000 * c5GapLo * x ^ 2 +
      278853284838453 / 312500000000 * c5GapLo * x ^ 3 + 8453213 / 78125 * c5GapLo * x ^ 4 +
      2448 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOp0_loExact mixedCert5_OOp0_loLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      114651255590392947600111608589 / 20000000000000000000000000 * c5GapHi +
      2527200350987920259698137 / 2000000000000000000000 * c5GapHi * x +
      6158486936274801739 / 3125000000000000 * c5GapLo * x ^ 2 +
      278853284838453 / 312500000000 * c5GapLo * x ^ 3 + 8453213 / 78125 * c5GapLo * x ^ 4 +
      2448 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOp0_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 2) : 0 ≤ mixedCert5_OOp0_loLow x := by
  have hz : 0 ≤ 2 - x := by linarith
  have key : 32 * mixedCert5_OOp0_loLow x =
      27898556970729808164710910762905235909 / 1000000000000000000000000000000000000 * (2 - x) ^ 5 +
      37804510715479562129198696719048023909 / 200000000000000000000000000000000000 * x * (2 - x) ^
        4 +
      44710313171094043911499085738230811909 / 100000000000000000000000000000000000 * x ^ 2 * (2 -
        x) ^ 3 +
      43594279461697226861534919420453599909 / 100000000000000000000000000000000000 * x ^ 3 * (2 -
        x) ^ 2 +
      31926279330903175746829039365716387909 / 200000000000000000000000000000000000 * x ^ 4 * (2 -
        x) +
      19805070936722158752504287174019175909 / 1000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOp0_loLow
    ring
  have hprod : 0 ≤ 32 * mixedCert5_OOp0_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_lo_iv1 {x : ℝ} (hl : 2 ≤ x)
    (hh : x ≤ 3) : 0 ≤ mixedCert5_OOp0_loLow x := by
  have hy : 0 ≤ x - 2 := by linarith
  have hz : 0 ≤ 3 - x := by linarith
  have key : 1 * mixedCert5_OOp0_loLow x =
      19805070936722158752504287174019175909 / 1000000000000000000000000000000000000 * (3 - x) ^ 5 +
      13744466739631650255341911078170569909 / 200000000000000000000000000000000000 * (x - 2) * (3 -
        x) ^ 4 +
      7570560476694400288274816948081963909 / 100000000000000000000000000000000000 * (x - 2) ^ 2 *
        (3 - x) ^ 3 +
      2545696917661692374443359983753357909 / 100000000000000000000000000000000000 * (x - 2) ^ 3 *
        (3 - x) ^ 2 +
      721526358184572750587895385184751909 / 200000000000000000000000000000000000 * (x - 2) ^ 4 * (3
        - x) +
      5255796300904666367048778352376145909 / 1000000000000000000000000000000000000 * (x - 2) ^ 5 :=
        by
    unfold mixedCert5_OOp0_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOp0_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_lo_iv2 {x : ℝ} (hl : 3 ≤ x)
    (hh : x ≤ 4) : 0 ≤ mixedCert5_OOp0_loLow x := by
  have hy : 0 ≤ x - 3 := by linarith
  have hz : 0 ≤ 4 - x := by linarith
  have key : 1 * mixedCert5_OOp0_loLow x =
      5255796300904666367048778352376145909 / 1000000000000000000000000000000000000 * (4 - x) ^ 5 +
      9790066243624759983509661319567539909 / 200000000000000000000000000000000000 * (x - 3) * (4 -
        x) ^ 4 +
      20682776688542066840286891852518933909 / 100000000000000000000000000000000000 * (x - 3) ^ 2 *
        (4 - x) ^ 3 +
      41091675138298211887720825151230327909 / 100000000000000000000000000000000000 * (x - 3) ^ 3 *
        (4 - x) ^ 2 +
      75280606302525398789751816415701721909 / 200000000000000000000000000000000000 * (x - 3) ^ 4 *
        (4 - x) +
      128936303778937225923920220845933115909 / 1000000000000000000000000000000000000 * (x - 3) ^ 5
        := by
    unfold mixedCert5_OOp0_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOp0_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_lo_tail {x : ℝ} (hS : 4 ≤ x) : 0 ≤ mixedCert5_OOp0_loLow x := by
  have hy : 0 ≤ x - 4 := by linarith
  have key : mixedCert5_OOp0_loLow x =
      128936303778937225923920220845933115909 / 1000000000000000000000000000000000000 +
      26827848738205913567084202215115697 / 100000000000000000000000000000000 * (x - 4) +
      60833644725577000725429416143 / 312500000000000000000000000 * (x - 4) ^ 2 +
      1777104249285499492981361 / 31250000000000000000000 * (x - 4) ^ 3 +
      55581597190679481 / 7812500000000000 * (x - 4) ^ 4 +
      1237467504261 / 3906250000000 * (x - 4) ^ 5 := by
    unfold mixedCert5_OOp0_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOp0_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOp0_loLow x := by
  rcases le_or_gt x (2) with h0 | h0
  · exact mixedCert5_OOp0_lo_iv0 hx h0
  rcases le_or_gt x (3) with h1 | h1
  · exact mixedCert5_OOp0_lo_iv1 h0.le h1
  rcases le_or_gt x (4) with h2 | h2
  · exact mixedCert5_OOp0_lo_iv2 h1.le h2
  exact mixedCert5_OOp0_lo_tail h2.le

/-- Odd family `O`, pairing `k = 0, 2`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OOp0_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5OPair (-1) (x + x ^ 2) (2 + x)) := by
  rw [mixedCert5_OOp0_lo_eq]
  exact le_trans (mixedCert5_OOp0_lo_low_nonneg hx) (mixedCert5_OOp0_lo_low_le hx)

private def mixedCert5_OOp0_midExact (x : ℝ) : ℝ :=
    (325398663478488193385753455767 / 40000000000000000000000000 + (-114651255590392947600111608589
      / 20000000000000000000000000 : ℝ) * √2) +
    ((-412472128613332656390621 / 500000000000000000000 : ℝ) + 1205017354593135779101863 /
      2000000000000000000000 * √2) * x +
    ((-249291436491764832221 / 50000000000000000 : ℝ) + 87965945711383437407 / 25000000000000000 *
      √2) * x ^ 2 +
    ((-1131022683000289 / 625000000000 : ℝ) + 3187601743380867 / 2500000000000 * √2) * x ^ 3 +
    ((-1455025743 / 7812500 : ℝ) + 517231081 / 3906250 * √2) * x ^ 4 +
    ((-15648 / 3125 : ℝ) + 11736 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOp0_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5OPair (-1) C (2 + x)) (x + x ^ 2) (4 * x + 2 * x ^ 2) =
      mixedCert5_OOp0_midExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOp0_midExact, c5Psi, c5OPair, bern2Mid, c5Pm, c5Rest]
  linear_combination (-(7824 / 3125) * x ^ 5 - (41796 / 625) * x ^ 4 -
    (607699644860289 / 1250000000000) * x ^ 3 - (1468354154272929 / 1250000000000) * x ^ 2 -
    (91204043066959850340621 / 1000000000000000000000) * x +
    (467942116394713749659379 / 250000000000000000000)) * hs2

private def mixedCert5_OOp0_midLow (x : ℝ) : ℝ :=
    27898556970729808164710910762905235909 / 1000000000000000000000000000000000000 +
    5426337130350140655026707233369531 / 200000000000000000000000000000000 * x +
    (-24308479414082123413061442541 / 2500000000000000000000000000 : ℝ) * x ^ 2 +
    (-1614111507767751223082521 / 250000000000000000000000 : ℝ) * x ^ 3 +
    396233812949602197 / 390625000000000000 * x ^ 4 + 11865129599679 / 39062500000000 * x ^ 5

private theorem mixedCert5_OOp0_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOp0_midLow x ≤ mixedCert5_OOp0_midExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOp0_midExact x - mixedCert5_OOp0_midLow x =
      114651255590392947600111608589 / 20000000000000000000000000 * c5GapHi +
      1205017354593135779101863 / 2000000000000000000000 * c5GapLo * x +
      87965945711383437407 / 25000000000000000 * c5GapLo * x ^ 2 +
      3187601743380867 / 2500000000000 * c5GapLo * x ^ 3 + 517231081 / 3906250 * c5GapLo * x ^ 4 +
      11736 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOp0_midExact mixedCert5_OOp0_midLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      114651255590392947600111608589 / 20000000000000000000000000 * c5GapHi +
      1205017354593135779101863 / 2000000000000000000000 * c5GapLo * x +
      87965945711383437407 / 25000000000000000 * c5GapLo * x ^ 2 +
      3187601743380867 / 2500000000000 * c5GapLo * x ^ 3 + 517231081 / 3906250 * c5GapLo * x ^ 4 +
      11736 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOp0_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 2) : 0 ≤ mixedCert5_OOp0_midLow x := by
  have hz : 0 ≤ 2 - x := by linarith
  have key : 32 * mixedCert5_OOp0_midLow x =
      27898556970729808164710910762905235909 / 1000000000000000000000000000000000000 * (2 - x) ^ 5 +
      38751231231430089474764325229644297909 / 200000000000000000000000000000000000 * x * (2 - x) ^
        4 +
      45714548785877231038727908889823359909 / 100000000000000000000000000000000000 * x ^ 2 * (2 -
        x) ^ 3 +
      43623352809214428942737594543442421909 / 100000000000000000000000000000000000 * x ^ 3 * (2 -
        x) ^ 2 +
      30558433872268020470753314990501483909 / 200000000000000000000000000000000000 * x ^ 4 * (2 -
        x) +
      17566444109604520904559003031000545909 / 1000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOp0_midLow
    ring
  have hprod : 0 ≤ 32 * mixedCert5_OOp0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_mid_iv1 {x : ℝ} (hl : 2 ≤ x)
    (hh : x ≤ 5 / 2) : 0 ≤ mixedCert5_OOp0_midLow x := by
  have hy : 0 ≤ x - 2 := by linarith
  have hz : 0 ≤ 5 / 2 - x := by linarith
  have key : 1 / 32 * mixedCert5_OOp0_midLow x =
      17566444109604520904559003031000545909 / 1000000000000000000000000000000000000 * (5 / 2 - x) ^
        5 +
      14318446668938646013010425041125311409 / 200000000000000000000000000000000000 * (x - 2) * (5 /
        2 - x) ^ 4 +
      11075007301665452928073720025840076909 / 100000000000000000000000000000000000 * (x - 2) ^ 2 *
        (5 / 2 - x) ^ 3 +
      8008729947387543451026761935144842409 / 100000000000000000000000000000000000 * (x - 2) ^ 3 *
        (5 / 2 - x) ^ 2 +
      5342866442440879453451424719039607909 / 200000000000000000000000000000000000 * (x - 2) ^ 4 *
        (5 / 2 - x) +
      3360808623574526077233582327524373409 / 1000000000000000000000000000000000000 * (x - 2) ^ 5 :=
        by
    unfold mixedCert5_OOp0_midLow
    ring
  have hprod : 0 ≤ 1 / 32 * mixedCert5_OOp0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_mid_iv2 {x : ℝ} (hl : 5 / 2 ≤ x)
    (hh : x ≤ 11 / 4) : 0 ≤ mixedCert5_OOp0_midLow x := by
  have hy : 0 ≤ x - 5 / 2 := by linarith
  have hz : 0 ≤ 11 / 4 - x := by linarith
  have key : 1 / 1024 * mixedCert5_OOp0_midLow x =
      3360808623574526077233582327524373409 / 1000000000000000000000000000000000000 * (11 / 4 - x) ^
        5 +
      2369779714141349389124661131766756159 / 200000000000000000000000000000000000 * (x - 5 / 2) *
        (11 / 4 - x) ^ 4 +
      1549702226228250356355113642156638909 / 100000000000000000000000000000000000 * (x - 5 / 2) ^ 2
        * (11 / 4 - x) ^ 3 +
      936000139428862121660674102444021659 / 100000000000000000000000000000000000 * (x - 5 / 2) ^ 3
        * (11 / 4 - x) ^ 2 +
      567856183362636782171076756378904409 / 200000000000000000000000000000000000 * (x - 5 / 2) ^ 4
        * (11 / 4 - x) +
      488508465914837364410055847711287159 / 1000000000000000000000000000000000000 * (x - 5 / 2) ^ 5
        := by
    unfold mixedCert5_OOp0_midLow
    ring
  have hprod : 0 ≤ 1 / 1024 * mixedCert5_OOp0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_mid_iv3 {x : ℝ} (hl : 11 / 4 ≤ x)
    (hh : x ≤ 3) : 0 ≤ mixedCert5_OOp0_midLow x := by
  have hy : 0 ≤ x - 11 / 4 := by linarith
  have hz : 0 ≤ 3 - x := by linarith
  have key : 1 / 1024 * mixedCert5_OOp0_midLow x =
      488508465914837364410055847711287159 / 1000000000000000000000000000000000000 * (3 - x) ^ 5 +
      409160748467037946649034939043669909 / 200000000000000000000000000000000000 * (x - 11 / 4) *
        (3 - x) ^ 4 +
      618609269637664450616590467773552659 / 100000000000000000000000000000000000 * (x - 11 / 4) ^ 2
        * (3 - x) ^ 3 +
      1160092137311979902836456677650935409 / 100000000000000000000000000000000000 * (x - 11 / 4) ^
        3 * (3 - x) ^ 2 +
      2080902837641058259226367812425818159 / 200000000000000000000000000000000000 * (x - 11 / 4) ^
        4 * (3 - x) +
      3432686863281776380098058115848200909 / 1000000000000000000000000000000000000 * (x - 11 / 4) ^
        5 := by
    unfold mixedCert5_OOp0_midLow
    ring
  have hprod : 0 ≤ 1 / 1024 * mixedCert5_OOp0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_mid_iv4 {x : ℝ} (hl : 3 ≤ x)
    (hh : x ≤ 4) : 0 ≤ mixedCert5_OOp0_midLow x := by
  have hy : 0 ≤ x - 3 := by linarith
  have hz : 0 ≤ 4 - x := by linarith
  have key : 1 * mixedCert5_OOp0_midLow x =
      3432686863281776380098058115848200909 / 1000000000000000000000000000000000000 * (4 - x) ^ 5 +
      8839822965844648863584819329537731909 / 200000000000000000000000000000000000 * (x - 3) * (4 -
        x) ^ 4 +
      21142532273393757578780047241587262909 / 100000000000000000000000000000000000 * (x - 3) ^ 2 *
        (4 - x) ^ 3 +
      43646126315969221585634733451996793909 / 100000000000000000000000000000000000 * (x - 3) ^ 3 *
        (4 - x) ^ 2 +
      80770030289096703468963869560766324909 / 200000000000000000000000000000000000 * (x - 3) ^ 4 *
        (4 - x) +
      138351530371539191738446447167895855909 / 1000000000000000000000000000000000000 * (x - 3) ^ 5
        := by
    unfold mixedCert5_OOp0_midLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOp0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_mid_tail {x : ℝ} (hS : 4 ≤ x) : 0 ≤ mixedCert5_OOp0_midLow x := by
  have hy : 0 ≤ x - 4 := by linarith
  have key : mixedCert5_OOp0_midLow x =
      138351530371539191738446447167895855909 / 1000000000000000000000000000000000000 +
      57581500082442488269482577607129531 / 200000000000000000000000000000000 * (x - 4) +
      511439902732875159653836037459 / 2500000000000000000000000000 * (x - 4) ^ 2 +
      14593215446907471274197479 / 250000000000000000000000 * (x - 4) ^ 3 +
      2769259732885402197 / 390625000000000000 * (x - 4) ^ 4 +
      11865129599679 / 39062500000000 * (x - 4) ^ 5 := by
    unfold mixedCert5_OOp0_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOp0_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOp0_midLow x := by
  rcases le_or_gt x (2) with h0 | h0
  · exact mixedCert5_OOp0_mid_iv0 hx h0
  rcases le_or_gt x (5 / 2) with h1 | h1
  · exact mixedCert5_OOp0_mid_iv1 h0.le h1
  rcases le_or_gt x (11 / 4) with h2 | h2
  · exact mixedCert5_OOp0_mid_iv2 h1.le h2
  rcases le_or_gt x (3) with h3 | h3
  · exact mixedCert5_OOp0_mid_iv3 h2.le h3
  rcases le_or_gt x (4) with h4 | h4
  · exact mixedCert5_OOp0_mid_iv4 h3.le h4
  exact mixedCert5_OOp0_mid_tail h4.le

/-- Odd family `O`, pairing `k = 0, 2`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OOp0_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5OPair (-1) C (2 + x)) (x + x ^ 2) (4 * x + 2 * x ^ 2) := by
  rw [mixedCert5_OOp0_mid_eq]
  exact le_trans (mixedCert5_OOp0_mid_low_nonneg hx) (mixedCert5_OOp0_mid_low_le hx)

private def mixedCert5_OOp0_hiExact (x : ℝ) : ℝ :=
    (325398663478488193385753455767 / 40000000000000000000000000 + (-114651255590392947600111608589
      / 20000000000000000000000000 : ℝ) * √2) +
    ((-1730826952212255770940621 / 500000000000000000000 : ℝ) + 4937235060174191817901863 /
      2000000000000000000000 * √2) * x +
    ((-170251729566927521353 / 25000000000000000 : ℝ) + 60154456807084230451 / 12500000000000000 *
      √2) * x ^ 2 +
    ((-129274132207137 / 62500000000 : ℝ) + 364955465349411 / 250000000000 * √2) * x ^ 3 +
    ((-4817552661 / 31250000 : ℝ) + 1709420887 / 15625000 * √2) * x ^ 4 +
    ((-72 / 125 : ℝ) + 54 / 125 * √2) * x ^ 5

private theorem mixedCert5_OOp0_hi_eq (x : ℝ) :
    (c5OPair (-1) (4 * x + 2 * x ^ 2) (2 + x)) = mixedCert5_OOp0_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOp0_hiExact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(36 / 125) * x ^ 5 - (184176 / 3125) * x ^ 4 -
    (70582932823137 / 125000000000) * x ^ 3 - (63677535558453 / 39062500000) * x ^ 2 -
    (716218603429337450340621 / 1000000000000000000000) * x +
    (467942116394713749659379 / 250000000000000000000)) * hs2

private def mixedCert5_OOp0_hiLow (x : ℝ) : ℝ :=
    27898556970729808164710910762905235909 / 1000000000000000000000000000000000000 +
    5899697385798203976821601228969531 / 200000000000000000000000000000000 * x +
    (-5461612988487527774125827113 / 1250000000000000000000000000 : ℝ) * x ^ 2 +
    (-97156007035637290873593 / 25000000000000000000000 : ℝ) * x ^ 3 +
    870987169395522219 / 1562500000000000000 * x ^ 4 + 218376618399 / 6250000000000 * x ^ 5

private theorem mixedCert5_OOp0_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOp0_hiLow x ≤ mixedCert5_OOp0_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOp0_hiExact x - mixedCert5_OOp0_hiLow x =
      114651255590392947600111608589 / 20000000000000000000000000 * c5GapHi +
      4937235060174191817901863 / 2000000000000000000000 * c5GapLo * x +
      60154456807084230451 / 12500000000000000 * c5GapLo * x ^ 2 +
      364955465349411 / 250000000000 * c5GapLo * x ^ 3 + 1709420887 / 15625000 * c5GapLo * x ^ 4 +
      54 / 125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOp0_hiExact mixedCert5_OOp0_hiLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      114651255590392947600111608589 / 20000000000000000000000000 * c5GapHi +
      4937235060174191817901863 / 2000000000000000000000 * c5GapLo * x +
      60154456807084230451 / 12500000000000000 * c5GapLo * x ^ 2 +
      364955465349411 / 250000000000 * c5GapLo * x ^ 3 + 1709420887 / 15625000 * c5GapLo * x ^ 4 +
      54 / 125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOp0_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 4) : 0 ≤ mixedCert5_OOp0_hiLow x := by
  have hz : 0 ≤ 4 - x := by linarith
  have key : 1024 * mixedCert5_OOp0_hiLow x =
      27898556970729808164710910762905235909 / 1000000000000000000000000000000000000 * (4 - x) ^ 5 +
      51497346513922624071997315678783359909 / 200000000000000000000000000000000000 * x * (4 - x) ^
        4 +
      68105271431851404428402661890021483909 / 100000000000000000000000000000000000 * x ^ 2 * (4 -
        x) ^ 3 +
      52850393923393002770287141396619607909 / 100000000000000000000000000000000000 * x ^ 3 * (4 -
        x) ^ 2 +
      9401283754176744706202946198577731909 / 200000000000000000000000000000000000 * x ^ 4 * (4 - x)
        +
      5745843415076587916894268295895855909 / 1000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOp0_hiLow
    ring
  have hprod : 0 ≤ 1024 * mixedCert5_OOp0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_hi_iv1 {x : ℝ} (hl : 4 ≤ x)
    (hh : x ≤ 8) : 0 ≤ mixedCert5_OOp0_hiLow x := by
  have hy : 0 ≤ x - 4 := by linarith
  have hz : 0 ≤ 8 - x := by linarith
  have key : 1024 * mixedCert5_OOp0_hiLow x =
      5745843415076587916894268295895855909 / 1000000000000000000000000000000000000 * (8 - x) ^ 5 +
      2090403075976431127585590393213979909 / 200000000000000000000000000000000000 * (x - 4) * (8 -
        x) ^ 4 +
      38228632566992375613052429785892103909 / 100000000000000000000000000000000000 * (x - 4) ^ 2 *
        (8 - x) ^ 3 +
      182148434378998379054038978473930227909 / 100000000000000000000000000000000000 * (x - 4) ^ 3 *
        (8 - x) ^ 2 +
      566157043728113031203481428457328351909 / 200000000000000000000000000000000000 * (x - 4) ^ 4 *
        (8 - x) +
      1422659853714191713886507971736086475909 / 1000000000000000000000000000000000000 * (x - 4) ^ 5
        := by
    unfold mixedCert5_OOp0_hiLow
    ring
  have hprod : 0 ≤ 1024 * mixedCert5_OOp0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp0_hi_tail {x : ℝ} (hS : 8 ≤ x) : 0 ≤ mixedCert5_OOp0_hiLow x := by
  have hy : 0 ≤ x - 8 := by linarith
  have key : mixedCert5_OOp0_hiLow x =
      1422659853714191713886507971736086475909 / 1000000000000000000000000000000000000 +
      214125702496519670670756635819689531 / 200000000000000000000000000000000 * (x - 8) +
      369136094247628148854362572887 / 1250000000000000000000000000 * (x - 8) ^ 2 +
      907833566796310085254407 / 25000000000000000000000 * (x - 8) ^ 3 +
      3054753353385522219 / 1562500000000000000 * (x - 8) ^ 4 +
      218376618399 / 6250000000000 * (x - 8) ^ 5 := by
    unfold mixedCert5_OOp0_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOp0_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOp0_hiLow x := by
  rcases le_or_gt x (4) with h0 | h0
  · exact mixedCert5_OOp0_hi_iv0 hx h0
  rcases le_or_gt x (8) with h1 | h1
  · exact mixedCert5_OOp0_hi_iv1 h0.le h1
  exact mixedCert5_OOp0_hi_tail h1.le

/-- Odd family `O`, pairing `k = 0, 2`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OOp0_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5OPair (-1) (4 * x + 2 * x ^ 2) (2 + x)) := by
  rw [mixedCert5_OOp0_hi_eq]
  exact le_trans (mixedCert5_OOp0_hi_low_nonneg hx) (mixedCert5_OOp0_hi_low_le hx)

private def mixedCert5_OOt0_loExact (x : ℝ) : ℝ :=
    (20335289348590290491061352863 / 80000000000000000000000000 + (-155980705464904583219793 /
      1000000000000000000000 : ℝ) * √2) +
    (585577427251335513 / 6250000000000000 + (-316828963623445383219793 / 4000000000000000000000 :
      ℝ) * √2) * x +
    ((-380464019148664487 / 50000000000000000 : ℝ) + 149697373523 / 625000000000 * √2) * x ^ 2 +
    ((-18867997 / 3906250 : ℝ) + 16007232457841 / 2500000000000 * √2) * x ^ 3 +
    ((-18867997 / 62500000 : ℝ) + 748 / 625 * √2) * x ^ 4 + (0 + 187 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOt0_lo_eq (x : ℝ) :
    (c5Psi (-1) (0) (4 + x)) = mixedCert5_OOt0_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOt0_loExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OOt0_loLow (x : ℝ) : ℝ :=
    1680054385965519321810714086565633 / 50000000000000000000000000000000 +
    (-3664713193511069998631386652809367 / 200000000000000000000000000000000 : ℝ) * x +
    (-454409618347091174037049 / 62500000000000000000000 : ℝ) * x ^ 2 +
    1056212715788801144904317 / 250000000000000000000000 * x ^ 3 +
    21728794366319 / 15625000000000 * x ^ 4 + 26445793616319 / 312500000000000 * x ^ 5

private theorem mixedCert5_OOt0_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOt0_loLow x ≤ mixedCert5_OOt0_loExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOt0_loExact x - mixedCert5_OOt0_loLow x =
      155980705464904583219793 / 1000000000000000000000 * c5GapHi +
      316828963623445383219793 / 4000000000000000000000 * c5GapHi * x +
      149697373523 / 625000000000 * c5GapLo * x ^ 2 +
      16007232457841 / 2500000000000 * c5GapLo * x ^ 3 + 748 / 625 * c5GapLo * x ^ 4 +
      187 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOt0_loExact mixedCert5_OOt0_loLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      155980705464904583219793 / 1000000000000000000000 * c5GapHi +
      316828963623445383219793 / 4000000000000000000000 * c5GapHi * x +
      149697373523 / 625000000000 * c5GapLo * x ^ 2 +
      16007232457841 / 2500000000000 * c5GapLo * x ^ 3 + 748 / 625 * c5GapLo * x ^ 4 +
      187 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOt0_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 2) : 0 ≤ mixedCert5_OOt0_loLow x := by
  have hz : 0 ≤ 2 - x := by linarith
  have key : 32 * mixedCert5_OOt0_loLow x =
      1680054385965519321810714086565633 / 50000000000000000000000000000000 * (2 - x) ^ 5 +
      13135830666144123219475754212846963 / 100000000000000000000000000000000 * x * (2 - x) ^ 4 +
      2004251673480590365981452690009399 / 12500000000000000000000000000000 * x ^ 2 * (2 - x) ^ 3 +
      3134012288251989783304217707228229 / 50000000000000000000000000000000 * x ^ 3 * (2 - x) ^ 2 +
      1200908168753077804728941127209431 / 50000000000000000000000000000000 * x ^ 4 * (2 - x) +
      2662888181264920954846742320321899 / 100000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOt0_loLow
    ring
  have hprod : 0 ≤ 32 * mixedCert5_OOt0_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt0_lo_tail {x : ℝ} (hS : 2 ≤ x) : 0 ≤ mixedCert5_OOt0_loLow x := by
  have hy : 0 ≤ x - 2 := by linarith
  have key : mixedCert5_OOt0_loLow x =
      2662888181264920954846742320321899 / 100000000000000000000000000000000 +
      10912624568818449164775829347190633 / 200000000000000000000000000000000 * (x - 2) +
      7278012824727677086638853 / 125000000000000000000000 * (x - 2) ^ 2 +
      4683763790399841144904317 / 250000000000000000000000 * (x - 2) ^ 3 +
      69903382348957 / 31250000000000 * (x - 2) ^ 4 +
      26445793616319 / 312500000000000 * (x - 2) ^ 5 := by
    unfold mixedCert5_OOt0_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOt0_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOt0_loLow x := by
  rcases le_or_gt x (2) with h0 | h0
  · exact mixedCert5_OOt0_lo_iv0 hx h0
  exact mixedCert5_OOt0_lo_tail h0.le

/-- Odd family `O`, tail of parity `0`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OOt0_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi (-1) (0) (4 + x)) := by
  rw [mixedCert5_OOt0_lo_eq]
  exact le_trans (mixedCert5_OOt0_lo_low_nonneg hx) (mixedCert5_OOt0_lo_low_le hx)

private def mixedCert5_OOt0_midExact (x : ℝ) : ℝ :=
    (20335289348590290491061352863 / 80000000000000000000000000 + (-155980705464904583219793 /
      1000000000000000000000 : ℝ) * √2) +
    ((-342782306537419113 / 25000000000000000 : ℝ) + (-39044714573499783219793 /
      4000000000000000000000 : ℝ) * √2) * x +
    ((-1469379696672856413 / 12500000000000000 : ℝ) + 92080278118127 / 1250000000000 * √2) * x ^ 2 +
    ((-624683463 / 15625000 : ℝ) + 21097681728717 / 625000000000 * √2) * x ^ 3 +
    ((-238552587 / 62500000 : ℝ) + 18328 / 3125 * √2) * x ^ 4 + (0 + 1229 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOt0_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5Psi (-1) C (4 + x)) (0) (4 * x + 2 * x ^ 2) = mixedCert5_OOt0_midExact x :=
      by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOt0_midExact, c5Psi, bern2Mid, c5Pm, c5Rest]
  ring

private def mixedCert5_OOt0_midLow (x : ℝ) : ℝ :=
    1680054385965519321810714086565633 / 50000000000000000000000000000000 +
    (-5503136696754324442571060252809367 / 200000000000000000000000000000000 : ℝ) * x +
    (-1671679152582889695791901 / 125000000000000000000000 : ℝ) * x ^ 2 +
    484928911531732849957929 / 62500000000000000000000 * x ^ 3 +
    174900960263967 / 39062500000000 * x ^ 4 + 173806846815273 / 312500000000000 * x ^ 5

private theorem mixedCert5_OOt0_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOt0_midLow x ≤ mixedCert5_OOt0_midExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOt0_midExact x - mixedCert5_OOt0_midLow x =
      155980705464904583219793 / 1000000000000000000000 * c5GapHi +
      39044714573499783219793 / 4000000000000000000000 * c5GapHi * x +
      92080278118127 / 1250000000000 * c5GapLo * x ^ 2 +
      21097681728717 / 625000000000 * c5GapLo * x ^ 3 + 18328 / 3125 * c5GapLo * x ^ 4 +
      1229 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOt0_midExact mixedCert5_OOt0_midLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      155980705464904583219793 / 1000000000000000000000 * c5GapHi +
      39044714573499783219793 / 4000000000000000000000 * c5GapHi * x +
      92080278118127 / 1250000000000 * c5GapLo * x ^ 2 +
      21097681728717 / 625000000000 * c5GapLo * x ^ 3 + 18328 / 3125 * c5GapLo * x ^ 4 +
      1229 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOt0_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OOt0_midLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OOt0_midLow x =
      1680054385965519321810714086565633 / 50000000000000000000000000000000 * (1 - x) ^ 5 +
      28097951022556061993643221478503293 / 200000000000000000000000000000000 * x * (1 - x) ^ 4 +
      10628735501867712897219320212846963 / 50000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      13855533921299250398533224972884559 / 100000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      945439868781227425732457690009399 / 25000000000000000000000000000000 * x ^ 4 * (1 - x) +
      220179203677992042254025458690633 / 40000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOt0_midLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOt0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt0_mid_iv1 {x : ℝ} (hl : 1 ≤ x)
    (hh : x ≤ 2) : 0 ≤ mixedCert5_OOt0_midLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have hz : 0 ≤ 2 - x := by linarith
  have key : 1 * mixedCert5_OOt0_midLow x =
      220179203677992042254025458690633 / 40000000000000000000000000000000 * (2 - x) ^ 5 +
      1722720616824891353420805707228229 / 100000000000000000000000000000000 * (x - 1) * (2 - x) ^ 4
        +
      5619378488099177000497124761647091 / 100000000000000000000000000000000 * (x - 1) ^ 2 * (2 - x)
        ^ 3 +
      3787336464165163044312465727209431 / 25000000000000000000000000000000 * (x - 1) ^ 3 * (2 - x)
        ^ 2 +
      36610072167057261117032512256028357 / 200000000000000000000000000000000 * (x - 1) ^ 4 * (2 -
        x) +
      7658414298318131493977775920321899 / 100000000000000000000000000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OOt0_midLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOt0_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt0_mid_tail {x : ℝ} (hS : 2 ≤ x) : 0 ≤ mixedCert5_OOt0_midLow x := by
  have hy : 0 ≤ x - 2 := by linarith
  have key : mixedCert5_OOt0_midLow x =
      7658414298318131493977775920321899 / 100000000000000000000000000000000 +
      39974070816124053822745246947190633 / 200000000000000000000000000000000 * (x - 2) +
      23141680632159306103703247 / 125000000000000000000000 * (x - 2) ^ 2 +
      4114115977432694449957929 / 62500000000000000000000 * (x - 2) ^ 3 +
      1568638075132233 / 156250000000000 * (x - 2) ^ 4 +
      173806846815273 / 312500000000000 * (x - 2) ^ 5 := by
    unfold mixedCert5_OOt0_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOt0_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOt0_midLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OOt0_mid_iv0 hx h0
  rcases le_or_gt x (2) with h1 | h1
  · exact mixedCert5_OOt0_mid_iv1 h0.le h1
  exact mixedCert5_OOt0_mid_tail h1.le

/-- Odd family `O`, tail of parity `0`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OOt0_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5Psi (-1) C (4 + x)) (0) (4 * x + 2 * x ^ 2) := by
  rw [mixedCert5_OOt0_mid_eq]
  exact le_trans (mixedCert5_OOt0_mid_low_nonneg hx) (mixedCert5_OOt0_mid_low_le hx)

private def mixedCert5_OOt0_hiExact (x : ℝ) : ℝ :=
    (20335289348590290491061352863 / 80000000000000000000000000 + (-155980705464904583219793 /
      1000000000000000000000 : ℝ) * √2) +
    ((-1513937161040090139 / 12500000000000000 : ℝ) + 238739534476445816780207 /
      4000000000000000000000 * √2) * x +
    ((-10311426200634186817 / 50000000000000000 : ℝ) + 21225845186151 / 156250000000 * √2) * x ^ 2 +
    ((-84166139 / 1562500 : ℝ) + 23527644274379 / 500000000000 * √2) * x ^ 3 +
    ((-126003629 / 62500000 : ℝ) + 15348 / 3125 * √2) * x ^ 4 + (0 + 3 / 125 * √2) * x ^ 5

private theorem mixedCert5_OOt0_hi_eq (x : ℝ) :
    (c5Psi (-1) (4 * x + 2 * x ^ 2) (4 + x)) = mixedCert5_OOt0_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOt0_hiExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OOt0_hiLow (x : ℝ) : ℝ :=
    1680054385965519321810714086565633 / 50000000000000000000000000000000 +
    (-14683120400233897307497913522398941 / 400000000000000000000000000000000 : ℝ) * x +
    (-220532874196111230438713 / 15625000000000000000000 : ℝ) * x ^ 2 +
    633994914344365930951823 / 50000000000000000000000 * x ^ 3 +
    385129207631369 / 78125000000000 * x ^ 4 + 424264068711 / 12500000000000 * x ^ 5

private theorem mixedCert5_OOt0_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOt0_hiLow x ≤ mixedCert5_OOt0_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOt0_hiExact x - mixedCert5_OOt0_hiLow x =
      155980705464904583219793 / 1000000000000000000000 * c5GapHi +
      238739534476445816780207 / 4000000000000000000000 * c5GapLo * x +
      21225845186151 / 156250000000 * c5GapLo * x ^ 2 +
      23527644274379 / 500000000000 * c5GapLo * x ^ 3 + 15348 / 3125 * c5GapLo * x ^ 4 +
      3 / 125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOt0_hiExact mixedCert5_OOt0_hiLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      155980705464904583219793 / 1000000000000000000000 * c5GapHi +
      238739534476445816780207 / 4000000000000000000000 * c5GapLo * x +
      21225845186151 / 156250000000 * c5GapLo * x ^ 2 +
      23527644274379 / 500000000000 * c5GapLo * x ^ 3 + 15348 / 3125 * c5GapLo * x ^ 4 +
      3 / 125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOt0_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OOt0_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OOt0_hiLow x =
      1680054385965519321810714086565633 / 50000000000000000000000000000000 * (1 - x) ^ 5 +
      52519055038386875564930649940226379 / 400000000000000000000000000000000 * x * (1 - x) ^ 4 +
      17506556924221377253908605008913719 / 100000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3
        +
      17220331526165873424895535695428497 / 200000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      912137318001576329993229743257389 / 100000000000000000000000000000000 * x ^ 4 * (1 - x) +
      169070416096098495371330370126123 / 400000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOt0_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOt0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt0_hi_iv1 {x : ℝ} (hl : 1 ≤ x)
    (hh : x ≤ 5 / 4) : 0 ≤ mixedCert5_OOt0_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have hz : 0 ≤ 5 / 4 - x := by linarith
  have key : 1 / 1024 * mixedCert5_OOt0_hiLow x =
      169070416096098495371330370126123 / 400000000000000000000000000000000 * (5 / 4 - x) ^ 5 +
      578211130396157064310340280123519 / 1600000000000000000000000000000000 * (x - 1) * (5 / 4 - x)
        ^ 4 +
      233580102264391518322830278862289 / 400000000000000000000000000000000 * (x - 1) ^ 2 * (5 / 4 -
        x) ^ 3 +
      3457479606477125467170523985325637 / 800000000000000000000000000000000 * (x - 1) ^ 3 * (5 / 4
        - x) ^ 2 +
      1248783049397593627327860789115837 / 200000000000000000000000000000000 * (x - 1) ^ 4 * (5 / 4
        - x) +
      4107749158280889949748140658105551 / 1600000000000000000000000000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OOt0_hiLow
    ring
  have hprod : 0 ≤ 1 / 1024 * mixedCert5_OOt0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt0_hi_iv2 {x : ℝ} (hl : 5 / 4 ≤ x)
    (hh : x ≤ 3 / 2) : 0 ≤ mixedCert5_OOt0_hiLow x := by
  have hy : 0 ≤ x - 5 / 4 := by linarith
  have hz : 0 ≤ 3 / 2 - x := by linarith
  have key : 1 / 1024 * mixedCert5_OOt0_hiLow x =
      4107749158280889949748140658105551 / 1600000000000000000000000000000000 * (3 / 2 - x) ^ 5 +
      15543613593814075239429260134064407 / 800000000000000000000000000000000 * (x - 5 / 4) * (3 / 2
        - x) ^ 4 +
      45651405191371928387641791895729873 / 800000000000000000000000000000000 * (x - 5 / 4) ^ 2 * (3
        / 2 - x) ^ 3 +
      16176127755850144883207118480832733 / 200000000000000000000000000000000 * (x - 5 / 4) ^ 3 * (3
        / 2 - x) ^ 2 +
      88751912066304131367156522100931991 / 1600000000000000000000000000000000 * (x - 5 / 4) ^ 4 *
        (3 / 2 - x) +
      2366627540590815742267277843570661 / 160000000000000000000000000000000 * (x - 5 / 4) ^ 5 := by
    unfold mixedCert5_OOt0_hiLow
    ring
  have hprod : 0 ≤ 1 / 1024 * mixedCert5_OOt0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt0_hi_iv3 {x : ℝ} (hl : 3 / 2 ≤ x)
    (hh : x ≤ 2) : 0 ≤ mixedCert5_OOt0_hiLow x := by
  have hy : 0 ≤ x - 3 / 2 := by linarith
  have hz : 0 ≤ 2 - x := by linarith
  have key : 1 / 32 * mixedCert5_OOt0_hiLow x =
      2366627540590815742267277843570661 / 160000000000000000000000000000000 * (2 - x) ^ 5 +
      693321511546930072678822782553653 / 6250000000000000000000000000000 * (x - 3 / 2) * (2 - x) ^
        4 +
      129388746281909912872855330044468643 / 400000000000000000000000000000000 * (x - 3 / 2) ^ 2 *
        (2 - x) ^ 3 +
      91623770882155898578765905361034851 / 200000000000000000000000000000000 * (x - 3 / 2) ^ 3 * (2
        - x) ^ 2 +
      252731825377990921207870581199670761 / 800000000000000000000000000000000 * (x - 3 / 2) ^ 4 *
        (2 - x) +
      17025766791567901011741173223863591 / 200000000000000000000000000000000 * (x - 3 / 2) ^ 5 :=
        by
    unfold mixedCert5_OOt0_hiLow
    ring
  have hprod : 0 ≤ 1 / 32 * mixedCert5_OOt0_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt0_hi_tail {x : ℝ} (hS : 2 ≤ x) : 0 ≤ mixedCert5_OOt0_hiLow x := by
  have hy : 0 ≤ x - 2 := by linarith
  have key : mixedCert5_OOt0_hiLow x =
      17025766791567901011741173223863591 / 200000000000000000000000000000000 +
      87783510453367099026952883277601059 / 400000000000000000000000000000000 * (x - 2) +
      22874033549609968720767641 / 125000000000000000000000 * (x - 2) ^ 2 +
      2673738708410735210951823 / 50000000000000000000000 * (x - 2) ^ 3 +
      823291423851613 / 156250000000000 * (x - 2) ^ 4 +
      424264068711 / 12500000000000 * (x - 2) ^ 5 := by
    unfold mixedCert5_OOt0_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOt0_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOt0_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OOt0_hi_iv0 hx h0
  rcases le_or_gt x (5 / 4) with h1 | h1
  · exact mixedCert5_OOt0_hi_iv1 h0.le h1
  rcases le_or_gt x (3 / 2) with h2 | h2
  · exact mixedCert5_OOt0_hi_iv2 h1.le h2
  rcases le_or_gt x (2) with h3 | h3
  · exact mixedCert5_OOt0_hi_iv3 h2.le h3
  exact mixedCert5_OOt0_hi_tail h3.le

/-- Odd family `O`, tail of parity `0`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OOt0_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi (-1) (4 * x + 2 * x ^ 2) (4 + x)) := by
  rw [mixedCert5_OOt0_hi_eq]
  exact le_trans (mixedCert5_OOt0_hi_low_nonneg hx) (mixedCert5_OOt0_hi_low_le hx)

private def mixedCert5_OOp1_loExact (x : ℝ) : ℝ :=
    ((-4783014146688861556176512233087 / 40000000000000000000000000 : ℝ) +
      1691052360903542325402908171029 / 20000000000000000000000000 * √2) +
    ((-27081876614208473475185307 / 500000000000000000000 : ℝ) + 76904594156814489634095921 /
      2000000000000000000000 * √2) * x +
    ((-50070140270420586311 / 6250000000000000 : ℝ) + 18111140820221417937 / 3125000000000000 * √2)
      * x ^ 2 +
    ((-31964048242893 / 78125000000 : ℝ) + 98714882328679 / 312500000000 * √2) * x ^ 3 +
    (3450633 / 781250 + (-1110211 / 390625 : ℝ) * √2) * x ^ 4 +
    ((-192 / 3125 : ℝ) + 144 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOp1_lo_eq (x : ℝ) :
    (c5OPair 1 (x + x ^ 2) (3 + x)) = mixedCert5_OOp1_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOp1_loExact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(96 / 3125) * x ^ 5 - (96 / 125) * x ^ 4 -
    (42828219442893 / 156250000000) * x ^ 3 - (2390023097194641 / 625000000000) * x ^ 2 -
    (19452260075301595876805307 / 1000000000000000000000) * x -
    (7107790408607347876805307 / 200000000000000000000)) * hs2

private def mixedCert5_OOp1_loLow (x : ℝ) : ℝ :=
    211012316672587186439356540331857873 / 2000000000000000000000000000000000000 +
    43201360829381189592700225169609277 / 200000000000000000000000000000000 * x +
    57795084273976203735738623069 / 312500000000000000000000000 * x ^ 2 +
    1174773242540448980620923 / 31250000000000000000000 * x ^ 3 +
    7762052334826891 / 19531250000000000 * x ^ 4 + 72792206133 / 19531250000000 * x ^ 5

private theorem mixedCert5_OOp1_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOp1_loLow x ≤ mixedCert5_OOp1_loExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOp1_loExact x - mixedCert5_OOp1_loLow x =
      1691052360903542325402908171029 / 20000000000000000000000000 * c5GapLo +
      76904594156814489634095921 / 2000000000000000000000 * c5GapLo * x +
      18111140820221417937 / 3125000000000000 * c5GapLo * x ^ 2 +
      98714882328679 / 312500000000 * c5GapLo * x ^ 3 + 1110211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOp1_loExact mixedCert5_OOp1_loLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      1691052360903542325402908171029 / 20000000000000000000000000 * c5GapLo +
      76904594156814489634095921 / 2000000000000000000000 * c5GapLo * x +
      18111140820221417937 / 3125000000000000 * c5GapLo * x ^ 2 +
      98714882328679 / 312500000000 * c5GapLo * x ^ 3 + 1110211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOp1_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OOp1_loLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OOp1_loLow x =
      211012316672587186439356540331857873 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      86613733975434966371839806879550411873 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      210005309569542115948112975982928965873 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      377904287851252909391232771050467519873 / 200000000000000000000000000000000000 * x ^ 3 * (1 -
        x) ^ 2 +
      597988184404643474904853099282166073873 / 400000000000000000000000000000000000 * x ^ 4 * (1 -
        x) +
      878100935567515214620307867878024627873 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOp1_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOp1_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp1_lo_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OOp1_loLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OOp1_loLow x =
      878100935567515214620307867878024627873 / 2000000000000000000000000000000000000 +
      140056375581435869857727384297929277 / 200000000000000000000000000000000 * (x - 1) +
      93795085327314334690366313069 / 312500000000000000000000000 * (x - 1) ^ 2 +
      1225615052781469083020923 / 31250000000000000000000 * (x - 1) ^ 3 +
      8126013365491891 / 19531250000000000 * (x - 1) ^ 4 +
      72792206133 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OOp1_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOp1_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOp1_loLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OOp1_lo_iv0 hx h0
  exact mixedCert5_OOp1_lo_tail h0.le

/-- Odd family `O`, pairing `k = 1, 3`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OOp1_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5OPair 1 (x + x ^ 2) (3 + x)) := by
  rw [mixedCert5_OOp1_lo_eq]
  exact le_trans (mixedCert5_OOp1_lo_low_nonneg hx) (mixedCert5_OOp1_lo_low_le hx)

private def mixedCert5_OOp1_midExact (x : ℝ) : ℝ :=
    ((-4783014146688861556176512233087 / 40000000000000000000000000 : ℝ) +
      1691052360903542325402908171029 / 20000000000000000000000000 * √2) +
    ((-27734725108861704774755307 / 500000000000000000000 : ℝ) + 78741916460557840299615921 /
      2000000000000000000000 * √2) * x +
    ((-444386444501910773807 / 50000000000000000 : ℝ) + 160200432854491361269 / 25000000000000000 *
      √2) * x ^ 2 +
    ((-70012738730383 / 125000000000 : ℝ) + 210272696351149 / 500000000000 * √2) * x ^ 3 +
    (2442633 / 781250 + (-774211 / 390625 : ℝ) * √2) * x ^ 4 +
    ((-192 / 3125 : ℝ) + 144 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOp1_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5OPair 1 C (3 + x)) (x + x ^ 2) (4 * x + 2 * x ^ 2) =
      mixedCert5_OOp1_midExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOp1_midExact, c5Psi, c5OPair, bern2Mid, c5Pm, c5Rest]
  linear_combination (-(96 / 3125) * x ^ 5 - (96 / 125) * x ^ 4 -
    (71451152650383 / 250000000000) * x ^ 3 - (97941725121189 / 25000000000) * x ^ 2 -
    (19627820167806847876805307 / 1000000000000000000000) * x -
    (7107790408607347876805307 / 200000000000000000000)) * hs2

private def mixedCert5_OOp1_midLow (x : ℝ) : ℝ :=
    211012316672587186439356540331857873 / 2000000000000000000000000000000000000 +
    41898575007962582853215178017849277 / 200000000000000000000000000000000 * x +
    436440258941082897112313384753 / 2500000000000000000000000000 * x ^ 2 +
    1731954405437172773266313 / 50000000000000000000000 * x ^ 3 +
    6320840182810891 / 19531250000000000 * x ^ 4 + 72792206133 / 19531250000000 * x ^ 5

private theorem mixedCert5_OOp1_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOp1_midLow x ≤ mixedCert5_OOp1_midExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOp1_midExact x - mixedCert5_OOp1_midLow x =
      1691052360903542325402908171029 / 20000000000000000000000000 * c5GapLo +
      78741916460557840299615921 / 2000000000000000000000 * c5GapLo * x +
      160200432854491361269 / 25000000000000000 * c5GapLo * x ^ 2 +
      210272696351149 / 500000000000 * c5GapLo * x ^ 3 + 774211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOp1_midExact mixedCert5_OOp1_midLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      1691052360903542325402908171029 / 20000000000000000000000000 * c5GapLo +
      78741916460557840299615921 / 2000000000000000000000 * c5GapLo * x +
      160200432854491361269 / 25000000000000000 * c5GapLo * x ^ 2 +
      210272696351149 / 500000000000 * c5GapLo * x ^ 3 + 774211 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOp1_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OOp1_midLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OOp1_midLow x =
      211012316672587186439356540331857873 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      84008162332597752892869712576030411873 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      202720533063809550368285139391968965873 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      363275942132056670705750888988147519873 / 200000000000000000000000000000000000 * x ^ 3 * (1 -
        x) ^ 2 +
      572731657966031772046012213364566073873 / 400000000000000000000000000000000000 * x ^ 4 * (1 -
        x) +
      838281853723279498777494364521224627873 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOp1_midLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOp1_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp1_mid_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OOp1_midLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OOp1_midLow x =
      838281853723279498777494364521224627873 / 2000000000000000000000000000000000000 +
      132775097878623863365741075578329277 / 200000000000000000000000000000000 * (x - 1) +
      701180999040907817390260334753 / 2500000000000000000000000000 * (x - 1) ^ 2 +
      1798543289386161097106313 / 50000000000000000000000 * (x - 1) ^ 3 +
      6684801213475891 / 19531250000000000 * (x - 1) ^ 4 +
      72792206133 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OOp1_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOp1_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOp1_midLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OOp1_mid_iv0 hx h0
  exact mixedCert5_OOp1_mid_tail h0.le

/-- Odd family `O`, pairing `k = 1, 3`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OOp1_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5OPair 1 C (3 + x)) (x + x ^ 2) (4 * x + 2 * x ^ 2) := by
  rw [mixedCert5_OOp1_mid_eq]
  exact le_trans (mixedCert5_OOp1_mid_low_nonneg hx) (mixedCert5_OOp1_mid_low_le hx)

private def mixedCert5_OOp1_hiExact (x : ℝ) : ℝ :=
    ((-4783014146688861556176512233087 / 40000000000000000000000000 : ℝ) +
      1691052360903542325402908171029 / 20000000000000000000000000 * √2) +
    ((-28387573603514936074325307 / 500000000000000000000 : ℝ) + 80579238764301190965135921 /
      2000000000000000000000 * √2) * x +
    ((-241258895420228428563 / 25000000000000000 : ℝ) + 86806873573605689521 / 12500000000000000 *
      √2) * x ^ 2 +
    ((-198482600680343 / 312500000000 : ℝ) + 593237552441029 / 1250000000000 * √2) * x ^ 3 +
    (5660004 / 390625 + (-3733336 / 390625 : ℝ) * √2) * x ^ 4 +
    ((-192 / 3125 : ℝ) + 144 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOp1_hi_eq (x : ℝ) :
    (c5OPair 1 (4 * x + 2 * x ^ 2) (3 + x)) = mixedCert5_OOp1_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOp1_hiExact, c5Psi, c5OPair, c5Pm, c5Rest]
  linear_combination (-(96 / 3125) * x ^ 5 - (96 / 125) * x ^ 4 -
    (185942885480343 / 625000000000) * x ^ 3 - (2507063158864809 / 625000000000) * x ^ 2 -
    (19803380260312099876805307 / 1000000000000000000000) * x -
    (7107790408607347876805307 / 200000000000000000000)) * hs2

private def mixedCert5_OOp1_hiLow (x : ℝ) : ℝ :=
    211012316672587186439356540331857873 / 2000000000000000000000000000000000000 +
    40595789186543976113730130866089277 / 200000000000000000000000000000000 * x +
    213401020461690030169358892477 / 1250000000000000000000000000 * x ^ 2 +
    4503418964791531143847873 / 125000000000000000000000 * x ^ 3 +
    2376684974240627 / 2441406250000000 * x ^ 4 + 72792206133 / 19531250000000 * x ^ 5

private theorem mixedCert5_OOp1_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOp1_hiLow x ≤ mixedCert5_OOp1_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_OOp1_hiExact x - mixedCert5_OOp1_hiLow x =
      1691052360903542325402908171029 / 20000000000000000000000000 * c5GapLo +
      80579238764301190965135921 / 2000000000000000000000 * c5GapLo * x +
      86806873573605689521 / 12500000000000000 * c5GapLo * x ^ 2 +
      593237552441029 / 1250000000000 * c5GapLo * x ^ 3 + 3733336 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOp1_hiExact mixedCert5_OOp1_hiLow c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      1691052360903542325402908171029 / 20000000000000000000000000 * c5GapLo +
      80579238764301190965135921 / 2000000000000000000000 * c5GapLo * x +
      86806873573605689521 / 12500000000000000 * c5GapLo * x ^ 2 +
      593237552441029 / 1250000000000 * c5GapLo * x ^ 3 + 3733336 / 390625 * c5GapHi * x ^ 4 +
      144 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOp1_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OOp1_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OOp1_hiLow x =
      211012316672587186439356540331857873 / 2000000000000000000000000000000000000 * (1 - x) ^ 5 +
      81402590689760539413899618272510411873 / 400000000000000000000000000000000000 * x * (1 - x) ^
        4 +
      196738332336718896468457302801008965873 / 200000000000000000000000000000000000 * x ^ 2 * (1 -
        x) ^ 3 +
      353423707601214108180269006925827519873 / 200000000000000000000000000000000000 * x ^ 3 * (1 -
        x) ^ 2 +
      559053582893092208707171327446966073873 / 400000000000000000000000000000000000 * x ^ 4 * (1 -
        x) +
      821619674610286835734680861164424627873 / 2000000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOp1_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOp1_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOp1_hi_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OOp1_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OOp1_hiLow x =
      821619674610286835734680861164424627873 / 2000000000000000000000000000000000000 +
      131283045858597313513754766858729277 / 200000000000000000000000000000000 * (x - 1) +
      355851352658228290628795082477 / 1250000000000000000000000000 * (x - 1) ^ 2 +
      4994822748708523553447873 / 125000000000000000000000 * (x - 1) ^ 3 +
      302772512884219 / 305175781250000 * (x - 1) ^ 4 +
      72792206133 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OOp1_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOp1_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOp1_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OOp1_hi_iv0 hx h0
  exact mixedCert5_OOp1_hi_tail h0.le

/-- Odd family `O`, pairing `k = 1, 3`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OOp1_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5OPair 1 (4 * x + 2 * x ^ 2) (3 + x)) := by
  rw [mixedCert5_OOp1_hi_eq]
  exact le_trans (mixedCert5_OOp1_hi_low_nonneg hx) (mixedCert5_OOp1_hi_low_le hx)

private def mixedCert5_OOt1_loExact (x : ℝ) : ℝ :=
    ((-222700333358612166046043270343 / 80000000000000000000000000 : ℝ) + 2369263469535782625601769
      / 800000000000000000000 * √2) +
    ((-163600664307459653 / 200000000000000 : ℝ) + 6445073337877142625601769 /
      4000000000000000000000 * √2) * x +
    (71805671692540347 / 2000000000000000 + 153482870062801 / 500000000000 * √2) * x ^ 2 +
    (1839112 / 78125 + 52227623354267 / 2500000000000 * √2) * x ^ 3 +
    (459778 / 390625 + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOt1_lo_eq (x : ℝ) :
    (c5Psi 1 (0) (5 + x)) = mixedCert5_OOt1_loExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOt1_loExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OOt1_loLow (x : ℝ) : ℝ :=
    112364119785918345667779699903383253 / 80000000000000000000000000000000 +
    584269683874594746594885290246383253 / 400000000000000000000000000000000 * x +
    23500897435742071458039837 / 50000000000000000000000 * x ^ 2 +
    13271259727795654261013279 / 250000000000000000000000 * x ^ 3 +
    1980533356237 / 1562500000000 * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OOt1_lo_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOt1_loLow x ≤ mixedCert5_OOt1_loExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OOt1_loExact x - mixedCert5_OOt1_loLow x =
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6445073337877142625601769 / 4000000000000000000000 * c5GapLo * x +
      153482870062801 / 500000000000 * c5GapLo * x ^ 2 +
      52227623354267 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOt1_loExact mixedCert5_OOt1_loLow c5GapLo
    ring
  have hrem : 0 ≤
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6445073337877142625601769 / 4000000000000000000000 * c5GapLo * x +
      153482870062801 / 500000000000 * c5GapLo * x ^ 2 +
      52227623354267 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOt1_lo_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OOt1_loLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OOt1_loLow x =
      112364119785918345667779699903383253 / 80000000000000000000000000000000 * (1 - x) ^ 5 +
      1696686339261276694144688893915482289 / 200000000000000000000000000000000 * x * (1 - x) ^ 4 +
      4071645952140116420716422426077347831 / 200000000000000000000000000000000 * x ^ 2 * (1 - x) ^
        3 +
      1213634955820721065596109258880932771 / 50000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      5753178316272290108702232239370114337 / 400000000000000000000000000000000 * x ^ 4 * (1 - x) +
      677919971274240316147861866081649759 / 200000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOt1_loLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOt1_loLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt1_lo_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OOt1_loLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OOt1_loLow x =
      677919971274240316147861866081649759 / 200000000000000000000000000000000 +
      1026021396470113052776386421446383253 / 400000000000000000000000000000000 * (x - 1) +
      79614314675442004036619511 / 125000000000000000000000 * (x - 1) ^ 2 +
      14547852042586502261013279 / 250000000000000000000000 * (x - 1) ^ 3 +
      5022044068711 / 3906250000000 * (x - 1) ^ 4 +
      141421356237 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OOt1_loLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOt1_lo_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOt1_loLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OOt1_lo_iv0 hx h0
  exact mixedCert5_OOt1_lo_tail h0.le

/-- Odd family `O`, tail of parity `1`, Bernstein coefficient `lo`. -/
theorem mixedCert5_OOt1_lo {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi 1 (0) (5 + x)) := by
  rw [mixedCert5_OOt1_lo_eq]
  exact le_trans (mixedCert5_OOt1_lo_low_nonneg hx) (mixedCert5_OOt1_lo_low_le hx)

private def mixedCert5_OOt1_midExact (x : ℝ) : ℝ :=
    ((-222700333358612166046043270343 / 80000000000000000000000000 : ℝ) + 2369263469535782625601769
      / 800000000000000000000 * √2) +
    ((-1392917171880727451 / 1562500000000000 : ℝ) + 6523100045657254625601769 /
      4000000000000000000000 * √2) * x +
    ((-397682479836418479 / 12500000000000000 : ℝ) + 200387758741951 / 625000000000 * √2) * x ^ 2 +
    (386662 / 78125 + 14276073147631 / 625000000000 * √2) * x ^ 3 +
    ((-290819 / 781250 : ℝ) + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOt1_mid_eq (x : ℝ) :
    bern2Mid (fun C => c5Psi 1 C (5 + x)) (0) (4 * x + 2 * x ^ 2) = mixedCert5_OOt1_midExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOt1_midExact, c5Psi, bern2Mid, c5Pm, c5Rest]
  ring

private def mixedCert5_OOt1_midLow (x : ℝ) : ℝ :=
    112364119785918345667779699903383253 / 80000000000000000000000000000000 +
    565918859325019343754643834246383253 / 400000000000000000000000000000000 * x +
    26350696215397370932398387 / 62500000000000000000000 * x ^ 2 +
    2328271226276593543624547 / 62500000000000000000000 * x ^ 3 +
    (-440216643763 / 1562500000000 : ℝ) * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OOt1_mid_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOt1_midLow x ≤ mixedCert5_OOt1_midExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OOt1_midExact x - mixedCert5_OOt1_midLow x =
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6523100045657254625601769 / 4000000000000000000000 * c5GapLo * x +
      200387758741951 / 625000000000 * c5GapLo * x ^ 2 +
      14276073147631 / 625000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOt1_midExact mixedCert5_OOt1_midLow c5GapLo
    ring
  have hrem : 0 ≤
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6523100045657254625601769 / 4000000000000000000000 * c5GapLo * x +
      200387758741951 / 625000000000 * c5GapLo * x ^ 2 +
      14276073147631 / 625000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOt1_mid_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 16) : 0 ≤ mixedCert5_OOt1_midLow x := by
  have hz : 0 ≤ 16 - x := by linarith
  have key : 1048576 * mixedCert5_OOt1_midLow x =
      112364119785918345667779699903383253 / 80000000000000000000000000000000 * (16 - x) ^ 5 +
      11863804743848268141768793845526713373 / 400000000000000000000000000000000 * x * (16 - x) ^ 4
        +
      42504996832702103909663853823868845421 / 200000000000000000000000000000000 * x ^ 2 * (16 - x)
        ^ 3 +
      125249795878262032840375334871010977469 / 200000000000000000000000000000000 * x ^ 3 * (16 - x)
        ^ 2 +
      283229708778373718020898899425353109517 / 400000000000000000000000000000000 * x ^ 4 * (16 - x)
        +
      107956626792319885308926041985059048313 / 400000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOt1_midLow
    ring
  have hprod : 0 ≤ 1048576 * mixedCert5_OOt1_midLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt1_mid_tail {x : ℝ} (hS : 16 ≤ x) : 0 ≤ mixedCert5_OOt1_midLow x := by
  have hy : 0 ≤ x - 16 := by linarith
  have key : mixedCert5_OOt1_midLow x =
      107956626792319885308926041985059048313 / 400000000000000000000000000000000 +
      16034589073951606782733206906246383253 / 400000000000000000000000000000000 * (x - 16) +
      120328994486223173026376643 / 62500000000000000000000 * (x - 16) ^ 2 +
      1780578493390065543624547 / 62500000000000000000000 * (x - 16) ^ 3 +
      61658480977 / 7812500000000 * (x - 16) ^ 4 +
      141421356237 / 39062500000000 * (x - 16) ^ 5 := by
    unfold mixedCert5_OOt1_midLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOt1_mid_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOt1_midLow x := by
  rcases le_or_gt x (16) with h0 | h0
  · exact mixedCert5_OOt1_mid_iv0 hx h0
  exact mixedCert5_OOt1_mid_tail h0.le

/-- Odd family `O`, tail of parity `1`, Bernstein coefficient `mid`. -/
theorem mixedCert5_OOt1_mid {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5Psi 1 C (5 + x)) (0) (4 * x + 2 * x ^ 2) := by
  rw [mixedCert5_OOt1_mid_eq]
  exact le_trans (mixedCert5_OOt1_mid_low_nonneg hx) (mixedCert5_OOt1_mid_low_le hx)

private def mixedCert5_OOt1_hiExact (x : ℝ) : ℝ :=
    ((-222700333358612166046043270343 / 80000000000000000000000000 : ℝ) + 2369263469535782625601769
      / 800000000000000000000 * √2) +
    ((-24123266461750821807 / 25000000000000000 : ℝ) + 6601126753437366625601769 /
      4000000000000000000000 * √2) * x +
    ((-4414233631004856507 / 50000000000000000 : ℝ) + 835687719621603 / 2500000000000 * √2) * x ^ 2
      +
    ((-187088 / 78125 : ℝ) + 61980961826781 / 2500000000000 * √2) * x ^ 3 +
    (347778 / 390625 + 8 / 125 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_OOt1_hi_eq (x : ℝ) :
    (c5Psi 1 (4 * x + 2 * x ^ 2) (5 + x)) = mixedCert5_OOt1_hiExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_OOt1_hiExact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_OOt1_hiLow (x : ℝ) : ℝ :=
    112364119785918345667779699903383253 / 80000000000000000000000000000000 +
    547568034775443940914402378246383253 / 400000000000000000000000000000000 * x +
    96112922544468610168987911 / 250000000000000000000000 * x ^ 2 +
    8166750082417094087983097 / 250000000000000000000000 * x ^ 3 +
    1532533356237 / 1562500000000 * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_OOt1_hi_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_OOt1_hiLow x ≤ mixedCert5_OOt1_hiExact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_OOt1_hiExact x - mixedCert5_OOt1_hiLow x =
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6601126753437366625601769 / 4000000000000000000000 * c5GapLo * x +
      835687719621603 / 2500000000000 * c5GapLo * x ^ 2 +
      61980961826781 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_OOt1_hiExact mixedCert5_OOt1_hiLow c5GapLo
    ring
  have hrem : 0 ≤
      2369263469535782625601769 / 800000000000000000000 * c5GapLo +
      6601126753437366625601769 / 4000000000000000000000 * c5GapLo * x +
      835687719621603 / 2500000000000 * c5GapLo * x ^ 2 +
      61980961826781 / 2500000000000 * c5GapLo * x ^ 3 + 8 / 125 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_OOt1_hi_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_OOt1_hiLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_OOt1_hiLow x =
      112364119785918345667779699903383253 / 80000000000000000000000000000000 * (1 - x) ^ 5 +
      1678335514711701291304447437915482289 / 200000000000000000000000000000000 * x * (1 - x) ^ 4 +
      3981129402234421411658487582877347831 / 200000000000000000000000000000000 * x ^ 2 * (1 - x) ^
        3 +
      1172252878286737201028414274080932771 / 50000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      5487243090766115107244789893770114337 / 400000000000000000000000000000000 * x ^ 4 * (1 - x) +
      638314943300968667472227245281649759 / 200000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_OOt1_hiLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_OOt1_hiLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_OOt1_hi_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_OOt1_hiLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_OOt1_hiLow x =
      638314943300968667472227245281649759 / 200000000000000000000000000000000 +
      895906342243571567477482559046383253 / 400000000000000000000000000000000 * (x - 1) +
      61046727890253290216468601 / 125000000000000000000000 * (x - 1) ^ 2 +
      9156622397207942087983097 / 250000000000000000000000 * (x - 1) ^ 3 +
      3902044068711 / 3906250000000 * (x - 1) ^ 4 +
      141421356237 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_OOt1_hiLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_OOt1_hi_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_OOt1_hiLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_OOt1_hi_iv0 hx h0
  exact mixedCert5_OOt1_hi_tail h0.le

/-- Odd family `O`, tail of parity `1`, Bernstein coefficient `hi`. -/
theorem mixedCert5_OOt1_hi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5Psi 1 (4 * x + 2 * x ^ 2) (5 + x)) := by
  rw [mixedCert5_OOt1_hi_eq]
  exact le_trans (mixedCert5_OOt1_hi_low_nonneg hx) (mixedCert5_OOt1_hi_low_le hx)

private def mixedCert5_ESp_11Exact (x : ℝ) : ℝ :=
    ((-121271038533098571529828750577 / 312500000000000000000000 : ℝ) +
      10719592127176966322662669149 / 39062500000000000000000 * √2) +
    ((-128286538080942267979773 / 390625000000000000 : ℝ) + 1452591588586586054790179 /
      6250000000000000000 * √2) * x +
    ((-19736057823971663133 / 156250000000000 : ℝ) + 1747991632862398521 / 19531250000000 * √2) * x
      ^ 2 +
    ((-24499098418917 / 976562500 : ℝ) + 278396107744391 / 15625000000 * √2) * x ^ 3 +
    ((-3578957057 / 1562500 : ℝ) + 640647618 / 390625 * √2) * x ^ 4 +
    ((-217152 / 3125 : ℝ) + 161356 / 3125 * √2) * x ^ 5

private theorem mixedCert5_ESp_11_eq (x : ℝ) :
    c5EPair (6 / 5) c5M11 ((3 + x) * x) (3 + x) = mixedCert5_ESp_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESp_11Exact, c5EPair, c5M11]
  linear_combination (-(108576 / 3125) * x ^ 5 - (13729248 / 15625) * x ^ 4 -
    (15797981694717 / 1953125000) * x ^ 3 - (1788605740175049 / 48828125000) * x ^ 2 -
    (69752584055938124969073 / 781250000000000000) * x -
    (15801141789104204969073 / 156250000000000000)) * hs2

private def mixedCert5_ESp_11Low (x : ℝ) : ℝ :=
    91275269102219335369837889498632313 / 3906250000000000000000000000000000 +
    169011586865701006501504647996423 / 625000000000000000000000000000 * x +
    502624610682788078102925477 / 1953125000000000000000000 * x ^ 2 +
    172597658046554149616667 / 1562500000000000000000 * x ^ 3 +
    563664291281746733 / 19531250000000000 * x ^ 4 + 275996089244343 / 78125000000000 * x ^ 5

private theorem mixedCert5_ESp_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESp_11Low x ≤ mixedCert5_ESp_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_ESp_11Exact x - mixedCert5_ESp_11Low x =
      10719592127176966322662669149 / 39062500000000000000000 * c5GapLo +
      1452591588586586054790179 / 6250000000000000000 * c5GapLo * x +
      1747991632862398521 / 19531250000000 * c5GapLo * x ^ 2 +
      278396107744391 / 15625000000 * c5GapLo * x ^ 3 + 640647618 / 390625 * c5GapLo * x ^ 4 +
      161356 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_ESp_11Exact mixedCert5_ESp_11Low c5GapLo
    ring
  have hrem : 0 ≤
      10719592127176966322662669149 / 39062500000000000000000 * c5GapLo +
      1452591588586586054790179 / 6250000000000000000 * c5GapLo * x +
      1747991632862398521 / 19531250000000 * c5GapLo * x ^ 2 +
      278396107744391 / 15625000000 * c5GapLo * x ^ 3 + 640647618 / 390625 * c5GapLo * x ^ 4 +
      161356 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_ESp_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESp_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESp_11Low x =
      91275269102219335369837889498632313 / 3906250000000000000000000000000000 * (1 - x) ^ 5 +
      302539752684345593496718699494161063 / 781250000000000000000000000000000 * x * (1 - x) ^ 4 +
      614329158403029467244184604889689813 / 390625000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3
        +
      1069792900769909494016402355685218563 / 390625000000000000000000000000000 * x ^ 3 * (1 - x) ^
        2 +
      1734626965947894080537538701880747313 / 781250000000000000000000000000000 * x ^ 4 * (1 - x) +
      2710873716213378652851760393476276063 / 3906250000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_ESp_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESp_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESp_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESp_11Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESp_11Low x =
      2710873716213378652851760393476276063 / 3906250000000000000000000000000000 +
      780997400212387657851377353276423 / 625000000000000000000000000000 * (x - 1) +
      1557063425437499928965426727 / 1953125000000000000000000 * (x - 1) ^ 2 +
      408169449105581704176667 / 1562500000000000000000 * (x - 1) ^ 3 +
      908659402837175483 / 19531250000000000 * (x - 1) ^ 4 +
      275996089244343 / 78125000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_ESp_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESp_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESp_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESp_11_iv0 hx h0
  exact mixedCert5_ESp_11_tail h0.le

/-- Even scalar pairing (`σσ` entry). -/
theorem mixedCert5_ESp_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5EPair (6 / 5) c5M11 ((3 + x) * x) (3 + x) := by
  rw [mixedCert5_ESp_11_eq]
  exact le_trans (mixedCert5_ESp_11_low_nonneg hx) (mixedCert5_ESp_11_low_le hx)

private def mixedCert5_ESp_22Exact (x : ℝ) : ℝ :=
    ((-2710169787993809317 / 156250000000000 : ℝ) + 59887048331642601 / 4882812500000 * √2) +
    ((-792027197420409 / 78125000000 : ℝ) + 1120614281809359 / 156250000000 * √2) * x +
    ((-1983862099217 / 781250000 : ℝ) + 1405672500747 / 781250000 * √2) * x ^ 2 +
    ((-1377546123 / 3906250 : ℝ) + 1957028403 / 7812500 * √2) * x ^ 3 +
    ((-2010022 / 78125 : ℝ) + 1430022 / 78125 * √2) * x ^ 4 +
    ((-10944 / 15625 : ℝ) + 8132 / 15625 * √2) * x ^ 5

private theorem mixedCert5_ESp_22_eq (x : ℝ) :
    c5EPair (6 / 5) c5M22 ((3 + x) * x) (3 + x) = mixedCert5_ESp_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESp_22Exact, c5EPair, c5M22]
  linear_combination (-(5472 / 15625) * x ^ 5 - (137808 / 15625) * x ^ 4 -
    (202724802 / 1953125) * x ^ 3 - (13685400009 / 19531250) * x ^ 2 -
    (52386759912213 / 19531250000) * x - (17383460367213 / 3906250000)) * hs2

private def mixedCert5_ESp_22Low (x : ℝ) : ℝ :=
    27008611010679761252437 / 488281250000000000000000 +
    73352067949468059622083 / 15625000000000000000000 * x +
    405901558996135609039 / 78125000000000000000 * x ^ 2 +
    1256386346590199511 / 781250000000000000 * x ^ 3 + 616725344373607 / 3906250000000000 * x ^ 4 +
    13909617229821 / 390625000000000 * x ^ 5

private theorem mixedCert5_ESp_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESp_22Low x ≤ mixedCert5_ESp_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_ESp_22Exact x - mixedCert5_ESp_22Low x =
      59887048331642601 / 4882812500000 * c5GapLo + 1120614281809359 / 156250000000 * c5GapLo * x +
      1405672500747 / 781250000 * c5GapLo * x ^ 2 + 1957028403 / 7812500 * c5GapLo * x ^ 3 +
      1430022 / 78125 * c5GapLo * x ^ 4 + 8132 / 15625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_ESp_22Exact mixedCert5_ESp_22Low c5GapLo
    ring
  have hrem : 0 ≤
      59887048331642601 / 4882812500000 * c5GapLo + 1120614281809359 / 156250000000 * c5GapLo * x +
      1405672500747 / 781250000 * c5GapLo * x ^ 2 + 1957028403 / 7812500 * c5GapLo * x ^ 3 +
      1430022 / 78125 * c5GapLo * x ^ 4 + 8132 / 15625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_ESp_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESp_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESp_22Low x =
      27008611010679761252437 / 488281250000000000000000 * (1 - x) ^ 5 +
      1941836142779420535561823 / 390625000000000000000000 * x * (1 - x) ^ 4 +
      2395195869503230524355699 / 97656250000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      8967797819371390462208473 / 195312500000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1856227938119889919225381 / 48828125000000000000000 * x ^ 4 * (1 - x) +
      22943458537441024001245123 / 1953125000000000000000000 * x ^ 5 := by
    unfold mixedCert5_ESp_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESp_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESp_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESp_22Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESp_22Low x =
      22943458537441024001245123 / 1953125000000000000000000 +
      323745401299276185897683 / 15625000000000000000000 * (x - 1) +
      884643738757670302339 / 78125000000000000000 * (x - 1) ^ 2 +
      2027958966685505111 / 781250000000000000 * (x - 1) ^ 3 +
      1312206205864657 / 3906250000000000 * (x - 1) ^ 4 +
      13909617229821 / 390625000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_ESp_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESp_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESp_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESp_22_iv0 hx h0
  exact mixedCert5_ESp_22_tail h0.le

/-- Even scalar pairing (`εε` entry). -/
theorem mixedCert5_ESp_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5EPair (6 / 5) c5M22 ((3 + x) * x) (3 + x) := by
  rw [mixedCert5_ESp_22_eq]
  exact le_trans (mixedCert5_ESp_22_low_nonneg hx) (mixedCert5_ESp_22_low_le hx)

private def mixedCert5_ESp_detExact (x : ℝ) : ℝ :=
    (9968623275841343852760596944333223249672251336720128245093583 /
      2500000000000000000000000000000000000000000000000000 +
      (-440555069734225118361328318482615043926591103460079705307137 /
      156250000000000000000000000000000000000000000000000 : ℝ) * √2) +
    (1673901262331247054442006462458100080205901528708502837 /
      195312500000000000000000000000000000000000000 +
      (-75752122300413923252797466829289914187306088328722939641 /
      12500000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (4802351197357418136725821635163797204560444248327463 /
      625000000000000000000000000000000000000000 +
      (-212235936203103156659628808022694782166100202355957 /
      39062500000000000000000000000000000000000 : ℝ) * √2) * x ^ 2 +
    (58204286047335806214036348163900611386799711 / 15258789062500000000000000000000000 +
      (-10536099731397472349159630445979516221303514467 / 3906250000000000000000000000000000000 : ℝ)
      * √2) * x ^ 3 +
    (461400405891731228325182848911430346485963 / 390625000000000000000000000000000 +
      (-20391195261529043349437764247204985560457 / 24414062500000000000000000000000 : ℝ) * √2) * x
      ^ 4 +
    (185130212057760161266746513100376061 / 762939453125000000000000000 +
      (-8378012887829173838801757804064375823 / 48828125000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (16558269921773168286699249084867 / 488281250000000000000000 + (-731772211543795754241975112413
      / 30517578125000000000000 : ℝ) * √2) * x ^ 6 +
    (608785058045318169125763 / 190734863281250000 + (-13774880616272667481874517 /
      6103515625000000000 : ℝ) * √2) * x ^ 7 +
    (234593824953321787167 / 1220703125000000 + (-10366983811562113863 / 76293945312500 : ℝ) * √2) *
      x ^ 8 +
    (201394722245328 / 30517578125 + (-142374482540886 / 30517578125 : ℝ) * √2) * x ^ 9 +
    (23713159104 / 244140625 + (-16747140096 / 244140625 : ℝ) * √2) * x ^ 10

private theorem mixedCert5_ESp_det_eq (x : ℝ) :
    c5EPair (6 / 5) c5M11 ((3 + x) * x) (3 + x) * c5EPair (6 / 5) c5M22 ((3 + x) * x) (3 + x) -
      c5EPair (6 / 5) c5M12 ((3 + x) * x) (3 + x) ^ 2 = mixedCert5_ESp_detExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESp_detExact, c5EPair, c5M11, c5M12, c5M22]
  linear_combination ((2817275904 / 244140625) * x ^ 10 * √2 ^ 2 -
    (8373570048 / 244140625) * x ^ 10 * √2 + (11856579552 / 244140625) * x ^ 10 +
    (142096716288 / 244140625) * x ^ 9 * √2 ^ 2 - (61274470620672 / 30517578125) * x ^ 9 * √2 +
    (100697361122664 / 30517578125) * x ^ 9 +
    (254207663608507218 / 19073486328125) * x ^ 8 * √2 ^ 2 -
    (1968951607596704907 / 38146972656250) * x ^ 8 * √2 +
    (57446181722397816753 / 610351562500000) * x ^ 8 +
    (35177638097575772433 / 190734863281250) * x ^ 7 * √2 ^ 2 -
    (37121960550439991936403 / 47683715820312500) * x ^ 7 * √2 +
    (2331864178188962037703677 / 1525878906250000000) * x ^ 7 +
    (26080354075126951528065457821 / 15258789062500000000000) * x ^ 6 * √2 ^ 2 -
    (469461253371070652309414842983 / 61035156250000000000000) * x ^ 6 * √2 +
    (15554755561800474801476102277477 / 976562500000000000000000) * x ^ 6 +
    (335794006773280800021309388911 / 30517578125000000000000) * x ^ 5 * √2 ^ 2 -
    (39693931668512899102626945073686189 / 762939453125000000000000000) * x ^ 5 * √2 +
    (684853386618156257728416495086757369 / 6103515625000000000000000000) * x ^ 5 +
    (59999636304271744035452450243719406379 / 1220703125000000000000000000000) * x ^ 4 * √2 ^ 2 -
    (1181516537476537649357938973237590012017 / 4882812500000000000000000000000) * x ^ 4 * √2 +
    (210601465684409792533380405911975978334831 / 390625000000000000000000000000000) * x ^ 4 +
    (3608933229501730989096198604381255284291 / 24414062500000000000000000000000) * x ^ 3 * √2 ^ 2 -
    (22969452174066459359815477265222456809225953 / 30517578125000000000000000000000000) * x ^ 3 *
      √2 +
    (1681965860455370448851686354053592532710134627 / 976562500000000000000000000000000000) * x ^ 3
      +
    (1098708759474050342388359894037164624828218336551 / 3906250000000000000000000000000000000000) *
      x ^ 2 * √2 ^ 2 -
    (22996171729569476476775706894510630355535345639973 / 15625000000000000000000000000000000000000)
      * x ^ 2 * √2 +
    (4299660104127527296445750968976538484312888572945147 /
      1250000000000000000000000000000000000000000) * x ^ 2 +
    (117553381097076299172357805414763304319018336551 / 390625000000000000000000000000000000000) * x
      * √2 ^ 2 -
    (313820551594590953678352637665483233776654151577518913 /
      195312500000000000000000000000000000000000000) * x * √2 +
    (2978908772103522900145102903546519709433430464689763549 /
      781250000000000000000000000000000000000000000) * x +
    (21338373989554418359595552015813700922618336551 / 156250000000000000000000000000000000000) * √2
      ^ 2 -
    (28833317756958779116607234966002105946847529079206413 /
      39062500000000000000000000000000000000000000) * √2 +
    (69047081395976169120833542915886894675080999925349933802119 /
      39062500000000000000000000000000000000000000000000)) * hs2

private def mixedCert5_ESp_detLow (x : ℝ) : ℝ :=
    7333808317544301985537611786745556045555677557860106434564697 /
      7812500000000000000000000000000000000000000000000000000000000 +
    102644299826619889536601421613227152604325898631113783584721 /
      625000000000000000000000000000000000000000000000000000000 * x +
    521599685357756348723774450675523455273730480985795117 /
      1953125000000000000000000000000000000000000000000000 * x ^ 2 +
    104669369294208035847883277836559104318720503152427 /
      195312500000000000000000000000000000000000000000 * x ^ 3 +
    1023812001880464105015541101753391116633459617 / 1220703125000000000000000000000000000000000 * x
      ^ 4 +
    1705996710152080382153186611046425201283063 / 2441406250000000000000000000000000000000 * x ^ 5 +
    484198639033246252022377564890608853 / 1525878906250000000000000000000000 * x ^ 6 +
    24943487600126752873561664406477 / 305175781250000000000000000000 * x ^ 7 +
    49247614878200955054336303 / 3814697265625000000000000 * x ^ 8 +
    1169952479312398463283 / 762939453125000000000 * x ^ 9 +
    1422189900337149 / 11920928955078125 * x ^ 10

private theorem mixedCert5_ESp_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESp_detLow x ≤ mixedCert5_ESp_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_ESp_detExact x - mixedCert5_ESp_detLow x =
      440555069734225118361328318482615043926591103460079705307137 /
        156250000000000000000000000000000000000000000000000 * c5GapHi +
      75752122300413923252797466829289914187306088328722939641 /
        12500000000000000000000000000000000000000000000 * c5GapHi * x +
      212235936203103156659628808022694782166100202355957 /
        39062500000000000000000000000000000000000 * c5GapHi * x ^ 2 +
      10536099731397472349159630445979516221303514467 / 3906250000000000000000000000000000000 *
        c5GapHi * x ^ 3 +
      20391195261529043349437764247204985560457 / 24414062500000000000000000000000 * c5GapHi * x ^ 4
        +
      8378012887829173838801757804064375823 / 48828125000000000000000000000 * c5GapHi * x ^ 5 +
      731772211543795754241975112413 / 30517578125000000000000 * c5GapHi * x ^ 6 +
      13774880616272667481874517 / 6103515625000000000 * c5GapHi * x ^ 7 +
      10366983811562113863 / 76293945312500 * c5GapHi * x ^ 8 +
      142374482540886 / 30517578125 * c5GapHi * x ^ 9 +
      16747140096 / 244140625 * c5GapHi * x ^ 10 := by
    unfold mixedCert5_ESp_detExact mixedCert5_ESp_detLow c5GapHi
    ring
  have hrem : 0 ≤
      440555069734225118361328318482615043926591103460079705307137 /
        156250000000000000000000000000000000000000000000000 * c5GapHi +
      75752122300413923252797466829289914187306088328722939641 /
        12500000000000000000000000000000000000000000000 * c5GapHi * x +
      212235936203103156659628808022694782166100202355957 /
        39062500000000000000000000000000000000000 * c5GapHi * x ^ 2 +
      10536099731397472349159630445979516221303514467 / 3906250000000000000000000000000000000 *
        c5GapHi * x ^ 3 +
      20391195261529043349437764247204985560457 / 24414062500000000000000000000000 * c5GapHi * x ^ 4
        +
      8378012887829173838801757804064375823 / 48828125000000000000000000000 * c5GapHi * x ^ 5 +
      731772211543795754241975112413 / 30517578125000000000000 * c5GapHi * x ^ 6 +
      13774880616272667481874517 / 6103515625000000000 * c5GapHi * x ^ 7 +
      10366983811562113863 / 76293945312500 * c5GapHi * x ^ 8 +
      142374482540886 / 30517578125 * c5GapHi * x ^ 9 +
      16747140096 / 244140625 * c5GapHi * x ^ 10 := by
    positivity
  linarith

private theorem mixedCert5_ESp_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESp_detLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESp_detLow x =
      7333808317544301985537611786745556045555677557860106434564697 /
        7812500000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      135639183100819163906289388803279496800963050846752335915465947 /
        781250000000000000000000000000000000000000000000000000000000 * x * (1 - x) ^ 9 +
      2792780769243051311422390052918739702226318202009437182167304773 /
        1562500000000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 8 +
      1698698915582519778070281666886020003473038280214673478231805341 /
        195312500000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 7 +
      20359559953911711879696391049022195635046258215170870821921563637 /
        781250000000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 - x) ^ 6 +
      103261765498729035300584280751949581651791205592560435543861469661 /
        1953125000000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 - x) ^ 5 +
      58385089746048171827310107735368691338893435295257526425719416137 /
        781250000000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 - x) ^ 4 +
      14205669768090374458468269393662078171677851349995714793602620341 /
        195312500000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 - x) ^ 3 +
      72526067864584929279853339360987226902881967124910528101335972273 /
        1562500000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 - x) ^ 2 +
      13627550990115962947061330812174693501513719393860390546162675947 /
        781250000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 - x) +
      22806569143316532399094834914276535275363314609287042869243577197 /
        7812500000000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_ESp_detLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESp_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESp_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESp_detLow x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESp_detLow x =
      22806569143316532399094834914276535275363314609287042869243577197 /
        7812500000000000000000000000000000000000000000000000000000000 +
      7343214522560455561626803281681473419079676172341321858464721 /
        625000000000000000000000000000000000000000000000000000000 * (x - 1) +
      40611590415432984780753623712914451692381061898758605117 /
        1953125000000000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      4092146615400485495117597400582513043670585058032427 /
        195312500000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      15960867474395296462476657412163540355841117117 / 1220703125000000000000000000000000000000000
        * (x - 1) ^ 4 +
      12854967570466460298899889553804406190083063 / 2441406250000000000000000000000000000000 * (x -
        1) ^ 5 +
      2143574472719078806157146412717303853 / 1525878906250000000000000000000000 * (x - 1) ^ 6 +
      77678244198109623707612098326477 / 305175781250000000000000000000 * (x - 1) ^ 7 +
      122375011012113831502071303 / 3814697265625000000000000 * (x - 1) ^ 8 +
      2080154015528173823283 / 762939453125000000000 * (x - 1) ^ 9 +
      1422189900337149 / 11920928955078125 * (x - 1) ^ 10 := by
    unfold mixedCert5_ESp_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESp_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESp_detLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESp_det_iv0 hx h0
  exact mixedCert5_ESp_det_tail h0.le

/-- Even scalar pairing (determinant). -/
theorem mixedCert5_ESp_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5EPair (6 / 5) c5M11 ((3 + x) * x) (3 + x) * c5EPair (6 / 5) c5M22 ((3 + x) * x) (3 + x) -
      c5EPair (6 / 5) c5M12 ((3 + x) * x) (3 + x) ^ 2 := by
  rw [mixedCert5_ESp_det_eq]
  exact le_trans (mixedCert5_ESp_det_low_nonneg hx) (mixedCert5_ESp_det_low_le hx)

private def mixedCert5_ESt_lo_11Exact (x : ℝ) : ℝ :=
    ((-562633404009208547520904211 / 62500000000000000000000 : ℝ) + 1755682421011578329897 /
      250000000000000000 * √2) +
    ((-106277626918107927 / 19531250000000 : ℝ) + 5482050849349978329897 / 1250000000000000000 * √2)
      * x +
    ((-249198622230607927 / 195312500000000 : ℝ) + 15757631606269 / 15625000000 * √2) * x ^ 2 +
    ((-91469437 / 625000 : ℝ) + 8225460535423 / 78125000000 * √2) * x ^ 3 +
    ((-91469437 / 12500000 : ℝ) + 1427 / 250 * √2) * x ^ 4 + (0 + 1427 / 6250 * √2) * x ^ 5

private theorem mixedCert5_ESt_lo_11_eq (x : ℝ) :
    (c5M11 (0) (5 + x)) = mixedCert5_ESt_lo_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_lo_11Exact, c5M11]
  ring

private def mixedCert5_ESt_lo_11Low (x : ℝ) : ℝ :=
    23237627497233613885631460117589 / 25000000000000000000000000000 +
    95102253799380972480593944517589 / 125000000000000000000000000000 * x +
    234876654996715355449753 / 1562500000000000000000 * x ^ 2 +
    19887822093440840483251 / 7812500000000000000000 * x ^ 3 +
    18869401350199 / 25000000000000 * x ^ 4 + 201808275350199 / 625000000000000 * x ^ 5

private theorem mixedCert5_ESt_lo_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_lo_11Low x ≤ mixedCert5_ESt_lo_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_ESt_lo_11Exact x - mixedCert5_ESt_lo_11Low x =
      1755682421011578329897 / 250000000000000000 * c5GapLo +
      5482050849349978329897 / 1250000000000000000 * c5GapLo * x +
      15757631606269 / 15625000000 * c5GapLo * x ^ 2 +
      8225460535423 / 78125000000 * c5GapLo * x ^ 3 + 1427 / 250 * c5GapLo * x ^ 4 +
      1427 / 6250 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_ESt_lo_11Exact mixedCert5_ESt_lo_11Low c5GapLo
    ring
  have hrem : 0 ≤
      1755682421011578329897 / 250000000000000000 * c5GapLo +
      5482050849349978329897 / 1250000000000000000 * c5GapLo * x +
      15757631606269 / 15625000000 * c5GapLo * x ^ 2 +
      8225460535423 / 78125000000 * c5GapLo * x ^ 3 + 1427 / 250 * c5GapLo * x ^ 4 +
      1427 / 6250 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_ESt_lo_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_lo_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_lo_11Low x =
      23237627497233613885631460117589 / 25000000000000000000000000000 * (1 - x) ^ 5 +
      338021470615110659810690223728657 / 62500000000000000000000000000 * x * (1 - x) ^ 4 +
      780540261229470906319964511974903 / 62500000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      223647937501334158490101176123123 / 15625000000000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1018450857141317024266567033010081 / 125000000000000000000000000000 * x ^ 4 * (1 - x) +
      115266718750301179296231750552767 / 62500000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_ESt_lo_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_lo_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_lo_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_lo_11Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_lo_11Low x =
      115266718750301179296231750552767 / 62500000000000000000000000000 +
      134216330361694768695750472517589 / 125000000000000000000000000000 * (x - 1) +
      647326451607148649349259 / 3906250000000000000000 * (x - 1) ^ 2 +
      68700608199964465483251 / 7812500000000000000000 * (x - 1) ^ 3 +
      148077641050597 / 62500000000000 * (x - 1) ^ 4 +
      201808275350199 / 625000000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_ESt_lo_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_lo_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_lo_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_lo_11_iv0 hx h0
  exact mixedCert5_ESt_lo_11_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `lo` (`σσ` entry). -/
theorem mixedCert5_ESt_lo_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M11 (0) (5 + x)) := by
  rw [mixedCert5_ESt_lo_11_eq]
  exact le_trans (mixedCert5_ESt_lo_11_low_nonneg hx) (mixedCert5_ESt_lo_11_low_le hx)

private def mixedCert5_ESt_lo_22Exact (x : ℝ) : ℝ :=
    ((-12749306611738031 / 31250000000000 : ℝ) + 1931495596357 / 6250000000 * √2) +
    ((-65934681049 / 312500000 : ℝ) + 5301436746357 / 31250000000 * √2) * x +
    ((-128941681049 / 3125000000 : ℝ) + 217196469 / 6250000 * √2) * x ^ 2 +
    ((-63007 / 15625 : ℝ) + 97398823 / 31250000 * √2) * x ^ 3 +
    ((-63007 / 312500 : ℝ) + 3 / 25 * √2) * x ^ 4 + (0 + 3 / 625 * √2) * x ^ 5

private theorem mixedCert5_ESt_lo_22_eq (x : ℝ) :
    (c5M22 (0) (5 + x)) = mixedCert5_ESt_lo_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_lo_22Exact, c5M22]
  ring

private def mixedCert5_ESt_lo_22Low (x : ℝ) : ℝ :=
    18168594567839436428609 / 625000000000000000000 +
    90389564184475508978609 / 3125000000000000000000 * x +
    4927883006067527153 / 625000000000000000 * x ^ 2 +
    1172873644547509051 / 3125000000000000000 * x ^ 3 + (-79791931289 / 2500000000000 : ℝ) * x ^ 4 +
    424264068711 / 62500000000000 * x ^ 5

private theorem mixedCert5_ESt_lo_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_lo_22Low x ≤ mixedCert5_ESt_lo_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_ESt_lo_22Exact x - mixedCert5_ESt_lo_22Low x =
      1931495596357 / 6250000000 * c5GapLo + 5301436746357 / 31250000000 * c5GapLo * x +
      217196469 / 6250000 * c5GapLo * x ^ 2 + 97398823 / 31250000 * c5GapLo * x ^ 3 +
      3 / 25 * c5GapLo * x ^ 4 + 3 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_ESt_lo_22Exact mixedCert5_ESt_lo_22Low c5GapLo
    ring
  have hrem : 0 ≤
      1931495596357 / 6250000000 * c5GapLo + 5301436746357 / 31250000000 * c5GapLo * x +
      217196469 / 6250000 * c5GapLo * x ^ 2 + 97398823 / 31250000 * c5GapLo * x ^ 3 +
      3 / 25 * c5GapLo * x ^ 4 + 3 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_ESt_lo_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_lo_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_lo_22Low x =
      18168594567839436428609 / 625000000000000000000 * (1 - x) ^ 5 +
      272302214190230709846917 / 1562500000000000000000 * x * (1 - x) ^ 4 +
      647313700080105746554943 / 1562500000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      190732279029298161456013 / 390625000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      891937373399884622026661 / 3125000000000000000000 * x ^ 4 * (1 - x) +
      103483149493941067968827 / 1562500000000000000000 * x ^ 5 := by
    unfold mixedCert5_ESt_lo_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_lo_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_lo_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_lo_22Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_lo_22Low x =
      103483149493941067968827 / 1562500000000000000000 +
      142894121539526057661609 / 3125000000000000000000 * (x - 1) +
      13885864256834081459 / 1562500000000000000 * (x - 1) ^ 2 +
      986046022458009051 / 3125000000000000000 * (x - 1) ^ 3 +
      12652206133 / 6250000000000 * (x - 1) ^ 4 + 424264068711 / 62500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_ESt_lo_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_lo_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_lo_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_lo_22_iv0 hx h0
  exact mixedCert5_ESt_lo_22_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `lo` (`εε` entry). -/
theorem mixedCert5_ESt_lo_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M22 (0) (5 + x)) := by
  rw [mixedCert5_ESt_lo_22_eq]
  exact le_trans (mixedCert5_ESt_lo_22_low_nonneg hx) (mixedCert5_ESt_lo_22_low_le hx)

private def mixedCert5_ESt_lo_detExact (x : ℝ) : ℝ :=
    (237718162313925565633517248684410297794766633540675056199 /
      100000000000000000000000000000000000000000000000000 +
      (-167241214204349245836707753356451087340555456923073 /
      100000000000000000000000000000000000000000000 : ℝ) * √2) +
    (18021840030930981645424654470808713970828996087 / 6250000000000000000000000000000000000000 +
      (-1011026866510460806623792931667576230386971456923073 /
      500000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (96420843629756436699939989795981578395828996087 / 62500000000000000000000000000000000000000 +
      (-336664668355978134809202425567200964321203 / 312500000000000000000000000000000000 : ℝ) * √2)
      * x ^ 2 +
    (6005791737392037765448476745006914577 / 12500000000000000000000000000000 +
      (-521979811533245190768040732912175321440401 / 1562500000000000000000000000000000000 : ℝ) *
      √2) * x ^ 3 +
    (24164862739974722421787793405006914577 / 250000000000000000000000000000000 +
      (-83764230879895956990564790926773 / 1250000000000000000000000000 : ℝ) * √2) * x ^ 4 +
    (4110616212773058092450897499 / 312500000000000000000000 + (-284989196361224254444404790926773 /
      31250000000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (3841322674900445020816965833 / 3125000000000000000000000 + (-3339526028159103718173 /
      3906250000000000000 : ℝ) * √2) * x ^ 6 +
    (121890825884689671 / 1562500000000000 + (-1065799403767371959739 / 19531250000000000000 : ℝ) *
      √2) * x ^ 7 +
    (201819825884689671 / 62500000000000000 + (-141293821653 / 62500000000 : ℝ) * √2) * x ^ 8 +
    (26643 / 312500 + (-15699313517 / 312500000000 : ℝ) * √2) * x ^ 9 +
    (26643 / 15625000 + 0 * √2) * x ^ 10

private theorem mixedCert5_ESt_lo_det_eq (x : ℝ) :
    (c5M11 (0) (5 + x)) * (c5M22 (0) (5 + x)) - (c5M12 (0) (5 + x)) ^ 2 = mixedCert5_ESt_lo_detExact
      x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_lo_detExact, c5M11, c5M12, c5M22]
  linear_combination ((26643 / 31250000) * x ^ 10 + (26643 / 625000) * x ^ 9 +
    (2137439364599437 / 1562500000000000) * x ^ 8 + (1138326864599437 / 39062500000000) * x ^ 7 +
    (1321274459364563384472770433 / 3125000000000000000000000) * x ^ 6 +
    (1336011157215266553418311299 / 312500000000000000000000) * x ^ 5 +
    (1883262176259218857222712548469717153 / 62500000000000000000000000000000) * x ^ 4 +
    (452585321193249134858860383469717153 / 3125000000000000000000000000000) * x ^ 3 +
    (4514672820650093656795956316429080108427386871 / 10000000000000000000000000000000000000000) * x
      ^ 2 +
    (820703231081931250618517108913605660427386871 / 1000000000000000000000000000000000000000) * x +
    (263436715920424918019698173034737048427386871 / 400000000000000000000000000000000000000)) * hs2

private def mixedCert5_ESt_lo_detLow (x : ℝ) : ℝ :=
    60168449861808069456019651960860180632759027877367762610313 /
      5000000000000000000000000000000000000000000000000000000 +
    596964796241551738158492765181511147527458846272110952660313 /
      25000000000000000000000000000000000000000000000000000000 * x +
    299423909279654375089495255598991207054260361892843 /
      15625000000000000000000000000000000000000000000 * x ^ 2 +
    626651920756651482149300999059537455782445446714281 /
      78125000000000000000000000000000000000000000000 * x ^ 3 +
    118190117359757442477653500014151341870013 / 62500000000000000000000000000000000000 * x ^ 4 +
    401301732574276153460425143235462697620013 / 1562500000000000000000000000000000000000 * x ^ 5 +
    3942517134096900665793270805913 / 195312500000000000000000000000 * x ^ 6 +
    818367598714289775349343749059 / 976562500000000000000000000000 * x ^ 7 +
    100009351125808039293 / 3125000000000000000000 * x ^ 8 +
    222040895210147165477 / 15625000000000000000000 * x ^ 9 + 26643 / 15625000 * x ^ 10

private theorem mixedCert5_ESt_lo_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_lo_detLow x ≤ mixedCert5_ESt_lo_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_ESt_lo_detExact x - mixedCert5_ESt_lo_detLow x =
      167241214204349245836707753356451087340555456923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      1011026866510460806623792931667576230386971456923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      336664668355978134809202425567200964321203 / 312500000000000000000000000000000000 * c5GapHi *
        x ^ 2 +
      521979811533245190768040732912175321440401 / 1562500000000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      83764230879895956990564790926773 / 1250000000000000000000000000 * c5GapHi * x ^ 4 +
      284989196361224254444404790926773 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      3339526028159103718173 / 3906250000000000000 * c5GapHi * x ^ 6 +
      1065799403767371959739 / 19531250000000000000 * c5GapHi * x ^ 7 +
      141293821653 / 62500000000 * c5GapHi * x ^ 8 +
      15699313517 / 312500000000 * c5GapHi * x ^ 9 := by
    unfold mixedCert5_ESt_lo_detExact mixedCert5_ESt_lo_detLow c5GapHi
    ring
  have hrem : 0 ≤
      167241214204349245836707753356451087340555456923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      1011026866510460806623792931667576230386971456923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      336664668355978134809202425567200964321203 / 312500000000000000000000000000000000 * c5GapHi *
        x ^ 2 +
      521979811533245190768040732912175321440401 / 1562500000000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      83764230879895956990564790926773 / 1250000000000000000000000000 * c5GapHi * x ^ 4 +
      284989196361224254444404790926773 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      3339526028159103718173 / 3906250000000000000 * c5GapHi * x ^ 6 +
      1065799403767371959739 / 19531250000000000000 * c5GapHi * x ^ 7 +
      141293821653 / 62500000000 * c5GapHi * x ^ 8 +
      15699313517 / 312500000000 * c5GapHi * x ^ 9 := by
    positivity
  linarith

private theorem mixedCert5_ESt_lo_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_lo_detLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_lo_detLow x =
      60168449861808069456019651960860180632759027877367762610313 /
        5000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      3605387289331955210959475363224520179165410240140499083175963 /
        25000000000000000000000000000000000000000000000000000000 * x * (1 - x) ^ 9 +
      9694831319964114135587024493392763450702363733942646980631621 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 8 +
      15406239308800602180687711578604162281697212591848403045489767 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 7 +
      64093541362178068617574454961441978285217534785766413302147471 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 - x) ^ 6 +
      91179685720320011385509331350614833332152951495644031022096909 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 - x) ^ 5 +
      22461270689760928712164292417316791359840877809590061747003511 /
        3125000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 - x) ^ 4 +
      30276191330094961177587540165945741140441595830519164397413523 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 - x) ^ 3 +
      53430366412051697688412830830824290730287477432923075603091693 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 - x) ^ 2 +
      13935275795627493611370319841182416134129923683185766544458467 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 - x) +
      815818790038995893559618772501905341069189257818034242855939 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_ESt_lo_detLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_lo_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_lo_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_lo_detLow x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_lo_detLow x =
      815818790038995893559618772501905341069189257818034242855939 /
        12500000000000000000000000000000000000000000000000000000 +
      2381100005152424259822055608855690687253861473174918312660313 /
        25000000000000000000000000000000000000000000000000000000 * (x - 1) +
      2244648992052946260071315289615665967726871074803529 /
        39062500000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      1452334196259316381029615939692694713942516946714281 /
        78125000000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      548704978405399627221848416318796103485039 / 156250000000000000000000000000000000000 * (x - 1)
        ^ 4 +
      624309087038898001255454291887669097620013 / 1562500000000000000000000000000000000000 * (x -
        1) ^ 5 +
      13915822379344312359489880136489 / 488281250000000000000000000000 * (x - 1) ^ 6 +
      1767805490751640995905093749059 / 976562500000000000000000000000 * (x - 1) ^ 7 +
      1848674906260182342879 / 7812500000000000000000 * (x - 1) ^ 8 +
      488470895210147165477 / 15625000000000000000000 * (x - 1) ^ 9 +
      26643 / 15625000 * (x - 1) ^ 10 := by
    unfold mixedCert5_ESt_lo_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_lo_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_lo_detLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_lo_det_iv0 hx h0
  exact mixedCert5_ESt_lo_det_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `lo` (determinant). -/
theorem mixedCert5_ESt_lo_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M11 (0) (5 + x)) * (c5M22 (0) (5 + x)) - (c5M12 (0) (5 + x)) ^ 2 := by
  rw [mixedCert5_ESt_lo_det_eq]
  exact le_trans (mixedCert5_ESt_lo_det_low_nonneg hx) (mixedCert5_ESt_lo_det_low_le hx)

private def mixedCert5_ESt_mid_11Exact (x : ℝ) : ℝ :=
    ((-562633404009208547520904211 / 62500000000000000000000 : ℝ) + 1755682421011578329897 /
      250000000000000000 * √2) +
    ((-9895310528327027961 / 1562500000000000 : ℝ) + 6616168983338218329897 / 1250000000000000000 *
      √2) * x +
    ((-3032964106720994683 / 1562500000000000 : ℝ) + 142776470830953 / 78125000000 * √2) * x ^ 2 +
    ((-19113754879 / 62500000 : ℝ) + 14767195130187 / 39062500000 * √2) * x ^ 3 +
    ((-153003121 / 7812500 : ℝ) + 57409 / 1250 * √2) * x ^ 4 + (0 + 7696 / 3125 * √2) * x ^ 5

private theorem mixedCert5_ESt_mid_11_eq (x : ℝ) :
    bern2Mid (fun C => c5M11 C (5 + x)) (0) ((3 + x) * x) = mixedCert5_ESt_mid_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_mid_11Exact, bern2Mid, c5M11]
  ring

private def mixedCert5_ESt_mid_11Low (x : ℝ) : ℝ :=
    23237627497233613885631460117589 / 25000000000000000000000000000 +
    144042748450702055009246824517589 / 125000000000000000000000000000 * x +
    5026821610040870204203861 / 7812500000000000000000 * x ^ 2 +
    893787083189967319426319 / 3906250000000000000000 * x ^ 3 +
    5670808704209933 / 125000000000000 * x ^ 4 + 68023672349997 / 19531250000000 * x ^ 5

private theorem mixedCert5_ESt_mid_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_mid_11Low x ≤ mixedCert5_ESt_mid_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_ESt_mid_11Exact x - mixedCert5_ESt_mid_11Low x =
      1755682421011578329897 / 250000000000000000 * c5GapLo +
      6616168983338218329897 / 1250000000000000000 * c5GapLo * x +
      142776470830953 / 78125000000 * c5GapLo * x ^ 2 +
      14767195130187 / 39062500000 * c5GapLo * x ^ 3 + 57409 / 1250 * c5GapLo * x ^ 4 +
      7696 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_ESt_mid_11Exact mixedCert5_ESt_mid_11Low c5GapLo
    ring
  have hrem : 0 ≤
      1755682421011578329897 / 250000000000000000 * c5GapLo +
      6616168983338218329897 / 1250000000000000000 * c5GapLo * x +
      142776470830953 / 78125000000 * c5GapLo * x ^ 2 +
      14767195130187 / 39062500000 * c5GapLo * x ^ 3 + 57409 / 1250 * c5GapLo * x ^ 4 +
      7696 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_ESt_mid_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_mid_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_mid_11Low x =
      23237627497233613885631460117589 / 25000000000000000000000000000 * (1 - x) ^ 5 +
      362491717940771201075016663728657 / 62500000000000000000000000000 * x * (1 - x) ^ 4 +
      909240757212571418792911039974903 / 62500000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      287003311188741718545060186123123 / 15625000000000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1461272300543978178422843545010081 / 125000000000000000000000000000 * x ^ 4 * (1 - x) +
      187683689283426457863154054552767 / 62500000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_ESt_mid_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_mid_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_mid_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_mid_11Low x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_mid_11Low x =
      187683689283426457863154054552767 / 62500000000000000000000000000 +
      415564592290286400208697000517589 / 125000000000000000000000000000 * (x - 1) +
      511527682506375479830471 / 312500000000000000000 * (x - 1) ^ 2 +
      1738685515916202944426319 / 3906250000000000000000 * (x - 1) ^ 3 +
      7847566219409837 / 125000000000000 * (x - 1) ^ 4 +
      68023672349997 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_ESt_mid_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_mid_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_mid_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_mid_11_iv0 hx h0
  exact mixedCert5_ESt_mid_11_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `mid` (`σσ` entry). -/
theorem mixedCert5_ESt_mid_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5M11 C (5 + x)) (0) ((3 + x) * x) := by
  rw [mixedCert5_ESt_mid_11_eq]
  exact le_trans (mixedCert5_ESt_mid_11_low_nonneg hx) (mixedCert5_ESt_mid_11_low_le hx)

private def mixedCert5_ESt_mid_22Exact (x : ℝ) : ℝ :=
    ((-12749306611738031 / 31250000000000 : ℝ) + 1931495596357 / 6250000000 * √2) +
    ((-1376209394093 / 6250000000 : ℝ) + 5561093923857 / 31250000000 * √2) * x +
    ((-301319286469 / 6250000000 : ℝ) + 1317466173 / 31250000 * √2) * x ^ 2 +
    ((-89293 / 15625 : ℝ) + 347218603 / 62500000 * √2) * x ^ 3 +
    ((-103447 / 312500 : ℝ) + 1491 / 3125 * √2) * x ^ 4 + (0 + 77 / 3125 * √2) * x ^ 5

private theorem mixedCert5_ESt_mid_22_eq (x : ℝ) :
    bern2Mid (fun C => c5M22 C (5 + x)) (0) ((3 + x) * x) = mixedCert5_ESt_mid_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_mid_22Exact, bern2Mid, c5M22]
  ring

private def mixedCert5_ESt_mid_22Low (x : ℝ) : ℝ :=
    18168594567839436428609 / 625000000000000000000 +
    98352747826696950046109 / 3125000000000000000000 * x +
    35658209747530071001 / 3125000000000000000 * x ^ 2 +
    13386925746976476911 / 6250000000000000000 * x ^ 3 + 107412242149367 / 312500000000000 * x ^ 4 +
    10889444430249 / 312500000000000 * x ^ 5

private theorem mixedCert5_ESt_mid_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_mid_22Low x ≤ mixedCert5_ESt_mid_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_ESt_mid_22Exact x - mixedCert5_ESt_mid_22Low x =
      1931495596357 / 6250000000 * c5GapLo + 5561093923857 / 31250000000 * c5GapLo * x +
      1317466173 / 31250000 * c5GapLo * x ^ 2 + 347218603 / 62500000 * c5GapLo * x ^ 3 +
      1491 / 3125 * c5GapLo * x ^ 4 + 77 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_ESt_mid_22Exact mixedCert5_ESt_mid_22Low c5GapLo
    ring
  have hrem : 0 ≤
      1931495596357 / 6250000000 * c5GapLo + 5561093923857 / 31250000000 * c5GapLo * x +
      1317466173 / 31250000 * c5GapLo * x ^ 2 + 347218603 / 62500000 * c5GapLo * x ^ 3 +
      1491 / 3125 * c5GapLo * x ^ 4 + 77 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_ESt_mid_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_mid_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_mid_22Low x =
      18168594567839436428609 / 625000000000000000000 * (1 - x) ^ 5 +
      276283806011341430380667 / 1562500000000000000000 * x * (1 - x) ^ 4 +
      668749464723144846307943 / 1562500000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      403053576867057993291401 / 781250000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      969061532913834070813661 / 3125000000000000000000 * x ^ 4 * (1 - x) +
      116365205076354300822827 / 1562500000000000000000 * x ^ 5 := by
    unfold mixedCert5_ESt_mid_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_mid_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_mid_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_mid_22Low x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_mid_22Low x =
      116365205076354300822827 / 1562500000000000000000 +
      194590517849708937414609 / 3125000000000000000000 * (x - 1) +
      25308910935992682547 / 1250000000000000000 * (x - 1) ^ 2 +
      24157794004975636911 / 6250000000000000000 * (x - 1) ^ 3 +
      40464866075153 / 78125000000000 * (x - 1) ^ 4 +
      10889444430249 / 312500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_ESt_mid_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_mid_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_mid_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_mid_22_iv0 hx h0
  exact mixedCert5_ESt_mid_22_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `mid` (`εε` entry). -/
theorem mixedCert5_ESt_mid_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5M22 C (5 + x)) (0) ((3 + x) * x) := by
  rw [mixedCert5_ESt_mid_22_eq]
  exact le_trans (mixedCert5_ESt_mid_22_low_nonneg hx) (mixedCert5_ESt_mid_22_low_le hx)

private def mixedCert5_ESt_mid_detExact (x : ℝ) : ℝ :=
    (237718162313925565633517248684410297794766633540675056199 /
      100000000000000000000000000000000000000000000000000 +
      (-167241214204349245836707753356451087340555456923073 /
      100000000000000000000000000000000000000000000 : ℝ) * √2) +
    (998481991131255944201026845941898156199138024543 / 250000000000000000000000000000000000000000 +
      (-1400821643570946979171245602972050314244833056923073 /
      500000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (772365963432812295081757486574969353290408711369 / 250000000000000000000000000000000000000000 +
      (-3369452196636955049350395181552329669702451 / 1562500000000000000000000000000000000 : ℝ) *
      √2) * x ^ 2 +
    (55281580293451628502350097410770057679 / 39062500000000000000000000000000 +
      (-3059852592617634925602830593978268061154911 / 3125000000000000000000000000000000000 : ℝ) *
      √2) * x ^ 3 +
    (1053835466850719252399164431614769581583 / 2500000000000000000000000000000000 +
      (-17949596625422051283368080334081819 / 62500000000000000000000000000 : ℝ) * √2) * x ^ 4 +
    (535506053657919613892550885081 / 6250000000000000000000000 + (-28430874849530408973994835838459
      / 500000000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (7636025122057918187963486253 / 625000000000000000000000 + (-302581528231535784633143 /
      39062500000000000000 : ℝ) * √2) * x ^ 6 +
    (193569445976809223 / 156250000000000 + (-28070439677863838515809 / 39062500000000000000 : ℝ) *
      √2) * x ^ 7 +
    (69626938252420109 / 781250000000000 + (-8234317496629 / 195312500000 : ℝ) * √2) * x ^ 8 +
    (1700026 / 390625 + (-117234626131 / 97656250000 : ℝ) * √2) * x ^ 9 +
    (1121102 / 9765625 + 0 * √2) * x ^ 10

private theorem mixedCert5_ESt_mid_det_eq (x : ℝ) :
    bern2Mid (fun C => c5M11 C (5 + x)) (0) ((3 + x) * x) * bern2Mid (fun C => c5M22 C (5 + x)) (0)
      ((3 + x) * x) - bern2Mid (fun C => c5M12 C (5 + x)) (0) ((3 + x) * x) ^ 2 =
      mixedCert5_ESt_mid_detExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_mid_detExact, bern2Mid, c5M11, c5M12, c5M22]
  linear_combination ((560551 / 9765625) * x ^ 10 + (850013 / 390625) * x ^ 9 +
    (162814459371871277 / 3906250000000000) * x ^ 8 +
    (330073419865807779 / 625000000000000) * x ^ 7 +
    (29728194057157781487931800279 / 6250000000000000000000000) * x ^ 6 +
    (95966053456263265350643977643 / 3125000000000000000000000) * x ^ 5 +
    (17524210575682707913105591728035990333 / 125000000000000000000000000000000) * x ^ 4 +
    (55115392439311826164715647240283914471 / 125000000000000000000000000000000) * x ^ 3 +
    (9131404193124331632530028430845926627227386871 / 10000000000000000000000000000000000000000) * x
      ^ 2 +
    (1135989770461189694274430192819539276627386871 / 1000000000000000000000000000000000000000) * x
      +
    (263436715920424918019698173034737048427386871 / 400000000000000000000000000000000000000)) * hs2

private def mixedCert5_ESt_mid_detLow (x : ℝ) : ℝ :=
    60168449861808069456019651960860180632759027877367762610313 /
      5000000000000000000000000000000000000000000000000000000 +
    795150772451816835909339382139096095874611607321780552660313 /
      25000000000000000000000000000000000000000000000000000000 * x +
    3108113859000619418161660826482572874349123136442831 /
      78125000000000000000000000000000000000000000000 * x ^ 2 +
    4762069405633295142046123476997338162576880882907591 /
      156250000000000000000000000000000000000000000000 * x ^ 3 +
    48066184217291784676004352816268488259731539 / 3125000000000000000000000000000000000000 * x ^ 4
      +
    131657774504961148307625661782480170021379 / 25000000000000000000000000000000000000 * x ^ 5 +
    2466833458895756165161613368326983 / 1953125000000000000000000000000 * x ^ 6 +
    434738249989879352698835108116729 / 1953125000000000000000000000000 * x ^ 7 +
    288082554121468275939149 / 9765625000000000000000 * x ^ 8 +
    12960585087249552672411 / 4882812500000000000000 * x ^ 9 + 1121102 / 9765625 * x ^ 10

private theorem mixedCert5_ESt_mid_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_mid_detLow x ≤ mixedCert5_ESt_mid_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_ESt_mid_detExact x - mixedCert5_ESt_mid_detLow x =
      167241214204349245836707753356451087340555456923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      1400821643570946979171245602972050314244833056923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      3369452196636955049350395181552329669702451 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 2 +
      3059852592617634925602830593978268061154911 / 3125000000000000000000000000000000000 * c5GapHi
        * x ^ 3 +
      17949596625422051283368080334081819 / 62500000000000000000000000000 * c5GapHi * x ^ 4 +
      28430874849530408973994835838459 / 500000000000000000000000000 * c5GapHi * x ^ 5 +
      302581528231535784633143 / 39062500000000000000 * c5GapHi * x ^ 6 +
      28070439677863838515809 / 39062500000000000000 * c5GapHi * x ^ 7 +
      8234317496629 / 195312500000 * c5GapHi * x ^ 8 +
      117234626131 / 97656250000 * c5GapHi * x ^ 9 := by
    unfold mixedCert5_ESt_mid_detExact mixedCert5_ESt_mid_detLow c5GapHi
    ring
  have hrem : 0 ≤
      167241214204349245836707753356451087340555456923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      1400821643570946979171245602972050314244833056923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      3369452196636955049350395181552329669702451 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 2 +
      3059852592617634925602830593978268061154911 / 3125000000000000000000000000000000000 * c5GapHi
        * x ^ 3 +
      17949596625422051283368080334081819 / 62500000000000000000000000000 * c5GapHi * x ^ 4 +
      28430874849530408973994835838459 / 500000000000000000000000000 * c5GapHi * x ^ 5 +
      302581528231535784633143 / 39062500000000000000 * c5GapHi * x ^ 6 +
      28070439677863838515809 / 39062500000000000000 * c5GapHi * x ^ 7 +
      8234317496629 / 195312500000 * c5GapHi * x ^ 8 +
      117234626131 / 97656250000 * c5GapHi * x ^ 9 := by
    positivity
  linarith

private theorem mixedCert5_ESt_mid_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_mid_detLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_mid_detLow x =
      60168449861808069456019651960860180632759027877367762610313 /
        5000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      3803573265542220308710321980182105127512563001190168683175963 /
        25000000000000000000000000000000000000000000000000000000 * x * (1 - x) ^ 9 +
      10844427302926682682300103797459914412517002570982738740631621 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 8 +
      18361300077323290174892310101409632123871872690140904845489767 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 7 +
      81768142312772130984216658390319140660098228244824992422147471 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 - x) ^ 6 +
      125069016163980513651324647555226032709280268445826383902096909 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 - x) ^ 5 +
      33264126905482675949656201248850403583015451584297803047003511 /
        3125000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 - x) ^ 4 +
      48599439392596659715379831380055743883615111882697066277413523 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 - x) ^ 3 +
      93303986507651625427955325688252124253664836885089118003091693 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 - x) ^ 2 +
      26565071536230265389639285351230591404703326549914562384458467 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 - x) +
      1703327323607365928284455026654251007270829201817769922855939 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_ESt_mid_detLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_mid_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_mid_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_mid_detLow x
  := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_mid_detLow x =
      1703327323607365928284455026654251007270829201817769922855939 /
        12500000000000000000000000000000000000000000000000000000 +
      7501474935917053176049815181854428740713257486440836072660313 /
        25000000000000000000000000000000000000000000000000000000 * (x - 1) +
      9397252257802713083503387407574240332136907624321687 /
        31250000000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      28063230326903958271113835865706060440859376182907591 /
        156250000000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      110737583571990293695912019482351505261546707 / 1562500000000000000000000000000000000000 * (x
        - 1) ^ 4 +
      488352118678014915256146630491769219621379 / 25000000000000000000000000000000000000 * (x - 1)
        ^ 5 +
      3802912727418359474552851562572043 / 976562500000000000000000000000 * (x - 1) ^ 6 +
      1109209209840622152684191908116729 / 1953125000000000000000000000000 * (x - 1) ^ 7 +
      571822675691960224042547 / 9765625000000000000000 * (x - 1) ^ 8 +
      18566095087249552672411 / 4882812500000000000000 * (x - 1) ^ 9 +
      1121102 / 9765625 * (x - 1) ^ 10 := by
    unfold mixedCert5_ESt_mid_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_mid_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_mid_detLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_mid_det_iv0 hx h0
  exact mixedCert5_ESt_mid_det_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `mid` (determinant). -/
theorem mixedCert5_ESt_mid_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5M11 C (5 + x)) (0) ((3 + x) * x) * bern2Mid (fun C => c5M22 C (5 + x))
      (0) ((3 + x) * x) - bern2Mid (fun C => c5M12 C (5 + x)) (0) ((3 + x) * x) ^ 2 := by
  rw [mixedCert5_ESt_mid_det_eq]
  exact le_trans (mixedCert5_ESt_mid_det_low_nonneg hx) (mixedCert5_ESt_mid_det_low_le hx)

private def mixedCert5_ESt_hi_11Exact (x : ℝ) : ℝ :=
    ((-562633404009208547520904211 / 62500000000000000000000 : ℝ) + 1755682421011578329897 /
      250000000000000000 * √2) +
    ((-5644205451602710881 / 781250000000000 : ℝ) + 7750287117326458329897 / 1250000000000000000 *
      √2) * x +
    ((-79496068232442519 / 31250000000000 : ℝ) + 198733971130561 / 78125000000 * √2) * x ^ 2 +
    ((-827487836 / 1953125 : ℝ) + 1755331299413 / 3125000000 * √2) * x ^ 3 +
    ((-7786051 / 312500 : ℝ) + 190684 / 3125 * √2) * x ^ 4 + (0 + 1508 / 625 * √2) * x ^ 5

private theorem mixedCert5_ESt_hi_11_eq (x : ℝ) :
    (c5M11 ((3 + x) * x) (5 + x)) = mixedCert5_ESt_hi_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_hi_11Exact, c5M11]
  ring

private def mixedCert5_ESt_hi_11Low (x : ℝ) : ℝ :=
    23237627497233613885631460117589 / 25000000000000000000000000000 +
    192983243102023137537899704517589 / 125000000000000000000000000000 * x +
    8231210669538111068658957 / 7812500000000000000000 * x ^ 2 +
    115843279248241981988881 / 312500000000000000000 * x ^ 3 +
    4795184723174027 / 78125000000000 * x ^ 4 + 53315851301349 / 15625000000000 * x ^ 5

private theorem mixedCert5_ESt_hi_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_hi_11Low x ≤ mixedCert5_ESt_hi_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_ESt_hi_11Exact x - mixedCert5_ESt_hi_11Low x =
      1755682421011578329897 / 250000000000000000 * c5GapLo +
      7750287117326458329897 / 1250000000000000000 * c5GapLo * x +
      198733971130561 / 78125000000 * c5GapLo * x ^ 2 +
      1755331299413 / 3125000000 * c5GapLo * x ^ 3 + 190684 / 3125 * c5GapLo * x ^ 4 +
      1508 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_ESt_hi_11Exact mixedCert5_ESt_hi_11Low c5GapLo
    ring
  have hrem : 0 ≤
      1755682421011578329897 / 250000000000000000 * c5GapLo +
      7750287117326458329897 / 1250000000000000000 * c5GapLo * x +
      198733971130561 / 78125000000 * c5GapLo * x ^ 2 +
      1755331299413 / 3125000000 * c5GapLo * x ^ 3 + 190684 / 3125 * c5GapLo * x ^ 4 +
      1508 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_ESt_hi_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_hi_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_hi_11Low x =
      23237627497233613885631460117589 / 25000000000000000000000000000 * (1 - x) ^ 5 +
      386961965266431742339343103728657 / 62500000000000000000000000000 * x * (1 - x) ^ 4 +
      1032756858991191510765857567974903 / 62500000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      345152032163868205450019196123123 / 15625000000000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1848318690932434257379120057010081 / 125000000000000000000000000000 * x ^ 4 * (1 - x) +
      247653442683793506030076358552767 / 62500000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_ESt_hi_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_hi_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_hi_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_hi_11Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_hi_11Low x =
      247653442683793506030076358552767 / 62500000000000000000000000000 +
      628215735905500802921643528517589 / 125000000000000000000000000000 * (x - 1) +
      2507893337945927614728129 / 976562500000000000000 * (x - 1) ^ 2 +
      203229405079296213988881 / 312500000000000000000 * (x - 1) ^ 3 +
      766010125713469 / 9765625000000 * (x - 1) ^ 4 +
      53315851301349 / 15625000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_ESt_hi_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_hi_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_hi_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_hi_11_iv0 hx h0
  exact mixedCert5_ESt_hi_11_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `hi` (`σσ` entry). -/
theorem mixedCert5_ESt_hi_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M11 ((3 + x) * x) (5 + x)) := by
  rw [mixedCert5_ESt_hi_11_eq]
  exact le_trans (mixedCert5_ESt_hi_11_low_nonneg hx) (mixedCert5_ESt_hi_11_low_le hx)

private def mixedCert5_ESt_hi_22Exact (x : ℝ) : ℝ :=
    ((-12749306611738031 / 31250000000000 : ℝ) + 1931495596357 / 6250000000 * √2) +
    ((-716862583603 / 3125000000 : ℝ) + 5820751101357 / 31250000000 * √2) * x +
    ((-8502928771 / 156250000 : ℝ) + 1520600001 / 31250000 * √2) * x ^ 2 +
    ((-1078489 / 156250 : ℝ) + 11262489 / 1562500 * √2) * x ^ 3 +
    ((-5906 / 15625 : ℝ) + 1914 / 3125 * √2) * x ^ 4 + (0 + 76 / 3125 * √2) * x ^ 5

private theorem mixedCert5_ESt_hi_22_eq (x : ℝ) :
    (c5M22 ((3 + x) * x) (5 + x)) = mixedCert5_ESt_hi_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_hi_22Exact, c5M22]
  ring

private def mixedCert5_ESt_hi_22Low (x : ℝ) : ℝ :=
    18168594567839436428609 / 625000000000000000000 +
    106315931468918391113609 / 3125000000000000000000 * x +
    44986739015403556237 / 3125000000000000000 * x ^ 2 +
    514267468984293893 / 156250000000000000 * x ^ 3 + 76280237918809 / 156250000000000 * x ^ 4 +
    2687005768503 / 78125000000000 * x ^ 5

private theorem mixedCert5_ESt_hi_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_hi_22Low x ≤ mixedCert5_ESt_hi_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_ESt_hi_22Exact x - mixedCert5_ESt_hi_22Low x =
      1931495596357 / 6250000000 * c5GapLo + 5820751101357 / 31250000000 * c5GapLo * x +
      1520600001 / 31250000 * c5GapLo * x ^ 2 + 11262489 / 1562500 * c5GapLo * x ^ 3 +
      1914 / 3125 * c5GapLo * x ^ 4 + 76 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_ESt_hi_22Exact mixedCert5_ESt_hi_22Low c5GapLo
    ring
  have hrem : 0 ≤
      1931495596357 / 6250000000 * c5GapLo + 5820751101357 / 31250000000 * c5GapLo * x +
      1520600001 / 31250000 * c5GapLo * x ^ 2 + 11262489 / 1562500 * c5GapLo * x ^ 3 +
      1914 / 3125 * c5GapLo * x ^ 4 + 76 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_ESt_hi_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_hi_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_hi_22Low x =
      18168594567839436428609 / 625000000000000000000 * (1 - x) ^ 5 +
      280265397832452150914417 / 1562500000000000000000 * x * (1 - x) ^ 4 +
      689340096641524471060943 / 1562500000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      52861590113480584833847 / 97656250000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1036535110635618079600661 / 3125000000000000000000 * x ^ 4 * (1 - x) +
      127032038846160653676827 / 1562500000000000000000 * x ^ 5 := by
    unfold mixedCert5_ESt_hi_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_hi_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_hi_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_hi_22Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_hi_22Low x =
      127032038846160653676827 / 1562500000000000000000 +
      233785277825988457167609 / 3125000000000000000000 * (x - 1) +
      86071218012119469817 / 3125000000000000000 * (x - 1) ^ 2 +
      873128536029589893 / 156250000000000000 * (x - 1) ^ 3 +
      103150295603839 / 156250000000000 * (x - 1) ^ 4 +
      2687005768503 / 78125000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_ESt_hi_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_hi_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_hi_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_hi_22_iv0 hx h0
  exact mixedCert5_ESt_hi_22_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `hi` (`εε` entry). -/
theorem mixedCert5_ESt_hi_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M22 ((3 + x) * x) (5 + x)) := by
  rw [mixedCert5_ESt_hi_22_eq]
  exact le_trans (mixedCert5_ESt_hi_22_low_nonneg hx) (mixedCert5_ESt_hi_22_low_le hx)

private def mixedCert5_ESt_hi_detExact (x : ℝ) : ℝ :=
    (237718162313925565633517248684410297794766633540675056199 /
      100000000000000000000000000000000000000000000000000 +
      (-167241214204349245836707753356451087340555456923073 /
      100000000000000000000000000000000000000000000 : ℝ) * √2) +
    (638045190512636311292533756525723876782558102803 / 125000000000000000000000000000000000000000 +
      (-1790616420631433151718698274276524398102694656923073 /
      500000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (114445134569892355713108292526112165015710143839 / 25000000000000000000000000000000000000000 +
      (-4992103843356474528780580856528384017798887 / 1562500000000000000000000000000000000 : ℝ) *
      √2) * x ^ 2 +
    (88985950047616495448411648875204888259 / 39062500000000000000000000000000 +
      (-245998708947974086394410199949119163971451 / 156250000000000000000000000000000000 : ℝ) * √2)
      * x ^ 3 +
    (11088424233495319598796025726374946339 / 15625000000000000000000000000000 +
      (-470610337537324273189436179109863 / 976562500000000000000000000 : ℝ) * √2) * x ^ 4 +
    (2882367504029965890544225521 / 19531250000000000000000 + (-189757892682480156698312739478919 /
      1953125000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (412351613763222111713746651 / 19531250000000000000000 + (-1283656758269638979639 /
      97656250000000000 : ℝ) * √2) * x ^ 6 +
    (15867014209980039 / 7629394531250 + (-283741347901009391101 / 244140625000000000 : ℝ) * √2) * x
      ^ 7 +
    (6696777684470551 / 48828125000000 + (-742620102969 / 12207031250 : ℝ) * √2) * x ^ 8 +
    (54821264 / 9765625 + (-1731639558 / 1220703125 : ℝ) * √2) * x ^ 9 +
    (1086912 / 9765625 + 0 * √2) * x ^ 10

private theorem mixedCert5_ESt_hi_det_eq (x : ℝ) :
    (c5M11 ((3 + x) * x) (5 + x)) * (c5M22 ((3 + x) * x) (5 + x)) - (c5M12 ((3 + x) * x) (5 + x)) ^
      2 = mixedCert5_ESt_hi_detExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_ESt_hi_detExact, c5M11, c5M12, c5M22]
  linear_combination ((543456 / 9765625) * x ^ 10 + (27410632 / 9765625) * x ^ 9 +
    (1569183108694489 / 24414062500000) * x ^ 8 + (434291828365132993 / 488281250000000) * x ^ 7 +
    (321979679939838907753894541 / 39062500000000000000000) * x ^ 6 +
    (4145605021892355555818634431 / 78125000000000000000000) * x ^ 5 +
    (740736250670021531301882101774313659 / 3125000000000000000000000000000) * x ^ 4 +
    (44554731228416431964150600054089571411 / 62500000000000000000000000000000) * x ^ 3 +
    (13564305672519140029485924617742773146027386871 / 10000000000000000000000000000000000000000) *
      x ^ 2 +
    (1451276309840448137930343276725472892827386871 / 1000000000000000000000000000000000000000) * x
      +
    (263436715920424918019698173034737048427386871 / 400000000000000000000000000000000000000)) * hs2

private def mixedCert5_ESt_hi_detLow (x : ℝ) : ℝ :=
    60168449861808069456019651960860180632759027877367762610313 /
      5000000000000000000000000000000000000000000000000000000 +
    993336748662081933660185999096681044221764368371450152660313 /
      25000000000000000000000000000000000000000000000000000000 * x +
    4645997526711144624237559620268633604293133963421447 /
      78125000000000000000000000000000000000000000000 * x ^ 2 +
    402454483413538349494092845588382270640346633619331 /
      7812500000000000000000000000000000000000000000 * x ^ 3 +
    1374149632597193916213737222790952778187303 / 48828125000000000000000000000000000000 * x ^ 4 +
    993928250139229621822053693309054804926639 / 97656250000000000000000000000000000000 * x ^ 5 +
    12319663591522094628847738930959 / 4882812500000000000000000000 * x ^ 6 +
    5323679615488591070661005980981 / 12207031250000000000000000000 * x ^ 7 +
    31198549990142292264689 / 610351562500000000000 * x ^ 8 +
    110093746298067284299 / 30517578125000000000 * x ^ 9 + 1086912 / 9765625 * x ^ 10

private theorem mixedCert5_ESt_hi_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_ESt_hi_detLow x ≤ mixedCert5_ESt_hi_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_ESt_hi_detExact x - mixedCert5_ESt_hi_detLow x =
      167241214204349245836707753356451087340555456923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      1790616420631433151718698274276524398102694656923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      4992103843356474528780580856528384017798887 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 2 +
      245998708947974086394410199949119163971451 / 156250000000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      470610337537324273189436179109863 / 976562500000000000000000000 * c5GapHi * x ^ 4 +
      189757892682480156698312739478919 / 1953125000000000000000000000 * c5GapHi * x ^ 5 +
      1283656758269638979639 / 97656250000000000 * c5GapHi * x ^ 6 +
      283741347901009391101 / 244140625000000000 * c5GapHi * x ^ 7 +
      742620102969 / 12207031250 * c5GapHi * x ^ 8 + 1731639558 / 1220703125 * c5GapHi * x ^ 9 := by
    unfold mixedCert5_ESt_hi_detExact mixedCert5_ESt_hi_detLow c5GapHi
    ring
  have hrem : 0 ≤
      167241214204349245836707753356451087340555456923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      1790616420631433151718698274276524398102694656923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      4992103843356474528780580856528384017798887 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 2 +
      245998708947974086394410199949119163971451 / 156250000000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      470610337537324273189436179109863 / 976562500000000000000000000 * c5GapHi * x ^ 4 +
      189757892682480156698312739478919 / 1953125000000000000000000000 * c5GapHi * x ^ 5 +
      1283656758269638979639 / 97656250000000000 * c5GapHi * x ^ 6 +
      283741347901009391101 / 244140625000000000 * c5GapHi * x ^ 7 +
      742620102969 / 12207031250 * c5GapHi * x ^ 8 + 1731639558 / 1220703125 * c5GapHi * x ^ 9 := by
    positivity
  linarith

private theorem mixedCert5_ESt_hi_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_ESt_hi_detLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_ESt_hi_detLow x =
      60168449861808069456019651960860180632759027877367762610313 /
        5000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      4001759241752485406461168597139690075859715762239838283175963 /
        25000000000000000000000000000000000000000000000000000000 * x * (1 - x) ^ 9 +
      11982325582706559655151057380774816396870231728022830500631621 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 8 +
      21260700221055911060451934219441787816169616540433406645489767 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 7 +
      98981921061099116751606952939940042579133665127883571542147471 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 - x) ^ 6 +
      157874863712364101200951675734759883454917777172008736782096909 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 - x) ^ 5 +
      43671415430384998451652154458349728231376112299005544347003511 /
        3125000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 - x) ^ 4 +
      66187873197509579394286881062888917688046396454874968157413523 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 - x) ^ 3 +
      131481475439862992145756155827872209296942755505255160403091693 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 - x) ^ 2 +
      38638464531333818003837882412563187987865510984643358224458467 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 - x) +
      2551056617353907355694076606320706493650795161817505602855939 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_ESt_hi_detLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_ESt_hi_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_ESt_hi_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_ESt_hi_detLow x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_ESt_hi_detLow x =
      2551056617353907355694076606320706493650795161817505602855939 /
        12500000000000000000000000000000000000000000000000000000 +
      12382667815744329110043649713850941885150392251706753832660313 /
        25000000000000000000000000000000000000000000000000000000 * (x - 1) +
      41657469436594662886506589636459693233514753772001377 /
        78125000000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      2615367426808105255411356573786498292621531753619331 /
        7812500000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      13300565959280944232371019866089559581007801 / 97656250000000000000000000000000000000 * (x -
        1) ^ 4 +
      3693333881183019944875801609828942804926639 / 97656250000000000000000000000000000000 * (x - 1)
        ^ 5 +
      179041137114640236974837258388529 / 24414062500000000000000000000 * (x - 1) ^ 6 +
      12063834360603526726916845980981 / 12207031250000000000000000000 * (x - 1) ^ 7 +
      54072364323794403438509 / 610351562500000000000 * (x - 1) ^ 8 +
      144059746298067284299 / 30517578125000000000 * (x - 1) ^ 9 +
      1086912 / 9765625 * (x - 1) ^ 10 := by
    unfold mixedCert5_ESt_hi_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_ESt_hi_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_ESt_hi_detLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_ESt_hi_det_iv0 hx h0
  exact mixedCert5_ESt_hi_det_tail h0.le

/-- Even family `S`, tail, Bernstein coefficient `hi` (determinant). -/
theorem mixedCert5_ESt_hi_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M11 ((3 + x) * x) (5 + x)) * (c5M22 ((3 + x) * x) (5 + x)) - (c5M12 ((3 + x) * x) (5 +
      x)) ^ 2 := by
  rw [mixedCert5_ESt_hi_det_eq]
  exact le_trans (mixedCert5_ESt_hi_det_low_nonneg hx) (mixedCert5_ESt_hi_det_low_le hx)

private def mixedCert5_EEp_lo_11Exact (x : ℝ) : ℝ :=
    ((-14322729821591918697699137899 / 31250000000000000000000 : ℝ) + 5063885796343581229929412633 /
      15625000000000000000000 * √2) +
    ((-52071168338082964794891 / 156250000000000000 : ℝ) + 147409631911721749426673 /
      625000000000000000 * √2) * x +
    ((-1734256336644675471 / 15625000000000 : ℝ) + 614818186197103157 / 7812500000000 * √2) * x ^ 2
      +
    ((-8178132859439 / 390625000 : ℝ) + 23249922920317 / 1562500000 * √2) * x ^ 3 +
    ((-298895259 / 156250 : ℝ) + 107249753 / 78125 * √2) * x ^ 4 +
    ((-36192 / 625 : ℝ) + 27144 / 625 * √2) * x ^ 5

private theorem mixedCert5_EEp_lo_11_eq (x : ℝ) :
    (c5EPair 1 c5M11 (6 + 3 * x + x ^ 2) (3 + x)) = mixedCert5_EEp_lo_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_lo_11Exact, c5EPair, c5M11]
  linear_combination (-(18096 / 625) * x ^ 5 - (2288208 / 3125) * x ^ 4 -
    (5260377898239 / 781250000) * x ^ 3 - (639068463391683 / 19531250000) * x ^ 2 -
    (29149845673551150989691 / 312500000000000000) * x -
    (7680547584606510989691 / 62500000000000000)) * hs2

private def mixedCert5_EEp_lo_11Low (x : ℝ) : ℝ :=
    5106068594098281237175385661142021 / 1562500000000000000000000000000000 +
    18402732119458943733972842709501 / 62500000000000000000000000000 * x +
    235604898932948313534340209 / 781250000000000000000000 * x ^ 2 +
    16782488021341821967129 / 156250000000000000000 * x ^ 3 +
    222642575343259461 / 7812500000000000 * x ^ 4 + 27442661712141 / 7812500000000 * x ^ 5

private theorem mixedCert5_EEp_lo_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_lo_11Low x ≤ mixedCert5_EEp_lo_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEp_lo_11Exact x - mixedCert5_EEp_lo_11Low x =
      5063885796343581229929412633 / 15625000000000000000000 * c5GapLo +
      147409631911721749426673 / 625000000000000000 * c5GapLo * x +
      614818186197103157 / 7812500000000 * c5GapLo * x ^ 2 +
      23249922920317 / 1562500000 * c5GapLo * x ^ 3 + 107249753 / 78125 * c5GapLo * x ^ 4 +
      27144 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEp_lo_11Exact mixedCert5_EEp_lo_11Low c5GapLo
    ring
  have hrem : 0 ≤
      5063885796343581229929412633 / 15625000000000000000000 * c5GapLo +
      147409631911721749426673 / 625000000000000000 * c5GapLo * x +
      614818186197103157 / 7812500000000 * c5GapLo * x ^ 2 +
      23249922920317 / 1562500000 * c5GapLo * x ^ 3 + 107249753 / 78125 * c5GapLo * x ^ 4 +
      27144 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEp_lo_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEp_lo_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEp_lo_11Low x =
      5106068594098281237175385661142021 / 1562500000000000000000000000000000 * (1 - x) ^ 5 +
      97119729191392999907039599208647021 / 312500000000000000000000000000000 * x * (1 - x) ^ 4 +
      236254369575277381283771854556152021 / 156250000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3
        +
      439292477767093247334501151703657021 / 156250000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      731922244801912798466356490651162021 / 312500000000000000000000000000000 * x ^ 4 * (1 - x) +
      1154226097070966813526466871398667021 / 1562500000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEp_lo_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEp_lo_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_lo_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEp_lo_11Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEp_lo_11Low x =
      1154226097070966813526466871398667021 / 1562500000000000000000000000000000 +
      84460770453810803012022076149501 / 62500000000000000000000000000 * (x - 1) +
      648370426171172319641275209 / 781250000000000000000000 * (x - 1) ^ 2 +
      40082426391230778847129 / 156250000000000000000 * (x - 1) ^ 3 +
      359855883903964461 / 7812500000000000 * (x - 1) ^ 4 +
      27442661712141 / 7812500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEp_lo_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_lo_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_lo_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEp_lo_11_iv0 hx h0
  exact mixedCert5_EEp_lo_11_tail h0.le

/-- Even family `E`, pairing, Bernstein coefficient `lo` (`σσ` entry). -/
theorem mixedCert5_EEp_lo_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5EPair 1 c5M11 (6 + 3 * x + x ^ 2) (3 + x)) := by
  rw [mixedCert5_EEp_lo_11_eq]
  exact le_trans (mixedCert5_EEp_lo_11_low_nonneg hx) (mixedCert5_EEp_lo_11_low_le hx)

private def mixedCert5_EEp_lo_22Exact (x : ℝ) : ℝ :=
    ((-246397719283482279 / 15625000000000 : ℝ) + 87115226189848093 / 7812500000000 * √2) +
    ((-70504167511787 / 7812500000 : ℝ) + 99755844783393 / 15625000000 * √2) * x +
    ((-169543572999 / 78125000 : ℝ) + 120193463541 / 78125000 * √2) * x ^ 2 +
    ((-115036469 / 390625 : ℝ) + 163560741 / 781250 * √2) * x ^ 3 +
    ((-335988 / 15625 : ℝ) + 239292 / 15625 * √2) * x ^ 4 +
    ((-1824 / 3125 : ℝ) + 1368 / 3125 * √2) * x ^ 5

private theorem mixedCert5_EEp_lo_22_eq (x : ℝ) :
    (c5EPair 1 c5M22 (6 + 3 * x + x ^ 2) (3 + x)) = mixedCert5_EEp_lo_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_lo_22Exact, c5EPair, c5M22]
  linear_combination (-(912 / 3125) * x ^ 5 - (22968 / 3125) * x ^ 4 - (33769467 / 390625) * x ^ 3 -
    (4715160003 / 7812500) * x ^ 2 - (18793190530071 / 7812500000) * x -
    (6349624015071 / 1562500000)) * hs2

private def mixedCert5_EEp_lo_22Low (x : ℝ) : ℝ :=
    67472487225403068106041 / 781250000000000000000000 +
    6773359477699554572141 / 1562500000000000000000 * x +
    43565324890632455217 / 7812500000000000000 * x ^ 2 +
    123688019348691617 / 78125000000000000 * x ^ 3 + 60549794166051 / 390625000000000 * x ^ 4 +
    1383051916527 / 39062500000000 * x ^ 5

private theorem mixedCert5_EEp_lo_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_lo_22Low x ≤ mixedCert5_EEp_lo_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEp_lo_22Exact x - mixedCert5_EEp_lo_22Low x =
      87115226189848093 / 7812500000000 * c5GapLo + 99755844783393 / 15625000000 * c5GapLo * x +
      120193463541 / 78125000 * c5GapLo * x ^ 2 + 163560741 / 781250 * c5GapLo * x ^ 3 +
      239292 / 15625 * c5GapLo * x ^ 4 + 1368 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEp_lo_22Exact mixedCert5_EEp_lo_22Low c5GapLo
    ring
  have hrem : 0 ≤
      87115226189848093 / 7812500000000 * c5GapLo + 99755844783393 / 15625000000 * c5GapLo * x +
      120193463541 / 78125000 * c5GapLo * x ^ 2 + 163560741 / 781250 * c5GapLo * x ^ 3 +
      239292 / 15625 * c5GapLo * x ^ 4 + 1368 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEp_lo_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEp_lo_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEp_lo_22Low x =
      67472487225403068106041 / 781250000000000000000000 * (1 - x) ^ 5 +
      744808434995358525320141 / 156250000000000000000000 * x * (1 - x) ^ 4 +
      1857797631671638534704241 / 78125000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      3530128096602934713258341 / 78125000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      5909707766804359077982441 / 156250000000000000000000 * x ^ 4 * (1 - x) +
      9196325535287984045876541 / 781250000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEp_lo_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEp_lo_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_lo_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEp_lo_22Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEp_lo_22Low x =
      9196325535287984045876541 / 781250000000000000000000 +
      32866177684836249678941 / 1562500000000000000000 * (x - 1) +
      90703809828220060317 / 7812500000000000000 * (x - 1) ^ 2 +
      199788893012072417 / 78125000000000000 * (x - 1) ^ 3 +
      129702389992401 / 390625000000000 * (x - 1) ^ 4 +
      1383051916527 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEp_lo_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_lo_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_lo_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEp_lo_22_iv0 hx h0
  exact mixedCert5_EEp_lo_22_tail h0.le

/-- Even family `E`, pairing, Bernstein coefficient `lo` (`εε` entry). -/
theorem mixedCert5_EEp_lo_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5EPair 1 c5M22 (6 + 3 * x + x ^ 2) (3 + x)) := by
  rw [mixedCert5_EEp_lo_22_eq]
  exact le_trans (mixedCert5_EEp_lo_22_low_nonneg hx) (mixedCert5_EEp_lo_22_low_le hx)

private def mixedCert5_EEp_lo_detExact (x : ℝ) : ℝ :=
    (195659393806015511674127156165025908326609161065351676398447 /
      25000000000000000000000000000000000000000000000000 +
      (-34588021040099109116304272148926803751264735230081585917373 /
      6250000000000000000000000000000000000000000000000 : ℝ) * √2) +
    (175478568041532462046557512380850112948004667551786471 /
      15625000000000000000000000000000000000000000 +
      (-992656677200054454510800668000317277277008007455774169 /
      125000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (48249888304272236698047383740332440147522705575367 / 6250000000000000000000000000000000000000 +
      (-8529456182159414563302008360479359582356501495653 / 1562500000000000000000000000000000000000
      : ℝ) * √2) * x ^ 2 +
    (15978749046496014733968889868246495172104677 / 4882812500000000000000000000000000 +
      (-90389445264665189661328773516625778345184003 / 39062500000000000000000000000000000 : ℝ) *
      √2) * x ^ 3 +
    (3608285513779375383550934544047232741867 / 3906250000000000000000000000000 +
      (-637860094723996162617869947843230849153 / 976562500000000000000000000000 : ℝ) * √2) * x ^ 4
      +
    (10943979309408665659843605849993313 / 61035156250000000000000000 +
      (-61908231480551645141023757967874607 / 488281250000000000000000000 : ℝ) * √2) * x ^ 5 +
    (118249520345836067947849317603 / 4882812500000000000000 + (-20903479416850586968324749577 /
      1220703125000000000000 : ℝ) * √2) * x ^ 6 +
    (17101524297606501938727 / 7629394531250000 + (-96737273323923189014453 / 61035156250000000 : ℝ)
      * √2) * x ^ 7 +
    (1640367994173018303 / 12207031250000 + (-289951756828175877 / 3051757812500 : ℝ) * √2) * x ^ 8
      +
    (5640440666112 / 1220703125 + (-3987096593496 / 1220703125 : ℝ) * √2) * x ^ 9 +
    (665190144 / 9765625 + (-469545984 / 9765625 : ℝ) * √2) * x ^ 10

private theorem mixedCert5_EEp_lo_det_eq (x : ℝ) :
    (c5EPair 1 c5M11 (6 + 3 * x + x ^ 2) (3 + x)) * (c5EPair 1 c5M22 (6 + 3 * x + x ^ 2) (3 + x)) -
      (c5EPair 1 c5M12 (6 + 3 * x + x ^ 2) (3 + x)) ^ 2 = mixedCert5_EEp_lo_detExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_lo_detExact, c5EPair, c5M11, c5M12, c5M22]
  linear_combination ((78257664 / 9765625) * x ^ 10 * √2 ^ 2 - (234772992 / 9765625) * x ^ 10 * √2 +
    (332595072 / 9765625) * x ^ 10 + (3947131008 / 9765625) * x ^ 9 * √2 ^ 2 -
    (1713022688352 / 1220703125) * x ^ 9 * √2 + (2820220333056 / 1220703125) * x ^ 9 +
    (14118061218250401 / 1525878906250) * x ^ 8 * √2 ^ 2 -
    (54941693748193203 / 1525878906250) * x ^ 8 * √2 +
    (401586082236979527 / 6103515625000) * x ^ 8 +
    (3941619418486196937 / 30517578125000) * x ^ 7 * √2 ^ 2 -
    (8335338167276065146909 / 15258789062500000) * x ^ 7 * √2 +
    (8186662677927007089051 / 7629394531250000) * x ^ 7 +
    (2991732637770375806105050869 / 2441406250000000000000) * x ^ 6 * √2 ^ 2 -
    (13438519512824177491055552607 / 2441406250000000000000) * x ^ 6 * √2 +
    (111132516495522393437461296693 / 9765625000000000000000) * x ^ 6 +
    (40113799398047256432287709879 / 4882812500000000000000) * x ^ 5 * √2 ^ 2 -
    (4717359299199318244404087188810271 / 122070312500000000000000000) * x ^ 5 * √2 +
    (10134287977088989481598497454387063 / 122070312500000000000000000) * x ^ 5 +
    (7629775717313929017075407793488822931 / 195312500000000000000000000000) * x ^ 4 * √2 ^ 2 -
    (37260217418295533293011980016424523193 / 195312500000000000000000000000) * x ^ 4 * √2 +
    (1650513161394710896296384892649508076099 / 3906250000000000000000000000000) * x ^ 4 +
    (506714894803962584459310213635846142699 / 3906250000000000000000000000000) * x ^ 3 * √2 ^ 2 -
    (6378557165105201137599500652032660858488059 / 9765625000000000000000000000000000) * x ^ 3 * √2
      +
    (7237785090852217382067566314036863517994401 / 4882812500000000000000000000000000) * x ^ 3 +
    (181636238150963076727728822426208802387526481839 / 625000000000000000000000000000000000000) * x
      ^ 2 * √2 ^ 2 -
    (937496665737756240979425909915459428021235336717 / 625000000000000000000000000000000000000) * x
      ^ 2 * √2 +
    (43375096337308317699586503861650063738714715607163 / 12500000000000000000000000000000000000000)
      * x ^ 2 +
    (25293547130628899459537834981405100108726481839 / 62500000000000000000000000000000000000) * x *
      √2 ^ 2 -
    (66673465712351536608408252470149019046734470160157657 /
      31250000000000000000000000000000000000000000) * x * √2 +
    (156735815488402845758628641390148226205207716340730971 /
      31250000000000000000000000000000000000000000) * x +
    (6771547320160479900557613990172477509126481839 / 25000000000000000000000000000000000000) * √2 ^
      2 -
    (9103238518586680874792072755049926860470355980907657 /
      6250000000000000000000000000000000000000000) * √2 +
    (21716851596250881353563016878042636385015100376659324605791 /
      6250000000000000000000000000000000000000000000000)) * hs2

private def mixedCert5_EEp_lo_detLow (x : ℝ) : ℝ :=
    35546199344939529275484202735452081306837527068181966938613 /
      312500000000000000000000000000000000000000000000000000000000 +
    432443848116437651308399426795792881006123789007886291889 /
      6250000000000000000000000000000000000000000000000000000 * x +
    (-26823386034805536966209947414127235029073973860716707 /
      78125000000000000000000000000000000000000000000000 : ℝ) * x ^ 2 +
    649133696903141250421331420961297724290039069643 /
      1953125000000000000000000000000000000000000000 * x ^ 3 +
    49079258849494123299521244394425868673216793 / 48828125000000000000000000000000000000000 * x ^ 4
      +
    18694625636075814601028199182321869375767 / 24414062500000000000000000000000000000 * x ^ 5 +
    19799710887169514689054036971594337 / 61035156250000000000000000000000 * x ^ 6 +
    251522924942934809817078146093 / 3051757812500000000000000000 * x ^ 7 +
    1914580047023959032464637 / 152587890625000000000000 * x ^ 8 +
    11466181692869385747 / 7629394531250000000 * x ^ 9 + 56242444635621 / 476837158203125 * x ^ 10

private theorem mixedCert5_EEp_lo_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_lo_detLow x ≤ mixedCert5_EEp_lo_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_EEp_lo_detExact x - mixedCert5_EEp_lo_detLow x =
      34588021040099109116304272148926803751264735230081585917373 /
        6250000000000000000000000000000000000000000000000 * c5GapHi +
      992656677200054454510800668000317277277008007455774169 /
        125000000000000000000000000000000000000000000 * c5GapHi * x +
      8529456182159414563302008360479359582356501495653 / 1562500000000000000000000000000000000000 *
        c5GapHi * x ^ 2 +
      90389445264665189661328773516625778345184003 / 39062500000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      637860094723996162617869947843230849153 / 976562500000000000000000000000 * c5GapHi * x ^ 4 +
      61908231480551645141023757967874607 / 488281250000000000000000000 * c5GapHi * x ^ 5 +
      20903479416850586968324749577 / 1220703125000000000000 * c5GapHi * x ^ 6 +
      96737273323923189014453 / 61035156250000000 * c5GapHi * x ^ 7 +
      289951756828175877 / 3051757812500 * c5GapHi * x ^ 8 +
      3987096593496 / 1220703125 * c5GapHi * x ^ 9 + 469545984 / 9765625 * c5GapHi * x ^ 10 := by
    unfold mixedCert5_EEp_lo_detExact mixedCert5_EEp_lo_detLow c5GapHi
    ring
  have hrem : 0 ≤
      34588021040099109116304272148926803751264735230081585917373 /
        6250000000000000000000000000000000000000000000000 * c5GapHi +
      992656677200054454510800668000317277277008007455774169 /
        125000000000000000000000000000000000000000000 * c5GapHi * x +
      8529456182159414563302008360479359582356501495653 / 1562500000000000000000000000000000000000 *
        c5GapHi * x ^ 2 +
      90389445264665189661328773516625778345184003 / 39062500000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      637860094723996162617869947843230849153 / 976562500000000000000000000000 * c5GapHi * x ^ 4 +
      61908231480551645141023757967874607 / 488281250000000000000000000 * c5GapHi * x ^ 5 +
      20903479416850586968324749577 / 1220703125000000000000 * c5GapHi * x ^ 6 +
      96737273323923189014453 / 61035156250000000 * c5GapHi * x ^ 7 +
      289951756828175877 / 3051757812500 * c5GapHi * x ^ 8 +
      3987096593496 / 1220703125 * c5GapHi * x ^ 9 + 469545984 / 9765625 * c5GapHi * x ^ 10 := by
    positivity
  linarith

private theorem mixedCert5_EEp_lo_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1 / 2) : 0 ≤ mixedCert5_EEp_lo_detLow x := by
  have hz : 0 ≤ 1 / 2 - x := by linarith
  have key : 1 / 1024 * mixedCert5_EEp_lo_detLow x =
      35546199344939529275484202735452081306837527068181966938613 /
        312500000000000000000000000000000000000000000000000000000000 * (1 / 2 - x) ^ 10 +
      1116655819636033657546482769724934283822146999587897696661113 /
        31250000000000000000000000000000000000000000000000000000000 * x * (1 / 2 - x) ^ 9 +
      14415211752383042679115342547604301371222313476825179437452517 /
        62500000000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 / 2 - x) ^ 8 +
      4796514822145128974234115938766897922888522596560146068318339 /
        7812500000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 / 2 - x) ^ 7 +
      27505239503863875822040684794239943524311675645083163002400873 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 / 2 - x) ^ 6 +
      66737592511282209956836155332063053699578492111487020779720119 /
        78125000000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 / 2 - x) ^ 5 +
      27986817006511712060385374035412096496240975255909054250745873 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 / 2 - x) ^ 4 +
      8465782350327636344912638657842038999334190417867686424988339 /
        7812500000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 / 2 - x) ^ 3 +
      58351454905485811117168769587264514250886599595031611042467517 /
        62500000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 / 2 - x) ^ 2 +
      13609754269762597242679639116277093161471420986174257934441113 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 / 2 - x) +
      25916949240745241057959390879030035742780256984408632264163613 /
        312500000000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_EEp_lo_detLow
    ring
  have hprod : 0 ≤ 1 / 1024 * mixedCert5_EEp_lo_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_lo_det_iv1 {x : ℝ} (hl : 1 / 2 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEp_lo_detLow x := by
  have hy : 0 ≤ x - 1 / 2 := by linarith
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 / 1024 * mixedCert5_EEp_lo_detLow x =
      25916949240745241057959390879030035742780256984408632264163613 /
        312500000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      38224144211727884873239142641782978324089092982643006593886113 /
        31250000000000000000000000000000000000000000000000000000000 * (x - 1 / 2) * (1 - x) ^ 9 +
      501410473860860988467239833046370447178004695531469086912477517 /
        62500000000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 2 * (1 - x) ^ 8
        +
      240292755527076270543983273427432493516194020895729424359993339 /
        7812500000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 3 * (1 - x) ^ 7 +
      2383924555705305147700366555298956115648547333229287941644125873 /
        31250000000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 4 * (1 - x) ^ 6
        +
      9993832640219824717483370428099117585872462898024172848504895119 /
        78125000000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 5 * (1 - x) ^ 5
        +
      4592752968433351178343290602262886230986554698550165494092470873 /
        31250000000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 6 * (1 - x) ^ 4
        +
      893222826931509474447615458164774502958540422359908867916663339 /
        7812500000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 7 * (1 - x) ^ 3 +
      3605817214692582983840268408850801024075453358842599082917492517 /
        62500000000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 8 * (1 - x) ^ 2
        +
      533381738785176220666264554840908635750109905237810635631666113 /
        31250000000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 9 * (1 - x) +
      703182091792405928757835774928355484860128457877475668561388613 /
        312500000000000000000000000000000000000000000000000000000000 * (x - 1 / 2) ^ 10 := by
    unfold mixedCert5_EEp_lo_detLow
    ring
  have hprod : 0 ≤ 1 / 1024 * mixedCert5_EEp_lo_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_lo_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEp_lo_detLow x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEp_lo_detLow x =
      703182091792405928757835774928355484860128457877475668561388613 /
        312500000000000000000000000000000000000000000000000000000000 +
      67920141202891883236628488034978739644007421055866013171889 /
        6250000000000000000000000000000000000000000000000000000 * (x - 1) +
      1667923713455321853340141980348224721573155927296443293 /
        78125000000000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      43410028143410619339558563805830507892618325949643 /
        1953125000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      667817243324240888053604110488856606430886793 / 48828125000000000000000000000000000000000 * (x
        - 1) ^ 4 +
      130973247353261943558500563977772278175767 / 24414062500000000000000000000000000000 * (x - 1)
        ^ 5 +
      85673287915262448929032911824614337 / 61035156250000000000000000000000 * (x - 1) ^ 6 +
      766162946324244337768220066093 / 3051757812500000000000000000 * (x - 1) ^ 7 +
      4788383954493390866924637 / 152587890625000000000000 * (x - 1) ^ 8 +
      20464972834568745747 / 7629394531250000000 * (x - 1) ^ 9 +
      56242444635621 / 476837158203125 * (x - 1) ^ 10 := by
    unfold mixedCert5_EEp_lo_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_lo_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_lo_detLow x := by
  rcases le_or_gt x (1 / 2) with h0 | h0
  · exact mixedCert5_EEp_lo_det_iv0 hx h0
  rcases le_or_gt x (1) with h1 | h1
  · exact mixedCert5_EEp_lo_det_iv1 h0.le h1
  exact mixedCert5_EEp_lo_det_tail h1.le

/-- Even family `E`, pairing, Bernstein coefficient `lo` (determinant). -/
theorem mixedCert5_EEp_lo_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5EPair 1 c5M11 (6 + 3 * x + x ^ 2) (3 + x)) * (c5EPair 1 c5M22 (6 + 3 * x + x ^ 2) (3 +
      x)) - (c5EPair 1 c5M12 (6 + 3 * x + x ^ 2) (3 + x)) ^ 2 := by
  rw [mixedCert5_EEp_lo_det_eq]
  exact le_trans (mixedCert5_EEp_lo_det_low_nonneg hx) (mixedCert5_EEp_lo_det_low_le hx)

private def mixedCert5_EEp_mid_11Exact (x : ℝ) : ℝ :=
    ((-14322729821591918697699137899 / 31250000000000000000000 : ℝ) + 5063885796343581229929412633 /
      15625000000000000000000 * √2) +
    ((-59897579632209346197891 / 156250000000000000 : ℝ) + 169523306358976419834673 /
      625000000000000000 * √2) * x +
    ((-113156732049676354953 / 781250000000000 : ℝ) + 40077432683364941651 / 390625000000000 * √2) *
      x ^ 2 +
    ((-547087122238531 / 19531250000 : ℝ) + 48565366441249 / 2441406250 * √2) * x ^ 3 +
    ((-9252699861 / 3906250 : ℝ) + 3315983912 / 1953125 * √2) * x ^ 4 +
    ((-177216 / 3125 : ℝ) + 132912 / 3125 * √2) * x ^ 5

private theorem mixedCert5_EEp_mid_11_eq (x : ℝ) :
    bern2Mid (fun C => c5EPair 1 c5M11 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) =
      mixedCert5_EEp_mid_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_mid_11Exact, c5EPair, bern2Mid, c5M11]
  linear_combination (-(88608 / 3125) * x ^ 5 - (2850402 / 3125) * x ^ 4 -
    (44622056032707 / 4882812500) * x ^ 3 - (839477792640213 / 19531250000) * x ^ 2 -
    (33535506343492350989691 / 312500000000000000) * x -
    (7680547584606510989691 / 62500000000000000)) * hs2

private def mixedCert5_EEp_mid_11Low (x : ℝ) : ℝ :=
    5106068594098281237175385661142021 / 1562500000000000000000000000000000 +
    15184046183153192965762977405501 / 62500000000000000000000000000 * x +
    9968282094722489452789927287 / 39062500000000000000000000 * x ^ 2 +
    29590960286682260220013 / 244140625000000000000 * x ^ 3 +
    789493630639107393 / 24414062500000000 * x ^ 4 + 67187206260759 / 19531250000000 * x ^ 5

private theorem mixedCert5_EEp_mid_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_mid_11Low x ≤ mixedCert5_EEp_mid_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEp_mid_11Exact x - mixedCert5_EEp_mid_11Low x =
      5063885796343581229929412633 / 15625000000000000000000 * c5GapLo +
      169523306358976419834673 / 625000000000000000 * c5GapLo * x +
      40077432683364941651 / 390625000000000 * c5GapLo * x ^ 2 +
      48565366441249 / 2441406250 * c5GapLo * x ^ 3 + 3315983912 / 1953125 * c5GapLo * x ^ 4 +
      132912 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEp_mid_11Exact mixedCert5_EEp_mid_11Low c5GapLo
    ring
  have hrem : 0 ≤
      5063885796343581229929412633 / 15625000000000000000000 * c5GapLo +
      169523306358976419834673 / 625000000000000000 * c5GapLo * x +
      40077432683364941651 / 390625000000000 * c5GapLo * x ^ 2 +
      48565366441249 / 2441406250 * c5GapLo * x ^ 3 + 3315983912 / 1953125 * c5GapLo * x ^ 4 +
      132912 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEp_mid_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEp_mid_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEp_mid_11Low x =
      5106068594098281237175385661142021 / 1562500000000000000000000000000000 * (1 - x) ^ 5 +
      81026299509864246065990272688647021 / 312500000000000000000000000000000 * x * (1 - x) ^ 4 +
      196819658804520168705964868864152021 / 156250000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3
        +
      371424361061542695697907494187657021 / 156250000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      633884139336589048213026468659162021 / 312500000000000000000000000000000 * x ^ 4 * (1 - x) +
      1028723221658357742052930112278667021 / 1562500000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEp_mid_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEp_mid_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_mid_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEp_mid_11Low x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEp_mid_11Low x =
      1028723221658357742052930112278667021 / 1562500000000000000000000000000000 +
      78967816464353738767980728723901 / 62500000000000000000000000000 * (x - 1) +
      33094826011680585331196167287 / 39062500000000000000000000 * (x - 1) ^ 2 +
      69569106294841430940013 / 244140625000000000000 * (x - 1) ^ 3 +
      1209413669768851143 / 24414062500000000 * (x - 1) ^ 4 +
      67187206260759 / 19531250000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEp_mid_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_mid_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_mid_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEp_mid_11_iv0 hx h0
  exact mixedCert5_EEp_mid_11_tail h0.le

/-- Even family `E`, pairing, Bernstein coefficient `mid` (`σσ` entry). -/
theorem mixedCert5_EEp_mid_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5EPair 1 c5M11 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) :=
      by
  rw [mixedCert5_EEp_mid_11_eq]
  exact le_trans (mixedCert5_EEp_mid_11_low_nonneg hx) (mixedCert5_EEp_mid_11_low_le hx)

private def mixedCert5_EEp_mid_22Exact (x : ℝ) : ℝ :=
    ((-246397719283482279 / 15625000000000 : ℝ) + 87115226189848093 / 7812500000000 * √2) +
    ((-148523692557049 / 15625000000 : ℝ) + 105070132709043 / 15625000000 * √2) * x +
    ((-7789624063299 / 3125000000 : ℝ) + 2759651882583 / 1562500000 * √2) * x ^ 2 +
    ((-2815177051 / 7812500 : ℝ) + 7999555053 / 31250000 * √2) * x ^ 3 +
    ((-3997137 / 156250 : ℝ) + 1423779 / 78125 * √2) * x ^ 4 +
    ((-72 / 125 : ℝ) + 54 / 125 * √2) * x ^ 5

private theorem mixedCert5_EEp_mid_22_eq (x : ℝ) :
    bern2Mid (fun C => c5EPair 1 c5M22 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) =
      mixedCert5_EEp_mid_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_mid_22Exact, c5EPair, bern2Mid, c5M22]
  linear_combination (-(36 / 125) * x ^ 5 - (5604 / 625) * x ^ 4 - (1689061551 / 15625000) * x ^ 3 -
    (2722162179 / 3906250) * x ^ 2 - (19807976417571 / 7812500000) * x -
    (6349624015071 / 1562500000)) * hs2

private def mixedCert5_EEp_mid_22Low (x : ℝ) : ℝ :=
    67472487225403068106041 / 781250000000000000000000 +
    6791412009535974351191 / 1562500000000000000000 * x +
    792508811928138720171 / 156250000000000000000 * x ^ 2 +
    5237104487806415561 / 3125000000000000000 * x ^ 3 +
    1495907161759623 / 7812500000000000 * x ^ 4 + 218376618399 / 6250000000000 * x ^ 5

private theorem mixedCert5_EEp_mid_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_mid_22Low x ≤ mixedCert5_EEp_mid_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEp_mid_22Exact x - mixedCert5_EEp_mid_22Low x =
      87115226189848093 / 7812500000000 * c5GapLo + 105070132709043 / 15625000000 * c5GapLo * x +
      2759651882583 / 1562500000 * c5GapLo * x ^ 2 + 7999555053 / 31250000 * c5GapLo * x ^ 3 +
      1423779 / 78125 * c5GapLo * x ^ 4 + 54 / 125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEp_mid_22Exact mixedCert5_EEp_mid_22Low c5GapLo
    ring
  have hrem : 0 ≤
      87115226189848093 / 7812500000000 * c5GapLo + 105070132709043 / 15625000000 * c5GapLo * x +
      2759651882583 / 1562500000 * c5GapLo * x ^ 2 + 7999555053 / 31250000 * c5GapLo * x ^ 3 +
      1423779 / 78125 * c5GapLo * x ^ 4 + 54 / 125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEp_mid_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEp_mid_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEp_mid_22Low x =
      67472487225403068106041 / 781250000000000000000000 * (1 - x) ^ 5 +
      746613688179000503225141 / 156250000000000000000000 * x * (1 - x) ^ 4 +
      1822009295096667298429741 / 78125000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      3424586920173563842744841 / 78125000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      5715192318840042985195441 / 156250000000000000000000 * x ^ 4 * (1 - x) +
      8911886467061525034806541 / 781250000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEp_mid_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEp_mid_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_mid_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEp_mid_22Low x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEp_mid_22Low x =
      8911886467061525034806541 / 781250000000000000000000 +
      31966941482214820496111 / 1562500000000000000000 * (x - 1) +
      1812177499110005814321 / 156250000000000000000 * (x - 1) ^ 2 +
      8722439038616812361 / 3125000000000000000 * (x - 1) ^ 3 +
      2860761026753373 / 7812500000000000 * (x - 1) ^ 4 +
      218376618399 / 6250000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEp_mid_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_mid_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_mid_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEp_mid_22_iv0 hx h0
  exact mixedCert5_EEp_mid_22_tail h0.le

/-- Even family `E`, pairing, Bernstein coefficient `mid` (`εε` entry). -/
theorem mixedCert5_EEp_mid_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5EPair 1 c5M22 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) :=
      by
  rw [mixedCert5_EEp_mid_22_eq]
  exact le_trans (mixedCert5_EEp_mid_22_low_nonneg hx) (mixedCert5_EEp_mid_22_low_le hx)

private def mixedCert5_EEp_mid_detExact (x : ℝ) : ℝ :=
    (195659393806015511674127156165025908326609161065351676398447 /
      25000000000000000000000000000000000000000000000000 +
      (-34588021040099109116304272148926803751264735230081585917373 /
      6250000000000000000000000000000000000000000000000 : ℝ) * √2) +
    (206936108930920171049794384655126939339119117794552721 /
      15625000000000000000000000000000000000000000 +
      (-1170607401802810099036416687577630139990365275838454169 /
      125000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (644780100065435067191730373150146496373522133547883 / 62500000000000000000000000000000000000000
      + (-113982096865711758087066740595664479219595314366097 /
      15625000000000000000000000000000000000000 : ℝ) * √2) * x ^ 2 +
    (115601415399912428375398935707485099439925027 / 24414062500000000000000000000000000 +
      (-2615761430500276929052423341159044955313768737 / 781250000000000000000000000000000000 : ℝ) *
      √2) * x ^ 3 +
    (175299996156125015156980178811153061822219 / 125000000000000000000000000000000 +
      (-30988941801698930850513285299637625563921 / 31250000000000000000000000000000 : ℝ) * √2) * x
      ^ 4 +
    (546285389175086675492128176600070323 / 1953125000000000000000000000 +
      (-3090249508459220712186481191857692247 / 15625000000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (5923015088163591012691045393861 / 156250000000000000000000 + (-1047041618048375179106020168799
      / 39062500000000000000000 : ℝ) * √2) * x ^ 6 +
    (4144326865936468091283093 / 1220703125000000000 + (-23443218067462217286368777 /
      9765625000000000000 : ℝ) * √2) * x ^ 7 +
    (182585578123033268313 / 976562500000000 + (-32274324394409686467 / 244140625000000 : ℝ) * √2) *
      x ^ 8 +
    (6752781412146 / 1220703125 + (-19093794422247 / 4882812500 : ℝ) * √2) * x ^ 9 +
    (25781112 / 390625 + (-18198432 / 390625 : ℝ) * √2) * x ^ 10

private theorem mixedCert5_EEp_mid_det_eq (x : ℝ) :
    bern2Mid (fun C => c5EPair 1 c5M11 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) *
      bern2Mid (fun C => c5EPair 1 c5M22 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) -
      bern2Mid (fun C => c5EPair 1 c5M12 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) ^ 2
      = mixedCert5_EEp_mid_detExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_mid_detExact, c5EPair, bern2Mid, c5M11, c5M12, c5M22]
  linear_combination ((3033072 / 390625) * x ^ 10 * √2 ^ 2 - (9099216 / 390625) * x ^ 10 * √2 +
    (12890556 / 390625) * x ^ 10 + (960032592 / 1953125) * x ^ 9 * √2 ^ 2 -
    (2064580369191 / 1220703125) * x ^ 9 * √2 + (3376390706073 / 1220703125) * x ^ 9 +
    (640935636975453753 / 48828125000000) * x ^ 8 * √2 ^ 2 -
    (2463808349380541259 / 48828125000000) * x ^ 8 * √2 +
    (89404082062720220841 / 976562500000000) * x ^ 8 +
    (38858804224406797959 / 195312500000000) * x ^ 7 * √2 ^ 2 -
    (2032735053151352315017281 / 2441406250000000000) * x ^ 7 * √2 +
    (992512712234117557304367 / 610351562500000000) * x ^ 7 +
    (757306847548129709396475828351 / 390625000000000000000000) * x ^ 6 * √2 ^ 2 -
    (3379103882270140914737317885053 / 390625000000000000000000) * x ^ 6 * √2 +
    (27847236053909710845611449612479 / 1562500000000000000000000) * x ^ 6 +
    (2515113702887510417567977579491 / 195312500000000000000000) * x ^ 5 * √2 ^ 2 -
    (235875340080582084085934652874327191 / 3906250000000000000000000000) * x ^ 5 * √2 +
    (505980623810295596697687695020371573 / 3906250000000000000000000000) * x ^ 5 +
    (463510653204245803059212413215021921483 / 7812500000000000000000000000000) * x ^ 4 * √2 ^ 2 -
    (2262368451504395526702122184684120778449 / 7812500000000000000000000000000) * x ^ 4 * √2 +
    (10021937520953671656159586022375779469327 / 15625000000000000000000000000000) * x ^ 4 +
    (1460554445035726438069439076192727349043 / 7812500000000000000000000000000) * x ^ 3 * √2 ^ 2 -
    (184184722478043941972875608508475363705578161 / 195312500000000000000000000000000000) * x ^ 3 *
      √2 +
    (418635236640710571544744985787409509717750733 / 195312500000000000000000000000000000) * x ^ 3 +
    (240962721101407556467219381084822827845526481839 / 625000000000000000000000000000000000000) * x
      ^ 2 * √2 ^ 2 -
    (1248040294650588737572905547649810532793378728717 / 625000000000000000000000000000000000000) *
      x ^ 2 * √2 +
    (289498565960721359094377071546367137737377961488571 /
      62500000000000000000000000000000000000000) * x ^ 2 +
    (29644551779958690318855493791274104351726481839 / 62500000000000000000000000000000000000) * x *
      √2 ^ 2 -
    (78377273832727268928777124867275539461002394160157657 /
      31250000000000000000000000000000000000000000) * x * √2 +
    (184665198994838261146776453476146904055569902972620971 /
      31250000000000000000000000000000000000000000) * x +
    (6771547320160479900557613990172477509126481839 / 25000000000000000000000000000000000000) * √2 ^
      2 -
    (9103238518586680874792072755049926860470355980907657 /
      6250000000000000000000000000000000000000000) * √2 +
    (21716851596250881353563016878042636385015100376659324605791 /
      6250000000000000000000000000000000000000000000000)) * hs2

private def mixedCert5_EEp_mid_detLow (x : ℝ) : ℝ :=
    35546199344939529275484202735452081306837527068181966938613 /
      312500000000000000000000000000000000000000000000000000000000 +
    379770663197271181407588785081956018336773507813307371889 /
      6250000000000000000000000000000000000000000000000000000 * x +
    (-111982084554031541806753670112349541922233163993331543 /
      781250000000000000000000000000000000000000000000000 : ℝ) * x ^ 2 +
    91659814330050590578356406883237403389187834297 /
      39062500000000000000000000000000000000000000000 * x ^ 3 +
    862963205662745168412383522664185873809455401 / 1562500000000000000000000000000000000000000 * x
      ^ 4 +
    517369976746779855058379331369068221156607 / 781250000000000000000000000000000000000 * x ^ 5 +
    665771029289397923301092194364190919 / 1953125000000000000000000000000000 * x ^ 6 +
    44899532741162782776963221309537 / 488281250000000000000000000000 * x ^ 7 +
    180362776622911128752684427 / 12207031250000000000000000 * x ^ 8 +
    421130967334810286607 / 244140625000000000000 * x ^ 9 +
    69754143046581 / 610351562500000 * x ^ 10

private theorem mixedCert5_EEp_mid_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_mid_detLow x ≤ mixedCert5_EEp_mid_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_EEp_mid_detExact x - mixedCert5_EEp_mid_detLow x =
      34588021040099109116304272148926803751264735230081585917373 /
        6250000000000000000000000000000000000000000000000 * c5GapHi +
      1170607401802810099036416687577630139990365275838454169 /
        125000000000000000000000000000000000000000000 * c5GapHi * x +
      113982096865711758087066740595664479219595314366097 /
        15625000000000000000000000000000000000000 * c5GapHi * x ^ 2 +
      2615761430500276929052423341159044955313768737 / 781250000000000000000000000000000000 *
        c5GapHi * x ^ 3 +
      30988941801698930850513285299637625563921 / 31250000000000000000000000000000 * c5GapHi * x ^ 4
        +
      3090249508459220712186481191857692247 / 15625000000000000000000000000 * c5GapHi * x ^ 5 +
      1047041618048375179106020168799 / 39062500000000000000000 * c5GapHi * x ^ 6 +
      23443218067462217286368777 / 9765625000000000000 * c5GapHi * x ^ 7 +
      32274324394409686467 / 244140625000000 * c5GapHi * x ^ 8 +
      19093794422247 / 4882812500 * c5GapHi * x ^ 9 + 18198432 / 390625 * c5GapHi * x ^ 10 := by
    unfold mixedCert5_EEp_mid_detExact mixedCert5_EEp_mid_detLow c5GapHi
    ring
  have hrem : 0 ≤
      34588021040099109116304272148926803751264735230081585917373 /
        6250000000000000000000000000000000000000000000000 * c5GapHi +
      1170607401802810099036416687577630139990365275838454169 /
        125000000000000000000000000000000000000000000 * c5GapHi * x +
      113982096865711758087066740595664479219595314366097 /
        15625000000000000000000000000000000000000 * c5GapHi * x ^ 2 +
      2615761430500276929052423341159044955313768737 / 781250000000000000000000000000000000 *
        c5GapHi * x ^ 3 +
      30988941801698930850513285299637625563921 / 31250000000000000000000000000000 * c5GapHi * x ^ 4
        +
      3090249508459220712186481191857692247 / 15625000000000000000000000000 * c5GapHi * x ^ 5 +
      1047041618048375179106020168799 / 39062500000000000000000 * c5GapHi * x ^ 6 +
      23443218067462217286368777 / 9765625000000000000 * c5GapHi * x ^ 7 +
      32274324394409686467 / 244140625000000 * c5GapHi * x ^ 8 +
      19093794422247 / 4882812500 * c5GapHi * x ^ 9 + 18198432 / 390625 * c5GapHi * x ^ 10 := by
    positivity
  linarith

private theorem mixedCert5_EEp_mid_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEp_mid_detLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEp_mid_detLow x =
      35546199344939529275484202735452081306837527068181966938613 /
        312500000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      1934399515331295436313428128145232172990705066134718826383613 /
        31250000000000000000000000000000000000000000000000000000000 * x * (1 - x) ^ 9 +
      25540708717536338745622054873007147028292500327344777732457517 /
        62500000000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 8 +
      8256083640455508524743325609283061195974504880196254195820839 /
        7812500000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 7 +
      52602773102085486157894813797864381391155877569552789339090873 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 - x) ^ 6 +
      287754203167220327777331247672515330439086529989071933842307619 /
        78125000000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 - x) ^ 5 +
      302033919567287562187058204120125176250413318469803145195780873 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 - x) ^ 4 +
      127318256817242457002214886681183712717161714005415155869160839 /
        7812500000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 - x) ^ 3 +
      966944075313132327200026775934530003840033265043720835262487517 /
        62500000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 - x) ^ 2 +
      241041252316018605923202769164513020854782532892864119941943613 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 - x) +
      494956270365120042547765637814998025720899630194776933361388613 /
        312500000000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_EEp_mid_detLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEp_mid_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_mid_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEp_mid_detLow x
  := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEp_mid_detLow x =
      494956270365120042547765637814998025720899630194776933361388613 /
        312500000000000000000000000000000000000000000000000000000000 +
      50783003609820287324912573730097000973223419460382562683889 /
        6250000000000000000000000000000000000000000000000000000 * (x - 1) +
      13535099586385972543903345891353473249275554309064488457 /
        781250000000000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      775616793735412722661419401088615902962638227934297 /
        39062500000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      21047813309515467143973101221313303113375525401 / 1562500000000000000000000000000000000000000
        * (x - 1) ^ 4 +
      4462564840971418532656528220211569626756607 / 781250000000000000000000000000000000000 * (x -
        1) ^ 5 +
      3060857979488892642467992623991226919 / 1953125000000000000000000000000000 * (x - 1) ^ 6 +
      139633448641072460613526237949537 / 488281250000000000000000000000 * (x - 1) ^ 7 +
      432650440665498657725834427 / 12207031250000000000000000 * (x - 1) ^ 8 +
      700147539521134286607 / 244140625000000000000 * (x - 1) ^ 9 +
      69754143046581 / 610351562500000 * (x - 1) ^ 10 := by
    unfold mixedCert5_EEp_mid_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_mid_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_mid_detLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEp_mid_det_iv0 hx h0
  exact mixedCert5_EEp_mid_det_tail h0.le

/-- Even family `E`, pairing, Bernstein coefficient `mid` (determinant). -/
theorem mixedCert5_EEp_mid_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5EPair 1 c5M11 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) *
      bern2Mid (fun C => c5EPair 1 c5M22 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) -
      bern2Mid (fun C => c5EPair 1 c5M12 C (3 + x)) (6 + 3 * x + x ^ 2) (6 + 8 * x + 2 * x ^ 2) ^ 2
      := by
  rw [mixedCert5_EEp_mid_det_eq]
  exact le_trans (mixedCert5_EEp_mid_det_low_nonneg hx) (mixedCert5_EEp_mid_det_low_le hx)

private def mixedCert5_EEp_hi_11Exact (x : ℝ) : ℝ :=
    ((-14322729821591918697699137899 / 31250000000000000000000 : ℝ) + 5063885796343581229929412633 /
      15625000000000000000000 * √2) +
    ((-67723990926335727600891 / 156250000000000000 : ℝ) + 191636980806231090242673 /
      625000000000000000 * √2) * x +
    ((-32952094166935984089 / 195312500000000 : ℝ) + 11659517505937431363 / 97656250000000 * √2) * x
      ^ 2 +
    ((-290287760255681 / 9765625000 : ℝ) + 821654149287043 / 39062500000 * √2) * x ^ 3 +
    ((-58664113017 / 31250000 : ℝ) + 20739724339 / 15625000 * √2) * x ^ 4 +
    ((-2148 / 3125 : ℝ) + 1611 / 3125 * √2) * x ^ 5

private theorem mixedCert5_EEp_hi_11_eq (x : ℝ) :
    (c5EPair 1 c5M11 (6 + 8 * x + 2 * x ^ 2) (3 + x)) = mixedCert5_EEp_hi_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_hi_11Exact, c5EPair, c5M11]
  linear_combination (-(1074 / 3125) * x ^ 5 - (2127666 / 3125) * x ^ 4 -
    (185312938305681 / 19531250000) * x ^ 3 - (972963684388743 / 19531250000) * x ^ 2 -
    (37921167013433550989691 / 312500000000000000) * x -
    (7680547584606510989691 / 62500000000000000)) * hs2

private def mixedCert5_EEp_hi_11Low (x : ℝ) : ℝ :=
    5106068594098281237175385661142021 / 1562500000000000000000000000000000 +
    11965360246847442197553112101501 / 62500000000000000000000000000 * x +
    1300070411916038969559461031 / 9765625000000000000000000 * x ^ 2 +
    84340047659687671337191 / 3906250000000000000000 * x ^ 3 +
    (-165706847101647657 / 1562500000000000000 : ℝ) * x ^ 4 +
    13029804897807 / 312500000000000 * x ^ 5

private theorem mixedCert5_EEp_hi_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_hi_11Low x ≤ mixedCert5_EEp_hi_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEp_hi_11Exact x - mixedCert5_EEp_hi_11Low x =
      5063885796343581229929412633 / 15625000000000000000000 * c5GapLo +
      191636980806231090242673 / 625000000000000000 * c5GapLo * x +
      11659517505937431363 / 97656250000000 * c5GapLo * x ^ 2 +
      821654149287043 / 39062500000 * c5GapLo * x ^ 3 + 20739724339 / 15625000 * c5GapLo * x ^ 4 +
      1611 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEp_hi_11Exact mixedCert5_EEp_hi_11Low c5GapLo
    ring
  have hrem : 0 ≤
      5063885796343581229929412633 / 15625000000000000000000 * c5GapLo +
      191636980806231090242673 / 625000000000000000 * c5GapLo * x +
      11659517505937431363 / 97656250000000 * c5GapLo * x ^ 2 +
      821654149287043 / 39062500000 * c5GapLo * x ^ 3 + 20739724339 / 15625000 * c5GapLo * x ^ 4 +
      1611 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEp_hi_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEp_hi_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEp_hi_11Low x =
      5106068594098281237175385661142021 / 1562500000000000000000000000000000 * (1 - x) ^ 5 +
      64932869828335492224940946168647021 / 312500000000000000000000000000000 * x * (1 - x) ^ 4 +
      145560797653229326725657883172152021 / 156250000000000000000000000000000 * x ^ 2 * (1 - x) ^ 3
        +
      250363453975167291592813836671657021 / 156250000000000000000000000000000 * x ^ 3 * (1 - x) ^ 2
        +
      382681299331116564148496446667162021 / 312500000000000000000000000000000 * x ^ 4 * (1 - x) +
      545886801913113027183393353158667021 / 1562500000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEp_hi_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEp_hi_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_hi_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEp_hi_11Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEp_hi_11Low x =
      545886801913113027183393353158667021 / 1562500000000000000000000000000000 +
      32641100516399292606979381298301 / 62500000000000000000000000000 * (x - 1) +
      1930478576627949404950893531 / 9765625000000000000000000 * (x - 1) ^ 2 +
      84311704800897069767191 / 3906250000000000000000 * (x - 1) ^ 3 +
      160038275343527343 / 1562500000000000000 * (x - 1) ^ 4 +
      13029804897807 / 312500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEp_hi_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_hi_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_hi_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEp_hi_11_iv0 hx h0
  exact mixedCert5_EEp_hi_11_tail h0.le

/-- Even family `E`, pairing, Bernstein coefficient `hi` (`σσ` entry). -/
theorem mixedCert5_EEp_hi_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5EPair 1 c5M11 (6 + 8 * x + 2 * x ^ 2) (3 + x)) := by
  rw [mixedCert5_EEp_hi_11_eq]
  exact le_trans (mixedCert5_EEp_hi_11_low_nonneg hx) (mixedCert5_EEp_hi_11_low_le hx)

private def mixedCert5_EEp_hi_22Exact (x : ℝ) : ℝ :=
    ((-246397719283482279 / 15625000000000 : ℝ) + 87115226189848093 / 7812500000000 * √2) +
    ((-39009762522631 / 3906250000 : ℝ) + 110384420634693 / 15625000000 * √2) * x +
    ((-4246276853319 / 1562500000 : ℝ) + 1503741997173 / 781250000 * √2) * x ^ 2 +
    ((-1465086611 / 3906250 : ℝ) + 4154788233 / 15625000 * √2) * x ^ 3 +
    ((-3268491 / 156250 : ℝ) + 1151697 / 78125 * √2) * x ^ 4 +
    ((-264 / 3125 : ℝ) + 198 / 3125 * √2) * x ^ 5

private theorem mixedCert5_EEp_hi_22_eq (x : ℝ) :
    (c5EPair 1 c5M22 (6 + 8 * x + 2 * x ^ 2) (3 + x)) = mixedCert5_EEp_hi_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_hi_22Exact, c5EPair, c5M22]
  linear_combination (-(132 / 3125) * x ^ 5 - (21732 / 3125) * x ^ 4 -
    (871922211 / 7812500) * x ^ 3 - (5937238713 / 7812500) * x ^ 2 -
    (20822762305071 / 7812500000) * x - (6349624015071 / 1562500000)) * hs2

private def mixedCert5_EEp_hi_22Low (x : ℝ) : ℝ :=
    67472487225403068106041 / 781250000000000000000000 +
    6809464541372394130241 / 1562500000000000000000 * x +
    347390004790679918001 / 78125000000000000000 * x ^ 2 +
    1541142388388759221 / 1562500000000000000 * x ^ 3 +
    (-549998285915811 / 7812500000000000 : ℝ) * x ^ 4 + 800714267463 / 156250000000000 * x ^ 5

private theorem mixedCert5_EEp_hi_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_hi_22Low x ≤ mixedCert5_EEp_hi_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEp_hi_22Exact x - mixedCert5_EEp_hi_22Low x =
      87115226189848093 / 7812500000000 * c5GapLo + 110384420634693 / 15625000000 * c5GapLo * x +
      1503741997173 / 781250000 * c5GapLo * x ^ 2 + 4154788233 / 15625000 * c5GapLo * x ^ 3 +
      1151697 / 78125 * c5GapLo * x ^ 4 + 198 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEp_hi_22Exact mixedCert5_EEp_hi_22Low c5GapLo
    ring
  have hrem : 0 ≤
      87115226189848093 / 7812500000000 * c5GapLo + 110384420634693 / 15625000000 * c5GapLo * x +
      1503741997173 / 781250000 * c5GapLo * x ^ 2 + 4154788233 / 15625000 * c5GapLo * x ^ 3 +
      1151697 / 78125 * c5GapLo * x ^ 4 + 198 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEp_hi_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 4) : 0 ≤ mixedCert5_EEp_hi_22Low x := by
  have hz : 0 ≤ 4 - x := by linarith
  have key : 1024 * mixedCert5_EEp_hi_22Low x =
      67472487225403068106041 / 781250000000000000000000 * (4 - x) ^ 5 +
      2791258303774360720202441 / 156250000000000000000000 * x * (4 - x) ^ 4 +
      11073284196974197060314841 / 78125000000000000000000 * x ^ 2 * (4 - x) ^ 3 +
      29845205809668941595643241 / 78125000000000000000000 * x ^ 3 * (4 - x) ^ 2 +
      61222687560813671513387641 / 156250000000000000000000 * x ^ 4 * (4 - x) +
      108605059694885071680748041 / 781250000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEp_hi_22Low
    ring
  have hprod : 0 ≤ 1024 * mixedCert5_EEp_hi_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_hi_22_tail {x : ℝ} (hS : 4 ≤ x) : 0 ≤ mixedCert5_EEp_hi_22Low x := by
  have hy : 0 ≤ x - 4 := by linarith
  have key : mixedCert5_EEp_hi_22Low x =
      108605059694885071680748041 / 781250000000000000000000 +
      118455930335178500418401 / 1562500000000000000000 * (x - 4) +
      1000305648932916890601 / 78125000000000000000 * (x - 4) ^ 2 +
      1062290701398964021 / 1562500000000000000 * (x - 4) ^ 3 +
      250715981547189 / 7812500000000000 * (x - 4) ^ 4 +
      800714267463 / 156250000000000 * (x - 4) ^ 5 := by
    unfold mixedCert5_EEp_hi_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_hi_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_hi_22Low x := by
  rcases le_or_gt x (4) with h0 | h0
  · exact mixedCert5_EEp_hi_22_iv0 hx h0
  exact mixedCert5_EEp_hi_22_tail h0.le

/-- Even family `E`, pairing, Bernstein coefficient `hi` (`εε` entry). -/
theorem mixedCert5_EEp_hi_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5EPair 1 c5M22 (6 + 8 * x + 2 * x ^ 2) (3 + x)) := by
  rw [mixedCert5_EEp_hi_22_eq]
  exact le_trans (mixedCert5_EEp_hi_22_low_nonneg hx) (mixedCert5_EEp_hi_22_low_le hx)

private def mixedCert5_EEp_hi_detExact (x : ℝ) : ℝ :=
    (195659393806015511674127156165025908326609161065351676398447 /
      25000000000000000000000000000000000000000000000000 +
      (-34588021040099109116304272148926803751264735230081585917373 /
      6250000000000000000000000000000000000000000000000 : ℝ) * √2) +
    (238393649820307880053031256929403765730233568037318971 /
      15625000000000000000000000000000000000000000 +
      (-1348558126405565743562032707154943002703722544221134169 /
      125000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (49278516512230680629962376240880938297790450708881 / 3906250000000000000000000000000000000000 +
      (-8711293312100501798666958531241000781412225860979 / 976562500000000000000000000000000000000
      : ℝ) * √2) * x ^ 2 +
    (285237066303513577140431742162384332755162713 / 48828125000000000000000000000000000 +
      (-1613544518129784164478361598879620678231628707 / 390625000000000000000000000000000000 : ℝ) *
      √2) * x ^ 3 +
    (525338906720801625106045004177887586860301 / 312500000000000000000000000000000 +
      (-92867672389760468900071949242273950464759 / 78125000000000000000000000000000 : ℝ) * √2) * x
      ^ 4 +
    (304434479108020976206935740300335319 / 976562500000000000000000000 +
      (-1722141086733231743534271806918200141 / 7812500000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (28611218451235474535088970052331 / 781250000000000000000000 + (-5057793194947442703237485604529
      / 195312500000000000000000 : ℝ) * √2) * x ^ 6 +
    (1525773886368268505866689 / 610351562500000000 + (-8631071859240043780974571 /
      4882812500000000000 : ℝ) * √2) * x ^ 7 +
    (244173806184928154979 / 3125000000000000 + (-43164340213827916761 / 781250000000000 : ℝ) * √2)
      * x ^ 8 +
    (15733726237179 / 48828125000 + (-89001559350681 / 390625000000 : ℝ) * √2) * x ^ 9 +
    (1356039 / 19531250 + (-478602 / 9765625 : ℝ) * √2) * x ^ 10

private theorem mixedCert5_EEp_hi_det_eq (x : ℝ) :
    (c5EPair 1 c5M11 (6 + 8 * x + 2 * x ^ 2) (3 + x)) * (c5EPair 1 c5M22 (6 + 8 * x + 2 * x ^ 2) (3
      + x)) - (c5EPair 1 c5M12 (6 + 8 * x + 2 * x ^ 2) (3 + x)) ^ 2 = mixedCert5_EEp_hi_detExact x
      := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEp_hi_detExact, c5EPair, c5M11, c5M12, c5M22]
  linear_combination ((79767 / 9765625) * x ^ 10 * √2 ^ 2 - (239301 / 9765625) * x ^ 10 * √2 +
    (1356039 / 39062500) * x ^ 10 + (280403118 / 9765625) * x ^ 9 * √2 ^ 2 -
    (9606844842393 / 97656250000) * x ^ 9 * √2 + (15733726237179 / 97656250000) * x ^ 9 +
    (2391022434786333759 / 488281250000000) * x ^ 8 * √2 ^ 2 -
    (9582358256739266277 / 488281250000000) * x ^ 8 * √2 +
    (146468409696813915597 / 3906250000000000) * x ^ 8 +
    (16557878959382193579 / 122070312500000) * x ^ 7 * √2 ^ 2 -
    (713454601923977722165563 / 1220703125000000000) * x ^ 7 * √2 +
    (1440488627393078427249189 / 1220703125000000000) * x ^ 7 +
    (348664093765497917391744559737 / 195312500000000000000000) * x ^ 6 * √2 ^ 2 -
    (1585033828806959825078673839211 / 195312500000000000000000) * x ^ 6 * √2 +
    (2665494745860646608575223259401 / 156250000000000000000000) * x ^ 6 +
    (1361665568499044747608951390971 / 97656250000000000000000) * x ^ 5 * √2 ^ 2 -
    (129190230077906544256027312078981773 / 1953125000000000000000000000) * x ^ 5 * √2 +
    (280420866974736315895849392099395319 / 1953125000000000000000000000) * x ^ 5 +
    (273196181995895409183722660063245462863 / 3906250000000000000000000000000) * x ^ 4 * √2 ^ 2 -
    (1342850123393186240710231722970197854589 / 3906250000000000000000000000000) * x ^ 4 * √2 +
    (467842459858162513477751017737110201071 / 610351562500000000000000000000) * x ^ 4 +
    (111535481188356216508982108952110150793 / 488281250000000000000000000000) * x ^ 3 * √2 ^ 2 -
    (113008517672191341281824723975219697620697571 / 97656250000000000000000000000000000) * x ^ 3 *
      √2 +
    (257816022169735817836648698189765318930337713 / 97656250000000000000000000000000000) * x ^ 3 +
    (292771820497943016766055541555436853303526481839 / 625000000000000000000000000000000000000) * x
      ^ 2 * √2 ^ 2 -
    (1521002629017560889683525578100918357565522120717 / 625000000000000000000000000000000000000) *
      x ^ 2 * √2 +
    (353658729520403170116961453977299376097142344941327 /
      62500000000000000000000000000000000000000) * x ^ 2 +
    (33995556429288481178173152601143108594726481839 / 62500000000000000000000000000000000000) * x *
      √2 ^ 2 -
    (90081081953103001249145997264402059875270318160157657 /
      31250000000000000000000000000000000000000000) * x * √2 +
    (212594582501273676534924265562145581905932089604510971 /
      31250000000000000000000000000000000000000000) * x +
    (6771547320160479900557613990172477509126481839 / 25000000000000000000000000000000000000) * √2 ^
      2 -
    (9103238518586680874792072755049926860470355980907657 /
      6250000000000000000000000000000000000000000) * √2 +
    (21716851596250881353563016878042636385015100376659324605791 /
      6250000000000000000000000000000000000000000000000)) * hs2

private def mixedCert5_EEp_hi_detLow (x : ℝ) : ℝ :=
    35546199344939529275484202735452081306837527068181966938613 /
      312500000000000000000000000000000000000000000000000000000000 +
    327097478278104711506778143368119155667423226618728451889 /
      6250000000000000000000000000000000000000000000000000000 * x +
    (-989252482589390144972291683147486747246001211218501 /
      48828125000000000000000000000000000000000000000000 : ℝ) * x ^ 2 +
    (-530746697065200083693913315705188082425797162133 /
      19531250000000000000000000000000000000000000000 : ℝ) * x ^ 3 +
    243996924285922064973412255576821638398091679 / 3906250000000000000000000000000000000000000 * x
      ^ 4 +
    27583709979445089242936084760066928585221 / 390625000000000000000000000000000000000 * x ^ 5 +
    244040046193577791041857391252399049 / 9765625000000000000000000000000000 * x ^ 6 +
    610486625790594714973894888051 / 244140625000000000000000000000 * x ^ 7 +
    (-7189767391517705896052559 / 39062500000000000000000000 : ℝ) * x ^ 8 +
    129879536521165550961 / 19531250000000000000000 * x ^ 9 +
    29351515445181 / 244140625000000000 * x ^ 10

private theorem mixedCert5_EEp_hi_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEp_hi_detLow x ≤ mixedCert5_EEp_hi_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_EEp_hi_detExact x - mixedCert5_EEp_hi_detLow x =
      34588021040099109116304272148926803751264735230081585917373 /
        6250000000000000000000000000000000000000000000000 * c5GapHi +
      1348558126405565743562032707154943002703722544221134169 /
        125000000000000000000000000000000000000000000 * c5GapHi * x +
      8711293312100501798666958531241000781412225860979 / 976562500000000000000000000000000000000 *
        c5GapHi * x ^ 2 +
      1613544518129784164478361598879620678231628707 / 390625000000000000000000000000000000 *
        c5GapHi * x ^ 3 +
      92867672389760468900071949242273950464759 / 78125000000000000000000000000000 * c5GapHi * x ^ 4
        +
      1722141086733231743534271806918200141 / 7812500000000000000000000000 * c5GapHi * x ^ 5 +
      5057793194947442703237485604529 / 195312500000000000000000 * c5GapHi * x ^ 6 +
      8631071859240043780974571 / 4882812500000000000 * c5GapHi * x ^ 7 +
      43164340213827916761 / 781250000000000 * c5GapHi * x ^ 8 +
      89001559350681 / 390625000000 * c5GapHi * x ^ 9 + 478602 / 9765625 * c5GapHi * x ^ 10 := by
    unfold mixedCert5_EEp_hi_detExact mixedCert5_EEp_hi_detLow c5GapHi
    ring
  have hrem : 0 ≤
      34588021040099109116304272148926803751264735230081585917373 /
        6250000000000000000000000000000000000000000000000 * c5GapHi +
      1348558126405565743562032707154943002703722544221134169 /
        125000000000000000000000000000000000000000000 * c5GapHi * x +
      8711293312100501798666958531241000781412225860979 / 976562500000000000000000000000000000000 *
        c5GapHi * x ^ 2 +
      1613544518129784164478361598879620678231628707 / 390625000000000000000000000000000000 *
        c5GapHi * x ^ 3 +
      92867672389760468900071949242273950464759 / 78125000000000000000000000000000 * c5GapHi * x ^ 4
        +
      1722141086733231743534271806918200141 / 7812500000000000000000000000 * c5GapHi * x ^ 5 +
      5057793194947442703237485604529 / 195312500000000000000000 * c5GapHi * x ^ 6 +
      8631071859240043780974571 / 4882812500000000000 * c5GapHi * x ^ 7 +
      43164340213827916761 / 781250000000000 * c5GapHi * x ^ 8 +
      89001559350681 / 390625000000 * c5GapHi * x ^ 9 + 478602 / 9765625 * c5GapHi * x ^ 10 := by
    positivity
  linarith

private theorem mixedCert5_EEp_hi_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 4) : 0 ≤ mixedCert5_EEp_hi_detLow x := by
  have hz : 0 ≤ 4 - x := by linarith
  have key : 1048576 * mixedCert5_EEp_hi_detLow x =
      35546199344939529275484202735452081306837527068181966938613 /
        312500000000000000000000000000000000000000000000000000000000 * (4 - x) ^ 10 +
      6577495764907033759411047070097835194655302059442751004718613 /
        31250000000000000000000000000000000000000000000000000000000 * x * (4 - x) ^ 9 +
      97815117130791441736886955766281436188435794520600979902487517 /
        62500000000000000000000000000000000000000000000000000000000 * x ^ 2 * (4 - x) ^ 8 +
      25137178399793834347449803861554460770358181216215966760835839 /
        7812500000000000000000000000000000000000000000000000000000 * x ^ 3 * (4 - x) ^ 7 +
      385898230366662672153468212447689173014821494282392613759230873 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 4 * (4 - x) ^ 6 +
      10936196239102005624002837115981823735696781390753433677217832619 /
        78125000000000000000000000000000000000000000000000000000000 * x ^ 5 * (4 - x) ^ 5 +
      20206294588758012859870420095244411673298057400741534003265990873 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 6 * (4 - x) ^ 4 +
      11186544117009562918196817463913232234188056869809618192334195839 /
        7812500000000000000000000000000000000000000000000000000000 * x ^ 7 * (4 - x) ^ 3 +
      103117727462499119324584156053317842497493674772371838994982607517 /
        62500000000000000000000000000000000000000000000000000000000 * x ^ 8 * (4 - x) ^ 2 +
      29830106301011387647038483899972645725637711344830485301386958613 /
        31250000000000000000000000000000000000000000000000000000000 * x ^ 9 * (4 - x) +
      68618593042113676338075295038801834765826745450717847369944738613 /
        312500000000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_EEp_hi_detLow
    ring
  have hprod : 0 ≤ 1048576 * mixedCert5_EEp_hi_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEp_hi_det_tail {x : ℝ} (hS : 4 ≤ x) : 0 ≤ mixedCert5_EEp_hi_detLow x :=
  by
  have hy : 0 ≤ x - 4 := by linarith
  have key : mixedCert5_EEp_hi_detLow x =
      68618593042113676338075295038801834765826745450717847369944738613 /
        312500000000000000000000000000000000000000000000000000000000 +
      1939424337055114434551840556941459452009451705294368103427889 /
        6250000000000000000000000000000000000000000000000000000 * (x - 4) +
      8971833565591661558621538144679039664475370098724791499 /
        48828125000000000000000000000000000000000000000000 * (x - 4) ^ 2 +
      1145156475106566273330737054924074337111189537157867 /
        19531250000000000000000000000000000000000000000 * (x - 4) ^ 3 +
      41939828313920196505315558627568356059442291679 / 3906250000000000000000000000000000000000000
        * (x - 4) ^ 4 +
      428284947411000135035321677618587615625221 / 390625000000000000000000000000000000000 * (x - 4)
        ^ 5 +
      534764812211271034837901057869519049 / 9765625000000000000000000000000000 * (x - 4) ^ 6 +
      333085449058435582682583088051 / 244140625000000000000000000000 * (x - 4) ^ 7 +
      5542853817291064973139441 / 39062500000000000000000000 * (x - 4) ^ 8 +
      223804385945744750961 / 19531250000000000000000 * (x - 4) ^ 9 +
      29351515445181 / 244140625000000000 * (x - 4) ^ 10 := by
    unfold mixedCert5_EEp_hi_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEp_hi_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEp_hi_detLow x := by
  rcases le_or_gt x (4) with h0 | h0
  · exact mixedCert5_EEp_hi_det_iv0 hx h0
  exact mixedCert5_EEp_hi_det_tail h0.le

/-- Even family `E`, pairing, Bernstein coefficient `hi` (determinant). -/
theorem mixedCert5_EEp_hi_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5EPair 1 c5M11 (6 + 8 * x + 2 * x ^ 2) (3 + x)) * (c5EPair 1 c5M22 (6 + 8 * x + 2 * x ^ 2)
      (3 + x)) - (c5EPair 1 c5M12 (6 + 8 * x + 2 * x ^ 2) (3 + x)) ^ 2 := by
  rw [mixedCert5_EEp_hi_det_eq]
  exact le_trans (mixedCert5_EEp_hi_det_low_nonneg hx) (mixedCert5_EEp_hi_det_low_le hx)

private def mixedCert5_EEt_lo_11Exact (x : ℝ) : ℝ :=
    ((-769923732153751555680904211 / 62500000000000000000000 : ℝ) + 2560182528202170329897 /
      250000000000000000 * √2) +
    ((-135028043780607927 / 19531250000000 : ℝ) + 7962350956540570329897 / 1250000000000000000 * √2)
      * x +
    ((-277949039093107927 / 195312500000000 : ℝ) + 22041881606269 / 15625000000 * √2) * x ^ 2 +
    ((-91469437 / 625000 : ℝ) + 10320210535423 / 78125000000 * √2) * x ^ 3 +
    ((-91469437 / 12500000 : ℝ) + 1427 / 250 * √2) * x ^ 4 + (0 + 1427 / 6250 * √2) * x ^ 5

private theorem mixedCert5_EEt_lo_11_eq (x : ℝ) :
    (c5M11 (6) (5 + x)) = mixedCert5_EEt_lo_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_lo_11Exact, c5M11]
  ring

private def mixedCert5_EEt_lo_11Low (x : ℝ) : ℝ :=
    54094992491121807108553764117589 / 25000000000000000000000000000 +
    261866990913050968967516248517589 / 125000000000000000000000000000 * x +
    893600478029082605449753 / 1562500000000000000000 * x ^ 2 +
    316130208070896590483251 / 7812500000000000000000 * x ^ 3 +
    18869401350199 / 25000000000000 * x ^ 4 + 201808275350199 / 625000000000000 * x ^ 5

private theorem mixedCert5_EEt_lo_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_lo_11Low x ≤ mixedCert5_EEt_lo_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEt_lo_11Exact x - mixedCert5_EEt_lo_11Low x =
      2560182528202170329897 / 250000000000000000 * c5GapLo +
      7962350956540570329897 / 1250000000000000000 * c5GapLo * x +
      22041881606269 / 15625000000 * c5GapLo * x ^ 2 +
      10320210535423 / 78125000000 * c5GapLo * x ^ 3 + 1427 / 250 * c5GapLo * x ^ 4 +
      1427 / 6250 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEt_lo_11Exact mixedCert5_EEt_lo_11Low c5GapLo
    ring
  have hrem : 0 ≤
      2560182528202170329897 / 250000000000000000 * c5GapLo +
      7962350956540570329897 / 1250000000000000000 * c5GapLo * x +
      22041881606269 / 15625000000 * c5GapLo * x ^ 2 +
      10320210535423 / 78125000000 * c5GapLo * x ^ 3 + 1427 / 250 * c5GapLo * x ^ 4 +
      1427 / 6250 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEt_lo_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_lo_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_lo_11Low x =
      54094992491121807108553764117589 / 25000000000000000000000000000 * (1 - x) ^ 5 +
      807120901595548073340680175728657 / 62500000000000000000000000000 * x * (1 - x) ^ 4 +
      1911852813225310419866866719974903 / 62500000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      561934221011313792498557304123123 / 15625000000000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      2624517404322248564787313849010081 / 125000000000000000000000000000 * x ^ 4 * (1 - x) +
      304511391800970996596998662552767 / 62500000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEt_lo_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_lo_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_lo_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_lo_11Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_lo_11Low x =
      304511391800970996596998662552767 / 62500000000000000000000000000 +
      420596513687461401182672776517589 / 125000000000000000000000000000 * (x - 1) +
      2738499588154250399349259 / 3906250000000000000000 * (x - 1) ^ 2 +
      364942994177420215483251 / 7812500000000000000000 * (x - 1) ^ 3 +
      148077641050597 / 62500000000000 * (x - 1) ^ 4 +
      201808275350199 / 625000000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEt_lo_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_lo_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_lo_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_lo_11_iv0 hx h0
  exact mixedCert5_EEt_lo_11_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `lo` (`σσ` entry). -/
theorem mixedCert5_EEt_lo_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M11 (6) (5 + x)) := by
  rw [mixedCert5_EEt_lo_11_eq]
  exact le_trans (mixedCert5_EEt_lo_11_low_nonneg hx) (mixedCert5_EEt_lo_11_low_le hx)

private def mixedCert5_EEt_lo_22Exact (x : ℝ) : ℝ :=
    ((-13806860873998031 / 31250000000000 : ℝ) + 2116541338357 / 6250000000 * √2) +
    ((-70787481049 / 312500000 : ℝ) + 5858482488357 / 31250000000 * √2) * x +
    ((-133794481049 / 3125000000 : ℝ) + 239516469 / 6250000 * √2) * x ^ 2 +
    ((-63007 / 15625 : ℝ) + 104838823 / 31250000 * √2) * x ^ 3 +
    ((-63007 / 312500 : ℝ) + 3 / 25 * √2) * x ^ 4 + (0 + 3 / 625 * √2) * x ^ 5

private theorem mixedCert5_EEt_lo_22_eq (x : ℝ) :
    (c5M22 (6) (5 + x)) = mixedCert5_EEt_lo_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_lo_22Exact, c5M22]
  ring

private def mixedCert5_EEt_lo_22Low (x : ℝ) : ℝ :=
    23186929122161429282609 / 625000000000000000000 +
    120639728504161501832609 / 3125000000000000000000 * x +
    7113847677277367153 / 625000000000000000 * x ^ 2 +
    2225048534950789051 / 3125000000000000000 * x ^ 3 + (-79791931289 / 2500000000000 : ℝ) * x ^ 4 +
    424264068711 / 62500000000000 * x ^ 5

private theorem mixedCert5_EEt_lo_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_lo_22Low x ≤ mixedCert5_EEt_lo_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEt_lo_22Exact x - mixedCert5_EEt_lo_22Low x =
      2116541338357 / 6250000000 * c5GapLo + 5858482488357 / 31250000000 * c5GapLo * x +
      239516469 / 6250000 * c5GapLo * x ^ 2 + 104838823 / 31250000 * c5GapLo * x ^ 3 +
      3 / 25 * c5GapLo * x ^ 4 + 3 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEt_lo_22Exact mixedCert5_EEt_lo_22Low c5GapLo
    ring
  have hrem : 0 ≤
      2116541338357 / 6250000000 * c5GapLo + 5858482488357 / 31250000000 * c5GapLo * x +
      239516469 / 6250000 * c5GapLo * x ^ 2 + 104838823 / 31250000 * c5GapLo * x ^ 3 +
      3 / 25 * c5GapLo * x ^ 4 + 3 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEt_lo_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_lo_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_lo_22Low x =
      23186929122161429282609 / 625000000000000000000 * (1 - x) ^ 5 +
      350156478279098616948917 / 1562500000000000000000 * x * (1 - x) ^ 4 +
      838737304255552153612943 / 1562500000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      249014698853393971434013 / 390625000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1173290214385632574792661 / 3125000000000000000000 * x ^ 4 * (1 - x) +
      137145067162815286530827 / 1562500000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEt_lo_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_lo_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_lo_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_lo_22Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_lo_22Low x =
      137145067162815286530827 / 1562500000000000000000 +
      198160457242520290515609 / 3125000000000000000000 * (x - 1) +
      20929038270463601459 / 1562500000000000000 * (x - 1) ^ 2 +
      2038220912861289051 / 3125000000000000000 * (x - 1) ^ 3 +
      12652206133 / 6250000000000 * (x - 1) ^ 4 + 424264068711 / 62500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEt_lo_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_lo_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_lo_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_lo_22_iv0 hx h0
  exact mixedCert5_EEt_lo_22_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `lo` (`εε` entry). -/
theorem mixedCert5_EEt_lo_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M22 (6) (5 + x)) := by
  rw [mixedCert5_EEt_lo_22_eq]
  exact le_trans (mixedCert5_EEt_lo_22_low_nonneg hx) (mixedCert5_EEt_lo_22_low_le hx)

private def mixedCert5_EEt_lo_detExact (x : ℝ) : ℝ :=
    (670120302325831533263380648142271048149611723241475056199 /
      100000000000000000000000000000000000000000000000000 +
      (-470980274737128357294215773591840210426844736923073 /
      100000000000000000000000000000000000000000000 : ℝ) * √2) +
    (47142276822453798872090572920281492307028996087 / 6250000000000000000000000000000000000000 +
      (-2632809080055221217259928227503685353473260736923073 /
      500000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (228617412448464933242465407577454356732028996087 / 62500000000000000000000000000000000000000 +
      (-788720438518009046200363039742335964321203 / 312500000000000000000000000000000000 : ℝ) * √2)
      * x ^ 2 +
    (12620797117166621653282856718286914577 / 12500000000000000000000000000000 +
      (-1071007553391342857557040937637220321440401 / 1562500000000000000000000000000000000 : ℝ) *
      √2) * x ^ 3 +
    (44076942981185089885622173378286914577 / 250000000000000000000000000000000 +
      (-147470641414464840549598390926773 / 1250000000000000000000000000 : ℝ) * √2) * x ^ 4 +
    (6398223470788425628850897499 / 312500000000000000000000 + (-428222168486185138003438390926773 /
      31250000000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (5092268475572234199616965833 / 3125000000000000000000000 + (-4333608048039003718173 /
      3906250000000000000 : ℝ) * √2) * x ^ 6 +
    (142822685084689671 / 1562500000000000 + (-1207811120893071959739 / 19531250000000000000 : ℝ) *
      √2) * x ^ 7 +
    (222751685084689671 / 62500000000000000 + (-141293821653 / 62500000000 : ℝ) * √2) * x ^ 8 +
    (26643 / 312500 + (-15699313517 / 312500000000 : ℝ) * √2) * x ^ 9 +
    (26643 / 15625000 + 0 * √2) * x ^ 10

private theorem mixedCert5_EEt_lo_det_eq (x : ℝ) :
    (c5M11 (6) (5 + x)) * (c5M22 (6) (5 + x)) - (c5M12 (6) (5 + x)) ^ 2 = mixedCert5_EEt_lo_detExact
      x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_lo_detExact, c5M11, c5M12, c5M22]
  linear_combination ((26643 / 31250000) * x ^ 10 + (26643 / 625000) * x ^ 9 +
    (2399087604599437 / 1562500000000000) * x ^ 8 + (1399975104599437 / 39062500000000) * x ^ 7 +
    (1877355320733704122872770433 / 3125000000000000000000000) * x ^ 6 +
    (2271638669322688768618311299 / 312500000000000000000000) * x ^ 5 +
    (3785199470792497921667425326149717153 / 62500000000000000000000000000000) * x ^ 4 +
    (1039348452880824507303573161149717153 / 3125000000000000000000000000000) * x ^ 3 +
    (11438792295044577709599137473680173894347386871 / 10000000000000000000000000000000000000000) *
      x ^ 2 +
    (2230260172381461158706293823284699446347386871 / 1000000000000000000000000000000000000000) * x
      +
    (752394146684497766728623776685830834347386871 / 400000000000000000000000000000000000000)) * hs2

private def mixedCert5_EEt_lo_detLow (x : ℝ) : ℝ :=
    202680508956306052150515060128358803106740372717103442610313 /
      5000000000000000000000000000000000000000000000000000000 +
    2401391881249945249356139629070671312413505706071846632660313 /
      25000000000000000000000000000000000000000000000000000000 * x +
    1383396058192766260012281010198866112733195361892843 /
      15625000000000000000000000000000000000000000000 * x ^ 2 +
    3148311611418433691132266065921777562992090446714281 /
      78125000000000000000000000000000000000000000000 * x ^ 3 +
    591486688235578260660232469028352941870013 / 62500000000000000000000000000000000000 * x ^ 4 +
    1711237434695305352651761118929664297620013 / 1562500000000000000000000000000000000000 * x ^ 5 +
    11834415944470756402885170805913 / 195312500000000000000000000000 * x ^ 6 +
    3859034779912437212791043749059 / 976562500000000000000000000000 * x ^ 7 +
    1146602311125808039293 / 3125000000000000000000 * x ^ 8 +
    222040895210147165477 / 15625000000000000000000 * x ^ 9 + 26643 / 15625000 * x ^ 10

private theorem mixedCert5_EEt_lo_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_lo_detLow x ≤ mixedCert5_EEt_lo_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_EEt_lo_detExact x - mixedCert5_EEt_lo_detLow x =
      470980274737128357294215773591840210426844736923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      2632809080055221217259928227503685353473260736923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      788720438518009046200363039742335964321203 / 312500000000000000000000000000000000 * c5GapHi *
        x ^ 2 +
      1071007553391342857557040937637220321440401 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 3 +
      147470641414464840549598390926773 / 1250000000000000000000000000 * c5GapHi * x ^ 4 +
      428222168486185138003438390926773 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      4333608048039003718173 / 3906250000000000000 * c5GapHi * x ^ 6 +
      1207811120893071959739 / 19531250000000000000 * c5GapHi * x ^ 7 +
      141293821653 / 62500000000 * c5GapHi * x ^ 8 +
      15699313517 / 312500000000 * c5GapHi * x ^ 9 := by
    unfold mixedCert5_EEt_lo_detExact mixedCert5_EEt_lo_detLow c5GapHi
    ring
  have hrem : 0 ≤
      470980274737128357294215773591840210426844736923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      2632809080055221217259928227503685353473260736923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      788720438518009046200363039742335964321203 / 312500000000000000000000000000000000 * c5GapHi *
        x ^ 2 +
      1071007553391342857557040937637220321440401 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 3 +
      147470641414464840549598390926773 / 1250000000000000000000000000 * c5GapHi * x ^ 4 +
      428222168486185138003438390926773 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      4333608048039003718173 / 3906250000000000000 * c5GapHi * x ^ 6 +
      1207811120893071959739 / 19531250000000000000 * c5GapHi * x ^ 7 +
      141293821653 / 62500000000 * c5GapHi * x ^ 8 +
      15699313517 / 312500000000 * c5GapHi * x ^ 9 := by
    positivity
  linarith

private theorem mixedCert5_EEt_lo_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_lo_detLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_lo_detLow x =
      202680508956306052150515060128358803106740372717103442610313 /
        5000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      12535417329065247856881892635488611467750524341927018763175963 /
        25000000000000000000000000000000000000000000000000000000 * x * (1 - x) ^ 9 +
      34714537569763397497045397403417479145555623897511721540631621 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 8 +
      56693335589825741794112396198799976043518199656006376165489767 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 7 +
      241898204260512103462453550104449229136554655338216543862147471 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 - x) ^ 6 +
      352254353507981485570629380802510173946022846112060857262096909 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 - x) ^ 5 +
      88659836742065090110995545560478236202104760361651206707003511 /
        3125000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 - x) ^ 4 +
      121887612442106789050345897390130539425540931612273965677413523 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 - x) ^ 3 +
      219018132173034351806591281495866177873696069374654088083091693 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 - x) ^ 2 +
      58069081275787598353441494412259225342643385463370171664458467 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 - x) +
      3450642738143567927554603356211484254193857249817241282855939 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_EEt_lo_detLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_lo_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_lo_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_lo_detLow x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_lo_detLow x =
      3450642738143567927554603356211484254193857249817241282855939 /
        12500000000000000000000000000000000000000000000000000000 +
      10943773487083760197650572711970459741233759532974653992660313 /
        25000000000000000000000000000000000000000000000000000000 * (x - 1) +
      10866011131042312664893959132135519792738676074803529 /
        39062500000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      7068558881095062939242715799473043621152161946714281 /
        78125000000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      2502307853954662166768740146701400903485039 / 156250000000000000000000000000000000000 * (x -
        1) ^ 4 +
      2444526952226130029725242587581870697620013 / 1562500000000000000000000000000000000000 * (x -
        1) ^ 5 +
      48866748739472467733265580136489 / 488281250000000000000000000000 * (x - 1) ^ 6 +
      7424955071949788433346793749059 / 976562500000000000000000000000 * (x - 1) ^ 7 +
      4465157306260182342879 / 7812500000000000000000 * (x - 1) ^ 8 +
      488470895210147165477 / 15625000000000000000000 * (x - 1) ^ 9 +
      26643 / 15625000 * (x - 1) ^ 10 := by
    unfold mixedCert5_EEt_lo_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_lo_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_lo_detLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_lo_det_iv0 hx h0
  exact mixedCert5_EEt_lo_det_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `lo` (determinant). -/
theorem mixedCert5_EEt_lo_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M11 (6) (5 + x)) * (c5M22 (6) (5 + x)) - (c5M12 (6) (5 + x)) ^ 2 := by
  rw [mixedCert5_EEt_lo_det_eq]
  exact le_trans (mixedCert5_EEt_lo_det_low_nonneg hx) (mixedCert5_EEt_lo_det_low_le hx)

private def mixedCert5_EEt_mid_11Exact (x : ℝ) : ℝ :=
    ((-769923732153751555680904211 / 62500000000000000000000 : ℝ) + 2560182528202170329897 /
      250000000000000000 * √2) +
    ((-1749623346782210537 / 195312500000000 : ℝ) + 10301369980509210329897 / 1250000000000000000 *
      √2) * x +
    ((-91112673933942519 / 31250000000000 : ℝ) + 245819318080463 / 78125000000 * √2) * x ^ 2 +
    ((-3826740203 / 7812500 : ℝ) + 2241335799413 / 3125000000 * √2) * x ^ 3 +
    ((-1990702751 / 62500000 : ℝ) + 113269 / 1250 * √2) * x ^ 4 + (0 + 29357 / 6250 * √2) * x ^ 5

private theorem mixedCert5_EEt_mid_11_eq (x : ℝ) :
    bern2Mid (fun C => c5M11 C (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) = mixedCert5_EEt_mid_11Exact x
      := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_mid_11Exact, bern2Mid, c5M11]
  ring

private def mixedCert5_EEt_mid_11Low (x : ℝ) : ℝ :=
    54094992491121807108553764117589 / 25000000000000000000000000000 +
    337074771802116037043923928517589 / 125000000000000000000000000000 * x +
    11985932868707943202897731 / 7812500000000000000000 * x ^ 2 +
    163903140415527048488881 / 312500000000000000000 * x ^ 3 +
    12037250097608753 / 125000000000000 * x ^ 4 + 4151706755049609 / 625000000000000 * x ^ 5

private theorem mixedCert5_EEt_mid_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_mid_11Low x ≤ mixedCert5_EEt_mid_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEt_mid_11Exact x - mixedCert5_EEt_mid_11Low x =
      2560182528202170329897 / 250000000000000000 * c5GapLo +
      10301369980509210329897 / 1250000000000000000 * c5GapLo * x +
      245819318080463 / 78125000000 * c5GapLo * x ^ 2 +
      2241335799413 / 3125000000 * c5GapLo * x ^ 3 + 113269 / 1250 * c5GapLo * x ^ 4 +
      29357 / 6250 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEt_mid_11Exact mixedCert5_EEt_mid_11Low c5GapLo
    ring
  have hrem : 0 ≤
      2560182528202170329897 / 250000000000000000 * c5GapLo +
      10301369980509210329897 / 1250000000000000000 * c5GapLo * x +
      245819318080463 / 78125000000 * c5GapLo * x ^ 2 +
      2241335799413 / 3125000000 * c5GapLo * x ^ 3 + 113269 / 1250 * c5GapLo * x ^ 4 +
      29357 / 6250 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEt_mid_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_mid_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_mid_11Low x =
      54094992491121807108553764117589 / 25000000000000000000000000000 * (1 - x) ^ 5 +
      844724792040080607378884015728657 / 62500000000000000000000000000 * x * (1 - x) ^ 4 +
      2122411818831940797424873807974903 / 62500000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      671010536154122333853234408123123 / 15625000000000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      3419158439614520991419735705010081 / 125000000000000000000000000000 * x ^ 4 * (1 - x) +
      438876753885940829014304422552767 / 62500000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEt_mid_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_mid_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_mid_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_mid_11Low x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_mid_11Low x =
      438876753885940829014304422552767 / 62500000000000000000000000000 +
      969609099244887298723308520517589 / 125000000000000000000000000000 * (x - 1) +
      14655800265428477669781903 / 3906250000000000000000 * (x - 1) ^ 2 +
      305034175166862623488881 / 312500000000000000000 * (x - 1) ^ 3 +
      8094478426329181 / 62500000000000 * (x - 1) ^ 4 +
      4151706755049609 / 625000000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEt_mid_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_mid_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_mid_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_mid_11_iv0 hx h0
  exact mixedCert5_EEt_mid_11_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `mid` (`σσ` entry). -/
theorem mixedCert5_EEt_mid_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5M11 C (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) := by
  rw [mixedCert5_EEt_mid_11_eq]
  exact le_trans (mixedCert5_EEt_mid_11_low_nonneg hx) (mixedCert5_EEt_mid_11_low_le hx)

private def mixedCert5_EEt_mid_22Exact (x : ℝ) : ℝ :=
    ((-13806860873998031 / 31250000000000 : ℝ) + 2116541338357 / 6250000000 * √2) +
    ((-386097173987 / 1562500000 : ℝ) + 6399701628357 / 31250000000 * √2) * x +
    ((-9111318271 / 156250000 : ℝ) + 844565479 / 15625000 * √2) * x ^ 2 +
    ((-119623 / 15625 : ℝ) + 13414989 / 1562500 * √2) * x ^ 3 +
    ((-143887 / 312500 : ℝ) + 2731 / 3125 * √2) * x ^ 4 + (0 + 139 / 3125 * √2) * x ^ 5

private theorem mixedCert5_EEt_mid_22_eq (x : ℝ) :
    bern2Mid (fun C => c5M22 C (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) = mixedCert5_EEt_mid_22Exact x
      := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_mid_22Exact, bern2Mid, c5M22]
  ring

private def mixedCert5_EEt_mid_22Low (x : ℝ) : ℝ :=
    23186929122161429282609 / 625000000000000000000 +
    132860135820384278012609 / 3125000000000000000000 * x +
    28326412761131542523 / 1562500000000000000 * x ^ 2 +
    700935938284436393 / 156250000000000000 * x ^ 3 + 242334723883247 / 312500000000000 * x ^ 4 +
    19657568516943 / 312500000000000 * x ^ 5

private theorem mixedCert5_EEt_mid_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_mid_22Low x ≤ mixedCert5_EEt_mid_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEt_mid_22Exact x - mixedCert5_EEt_mid_22Low x =
      2116541338357 / 6250000000 * c5GapLo + 6399701628357 / 31250000000 * c5GapLo * x +
      844565479 / 15625000 * c5GapLo * x ^ 2 + 13414989 / 1562500 * c5GapLo * x ^ 3 +
      2731 / 3125 * c5GapLo * x ^ 4 + 139 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEt_mid_22Exact mixedCert5_EEt_mid_22Low c5GapLo
    ring
  have hrem : 0 ≤
      2116541338357 / 6250000000 * c5GapLo + 6399701628357 / 31250000000 * c5GapLo * x +
      844565479 / 15625000 * c5GapLo * x ^ 2 + 13414989 / 1562500 * c5GapLo * x ^ 3 +
      2731 / 3125 * c5GapLo * x ^ 4 + 139 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEt_mid_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_mid_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_mid_22Low x =
      23186929122161429282609 / 625000000000000000000 * (1 - x) ^ 5 +
      356266681937210005038917 / 1562500000000000000000 * x * (1 - x) ^ 4 +
      873719912455935830613443 / 1562500000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      267560558295356889400513 / 390625000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1311533032672572024973661 / 3125000000000000000000 * x ^ 4 * (1 - x) +
      161043124321572568665827 / 1562500000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEt_mid_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_mid_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_mid_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_mid_22Low x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_mid_22Low x =
      161043124321572568665827 / 1562500000000000000000 +
      298898210543153661684609 / 3125000000000000000000 * (x - 1) +
      57607411052009194313 / 1562500000000000000 * (x - 1) ^ 2 +
      1283893228635645393 / 156250000000000000 * (x - 1) ^ 3 +
      170311283233981 / 156250000000000 * (x - 1) ^ 4 +
      19657568516943 / 312500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEt_mid_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_mid_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_mid_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_mid_22_iv0 hx h0
  exact mixedCert5_EEt_mid_22_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `mid` (`εε` entry). -/
theorem mixedCert5_EEt_mid_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5M22 C (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) := by
  rw [mixedCert5_EEt_mid_22_eq]
  exact le_trans (mixedCert5_EEt_mid_22_low_nonneg hx) (mixedCert5_EEt_mid_22_low_le hx)

private def mixedCert5_EEt_mid_detExact (x : ℝ) : ℝ :=
    (670120302325831533263380648142271048149611723241475056199 /
      100000000000000000000000000000000000000000000000000 +
      (-470980274737128357294215773591840210426844736923073 /
      100000000000000000000000000000000000000000000 : ℝ) * √2) +
    (5031215247106274866076824811487701693661526679 / 488281250000000000000000000000000000000 +
      (-3603663455445603490146103126927681950427558336923073 /
      500000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (189003081367345102053621584553973926097610143839 / 25000000000000000000000000000000000000000 +
      (-2049877985244057283475628466539401759018249 / 390625000000000000000000000000000000 : ℝ) *
      √2) * x ^ 2 +
    (21336855815932592160316592111537066209 / 6250000000000000000000000000000 +
      (-365544179641184372838959499263864718971451 / 156250000000000000000000000000000000 : ℝ) * √2)
      * x ^ 3 +
    (1295410379997960655837924884421792850057 / 1250000000000000000000000000000000 +
      (-21705560664946473673512171409717829 / 31250000000000000000000000000 : ℝ) * √2) * x ^ 4 +
    (345516512628108753986941493381 / 1562500000000000000000000 +
      (-4454418712640654978620323771084281 / 31250000000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (2126066201700367254564610719 / 62500000000000000000000 + (-399386170920430772052969 /
      19531250000000000000 : ℝ) * √2) * x ^ 6 +
    (14827610152461790451 / 3906250000000000 + (-7815113800386800489667 / 3906250000000000000 : ℝ) *
      √2) * x ^ 7 +
    (18765336166747735271 / 62500000000000000 + (-7585844433741 / 62500000000 : ℝ) * √2) * x ^ 8 +
    (605063187 / 39062500 + (-5374036807953 / 1562500000000 : ℝ) * √2) * x ^ 9 +
    (6222963 / 15625000 + 0 * √2) * x ^ 10

private theorem mixedCert5_EEt_mid_det_eq (x : ℝ) :
    bern2Mid (fun C => c5M11 C (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) * bern2Mid (fun C => c5M22 C (5
      + x)) (6) (6 + 8 * x + 2 * x ^ 2) - bern2Mid (fun C => c5M12 C (5 + x)) (6) (6 + 8 * x + 2 * x
      ^ 2) ^ 2 = mixedCert5_EEt_mid_detExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_mid_detExact, bern2Mid, c5M11, c5M12, c5M22]
  linear_combination ((6222963 / 31250000) * x ^ 10 + (605063187 / 78125000) * x ^ 9 +
    (55875169840108501 / 390625000000000) * x ^ 8 +
    (6540884183079789313 / 3906250000000000) * x ^ 7 +
    (8612539073354108305667869889 / 625000000000000000000000) * x ^ 6 +
    (25760975545431748039081717409 / 312500000000000000000000) * x ^ 5 +
    (1117800190208634374828379931190313659 / 3125000000000000000000000000000) * x ^ 4 +
    (34408889345090544604020093736973063719 / 31250000000000000000000000000000) * x ^ 3 +
    (23053636280630628106695724343324356575147386871 / 10000000000000000000000000000000000000000) *
      x ^ 2 +
    (3003772110040090644807210945039189089547386871 / 1000000000000000000000000000000000000000) * x
      +
    (752394146684497766728623776685830834347386871 / 400000000000000000000000000000000000000)) * hs2

private def mixedCert5_EEt_mid_detLow (x : ℝ) : ℝ :=
    202680508956306052150515060128358803106740372717103442610313 /
      5000000000000000000000000000000000000000000000000000000 +
    2780734004623907037709343857807606927980973975537632232660313 /
      25000000000000000000000000000000000000000000000000000000 * x +
    2710394920421594749949160854090930150996114388225119 /
      19531250000000000000000000000000000000000000000 * x ^ 2 +
    823192945034039096647188764096777170099335588619331 /
      7812500000000000000000000000000000000000000000 * x ^ 3 +
    84448061425993113505579456745929187536766349 / 1562500000000000000000000000000000000000 * x ^ 4
      +
    30541544831325043280384952492295166588452561 / 1562500000000000000000000000000000000000 * x ^ 5
      +
    4978917424433740069111890707089689 / 976562500000000000000000000000 * x ^ 6 +
    188768511220583655428885177503627 / 195312500000000000000000000000 * x ^ 7 +
    401866604322319089536821 / 3125000000000000000000 * x ^ 8 +
    830124587073177197719593 / 78125000000000000000000 * x ^ 9 + 6222963 / 15625000 * x ^ 10

private theorem mixedCert5_EEt_mid_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_mid_detLow x ≤ mixedCert5_EEt_mid_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_EEt_mid_detExact x - mixedCert5_EEt_mid_detLow x =
      470980274737128357294215773591840210426844736923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      3603663455445603490146103126927681950427558336923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      2049877985244057283475628466539401759018249 / 390625000000000000000000000000000000 * c5GapHi *
        x ^ 2 +
      365544179641184372838959499263864718971451 / 156250000000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      21705560664946473673512171409717829 / 31250000000000000000000000000 * c5GapHi * x ^ 4 +
      4454418712640654978620323771084281 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      399386170920430772052969 / 19531250000000000000 * c5GapHi * x ^ 6 +
      7815113800386800489667 / 3906250000000000000 * c5GapHi * x ^ 7 +
      7585844433741 / 62500000000 * c5GapHi * x ^ 8 +
      5374036807953 / 1562500000000 * c5GapHi * x ^ 9 := by
    unfold mixedCert5_EEt_mid_detExact mixedCert5_EEt_mid_detLow c5GapHi
    ring
  have hrem : 0 ≤
      470980274737128357294215773591840210426844736923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      3603663455445603490146103126927681950427558336923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      2049877985244057283475628466539401759018249 / 390625000000000000000000000000000000 * c5GapHi *
        x ^ 2 +
      365544179641184372838959499263864718971451 / 156250000000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      21705560664946473673512171409717829 / 31250000000000000000000000000 * c5GapHi * x ^ 4 +
      4454418712640654978620323771084281 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      399386170920430772052969 / 19531250000000000000 * c5GapHi * x ^ 6 +
      7815113800386800489667 / 3906250000000000000 * c5GapHi * x ^ 7 +
      7585844433741 / 62500000000 * c5GapHi * x ^ 8 +
      5374036807953 / 1562500000000 * c5GapHi * x ^ 9 := by
    positivity
  linarith

private theorem mixedCert5_EEt_mid_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_mid_detLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_mid_detLow x =
      202680508956306052150515060128358803106740372717103442610313 /
        5000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      12914759452439209645235096864225547083317992611392804363175963 /
        25000000000000000000000000000000000000000000000000000000 * x * (1 - x) ^ 9 +
      37049513027461833176592454571192791822060188029057558500631621 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 8 +
      63025847737367584999148956537272485740469342992155975925489767 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 7 +
      281663717846008933672394960912468668717496661870590500822147471 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 - x) ^ 6 +
      431972639141930895510547511950758894281558615962243786062096909 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 - x) ^ 5 +
      115134291539391345547360902943053714392794709502629501307003511 /
        3125000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 - x) ^ 4 +
      168528177461213041474088471300380548791122686072191193757413523 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 - x) ^ 3 +
      324163304208613557541488512274437543210084071729910343123091693 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 - x) ^ 2 +
      92493958684819153939150316157665528115796887320192095184458467 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 - x) +
      5946303178358037309663503093594514220755539349816580482855939 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_EEt_mid_detLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_mid_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_mid_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_mid_detLow x
  := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_mid_detLow x =
      5946303178358037309663503093594514220755539349816580482855939 /
        12500000000000000000000000000000000000000000000000000000 +
      26432104882341592254119745714224756299313899676139514472660313 /
        25000000000000000000000000000000000000000000000000000000 * (x - 1) +
      42007753277288328060704601998365734431110355205740203 /
        39062500000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      5163741867654908420432366806469547290257290618619331 /
        7812500000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      212896457122248544879159777619286558239514577 / 781250000000000000000000000000000000000 * (x -
        1) ^ 4 +
      123553259538996343101196175460965516988452561 / 1562500000000000000000000000000000000000 * (x
        - 1) ^ 5 +
      8027727655388148050087814159858317 / 488281250000000000000000000000 * (x - 1) ^ 6 +
      473747470718329147992059047503627 / 195312500000000000000000000000 * (x - 1) ^ 7 +
      9458976533358286008948431 / 39062500000000000000000 * (x - 1) ^ 8 +
      1141272737073177197719593 / 78125000000000000000000 * (x - 1) ^ 9 +
      6222963 / 15625000 * (x - 1) ^ 10 := by
    unfold mixedCert5_EEt_mid_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_mid_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_mid_detLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_mid_det_iv0 hx h0
  exact mixedCert5_EEt_mid_det_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `mid` (determinant). -/
theorem mixedCert5_EEt_mid_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bern2Mid (fun C => c5M11 C (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) * bern2Mid (fun C => c5M22 C
      (5 + x)) (6) (6 + 8 * x + 2 * x ^ 2) - bern2Mid (fun C => c5M12 C (5 + x)) (6) (6 + 8 * x + 2
      * x ^ 2) ^ 2 := by
  rw [mixedCert5_EEt_mid_det_eq]
  exact le_trans (mixedCert5_EEt_mid_det_low_nonneg hx) (mixedCert5_EEt_mid_det_low_le hx)

private def mixedCert5_EEt_hi_11Exact (x : ℝ) : ℝ :=
    ((-769923732153751555680904211 / 62500000000000000000000 : ℝ) + 2560182528202170329897 /
      250000000000000000 * √2) +
    ((-537241563939585451 / 48828125000000 : ℝ) + 12640389004477850329897 / 1250000000000000000 *
      √2) * x +
    ((-1548521749762347121 / 390625000000000 : ℝ) + 324321228129581 / 78125000000 * √2) * x ^ 2 +
    ((-9552284479 / 15625000 : ℝ) + 61770979435227 / 78125000000 * √2) * x ^ 3 +
    ((-1790088113 / 62500000 : ℝ) + 354611 / 6250 * √2) * x ^ 4 + (0 + 179 / 6250 * √2) * x ^ 5

private theorem mixedCert5_EEt_hi_11_eq (x : ℝ) :
    (c5M11 (6 + 8 * x + 2 * x ^ 2) (5 + x)) = mixedCert5_EEt_hi_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_hi_11Exact, c5M11]
  ring

private def mixedCert5_EEt_hi_11Low (x : ℝ) : ℝ :=
    54094992491121807108553764117589 / 25000000000000000000000000000 +
    412282552691181105120331608517589 / 125000000000000000000000000000 * x +
    14895512943287877378546697 / 7812500000000000000000 * x ^ 2 +
    3959593448317638633960799 / 7812500000000000000000 * x ^ 3 +
    32248687426558807 / 625000000000000 * x ^ 4 + 25314422766423 / 625000000000000 * x ^ 5

private theorem mixedCert5_EEt_hi_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_hi_11Low x ≤ mixedCert5_EEt_hi_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEt_hi_11Exact x - mixedCert5_EEt_hi_11Low x =
      2560182528202170329897 / 250000000000000000 * c5GapLo +
      12640389004477850329897 / 1250000000000000000 * c5GapLo * x +
      324321228129581 / 78125000000 * c5GapLo * x ^ 2 +
      61770979435227 / 78125000000 * c5GapLo * x ^ 3 + 354611 / 6250 * c5GapLo * x ^ 4 +
      179 / 6250 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEt_hi_11Exact mixedCert5_EEt_hi_11Low c5GapLo
    ring
  have hrem : 0 ≤
      2560182528202170329897 / 250000000000000000 * c5GapLo +
      12640389004477850329897 / 1250000000000000000 * c5GapLo * x +
      324321228129581 / 78125000000 * c5GapLo * x ^ 2 +
      61770979435227 / 78125000000 * c5GapLo * x ^ 3 + 354611 / 6250 * c5GapLo * x ^ 4 +
      179 / 6250 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEt_hi_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_hi_11Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_hi_11Low x =
      54094992491121807108553764117589 / 25000000000000000000000000000 * (1 - x) ^ 5 +
      882328682484613141417087855728657 / 62500000000000000000000000000 * x * (1 - x) ^ 4 +
      2296104021206710406982880895974903 / 62500000000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      744597882144259664807911512123123 / 15625000000000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      3849646372152063910052157561010081 / 125000000000000000000000000000 * x ^ 4 * (1 - x) +
      495447008891171721431610182552767 / 62500000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEt_hi_11Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_hi_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_hi_11_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_hi_11Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_hi_11Low x =
      495447008891171721431610182552767 / 62500000000000000000000000000 +
      1104823716759653304263944264517589 / 125000000000000000000000000000 * (x - 1) +
      14598054574039253340214547 / 3906250000000000000000 * (x - 1) ^ 2 +
      5575192122491381858960799 / 7812500000000000000000 * (x - 1) ^ 3 +
      16187629770195461 / 312500000000000 * (x - 1) ^ 4 +
      25314422766423 / 625000000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEt_hi_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_hi_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_hi_11Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_hi_11_iv0 hx h0
  exact mixedCert5_EEt_hi_11_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `hi` (`σσ` entry). -/
theorem mixedCert5_EEt_hi_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M11 (6 + 8 * x + 2 * x ^ 2) (5 + x)) := by
  rw [mixedCert5_EEt_hi_11_eq]
  exact le_trans (mixedCert5_EEt_hi_11_low_nonneg hx) (mixedCert5_EEt_hi_11_low_le hx)

private def mixedCert5_EEt_hi_22Exact (x : ℝ) : ℝ :=
    ((-13806860873998031 / 31250000000000 : ℝ) + 2116541338357 / 6250000000 * √2) +
    ((-418256942729 / 1562500000 : ℝ) + 6940920768357 / 31250000000 * √2) * x +
    ((-214167369791 / 3125000000 : ℝ) + 1979079571 / 31250000 * √2) * x ^ 2 +
    ((-675059 / 78125 : ℝ) + 290640737 / 31250000 * √2) * x ^ 3 +
    ((-121699 / 312500 : ℝ) + 1811 / 3125 * √2) * x ^ 4 + (0 + 11 / 3125 * √2) * x ^ 5

private theorem mixedCert5_EEt_hi_22_eq (x : ℝ) :
    (c5M22 (6 + 8 * x + 2 * x ^ 2) (5 + x)) = mixedCert5_EEt_hi_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_hi_22Exact, c5M22]
  ring

private def mixedCert5_EEt_hi_22Low (x : ℝ) : ℝ :=
    23186929122161429282609 / 625000000000000000000 +
    145080543136607054192609 / 3125000000000000000000 * x +
    65716747240760134327 / 3125000000000000000 * x ^ 2 +
    14100447204261226669 / 3125000000000000000 * x ^ 3 + 134415076145207 / 312500000000000 * x ^ 4 +
    1555634918607 / 312500000000000 * x ^ 5

private theorem mixedCert5_EEt_hi_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_hi_22Low x ≤ mixedCert5_EEt_hi_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_EEt_hi_22Exact x - mixedCert5_EEt_hi_22Low x =
      2116541338357 / 6250000000 * c5GapLo + 6940920768357 / 31250000000 * c5GapLo * x +
      1979079571 / 31250000 * c5GapLo * x ^ 2 + 290640737 / 31250000 * c5GapLo * x ^ 3 +
      1811 / 3125 * c5GapLo * x ^ 4 + 11 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_EEt_hi_22Exact mixedCert5_EEt_hi_22Low c5GapLo
    ring
  have hrem : 0 ≤
      2116541338357 / 6250000000 * c5GapLo + 6940920768357 / 31250000000 * c5GapLo * x +
      1979079571 / 31250000 * c5GapLo * x ^ 2 + 290640737 / 31250000 * c5GapLo * x ^ 3 +
      1811 / 3125 * c5GapLo * x ^ 4 + 11 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_EEt_hi_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_hi_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_hi_22Low x =
      23186929122161429282609 / 625000000000000000000 * (1 - x) ^ 5 +
      362376885595321393128917 / 1562500000000000000000 * x * (1 - x) ^ 4 +
      902692687947629907613943 / 1562500000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      280135050481781927367013 / 390625000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1386690687492718875154661 / 3125000000000000000000 * x ^ 4 * (1 - x) +
      171096045151536850800827 / 1562500000000000000000 * x ^ 5 := by
    unfold mixedCert5_EEt_hi_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_hi_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_hi_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_hi_22Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_hi_22Low x =
      171096045151536850800827 / 1562500000000000000000 +
      324269764022649632853609 / 3125000000000000000000 * (x - 1) +
      58119278457058467167 / 1562500000000000000 * (x - 1) ^ 2 +
      19632613741930206669 / 3125000000000000000 * (x - 1) ^ 3 +
      71096625369121 / 156250000000000 * (x - 1) ^ 4 +
      1555634918607 / 312500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_EEt_hi_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_hi_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_hi_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_hi_22_iv0 hx h0
  exact mixedCert5_EEt_hi_22_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `hi` (`εε` entry). -/
theorem mixedCert5_EEt_hi_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M22 (6 + 8 * x + 2 * x ^ 2) (5 + x)) := by
  rw [mixedCert5_EEt_hi_22_eq]
  exact le_trans (mixedCert5_EEt_hi_22_low_nonneg hx) (mixedCert5_EEt_hi_22_low_le hx)

private def mixedCert5_EEt_hi_detExact (x : ℝ) : ℝ :=
    (670120302325831533263380648142271048149611723241475056199 /
      100000000000000000000000000000000000000000000000000 +
      (-470980274737128357294215773591840210426844736923073 /
      100000000000000000000000000000000000000000000 : ℝ) * √2) +
    (408284167517334188497380711269018355253530434477 / 31250000000000000000000000000000000000000 +
      (-4574517830835985763032278026351678547381855936923073 /
      500000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (169025086741860137088203645185832377176605430777 / 15625000000000000000000000000000000000000 +
      (-11760362275936838054408840418117166250539977 / 1562500000000000000000000000000000000 : ℝ) *
      √2) * x ^ 2 +
    (1570976699613158962863522903480219343851 / 312500000000000000000000000000000 +
      (-5404737606526519395266587766799616457988619 / 1562500000000000000000000000000000000 : ℝ) *
      √2) * x ^ 3 +
    (1821385257659360627747872746207593920917 / 1250000000000000000000000000000000 +
      (-30751154676452722672119390470935637 / 31250000000000000000000000000 : ℝ) * √2) * x ^ 4 +
    (427631068232773932209029338459 / 1562500000000000000000000 +
      (-5602231319559247787401048122370197 / 31250000000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (102661268716077508836525179427 / 3125000000000000000000000 + (-399883473278707446204889 /
      19531250000000000000 : ℝ) * √2) * x ^ 6 +
    (18170347711642749417 / 7812500000000000 + (-26007505003133228714507 / 19531250000000000000 : ℝ)
      * √2) * x ^ 7 +
    (971429590023114843 / 12500000000000000 + (-59037272445117 / 1562500000000 : ℝ) * √2) * x ^ 8 +
    (15577951 / 39062500 + (-149960501377 / 1562500000000 : ℝ) * √2) * x ^ 9 +
    (8863 / 78125000 + 0 * √2) * x ^ 10

private theorem mixedCert5_EEt_hi_det_eq (x : ℝ) :
    (c5M11 (6 + 8 * x + 2 * x ^ 2) (5 + x)) * (c5M22 (6 + 8 * x + 2 * x ^ 2) (5 + x)) - (c5M12 (6 +
      8 * x + 2 * x ^ 2) (5 + x)) ^ 2 = mixedCert5_EEt_hi_detExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_EEt_hi_detExact, c5M11, c5M12, c5M22]
  linear_combination ((8863 / 156250000) * x ^ 10 + (15577951 / 78125000) * x ^ 9 +
    (265669159420703751 / 7812500000000000) * x ^ 8 +
    (1839764328820243731 / 1953125000000000) * x ^ 7 +
    (38740454862833101932416062193 / 3125000000000000000000000) * x ^ 6 +
    (151296174277671638623216821219 / 1562500000000000000000000) * x ^ 5 +
    (30355131332877267687080295562582829207 / 62500000000000000000000000000000) * x ^ 4 +
    (12392831243150690723220234328012238977 / 7812500000000000000000000000000) * x ^ 3 +
    (32530202277549224085117282395048539255947386871 / 10000000000000000000000000000000000000000) *
      x ^ 2 +
    (3777284047698720130908128066793678732747386871 / 1000000000000000000000000000000000000000) * x
      +
    (752394146684497766728623776685830834347386871 / 400000000000000000000000000000000000000)) * hs2

private def mixedCert5_EEt_hi_detLow (x : ℝ) : ℝ :=
    202680508956306052150515060128358803106740372717103442610313 /
      5000000000000000000000000000000000000000000000000000000 +
    3160076127997868826062548086544542543548442245003417832660313 /
      25000000000000000000000000000000000000000000000000000000 * x +
    13542242252700670601084502295641567112684730296336737 /
      78125000000000000000000000000000000000000000000 * x ^ 2 +
    10571513690538554119774506096424121829261875725672339 /
      78125000000000000000000000000000000000000000000 * x ^ 3 +
    102296571959970723095433137630686748473023197 / 1562500000000000000000000000000000000000 * x ^ 4
      +
    31493492647239332964350881114851676574380557 / 1562500000000000000000000000000000000000 * x ^ 5
      +
    3805614909655801706451704367813709 / 976562500000000000000000000000 * x ^ 6 +
    432285149000507855020287377227667 / 976562500000000000000000000000 * x ^ 7 +
    1896869368754091488455077 / 78125000000000000000000 * x ^ 8 +
    20552093256567096730137 / 78125000000000000000000 * x ^ 9 + 8863 / 78125000 * x ^ 10

private theorem mixedCert5_EEt_hi_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_EEt_hi_detLow x ≤ mixedCert5_EEt_hi_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_EEt_hi_detExact x - mixedCert5_EEt_hi_detLow x =
      470980274737128357294215773591840210426844736923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      4574517830835985763032278026351678547381855936923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      11760362275936838054408840418117166250539977 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 2 +
      5404737606526519395266587766799616457988619 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 3 +
      30751154676452722672119390470935637 / 31250000000000000000000000000 * c5GapHi * x ^ 4 +
      5602231319559247787401048122370197 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      399883473278707446204889 / 19531250000000000000 * c5GapHi * x ^ 6 +
      26007505003133228714507 / 19531250000000000000 * c5GapHi * x ^ 7 +
      59037272445117 / 1562500000000 * c5GapHi * x ^ 8 +
      149960501377 / 1562500000000 * c5GapHi * x ^ 9 := by
    unfold mixedCert5_EEt_hi_detExact mixedCert5_EEt_hi_detLow c5GapHi
    ring
  have hrem : 0 ≤
      470980274737128357294215773591840210426844736923073 /
        100000000000000000000000000000000000000000000 * c5GapHi +
      4574517830835985763032278026351678547381855936923073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      11760362275936838054408840418117166250539977 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 2 +
      5404737606526519395266587766799616457988619 / 1562500000000000000000000000000000000 * c5GapHi
        * x ^ 3 +
      30751154676452722672119390470935637 / 31250000000000000000000000000 * c5GapHi * x ^ 4 +
      5602231319559247787401048122370197 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      399883473278707446204889 / 19531250000000000000 * c5GapHi * x ^ 6 +
      26007505003133228714507 / 19531250000000000000 * c5GapHi * x ^ 7 +
      59037272445117 / 1562500000000 * c5GapHi * x ^ 8 +
      149960501377 / 1562500000000 * c5GapHi * x ^ 9 := by
    positivity
  linarith

private theorem mixedCert5_EEt_hi_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_EEt_hi_detLow x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_EEt_hi_detLow x =
      202680508956306052150515060128358803106740372717103442610313 /
        5000000000000000000000000000000000000000000000000000000 * (1 - x) ^ 10 +
      13294101575813171433588301092962482698885460880858589963175963 /
        25000000000000000000000000000000000000000000000000000000 * x * (1 - x) ^ 9 +
      39188658594006947880387931021193457533505838880603395460631621 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 2 * (1 - x) ^ 8 +
      68355517632398240771416233755079236056406213560305575685489767 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 3 * (1 - x) ^ 7 +
      312458177779153118765416908415773889561458348082964457782147471 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 4 * (1 - x) ^ 6 +
      488794476686002608697220096041297494216073540052426714862096909 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 5 * (1 - x) ^ 5 +
      132487423343779870393928297361759919533866011603607795907003511 /
        3125000000000000000000000000000000000000000000000000000 * x ^ 6 * (1 - x) ^ 4 +
      196576814486336131938283935917230270627306264852108421837413523 /
        6250000000000000000000000000000000000000000000000000000 * x ^ 7 * (1 - x) ^ 3 +
      381953402749424870014572380677251160702481949413166598163091693 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 8 * (1 - x) ^ 2 +
      109687106792710373881499334510840538359853181497014018704458467 /
        25000000000000000000000000000000000000000000000000000000 * x ^ 9 * (1 - x) +
      7069812713768458414983746314864515523431759049815919682855939 /
        12500000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_EEt_hi_detLow
    ring
  have hprod : 0 ≤ 1 * mixedCert5_EEt_hi_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_EEt_hi_det_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_EEt_hi_detLow x :=
  by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_EEt_hi_detLow x =
      7069812713768458414983746314864515523431759049815919682855939 /
        12500000000000000000000000000000000000000000000000000000 +
      31709147482658794418175591786449772108781999499304374952660313 /
        25000000000000000000000000000000000000000000000000000000 * (x - 1) +
      48519665397176191296274278777332363394783797536676877 /
        39062500000000000000000000000000000000000000000 * (x - 1) ^ 2 +
      54184908802846850704894921644726711811056793625672339 /
        78125000000000000000000000000000000000000000000 * (x - 1) ^ 3 +
      189007103493898672960380797098611749672462991 / 781250000000000000000000000000000000000 * (x -
        1) ^ 4 +
      84728506423883224825798530400712894174380557 / 1562500000000000000000000000000000000000 * (x -
        1) ^ 5 +
      3758559097508842082059818404203689 / 488281250000000000000000000000 * (x - 1) ^ 6 +
      631233822341372197394356727227667 / 976562500000000000000000000000 * (x - 1) ^ 7 +
      208223704306319535902631 / 7812500000000000000000 * (x - 1) ^ 8 +
      20640723256567096730137 / 78125000000000000000000 * (x - 1) ^ 9 +
      8863 / 78125000 * (x - 1) ^ 10 := by
    unfold mixedCert5_EEt_hi_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_EEt_hi_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_EEt_hi_detLow x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_EEt_hi_det_iv0 hx h0
  exact mixedCert5_EEt_hi_det_tail h0.le

/-- Even family `E`, tail, Bernstein coefficient `hi` (determinant). -/
theorem mixedCert5_EEt_hi_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (c5M11 (6 + 8 * x + 2 * x ^ 2) (5 + x)) * (c5M22 (6 + 8 * x + 2 * x ^ 2) (5 + x)) - (c5M12
      (6 + 8 * x + 2 * x ^ 2) (5 + x)) ^ 2 := by
  rw [mixedCert5_EEt_hi_det_eq]
  exact le_trans (mixedCert5_EEt_hi_det_low_nonneg hx) (mixedCert5_EEt_hi_det_low_le hx)

private def mixedCert5_sig3Exact (x : ℝ) : ℝ :=
    (21014783832476108418869469711 / 80000000000000000000000000 + (-2451894824868059080191226911 /
      16000000000000000000000000 : ℝ) * √2) +
    (64800545436318486553523 / 500000000000000000000 + (-384050815088895015881337 /
      4000000000000000000000 : ℝ) * √2) * x +
    (173629968211815777 / 50000000000000000 + (-597079184601748327 / 50000000000000000 : ℝ) * √2) *
      x ^ 2 +
    ((-1327608872911 / 312500000000 : ℝ) + 9515807000497 / 2500000000000 * √2) * x ^ 3 +
    ((-18867997 / 62500000 : ℝ) + 13157881 / 12500000 * √2) * x ^ 4 + (0 + 187 / 3125 * √2) * x ^ 5

private theorem mixedCert5_sig3_eq (x : ℝ) :
    c5Psi (-1) (51815 / 100000 * (51815 / 100000 - 3)) (51815 / 100000 + 3 + x) =
      mixedCert5_sig3Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_sig3Exact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_sig3Low (x : ℝ) : ℝ :=
    36772692581873881925017642038588339591 / 800000000000000000000000000000000000 +
    (-1236275392563049217959413706365103 / 200000000000000000000000000000000 : ℝ) * x +
    (-33538375623338418305143756913 / 2500000000000000000000000000 : ℝ) * x ^ 2 +
    283651233371024673049789 / 250000000000000000000000 * x ^ 3 +
    1483445436225053797 / 1250000000000000000 * x ^ 4 + 26445793616319 / 312500000000000 * x ^ 5

private theorem mixedCert5_sig3_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_sig3Low x ≤ mixedCert5_sig3Exact x := by
  have hlo := c5GapLo_nonneg
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_sig3Exact x - mixedCert5_sig3Low x =
      2451894824868059080191226911 / 16000000000000000000000000 * c5GapHi +
      384050815088895015881337 / 4000000000000000000000 * c5GapHi * x +
      597079184601748327 / 50000000000000000 * c5GapHi * x ^ 2 +
      9515807000497 / 2500000000000 * c5GapLo * x ^ 3 + 13157881 / 12500000 * c5GapLo * x ^ 4 +
      187 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_sig3Exact mixedCert5_sig3Low c5GapLo c5GapHi
    ring
  have hrem : 0 ≤
      2451894824868059080191226911 / 16000000000000000000000000 * c5GapHi +
      384050815088895015881337 / 4000000000000000000000 * c5GapHi * x +
      597079184601748327 / 50000000000000000 * c5GapHi * x ^ 2 +
      9515807000497 / 2500000000000 * c5GapLo * x ^ 3 + 13157881 / 12500000 * c5GapLo * x ^ 4 +
      187 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_sig3_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 2) : 0 ≤ mixedCert5_sig3Low x := by
  have hz : 0 ≤ 2 - x := by linarith
  have key : 32 * mixedCert5_sig3Low x =
      36772692581873881925017642038588339591 / 800000000000000000000000000000000000 * (2 - x) ^ 5 +
      34794651953773003176282580108404174791 / 160000000000000000000000000000000000 * x * (2 - x) ^
        4 +
      28523699245884806884489117293356009991 / 80000000000000000000000000000000000 * x ^ 2 * (2 - x)
        ^ 3 +
      18685981615639116212644713433443845191 / 80000000000000000000000000000000000 * x ^ 3 * (2 - x)
        ^ 2 +
      9045742473854664500012828368667680391 / 160000000000000000000000000000000000 * x ^ 4 * (2 - x)
        +
      8571760897787947742112921939027515591 / 800000000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_sig3Low
    ring
  have hprod : 0 ≤ 32 * mixedCert5_sig3Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_sig3_iv1 {x : ℝ} (hl : 2 ≤ x)
    (hh : x ≤ 4) : 0 ≤ mixedCert5_sig3Low x := by
  have hy : 0 ≤ x - 2 := by linarith
  have hz : 0 ≤ 4 - x := by linarith
  have key : 32 * mixedCert5_sig3Low x =
      8571760897787947742112921939027515591 / 800000000000000000000000000000000000 * (4 - x) ^ 5 +
      8097779321721230984213015509387350791 / 160000000000000000000000000000000000 * (x - 2) * (4 -
        x) ^ 4 +
      16790055311372249181045087714883185991 / 80000000000000000000000000000000000 * (x - 2) ^ 2 *
        (4 - x) ^ 3 +
      43617367943997498328128598395515021191 / 80000000000000000000000000000000000 * (x - 2) ^ 3 *
        (4 - x) ^ 2 +
      102753031963291237077239007391282856391 / 160000000000000000000000000000000000 * (x - 2) ^ 4 *
        (4 - x) +
      215741337192434339216407774542186691591 / 800000000000000000000000000000000000 * (x - 2) ^ 5
        := by
    unfold mixedCert5_sig3Low
    ring
  have hprod : 0 ≤ 32 * mixedCert5_sig3Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_sig3_tail {x : ℝ} (hS : 4 ≤ x) : 0 ≤ mixedCert5_sig3Low x := by
  have hy : 0 ≤ x - 4 := by linarith
  have key : mixedCert5_sig3Low x =
      215741337192434339216407774542186691591 / 800000000000000000000000000000000000 +
      70617690768214438836980479469314897 / 200000000000000000000000000000000 * (x - 4) +
      420723759451948151484830923087 / 2500000000000000000000000000 * (x - 4) ^ 2 +
      8415738212180028823449789 / 250000000000000000000000 * (x - 4) ^ 3 +
      3599108925530573797 / 1250000000000000000 * (x - 4) ^ 4 +
      26445793616319 / 312500000000000 * (x - 4) ^ 5 := by
    unfold mixedCert5_sig3Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_sig3_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_sig3Low x := by
  rcases le_or_gt x (2) with h0 | h0
  · exact mixedCert5_sig3_iv0 hx h0
  rcases le_or_gt x (4) with h1 | h1
  · exact mixedCert5_sig3_iv1 h0.le h1
  exact mixedCert5_sig3_tail h1.le

/-- Isolated `σ`, odd tail. -/
theorem mixedCert5_sig3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5Psi (-1) (51815 / 100000 * (51815 / 100000 - 3)) (51815 / 100000 + 3 + x) := by
  rw [mixedCert5_sig3_eq]
  exact le_trans (mixedCert5_sig3_low_nonneg hx) (mixedCert5_sig3_low_le hx)

private def mixedCert5_sig4Exact (x : ℝ) : ℝ :=
    ((-187565795190420567948065721719 / 80000000000000000000000000 : ℝ) +
      179423457359734917965011387011 / 80000000000000000000000000 * √2) +
    ((-81872937906691317733347 / 100000000000000000000 : ℝ) + 5309841658435955995291697 /
      4000000000000000000000 * √2) * x +
    (55056966564590023 / 10000000000000000 + 13842648831558830283 / 50000000000000000 * √2) * x ^ 2
      +
    (20773459707 / 976562500 + 51934098837307 / 2500000000000 * √2) * x ^ 3 +
    (459778 / 390625 + 90363 / 1562500 * √2) * x ^ 4 + (0 + 8 / 3125 * √2) * x ^ 5

private theorem mixedCert5_sig4_eq (x : ℝ) :
    c5Psi 1 (51815 / 100000 * (51815 / 100000 - 3)) (51815 / 100000 + 4 + x) = mixedCert5_sig4Exact
      x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_sig4Exact, c5Psi, c5Pm, c5Rest]
  ring

private def mixedCert5_sig4Low (x : ℝ) : ℝ :=
    6617729161503194498611274292344105637607 / 8000000000000000000000000000000000000 +
    423433257112968938126414976165264189 / 400000000000000000000000000000000 * x +
    1985174654953868156975166525071 / 5000000000000000000000000000 * x ^ 2 +
    12662596377510360752733759 / 250000000000000000000000 * x ^ 3 +
    196690458013644031 / 156250000000000000 * x ^ 4 + 141421356237 / 39062500000000 * x ^ 5

private theorem mixedCert5_sig4_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_sig4Low x ≤ mixedCert5_sig4Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_sig4Exact x - mixedCert5_sig4Low x =
      179423457359734917965011387011 / 80000000000000000000000000 * c5GapLo +
      5309841658435955995291697 / 4000000000000000000000 * c5GapLo * x +
      13842648831558830283 / 50000000000000000 * c5GapLo * x ^ 2 +
      51934098837307 / 2500000000000 * c5GapLo * x ^ 3 + 90363 / 1562500 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_sig4Exact mixedCert5_sig4Low c5GapLo
    ring
  have hrem : 0 ≤
      179423457359734917965011387011 / 80000000000000000000000000 * c5GapLo +
      5309841658435955995291697 / 4000000000000000000000 * c5GapLo * x +
      13842648831558830283 / 50000000000000000 * c5GapLo * x ^ 2 +
      51934098837307 / 2500000000000 * c5GapLo * x ^ 3 + 90363 / 1562500 * c5GapLo * x ^ 4 +
      8 / 3125 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_sig4_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_sig4Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_sig4Low x =
      6617729161503194498611274292344105637607 / 8000000000000000000000000000000000000 * (1 - x) ^ 5
        +
      8311462189955070251116934197005162393607 / 1600000000000000000000000000000000000 * x * (1 - x)
        ^ 4 +
      10322823163199564908738620745677579149607 / 800000000000000000000000000000000000 * x ^ 2 * (1
        - x) ^ 3 +
      12692332389644711625885081967161355905607 / 800000000000000000000000000000000000 * x ^ 3 * (1
        - x) ^ 2 +
      15462524287988603271842505890256492661607 / 1600000000000000000000000000000000000 * x ^ 4 * (1
        - x) +
      18677976350313149768374520543762989417607 / 8000000000000000000000000000000000000 * x ^ 5 :=
        by
    unfold mixedCert5_sig4Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_sig4Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_sig4_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_sig4Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_sig4Low x =
      18677976350313149768374520543762989417607 / 8000000000000000000000000000000000000 +
      803863015581136624133003663376624189 / 400000000000000000000000000000000 * (x - 1) +
      2782876024879092816091192065071 / 5000000000000000000000000000 * (x - 1) ^ 2 +
      13930466275596850551133759 / 250000000000000000000000 * (x - 1) ^ 3 +
      199518885138384031 / 156250000000000000 * (x - 1) ^ 4 +
      141421356237 / 39062500000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_sig4Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_sig4_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_sig4Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_sig4_iv0 hx h0
  exact mixedCert5_sig4_tail h0.le

/-- Isolated `σ`, even tail. -/
theorem mixedCert5_sig4 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5Psi 1 (51815 / 100000 * (51815 / 100000 - 3)) (51815 / 100000 + 4 + x) := by
  rw [mixedCert5_sig4_eq]
  exact le_trans (mixedCert5_sig4_low_nonneg hx) (mixedCert5_sig4_low_le hx)

private def mixedCert5_eps_11Exact (x : ℝ) : ℝ :=
    ((-498979213805274130304654211 / 62500000000000000000000 : ℝ) + 1476593522323000180076073 /
      250000000000000000000 * √2) +
    ((-98660329791204503343 / 19531250000000000 : ℝ) + 4689381677649382630297 / 1250000000000000000
      * √2) * x +
    ((-486570913713396479 / 390625000000000 : ℝ) + 13821787130644171 / 15625000000000 * √2) * x ^ 2
      +
    ((-92292661933 / 625000000 : ℝ) + 7592836847923 / 78125000000 * √2) * x ^ 3 +
    ((-91469437 / 12500000 : ℝ) + 1439843 / 250000 * √2) * x ^ 4 + (0 + 1427 / 6250 * √2) * x ^ 5

private theorem mixedCert5_eps_11_eq (x : ℝ) :
    c5M11 (209 / 200 * (209 / 200 - 3)) (209 / 200 + 4 + x) = mixedCert5_eps_11Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_eps_11Exact, c5M11]
  ring

private def mixedCert5_eps_11Low (x : ℝ) : ℝ :=
    9230173015577968123291785093017301 / 25000000000000000000000000000000 +
    31752606102405220347152106112389 / 125000000000000000000000000000 * x +
    8412226781225450278544527 / 1562500000000000000000000 * x ^ 2 +
    (-79868989442961223454249 / 7812500000000000000000 : ℝ) * x ^ 3 +
    20685675828350791 / 25000000000000000 * x ^ 4 + 201808275350199 / 625000000000000 * x ^ 5

private theorem mixedCert5_eps_11_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_eps_11Low x ≤ mixedCert5_eps_11Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_eps_11Exact x - mixedCert5_eps_11Low x =
      1476593522323000180076073 / 250000000000000000000 * c5GapLo +
      4689381677649382630297 / 1250000000000000000 * c5GapLo * x +
      13821787130644171 / 15625000000000 * c5GapLo * x ^ 2 +
      7592836847923 / 78125000000 * c5GapLo * x ^ 3 + 1439843 / 250000 * c5GapLo * x ^ 4 +
      1427 / 6250 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_eps_11Exact mixedCert5_eps_11Low c5GapLo
    ring
  have hrem : 0 ≤
      1476593522323000180076073 / 250000000000000000000 * c5GapLo +
      4689381677649382630297 / 1250000000000000000 * c5GapLo * x +
      13821787130644171 / 15625000000000 * c5GapLo * x ^ 2 +
      7592836847923 / 78125000000 * c5GapLo * x ^ 3 + 1439843 / 250000 * c5GapLo * x ^ 4 +
      1427 / 6250 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_eps_11_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 4) : 0 ≤ mixedCert5_eps_11Low x := by
  have hz : 0 ≤ 4 - x := by linarith
  have key : 1024 * mixedCert5_eps_11Low x =
      9230173015577968123291785093017301 / 25000000000000000000000000000000 * (4 - x) ^ 5 +
      14310589991962803378836122070999541 / 5000000000000000000000000000000 * x * (4 - x) ^ 4 +
      19606359973947010161511198940181781 / 2500000000000000000000000000000 * x ^ 2 * (4 - x) ^ 3 +
      23481766057738742614973996180564021 / 2500000000000000000000000000000 * x ^ 3 * (4 - x) ^ 2 +
      25360197941957715382081494272146261 / 5000000000000000000000000000000 * x ^ 4 * (4 - x) +
      33990218885979354644890673694928501 / 25000000000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_eps_11Low
    ring
  have hprod : 0 ≤ 1024 * mixedCert5_eps_11Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_eps_11_tail {x : ℝ} (hS : 4 ≤ x) : 0 ≤ mixedCert5_eps_11Low x := by
  have hy : 0 ≤ x - 4 := by linarith
  have key : mixedCert5_eps_11Low x =
      33990218885979354644890673694928501 / 25000000000000000000000000000000 +
      53937630900135245392557371392389 / 125000000000000000000000000000 * (x - 4) +
      263733947648541659988346927 / 1562500000000000000000000 * (x - 4) ^ 2 +
      427175940399190731545751 / 7812500000000000000000 * (x - 4) ^ 3 +
      182132296108509991 / 25000000000000000 * (x - 4) ^ 4 +
      201808275350199 / 625000000000000 * (x - 4) ^ 5 := by
    unfold mixedCert5_eps_11Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_eps_11_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_eps_11Low x := by
  rcases le_or_gt x (4) with h0 | h0
  · exact mixedCert5_eps_11_iv0 hx h0
  exact mixedCert5_eps_11_tail h0.le

/-- Isolated `ε` tail (`σσ` entry). -/
theorem mixedCert5_eps_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5M11 (209 / 200 * (209 / 200 - 3)) (209 / 200 + 4 + x) := by
  rw [mixedCert5_eps_11_eq]
  exact le_trans (mixedCert5_eps_11_low_nonneg hx) (mixedCert5_eps_11_low_le hx)

private def mixedCert5_eps_22Exact (x : ℝ) : ℝ :=
    ((-25277468133741487 / 62500000000000 : ℝ) + 76179010764574771 / 250000000000000 * √2) +
    ((-26174242036549 / 125000000000 : ℝ) + 103926184703671 / 625000000000 * √2) * x +
    ((-257996334439 / 6250000000 : ℝ) + 424334222511 / 12500000000 * √2) * x ^ 2 +
    ((-63574063 / 15625000 : ℝ) + 191087143 / 62500000 * √2) * x ^ 3 +
    ((-63007 / 312500 : ℝ) + 3027 / 25000 * √2) * x ^ 4 + (0 + 3 / 625 * √2) * x ^ 5

private theorem mixedCert5_eps_22_eq (x : ℝ) :
    c5M22 (209 / 200 * (209 / 200 - 3)) (209 / 200 + 4 + x) = mixedCert5_eps_22Exact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_eps_22Exact, c5M22]
  ring

private def mixedCert5_eps_22Low (x : ℝ) : ℝ :=
    662351765622591629413696727 / 25000000000000000000000000 +
    1610260971055616772646027 / 62500000000000000000000 * x +
    8410654357478555651107 / 1250000000000000000000 * x ^ 2 +
    1594177722513560891 / 6250000000000000000 * x ^ 3 +
    (-75973554670601 / 2500000000000000 : ℝ) * x ^ 4 + 424264068711 / 62500000000000 * x ^ 5

private theorem mixedCert5_eps_22_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_eps_22Low x ≤ mixedCert5_eps_22Exact x := by
  have hlo := c5GapLo_nonneg
  have hd : mixedCert5_eps_22Exact x - mixedCert5_eps_22Low x =
      76179010764574771 / 250000000000000 * c5GapLo + 103926184703671 / 625000000000 * c5GapLo * x +
      424334222511 / 12500000000 * c5GapLo * x ^ 2 + 191087143 / 62500000 * c5GapLo * x ^ 3 +
      3027 / 25000 * c5GapLo * x ^ 4 + 3 / 625 * c5GapLo * x ^ 5 := by
    unfold mixedCert5_eps_22Exact mixedCert5_eps_22Low c5GapLo
    ring
  have hrem : 0 ≤
      76179010764574771 / 250000000000000 * c5GapLo + 103926184703671 / 625000000000 * c5GapLo * x +
      424334222511 / 12500000000 * c5GapLo * x ^ 2 + 191087143 / 62500000 * c5GapLo * x ^ 3 +
      3027 / 25000 * c5GapLo * x ^ 4 + 3 / 625 * c5GapLo * x ^ 5 := by
    positivity
  linarith

private theorem mixedCert5_eps_22_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 1) : 0 ≤ mixedCert5_eps_22Low x := by
  have hz : 0 ≤ 1 - x := by linarith
  have key : 1 * mixedCert5_eps_22Low x =
      662351765622591629413696727 / 25000000000000000000000000 * (1 - x) ^ 5 +
      791172643307040971225378887 / 5000000000000000000000000 * x * (1 - x) ^ 4 +
      936814829706447424339275047 / 2500000000000000000000000 * x ^ 2 * (1 - x) ^ 3 +
      1099915995909816413111785207 / 2500000000000000000000000 * x ^ 3 * (1 - x) ^ 2 +
      1280961865896812159899309367 / 5000000000000000000000000 * x ^ 4 * (1 - x) +
      1480455922165242085058247527 / 25000000000000000000000000 * x ^ 5 := by
    unfold mixedCert5_eps_22Low
    ring
  have hprod : 0 ≤ 1 * mixedCert5_eps_22Low x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_eps_22_tail {x : ℝ} (hS : 1 ≤ x) : 0 ≤ mixedCert5_eps_22Low x := by
  have hy : 0 ≤ x - 1 := by linarith
  have key : mixedCert5_eps_22Low x =
      1480455922165242085058247527 / 25000000000000000000000000 +
      2493675703355374064486727 / 62500000000000000000000 * (x - 1) +
      9224093140717089185707 / 1250000000000000000000 * (x - 1) ^ 2 +
      1258706244518550891 / 6250000000000000000 * (x - 1) ^ 3 +
      8879259071599 / 2500000000000000 * (x - 1) ^ 4 +
      424264068711 / 62500000000000 * (x - 1) ^ 5 := by
    unfold mixedCert5_eps_22Low
    ring
  rw [key]
  positivity

private theorem mixedCert5_eps_22_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_eps_22Low x := by
  rcases le_or_gt x (1) with h0 | h0
  · exact mixedCert5_eps_22_iv0 hx h0
  exact mixedCert5_eps_22_tail h0.le

/-- Isolated `ε` tail (`εε` entry). -/
theorem mixedCert5_eps_22 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5M22 (209 / 200 * (209 / 200 - 3)) (209 / 200 + 4 + x) := by
  rw [mixedCert5_eps_22_eq]
  exact le_trans (mixedCert5_eps_22_low_nonneg hx) (mixedCert5_eps_22_low_le hx)

private def mixedCert5_eps_detExact (x : ℝ) : ℝ :=
    (92329542731240144661055531598559494901579535158054956199 /
      100000000000000000000000000000000000000000000000000 +
      (-65188256645945895132383115388266749627831236227300657 /
      100000000000000000000000000000000000000000000000 : ℝ) * √2) +
    (8773727817652128438344874419062976734731047671783 / 6250000000000000000000000000000000000000000
      + (-495880283933153967298505525981471997426872081499073 /
      500000000000000000000000000000000000000000000 : ℝ) * √2) * x +
    (56190429915383498824881487011307773465598601087 / 62500000000000000000000000000000000000000 +
      (-198598275338872092359402205471321744529118827 / 312500000000000000000000000000000000000 : ℝ)
      * √2) * x ^ 2 +
    (4057933212321136457446912325833043816193 / 12500000000000000000000000000000000 +
      (-358394697300990453176459490005593269290401 / 1562500000000000000000000000000000000 : ℝ) *
      √2) * x ^ 3 +
    (18463562031301552239262030964882486577 / 250000000000000000000000000000000 +
      (-65055788468059366317876390566353957 / 1250000000000000000000000000000 : ℝ) * √2) * x ^ 4 +
    (3473441413072256825148885956491 / 312500000000000000000000000 +
      (-243591402431555972880052534326773 / 31250000000000000000000000000 : ℝ) * √2) * x ^ 5 +
    (3504274771144585882171095833 / 3125000000000000000000000 + (-3065646489874336427039057 /
      3906250000000000000000 : ℝ) * √2) * x ^ 6 +
    (116525589086178698039 / 1562500000000000000 + (-1033412090734733464739 / 19531250000000000000 :
      ℝ) * √2) * x ^ 7 +
    (196860409416669671 / 62500000000000000 + (-142565466047877 / 62500000000000 : ℝ) * √2) * x ^ 8
      +
    (26882787 / 312500000 + (-15699313517 / 312500000000 : ℝ) * √2) * x ^ 9 +
    (26643 / 15625000 + 0 * √2) * x ^ 10

private theorem mixedCert5_eps_det_eq (x : ℝ) :
    c5M11 (209 / 200 * (209 / 200 - 3)) (209 / 200 + 4 + x) * c5M22 (209 / 200 * (209 / 200 - 3))
      (209 / 200 + 4 + x) - c5M12 (209 / 200 * (209 / 200 - 3)) (209 / 200 + 4 + x) ^ 2 =
      mixedCert5_eps_detExact x := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mixedCert5_eps_detExact, c5M11, c5M12, c5M22]
  linear_combination ((26643 / 31250000) * x ^ 10 + (26882787 / 625000000) * x ^ 9 +
    (2075446658749187 / 1562500000000000) * x ^ 8 +
    (1067793628487417183 / 39062500000000000) * x ^ 7 +
    (1166624740476300401189780433 / 3125000000000000000000000) * x ^ 6 +
    (1072629884780690437408160970691 / 312500000000000000000000000) * x ^ 5 +
    (1338972083410911728738609249492631653 / 62500000000000000000000000000000) * x ^ 4 +
    (280280025385978874053014762020092052877 / 3125000000000000000000000000000000) * x ^ 3 +
    (2406606607257659110211038638532589067051166871 / 10000000000000000000000000000000000000000) * x
      ^ 2 +
    (370855482484124109045481841527997384144994780839 / 1000000000000000000000000000000000000000000)
      * x +
    (97929388778554455838678636599404640122036818534551 /
      400000000000000000000000000000000000000000000)) * hs2

private def mixedCert5_eps_detLow (x : ℝ) : ℝ :=
    6971303731764496057505214317808902835039168980239132585775817 /
      5000000000000000000000000000000000000000000000000000000000 +
    30880127852936259267021438833248971060642691263514100116313 /
      25000000000000000000000000000000000000000000000000000000 * x +
    4588756370354534882643138485610803515579673050153587 /
      15625000000000000000000000000000000000000000000000 * x ^ 2 +
    19750496600328864590633930628120676779817352564281 /
      78125000000000000000000000000000000000000000000 * x ^ 3 +
    15751589682690095529040052253638879401033117 / 62500000000000000000000000000000000000000 * x ^ 4
      +
    142693815467735799091141631864356033020013 / 1562500000000000000000000000000000000000 * x ^ 5 +
    2243231024390221784618201794206217 / 195312500000000000000000000000000 * x ^ 6 +
    (-244776533364873964042065345941 / 976562500000000000000000000000 : ℝ) * x ^ 7 +
    (-237880309763170040303363 / 3125000000000000000000000 : ℝ) * x ^ 8 +
    234030245210147165477 / 15625000000000000000000 * x ^ 9 + 26643 / 15625000 * x ^ 10

private theorem mixedCert5_eps_det_low_le {x : ℝ} (hx : 0 ≤ x) :
    mixedCert5_eps_detLow x ≤ mixedCert5_eps_detExact x := by
  have hhi := c5GapHi_nonneg
  have hd : mixedCert5_eps_detExact x - mixedCert5_eps_detLow x =
      65188256645945895132383115388266749627831236227300657 /
        100000000000000000000000000000000000000000000000 * c5GapHi +
      495880283933153967298505525981471997426872081499073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      198598275338872092359402205471321744529118827 / 312500000000000000000000000000000000000 *
        c5GapHi * x ^ 2 +
      358394697300990453176459490005593269290401 / 1562500000000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      65055788468059366317876390566353957 / 1250000000000000000000000000000 * c5GapHi * x ^ 4 +
      243591402431555972880052534326773 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      3065646489874336427039057 / 3906250000000000000000 * c5GapHi * x ^ 6 +
      1033412090734733464739 / 19531250000000000000 * c5GapHi * x ^ 7 +
      142565466047877 / 62500000000000 * c5GapHi * x ^ 8 +
      15699313517 / 312500000000 * c5GapHi * x ^ 9 := by
    unfold mixedCert5_eps_detExact mixedCert5_eps_detLow c5GapHi
    ring
  have hrem : 0 ≤
      65188256645945895132383115388266749627831236227300657 /
        100000000000000000000000000000000000000000000000 * c5GapHi +
      495880283933153967298505525981471997426872081499073 /
        500000000000000000000000000000000000000000000 * c5GapHi * x +
      198598275338872092359402205471321744529118827 / 312500000000000000000000000000000000000 *
        c5GapHi * x ^ 2 +
      358394697300990453176459490005593269290401 / 1562500000000000000000000000000000000 * c5GapHi *
        x ^ 3 +
      65055788468059366317876390566353957 / 1250000000000000000000000000000 * c5GapHi * x ^ 4 +
      243591402431555972880052534326773 / 31250000000000000000000000000 * c5GapHi * x ^ 5 +
      3065646489874336427039057 / 3906250000000000000000 * c5GapHi * x ^ 6 +
      1033412090734733464739 / 19531250000000000000 * c5GapHi * x ^ 7 +
      142565466047877 / 62500000000000 * c5GapHi * x ^ 8 +
      15699313517 / 312500000000 * c5GapHi * x ^ 9 := by
    positivity
  linarith

private theorem mixedCert5_eps_det_iv0 {x : ℝ} (hx : 0 ≤ x)
    (hh : x ≤ 2) : 0 ≤ mixedCert5_eps_detLow x := by
  have hz : 0 ≤ 2 - x := by linarith
  have key : 1024 * mixedCert5_eps_detLow x =
      6971303731764496057505214317808902835039168980239132585775817 /
        5000000000000000000000000000000000000000000000000000000000 * (2 - x) ^ 10 +
      8206508845881946428186071871138861677464876630779696590428337 /
        500000000000000000000000000000000000000000000000000000000 * x * (2 - x) ^ 9 +
      86150147270805332119759008272535750379003654832721663627727713 /
        1000000000000000000000000000000000000000000000000000000000 * x ^ 2 * (2 - x) ^ 8 +
      33458285209645511905360118697752648449718934209244588871200131 /
        125000000000000000000000000000000000000000000000000000000 * x ^ 3 * (2 - x) ^ 7 +
      275695492245213098661194870911716849220638317577217926900103837 /
        500000000000000000000000000000000000000000000000000000000 * x ^ 4 * (2 - x) ^ 6 +
      997497608933336391376377804614146055050198257866882621409420271 /
        1250000000000000000000000000000000000000000000000000000000 * x ^ 5 * (2 - x) ^ 5 +
      416457876245768272074711274970631249904376529117700540407509677 /
        500000000000000000000000000000000000000000000000000000000 * x ^ 6 * (2 - x) ^ 4 +
      78021992109591745240597996862359713804587843336742357759030371 /
        125000000000000000000000000000000000000000000000000000000 * x ^ 7 * (2 - x) ^ 3 +
      321044607591821372222389238566922940442823634718803575622963793 /
        1000000000000000000000000000000000000000000000000000000000 * x ^ 8 * (2 - x) ^ 2 +
      50675104547910823232414444541768352290448761653499792115648497 /
        500000000000000000000000000000000000000000000000000000000 * x ^ 9 * (2 - x) +
      73547629864291822822533097651567501857876432462753235992301017 /
        5000000000000000000000000000000000000000000000000000000000 * x ^ 10 := by
    unfold mixedCert5_eps_detLow
    ring
  have hprod : 0 ≤ 1024 * mixedCert5_eps_detLow x := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem mixedCert5_eps_det_tail {x : ℝ} (hS : 2 ≤ x) : 0 ≤ mixedCert5_eps_detLow x := by
  have hy : 0 ≤ x - 2 := by linarith
  have key : mixedCert5_eps_detLow x =
      73547629864291822822533097651567501857876432462753235992301017 /
        5000000000000000000000000000000000000000000000000000000000 +
      571813132909524989752966327744978739185691770231336096916313 /
        25000000000000000000000000000000000000000000000000000000 * (x - 2) +
      276646072297081872819246545621875452873569598127290787 /
        15625000000000000000000000000000000000000000000000 * (x - 2) ^ 2 +
      592934698742787996692229201824262624830174522564281 /
        78125000000000000000000000000000000000000000000 * (x - 2) ^ 3 +
      111391004596232376576550093248877939009038317 / 62500000000000000000000000000000000000000 * (x
        - 2) ^ 4 +
      340526250972373609179445309613682465020013 / 1562500000000000000000000000000000000000 * (x -
        2) ^ 5 +
      2977554622391620593183677825571417 / 195312500000000000000000000000000 * (x - 2) ^ 6 +
      2270674124710600323734119654059 / 976562500000000000000000000000 * (x - 2) ^ 7 +
      1563776572993359755413837 / 3125000000000000000000000 * (x - 2) ^ 8 +
      766890245210147165477 / 15625000000000000000000 * (x - 2) ^ 9 +
      26643 / 15625000 * (x - 2) ^ 10 := by
    unfold mixedCert5_eps_detLow
    ring
  rw [key]
  positivity

private theorem mixedCert5_eps_det_low_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mixedCert5_eps_detLow x := by
  rcases le_or_gt x (2) with h0 | h0
  · exact mixedCert5_eps_det_iv0 hx h0
  exact mixedCert5_eps_det_tail h0.le

/-- Isolated `ε` tail (determinant). -/
theorem mixedCert5_eps_det {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ c5M11 (209 / 200 * (209 / 200 - 3)) (209 / 200 + 4 + x) * c5M22 (209 / 200 * (209 / 200 -
      3)) (209 / 200 + 4 + x) - c5M12 (209 / 200 * (209 / 200 - 3)) (209 / 200 + 4 + x) ^ 2 := by
  rw [mixedCert5_eps_det_eq]
  exact le_trans (mixedCert5_eps_det_low_nonneg hx) (mixedCert5_eps_det_low_le hx)

/-- Every unitary `ℤ₂`-odd block above the gap pairs nonnegatively with the certificate. -/
theorem mixedCert5_odd_nonneg {Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockData5 (51815 / 100000) (209 / 200) Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ) :
    0 ≤ mixedPair5 mixedCert5Alpha B.vec := by
  refine mixedOdd5_nonneg_of_families _ _ _ (fun x hx => ?_) (fun x hx => ?_)
    (fun x C hx h0 h1 => ?_) (fun x C hx h0 h1 => ?_) (fun x C hx h0 h1 => ?_)
    (fun x C hx h0 h1 => ?_) (fun x C hx h0 h1 => ?_) (fun x C hx h0 h1 => ?_)
    (fun x C hx h0 h1 => ?_) (fun x C hx h0 h1 => ?_) (fun x C hx h0 h1 => ?_)
    (fun x C hx h0 h1 => ?_) B hgap
  · rw [show (5 : ℝ) + x = 3 + x + 2 by ring, mixedCert5_oddPair]; exact mixedCert5_OSp0 hx
  · rw [show (6 : ℝ) + x = 4 + x + 2 by ring, mixedCert5_oddPair]; exact mixedCert5_OSp1 hx
  · rw [mixedCert5_oddPsi5]
    exact (c5Psi_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OSt0_lo hx) (mixedCert5_OSt0_mid
      hx) (mixedCert5_OSt0_hi hx)
  · rw [mixedCert5_oddPsi5]
    exact (c5Psi_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OSt1_lo hx) (mixedCert5_OSt1_mid
      hx) (mixedCert5_OSt1_hi hx)
  · rw [show (5 : ℝ) + x = 3 + x + 2 by ring, mixedCert5_oddPair]
    exact (c5OPair_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OEp0_lo hx) (mixedCert5_OEp0_mid
      hx) (mixedCert5_OEp0_hi hx)
  · rw [show (6 : ℝ) + x = 4 + x + 2 by ring, mixedCert5_oddPair]
    exact (c5OPair_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OEp1_lo hx) (mixedCert5_OEp1_mid
      hx) (mixedCert5_OEp1_hi hx)
  · rw [mixedCert5_oddPsi5]
    exact (c5Psi_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OEt0_lo hx) (mixedCert5_OEt0_mid
      hx) (mixedCert5_OEt0_hi hx)
  · rw [mixedCert5_oddPsi5]
    exact (c5Psi_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OEt1_lo hx) (mixedCert5_OEt1_mid
      hx) (mixedCert5_OEt1_hi hx)
  · rw [show (4 : ℝ) + x = 2 + x + 2 by ring, mixedCert5_oddPair]
    exact (c5OPair_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OOp0_lo hx) (mixedCert5_OOp0_mid
      hx) (mixedCert5_OOp0_hi hx)
  · rw [show (5 : ℝ) + x = 3 + x + 2 by ring, mixedCert5_oddPair]
    exact (c5OPair_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OOp1_lo hx) (mixedCert5_OOp1_mid
      hx) (mixedCert5_OOp1_hi hx)
  · rw [mixedCert5_oddPsi5]
    exact (c5Psi_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OOt0_lo hx) (mixedCert5_OOt0_mid
      hx) (mixedCert5_OOt0_hi hx)
  · rw [mixedCert5_oddPsi5]
    exact (c5Psi_quadC _ _).nonneg_of_bern2Mid h0 h1 (mixedCert5_OOt1_lo hx) (mixedCert5_OOt1_mid
      hx) (mixedCert5_OOt1_hi hx)

/-- Every unitary `ℤ₂`-even block above the gap pairs nonnegatively with the certificate. -/
theorem mixedCert5_even_nonneg {Δ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockData5 (51815 / 100000) (209 / 200) Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ) (X Y : ℝ) :
    0 ≤ mixedPair5 mixedCert5Alpha (B.vec X Y) := by
  refine mixedEven5_nonneg_of_families _ _ _ (fun x hx X Y => ?_) (fun x C hx h0 h1 X Y => ?_)
    (fun x C hx h0 h1 X Y => ?_) (fun x C hx h0 h1 X Y => ?_) B hgap X Y
  · rw [show (5 : ℝ) + x = 3 + x + 2 by ring, mixedCert5_evenPair]
    exact quadForm_nonneg_of_psd (mixedCert5_ESp_11 hx) (mixedCert5_ESp_22 hx)
      (by linarith [mixedCert5_ESp_det hx]) X Y
  · rw [mixedCert5_evenQuad5]
    exact QuadC.psd_of_bern (c5M11_quadC _) (c5M12_quadC _) (c5M22_quadC _) h0 h1
      (mixedCert5_ESt_lo_11 hx) (mixedCert5_ESt_lo_22 hx) (mixedCert5_ESt_lo_det hx)
      (mixedCert5_ESt_mid_11 hx) (mixedCert5_ESt_mid_22 hx) (mixedCert5_ESt_mid_det hx)
      (mixedCert5_ESt_hi_11 hx) (mixedCert5_ESt_hi_22 hx) (mixedCert5_ESt_hi_det hx) X Y
  · rw [show (5 : ℝ) + x = 3 + x + 2 by ring, mixedCert5_evenPair]
    exact QuadC.psd_of_bern (c5EPair_quadC c5M11_quadC _ _) (c5EPair_quadC c5M12_quadC _ _)
      (c5EPair_quadC c5M22_quadC _ _) h0 h1
      (mixedCert5_EEp_lo_11 hx) (mixedCert5_EEp_lo_22 hx) (mixedCert5_EEp_lo_det hx)
      (mixedCert5_EEp_mid_11 hx) (mixedCert5_EEp_mid_22 hx) (mixedCert5_EEp_mid_det hx)
      (mixedCert5_EEp_hi_11 hx) (mixedCert5_EEp_hi_22 hx) (mixedCert5_EEp_hi_det hx) X Y
  · rw [mixedCert5_evenQuad5]
    exact QuadC.psd_of_bern (c5M11_quadC _) (c5M12_quadC _) (c5M22_quadC _) h0 h1
      (mixedCert5_EEt_lo_11 hx) (mixedCert5_EEt_lo_22 hx) (mixedCert5_EEt_lo_det hx)
      (mixedCert5_EEt_mid_11 hx) (mixedCert5_EEt_mid_22 hx) (mixedCert5_EEt_mid_det hx)
      (mixedCert5_EEt_hi_11 hx) (mixedCert5_EEt_hi_22 hx) (mixedCert5_EEt_hi_det hx) X Y

/-- Leading part of the isolated `σ` block in explicit form. -/
def c5SigLead : ℝ :=
  c5Psi 1 (51815 / 100000 * (51815 / 100000 - 3)) (51815 / 100000) +
    (111028369 / 103630000 : ℝ) * (3 - 2 * √2) * c5Psi (-1) (51815 / 100000 * (51815 / 100000 - 3))
      ((51815 / 100000) + 1) +
    (76603704181 / 69800000000 : ℝ) * (17 - 12 * √2) * c5Psi 1 (51815 / 100000 * (51815 / 100000 -
      3)) ((51815 / 100000) + 2)

theorem mixedCert5_casimir_sigma : casimir3d (51815 / 100000) 0 = (51815 / 100000 * (51815 / 100000
  - 3)) := by
  unfold casimir3d; push_cast; ring

theorem mixedCert5_casimir_eps : casimir3d (209 / 200) 0 = (209 / 200 * (209 / 200 - 3)) := by
  unfold casimir3d; push_cast; ring

theorem mixedCert5_b2_eps : casimir3d_b2 (209 / 200) 0 = (89243 / 89162 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedCert5_b1_sigma : rpB1 (51815 / 100000) 0 (209 / 200 - 51815 / 100000) = (111028369 /
  103630000 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedCert5_b2_sigma : rpB2Scalar (51815 / 100000) (209 / 200 - 51815 / 100000) =
  (76603704181 / 69800000000 : ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedCert5_sigmaLead : mixedSigmaLead5 mixedCert5Alpha (51815 / 100000) (209 / 200) =
  c5SigLead := by
  unfold mixedSigmaLead5
  rw [mixedCert5_casimir_sigma, mixedCert5_b1_sigma, mixedCert5_b2_sigma, rhoCoord_half_sq_eq,
    rhoCoord_half_eq]
  simp only [mixedCert5_oddPsi5, c5SigLead, c5Psi]

/-- The isolated `σ` leading part is nonnegative. -/
theorem mixedCert5_sigLead_pos :
    0 ≤ c5SigLead := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg := c5GapLo_nonneg
  have key :
      c5SigLead = 25160469991346652921590964450520798536981535093336393 /
        1157339840000000000000000000000000000000000000000000 +
        240373432747302530186165543575329136653114989 / 11573398400000000000000000000000000000000 *
        c5GapLo := by
    simp only [c5SigLead, c5Psi, c5Pm, c5Rest, c5GapLo]
    linear_combination (-(100205559658051972238425249744335091800827199 /
      14466748000000000000000000000000000000000)) * hs2
  rw [key]
  positivity

/-- Core form, `σσ` entry. -/
theorem mixedCert5_core_11 :
    0 ≤ (c5EPair (89243 / 89162 : ℝ) c5M11 (209 / 200 * (209 / 200 - 3)) (209 / 200) + (1 + √2) / 2
      * c5SigLead) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg := c5GapLo_nonneg
  have key :
      (c5EPair (89243 / 89162 : ℝ) c5M11 (209 / 200 * (209 / 200 - 3)) (209 / 200) + (1 + √2) / 2 *
        c5SigLead) = 6973989884807911951496394155004122346503950280437609 /
        591689993200000000000000000000000000000000000000000000 +
        24924341436963355723466635916053934439484180715913 /
        644942092588000000000000000000000000000000000 * c5GapLo := by
    simp only [c5EPair, c5M11, c5SigLead, c5Psi, c5Pm, c5Rest, c5GapLo]
    linear_combination (-(100205559658051972238425249744335091800827199 /
      28933496000000000000000000000000000000000) * √2 -
      (41694846736780278890574691110746787528628112811431 /
        5159536740704000000000000000000000000000000000)) * hs2
  rw [key]
  positivity

/-- Core form, `εε` entry. -/
theorem mixedCert5_core_22 :
    0 ≤ c5EPair (89243 / 89162 : ℝ) c5M22 (209 / 200 * (209 / 200 - 3)) (209 / 200) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg := c5GapLo_nonneg
  have key :
      c5EPair (89243 / 89162 : ℝ) c5M22 (209 / 200 * (209 / 200 - 3)) (209 / 200) =
        29127970658239953799619074227 / 2229050000000000000000000000000 + 65146486177995377382271 /
        22290500000000000000 * c5GapLo := by
    simp only [c5EPair, c5M22, c5GapLo]
    linear_combination (-(5706893219073429857859 / 5572625000000000000)) * hs2
  rw [key]
  positivity

/-- Core form, determinant. -/
theorem mixedCert5_core_det :
    0 ≤ (c5EPair (89243 / 89162 : ℝ) c5M11 (209 / 200 * (209 / 200 - 3)) (209 / 200) + (1 + √2) / 2
      * c5SigLead) * c5EPair (89243 / 89162 : ℝ) c5M22 (209 / 200 * (209 / 200 - 3)) (209 / 200) -
      c5EPair (89243 / 89162 : ℝ) c5M12 (209 / 200 * (209 / 200 - 3)) (209 / 200) ^ 2 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg := c5GapLo_nonneg
  have key :
      (c5EPair (89243 / 89162 : ℝ) c5M11 (209 / 200 * (209 / 200 - 3)) (209 / 200) + (1 + √2) / 2 *
        c5SigLead) * c5EPair (89243 / 89162 : ℝ) c5M22 (209 / 200 * (209 / 200 - 3)) (209 / 200) -
        c5EPair (89243 / 89162 : ℝ) c5M12 (209 / 200 * (209 / 200 - 3)) (209 / 200) ^ 2 =
        15239127199529248836275266017772366143071656030759968715771241456724705119 /
        287521634296656280000000000000000000000000000000000000000000000000000000000000 +
        93844103797521171115167711543445954945175059130277372245686037213928762587 /
        2875216342966562800000000000000000000000000000000000000000000000000 * c5GapLo := by
    simp only [c5EPair, c5M11, c5M12, c5M22, c5SigLead, c5Psi, c5Pm, c5Rest, c5GapLo]
    linear_combination ((571862428925994839119417609970629599208606342445264038561191106941 /
      161235523147000000000000000000000000000000000000000000000000) * √2 ^ 3 -
      (6087339066199954569784519868974789334595587696991477284575555612782219 /
        359402042870820350000000000000000000000000000000000000000000000) * √2 ^ 2 +
      (3532274720456895647103849364083994584814550178849813310000455023527123159 /
        115008653718662512000000000000000000000000000000000000000000000000) * √2 -
      (5594350869267668103357883276567309648330762148774802273870922926783622467 /
        179701021435410175000000000000000000000000000000000000000000000000)) * hs2
  rw [key]
  positivity

theorem mixedCert5_kappa_le :
    (1 + √2) / 2 ≤ (4 * rhoCoord (1 / 2)) ^ ((51815 / 100000 : ℝ) - 209 / 200) := by
  rw [← four_rhoCoord_half_rpow_neg_half]
  exact Real.rpow_le_rpow_of_exponent_ge four_rhoCoord_half_pos
    (by linarith [four_rhoCoord_half_lt]) (by norm_num)

/-- The isolated `σ`, `ε` contribution is nonnegative against the certificate. -/
theorem mixedCert5_isolated_nonneg (S : MixedCorrelator3DSolution5 (51815 / 100000) (209 / 200))
    (x y : ℝ) :
    0 ≤ mixedPair5 mixedCert5Alpha (S.epsBlock.vec x y) +
      x ^ 2 * mixedPair5 mixedCert5Alpha S.sigBlock.vec := by
  have hlead : 0 ≤ mixedSigmaLead5 mixedCert5Alpha (51815 / 100000) (209 / 200) := by
    rw [mixedCert5_sigmaLead]; exact mixedCert5_sigLead_pos
  refine mixed5_isolated_nonneg mixedCert5Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedCert5_kappa_le hlead (fun X Y => ?_) (fun t ht X Y => ?_) (fun t ht => ?_)
    (fun t ht => ?_) x y
  · rw [mixedCert5_casimir_eps, mixedCert5_b2_eps, mixedCert5_evenPair, mixedCert5_sigmaLead]
    have h := quadForm_nonneg_of_psd mixedCert5_core_11 mixedCert5_core_22
      (sub_nonneg.mp mixedCert5_core_det) X Y
    linarith
  · rw [mixedCert5_casimir_eps, mixedCert5_evenQuad5]
    exact quadForm_nonneg_of_psd (mixedCert5_eps_11 ht) (mixedCert5_eps_22 ht)
      (by linarith [mixedCert5_eps_det ht]) X Y
  · rw [mixedCert5_casimir_sigma, mixedCert5_oddPsi5]; exact mixedCert5_sig3 ht
  · rw [mixedCert5_casimir_sigma, mixedCert5_oddPsi5]; exact mixedCert5_sig4 ht

theorem mixedCert5Alpha_identity_pos :
    0 < mixedPair5 mixedCert5Alpha (mixedIdentityVec5 (51815 / 100000) (209 / 200)) := by
  rw [mixedCert5Alpha_identity]; norm_num

/-- **Packet P21 exclusion.** No unitary 3D mixed-correlator crossing solution at `Λ = 5` with
gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at `(Δ_σ, Δ_ε) = (0.51815, 1.045)`. -/
theorem mixedCert5_excludes (S : MixedCorrelator3DSolution5 (51815 / 100000) (209 / 200)) :
    False :=
  S.exclusion mixedCert5Alpha mixedCert5Alpha_identity_pos (mixedCert5_isolated_nonneg S)
    (fun i x y => mixedCert5_even_nonneg _ (S.gapE i) x y)
    (fun k => mixedCert5_odd_nonneg _ (S.gapO k))

end MixedCert5
end

end Bootstrap3D
end Criticality
end Ising
end StatMech
