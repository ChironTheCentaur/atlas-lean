/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursion

/-!
# Exact Radial Ratios `b₄^{RP}`, `b₅^{RP}` for Mixed (`σ × ε`) Blocks, All Spins

For a `ℤ₂`-odd operator `O ∈ σ × ε` of dimension `Δ` and spin `ℓ`, write the diagonal
reflection-positive block as `G^{RP}(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + k}` and `δ = Δ_ε - Δ_σ`.
`Bootstrap3DMixedRadialRecursion` gives `c_k / c₀` for `k ≤ 3`. This module gives the next two
ratios, `k = 4, 5`, at every spin, and proves the pairing inequalities `c₂ ≤ c₄` and `c₃ ≤ c₅`
that a `Λ = 5` mixed functional pairs terms with (as `c₀ ≤ c₂`, `c₁ ≤ c₃` at `Λ = 3`).

## Contents

1. **Section A (`MixedRadialCoefficients45`):** with `L = ℓ(ℓ + 1)` and `u = δ²`,
   * `rpB4 = N₄(Δ, L, u) / (6 D₈)` with
     `D₈ = (Δ-ℓ-1)(Δ-ℓ)(Δ-ℓ+1)(Δ-ℓ+2)(Δ+ℓ)(Δ+ℓ+1)(Δ+ℓ+2)(Δ+ℓ+3)(2Δ-1)(2Δ+1)` (`rpD8`);
   * `rpB5 = N₅(Δ, L, u) / (15 D₁₀)`, `D₁₀ = D₈ (Δ-ℓ+3)(Δ+ℓ+4)` (`rpD10`); every term of `N₅`
     carries a factor `u`;
   * the scalar forms `rpB4Scalar`, `rpB5Scalar` and the consistency theorems `rpB4_scalar`,
     `rpB5_scalar` (spin `0`, `Δ ≠ 1`), `rpB4_zero_delta` (`δ = 0` gives the equal-external
     level-4 ratio, the same closed form as `casimir3d_b4` of `Bootstrap3DHighOrderB4`) and
     `rpB5_zero_delta` (`δ = 0` gives `0`).
2. **Section B (`MixedRadialInequalities45`):** with `t = Δ - ℓ - 1`,
   * `rpB4_sub_rpB2`: `b₄ - b₂ = G₄(t, ℓ, δ²) / (6 D₈)`, where `G₄` (`rpGap4`) has nonnegative
     coefficients, so `rpB2_le_rpB4` holds for `Δ > ℓ + 1` and every `δ`;
   * `rpB5_sub_rpB3`: `b₅ - b₃ = G₅(t, ℓ, δ²) / (15 D₁₀)`, `G₅` (`rpGap5`) with nonnegative
     coefficients, so `rpB3_le_rpB5` holds for `Δ > ℓ + 1` and every `δ`;
   * scalars: `b₄ - b₂ = Q₄² / (6Δ(Δ+3)(2Δ-1)(2Δ+1))` and `b₅ - b₃ = δ² Q₅² /
     (15Δ(Δ+1)(Δ+4)(2Δ-1)(2Δ+1))` (`rpB4Scalar_sub_rpB2Scalar`, `rpB5Scalar_sub_rpB3Scalar`), so
     both inequalities hold for every scalar `Δ > 1/2`.
3. **Section C (`MixedExactOddBlocks5`):** `MixedOddBlockDataExact5`, the exact odd block data of
   `Bootstrap3DMixedRadialRecursion` with `c₄`, `c₅` also exact, and the theorems `c2_le_c4`,
   `c3_le_c5` and `c_le_c_add_two` (`c_k ≤ c_{k+2}` for `k ≤ 3`).

## Provenance of the closed forms

`rpN4` and `rpN5` were obtained like `rpB2`, `rpB3`: the 3D Dolan–Osborn Casimir equation for
`g^{δ/2, δ/2}` was solved level by level in `(ρ, ρ̄)` monomials in exact rational arithmetic, the
result multiplied by `((1 - ρ)/(1 + ρ))^{2δ}`, and the numerators over `D₈`, `D₁₀` fitted as
polynomials in `(Δ, L, δ²)` by an overdetermined exact linear solve (40 surplus equations, all
consistent). The fit matches the solver exactly at fresh random rational points
`(Δ, ℓ ≤ 15, δ)` and at `ℓ = 25, 40`, including spin `0` against `rpB4Scalar`, `rpB5Scalar`; a
`10⁻¹²` relative perturbation is caught at every probe. At `δ = 0` the level-4 ratio equals the
independently derived `casimir3d_b4` of PR #21. The recursion itself is not formalised here: as
for `hc1_eq`, the exact ratios enter as block-data fields.

## Scope note

The inequalities of Section B are unconditional algebra on the closed forms. Reflection
positivity `c_k ≥ 0` and summability remain hypotheses, as in P9. Nothing here derives conformal
invariance of the lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. Closed Forms -/

section MixedRadialCoefficients45

/-- Numerator `N₄(Δ, L, u)` of `6 D₈ b₄^{RP}`, with `L = ℓ(ℓ + 1)` and `u = δ²`. -/
def rpN4 (Δ L u : ℝ) : ℝ :=
  (45 * Δ ^ 10 + 285 * Δ ^ 9 - 180 * Δ ^ 8 * L + 558 * Δ ^ 8 - 840 * Δ ^ 7 * L + 138 * Δ ^ 7
    + 270 * Δ ^ 6 * L ^ 2 - 1344 * Δ ^ 6 * L - 627 * Δ ^ 6 + 810 * Δ ^ 5 * L ^ 2 - 672 * Δ ^ 5 * L
    - 459 * Δ ^ 5 - 180 * Δ ^ 4 * L ^ 3 + 1002 * Δ ^ 4 * L ^ 2 + 444 * Δ ^ 4 * L + 24 * Δ ^ 4
    - 240 * Δ ^ 3 * L ^ 3 + 366 * Δ ^ 3 * L ^ 2 + 408 * Δ ^ 3 * L + 36 * Δ ^ 3 + 45 * Δ ^ 2 * L ^ 4
    - 204 * Δ ^ 2 * L ^ 3 - 12 * Δ ^ 2 * L ^ 2 - 264 * Δ ^ 2 * L - 15 * Δ * L ^ 4 + 168 * Δ * L ^ 3
    - 348 * Δ * L ^ 2 - 144 * Δ * L - 12 * L ^ 4 + 96 * L ^ 3 - 144 * L ^ 2) +
    u * (120 * Δ ^ 9 + 576 * Δ ^ 8 - 360 * Δ ^ 7 * L + 576 * Δ ^ 7 - 1128 * Δ ^ 6 * L - 912 * Δ ^ 6
    + 360 * Δ ^ 5 * L ^ 2 - 696 * Δ ^ 5 * L - 1560 * Δ ^ 5 + 528 * Δ ^ 4 * L ^ 2 + 456 * Δ ^ 4 * L
    + 144 * Δ ^ 4 - 120 * Δ ^ 3 * L ^ 3 + 24 * Δ ^ 3 * L ^ 2 + 768 * Δ ^ 3 * L + 864 * Δ ^ 3
    + 24 * Δ ^ 2 * L ^ 3 - 624 * Δ ^ 2 * L ^ 2 + 768 * Δ ^ 2 * L + 192 * Δ ^ 2 + 96 * Δ * L ^ 3
    - 288 * Δ * L ^ 2 + 192 * Δ * L) +
    u ^ 2 * (216 * Δ ^ 8 + 1080 * Δ ^ 7 - 432 * Δ ^ 6 * L + 1480 * Δ ^ 6 - 1248 * Δ ^ 5 * L
    - 328 * Δ ^ 5 + 216 * Δ ^ 4 * L ^ 2 - 240 * Δ ^ 4 * L - 1760 * Δ ^ 4 + 168 * Δ ^ 3 * L ^ 2
    + 1392 * Δ ^ 3 * L - 688 * Δ ^ 3 - 192 * Δ ^ 2 * L ^ 2 + 624 * Δ ^ 2 * L + 64 * Δ ^ 2
    - 192 * Δ * L ^ 2 - 96 * Δ * L - 64 * Δ) +
    u ^ 3 * (96 * Δ ^ 7 + 448 * Δ ^ 6 - 96 * Δ ^ 5 * L + 512 * Δ ^ 5 - 288 * Δ ^ 4 * L - 320 * Δ ^ 4
    - 96 * Δ ^ 3 * L - 736 * Δ ^ 3 + 288 * Δ ^ 2 * L - 128 * Δ ^ 2 + 192 * Δ * L + 128 * Δ) +
    u ^ 4 * (16 * Δ ^ 6 + 80 * Δ ^ 5 + 112 * Δ ^ 4 - 16 * Δ ^ 3 - 128 * Δ ^ 2 - 64 * Δ)

/-- `D₈ = (Δ-ℓ-1)(Δ-ℓ)(Δ-ℓ+1)(Δ-ℓ+2)(Δ+ℓ)(Δ+ℓ+1)(Δ+ℓ+2)(Δ+ℓ+3)(2Δ-1)(2Δ+1)`. -/
def rpD8 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  (Δ - ℓ - 1) * (Δ - ℓ) * (Δ - ℓ + 1) * (Δ - ℓ + 2) * (Δ + ℓ) * (Δ + ℓ + 1) * (Δ + ℓ + 2) *
    (Δ + ℓ + 3) * (2 * Δ - 1) * (2 * Δ + 1)

/-- Exact fourth radial ratio `c₄ / c₀` of `G^{RP}` at spin `ℓ ≥ 1`. -/
def rpB4 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  rpN4 Δ ((ℓ : ℝ) * (ℓ + 1)) (δ ^ 2) / (6 * rpD8 Δ ℓ)

/-- Numerator `N₅(Δ, L, u)` of `15 D₁₀ b₅^{RP}`, with `L = ℓ(ℓ + 1)` and `u = δ²`. -/
def rpN5 (Δ L u : ℝ) : ℝ :=
  u * (525 * Δ ^ 11 + 6090 * Δ ^ 10 - 2100 * Δ ^ 9 * L + 26805 * Δ ^ 9 - 18060 * Δ ^ 8 * L
    + 52370 * Δ ^ 8 + 3150 * Δ ^ 7 * L ^ 2 - 56760 * Δ ^ 7 * L + 30011 * Δ ^ 7
    + 17640 * Δ ^ 6 * L ^ 2 - 70080 * Δ ^ 6 * L - 42810 * Δ ^ 6 - 2100 * Δ ^ 5 * L ^ 3
    + 32760 * Δ ^ 5 * L ^ 2 + 10660 * Δ ^ 5 * L - 66569 * Δ ^ 5 - 5460 * Δ ^ 4 * L ^ 3
    + 10180 * Δ ^ 4 * L ^ 2 + 106940 * Δ ^ 4 * L - 21770 * Δ ^ 4 + 525 * Δ ^ 3 * L ^ 4
    - 2460 * Δ ^ 3 * L ^ 3 - 30370 * Δ ^ 3 * L ^ 2 + 70040 * Δ ^ 3 * L + 8364 * Δ ^ 3
    - 210 * Δ ^ 2 * L ^ 4 + 7500 * Δ ^ 2 * L ^ 3 - 33220 * Δ ^ 2 * L ^ 2 - 14480 * Δ ^ 2 * L
    + 6120 * Δ ^ 2 - 345 * Δ * L ^ 4 + 3120 * Δ * L ^ 3 - 3380 * Δ * L ^ 2 - 21840 * Δ * L + 864 * Δ
    + 30 * L ^ 4 - 600 * L ^ 3 + 3240 * L ^ 2 - 4320 * L) +
    u ^ 2 * (840 * Δ ^ 10 + 8880 * Δ ^ 9 - 2520 * Δ ^ 8 * L + 34200 * Δ ^ 8 - 19080 * Δ ^ 7 * L
    + 51680 * Δ ^ 7 + 2520 * Δ ^ 6 * L ^ 2 - 49360 * Δ ^ 6 * L - 1000 * Δ ^ 6
    + 11520 * Δ ^ 5 * L ^ 2 - 43440 * Δ ^ 5 * L - 79440 * Δ ^ 5 - 840 * Δ ^ 4 * L ^ 3
    + 14320 * Δ ^ 4 * L ^ 2 + 18440 * Δ ^ 4 * L - 56600 * Δ ^ 4 - 1320 * Δ ^ 3 * L ^ 3
    - 5440 * Δ ^ 3 * L ^ 2 + 57240 * Δ ^ 3 * L + 13120 * Δ ^ 3 + 840 * Δ ^ 2 * L ^ 3
    - 16840 * Δ ^ 2 * L ^ 2 + 33440 * Δ ^ 2 * L + 22560 * Δ ^ 2 + 1320 * Δ * L ^ 3
    - 6080 * Δ * L ^ 2 + 5280 * Δ * L + 5760 * Δ) +
    u ^ 3 * (600 * Δ ^ 9 + 6240 * Δ ^ 8 - 1200 * Δ ^ 7 * L + 23928 * Δ ^ 7 - 8560 * Δ ^ 6 * L
    + 38160 * Δ ^ 6 + 600 * Δ ^ 5 * L ^ 2 - 19200 * Δ ^ 5 * L + 10728 * Δ ^ 5 + 2320 * Δ ^ 4 * L ^ 2
    - 9040 * Δ ^ 4 * L - 35040 * Δ ^ 4 + 1760 * Δ ^ 3 * L ^ 2 + 17280 * Δ ^ 3 * L - 33528 * Δ ^ 3
    - 2320 * Δ ^ 2 * L ^ 2 + 17600 * Δ ^ 2 * L - 9360 * Δ ^ 2 - 2360 * Δ * L ^ 2 + 3120 * Δ * L
    - 1728 * Δ) +
    u ^ 4 * (160 * Δ ^ 8 + 1600 * Δ ^ 7 - 160 * Δ ^ 6 * L + 5760 * Δ ^ 6 - 1120 * Δ ^ 5 * L
    + 8000 * Δ ^ 5 - 2400 * Δ ^ 4 * L - 160 * Δ ^ 4 - 800 * Δ ^ 3 * L - 9600 * Δ ^ 3
    + 2560 * Δ ^ 2 * L - 5760 * Δ ^ 2 + 1920 * Δ * L) +
    u ^ 5 * (16 * Δ ^ 7 + 160 * Δ ^ 6 + 576 * Δ ^ 5 + 800 * Δ ^ 4 - 16 * Δ ^ 3 - 960 * Δ ^ 2
    - 576 * Δ)

/-- `D₁₀ = D₈ (Δ - ℓ + 3)(Δ + ℓ + 4)`. -/
def rpD10 (Δ : ℝ) (ℓ : ℕ) : ℝ := rpD8 Δ ℓ * (Δ - ℓ + 3) * (Δ + ℓ + 4)

/-- Exact fifth radial ratio `c₅ / c₀` of `G^{RP}` at spin `ℓ ≥ 1`. -/
def rpB5 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  rpN5 Δ ((ℓ : ℝ) * (ℓ + 1)) (δ ^ 2) / (15 * rpD10 Δ ℓ)

/-- Numerator of the scalar `b₄^{RP}`, with `u = δ²`. -/
def rpN4Scalar (Δ u : ℝ) : ℝ :=
  (45 * Δ ^ 5 + 105 * Δ ^ 4 + 3 * Δ ^ 3 - 9 * Δ ^ 2) +
    u * (120 * Δ ^ 4 + 96 * Δ ^ 3 - 168 * Δ ^ 2 - 48 * Δ) +
    u ^ 2 * (216 * Δ ^ 3 + 216 * Δ ^ 2 - 32 * Δ + 16) +
    u ^ 3 * (96 * Δ ^ 2 + 64 * Δ - 32) +
    u ^ 4 * (16 * Δ + 16)

/-- Exact fourth radial ratio `c₄ / c₀` of `G^{RP}` at spin `0`. -/
def rpB4Scalar (Δ δ : ℝ) : ℝ :=
  rpN4Scalar Δ (δ ^ 2) / (6 * Δ * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1))

/-- Numerator of the scalar `b₅^{RP}`, with `u = δ²`. -/
def rpN5Scalar (Δ u : ℝ) : ℝ :=
  u * (525 * Δ ^ 5 + 1890 * Δ ^ 4 + 1185 * Δ ^ 3 - 160 * Δ ^ 2 - 284 * Δ - 48) +
    u ^ 2 * (840 * Δ ^ 4 + 2160 * Δ ^ 3 + 120 * Δ ^ 2 - 880 * Δ - 320) +
    u ^ 3 * (600 * Δ ^ 3 + 1440 * Δ ^ 2 + 408 * Δ + 96) +
    u ^ 4 * (160 * Δ ^ 2 + 320 * Δ) +
    u ^ 5 * (16 * Δ + 32)

/-- Exact fifth radial ratio `c₅ / c₀` of `G^{RP}` at spin `0`. -/
def rpB5Scalar (Δ δ : ℝ) : ℝ :=
  rpN5Scalar Δ (δ ^ 2) / (15 * Δ * (Δ + 1) * (Δ + 2) * (Δ + 4) * (2 * Δ - 1) * (2 * Δ + 1))

/-- `D₈ > 0` above unitarity. -/
theorem rpD8_pos {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) : 0 < rpD8 Δ ℓ := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have a1 : 0 < Δ - ℓ - 1 := by linarith
  have a2 : 0 < Δ - ℓ := by linarith
  have a3 : 0 < Δ - ℓ + 1 := by linarith
  have a4 : 0 < Δ - ℓ + 2 := by linarith
  have a5 : 0 < Δ + ℓ := by linarith
  have a9 : 0 < 2 * Δ - 1 := by linarith
  have a10 : 0 < Δ := by linarith
  unfold rpD8
  positivity

/-- `D₁₀ > 0` above unitarity. -/
theorem rpD10_pos {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) : 0 < rpD10 Δ ℓ := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have a3 : 0 < Δ - ℓ + 3 := by linarith
  have a4 : 0 < Δ + ℓ + 4 := by linarith
  have := rpD8_pos hΔ
  unfold rpD10
  positivity

/-- Cancel a denominator against a cofactor decomposition: `x / y * z = x * w` when
`z = y * w`. -/
theorem rp_div_mul_cof {x y z w : ℝ} (hy : y ≠ 0) (h : z = y * w) : x / y * z = x * w := by
  rw [h, ← mul_assoc, div_mul_cancel₀ x hy]

/-- At `δ = 0` the level-4 ratio is the equal-external one (the closed form of `casimir3d_b4`
in `Bootstrap3DHighOrderB4`). -/
theorem rpB4_zero_delta {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) :
    rpB4 Δ ℓ 0 =
      1 + (Δ - 1) * (Δ + (ℓ : ℝ)) * (Δ - (ℓ : ℝ) - 1) *
          ((Δ + 2) ^ 2 * (7 * Δ + 3) - (7 * Δ + 2) * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) /
          (2 * (Δ + (ℓ : ℝ) + 1) * (Δ + (ℓ : ℝ) + 3) * (2 * Δ - 1) * (2 * Δ + 1) *
          (Δ - (ℓ : ℝ)) * (Δ - (ℓ : ℝ) + 2)) := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have a1 : Δ - ℓ - 1 ≠ 0 := by linarith
  have a2 : Δ - ℓ ≠ 0 := by linarith
  have a3 : Δ - ℓ + 1 ≠ 0 := by linarith
  have a4 : Δ - ℓ + 2 ≠ 0 := by linarith
  have a5 : Δ + ℓ ≠ 0 := by linarith
  have a6 : Δ + ℓ + 1 ≠ 0 := by linarith
  have a7 : Δ + ℓ + 2 ≠ 0 := by linarith
  have a8 : Δ + ℓ + 3 ≠ 0 := by linarith
  have a9 : 2 * Δ - 1 ≠ 0 := by linarith
  have a10 : 2 * Δ + 1 ≠ 0 := by linarith
  have p2 : 0 < Δ - ℓ := by linarith
  have p4 : 0 < Δ - ℓ + 2 := by linarith
  have p6 : 0 < Δ + ℓ + 1 := by linarith
  have p8 : 0 < Δ + ℓ + 3 := by linarith
  have p9 : 0 < 2 * Δ - 1 := by linarith
  have p10 : 0 < 2 * Δ + 1 := by linarith
  have hne : 6 * rpD8 Δ ℓ ≠ 0 := by have := rpD8_pos hΔ; positivity
  rw [rpB4, div_eq_iff hne, add_mul, one_mul, div_mul_eq_mul_div, ← sub_eq_iff_eq_add',
    eq_div_iff]
  · simp only [rpN4, rpD8]
    ring
  · positivity

/-- At `δ = 0` there is no fifth-order term. -/
theorem rpB5_zero_delta (Δ : ℝ) (ℓ : ℕ) : rpB5 Δ ℓ 0 = 0 := by simp [rpB5, rpN5]

/-- At spin `0` (and `Δ ≠ 1`, a removable `0/0` of the spin formula) `rpB4` is `rpB4Scalar`. -/
theorem rpB4_scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (hΔ1 : Δ ≠ 1) (δ : ℝ) :
    rpB4 Δ 0 δ = rpB4Scalar Δ δ := by
  have h0 : Δ ≠ 0 := by linarith
  have h1 : Δ - 1 ≠ 0 := sub_ne_zero.mpr hΔ1
  have h2 : Δ + 1 ≠ 0 := by linarith
  have h3 : Δ + 2 ≠ 0 := by linarith
  have h4 : Δ + 3 ≠ 0 := by linarith
  have h5 : 2 * Δ - 1 ≠ 0 := by linarith
  have h6 : 2 * Δ + 1 ≠ 0 := by linarith
  simp only [rpB4, rpN4, rpD8, rpB4Scalar, rpN4Scalar, Nat.cast_zero, sub_zero, add_zero,
    zero_add, zero_mul, mul_zero]
  field_simp
  ring

/-- At spin `0` (and `Δ ≠ 1`) `rpB5` is `rpB5Scalar`. -/
theorem rpB5_scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (hΔ1 : Δ ≠ 1) (δ : ℝ) :
    rpB5 Δ 0 δ = rpB5Scalar Δ δ := by
  have h0 : Δ ≠ 0 := by linarith
  have h1 : Δ - 1 ≠ 0 := sub_ne_zero.mpr hΔ1
  have h2 : Δ + 1 ≠ 0 := by linarith
  have h3 : Δ + 2 ≠ 0 := by linarith
  have h4 : Δ + 3 ≠ 0 := by linarith
  have h7 : Δ + 4 ≠ 0 := by linarith
  have h5 : 2 * Δ - 1 ≠ 0 := by linarith
  have h6 : 2 * Δ + 1 ≠ 0 := by linarith
  simp only [rpB5, rpN5, rpD10, rpD8, rpB5Scalar, rpN5Scalar, Nat.cast_zero, sub_zero, add_zero,
    zero_add, zero_mul, mul_zero]
  field_simp
  ring

end MixedRadialCoefficients45

/-! ## B. The Pairing Inequalities `c₂ ≤ c₄`, `c₃ ≤ c₅` -/

section MixedRadialInequalities45

/-- Part of the `u^0` coefficient of `rpGap4` (G₄). -/
def rpGap4C0 (t l : ℝ) : ℝ :=
  9 * t ^ 10 + 90 * t ^ 9 * l + 117 * t ^ 9 + 369 * t ^ 8 * l ^ 2 + 1017 * t ^ 8 * l + 630 * t ^ 8
    + 792 * t ^ 7 * l ^ 3 + 3564 * t ^ 7 * l ^ 2 + 4680 * t ^ 7 * l + 1818 * t ^ 7
    + 936 * t ^ 6 * l ^ 4 + 6408 * t ^ 6 * l ^ 3 + 13698 * t ^ 6 * l ^ 2 + 11250 * t ^ 6 * l
    + 3033 * t ^ 6 + 576 * t ^ 5 * l ^ 5 + 6192 * t ^ 5 * l ^ 4 + 19944 * t ^ 5 * l ^ 3
    + 26496 * t ^ 5 * l ^ 2 + 14994 * t ^ 5 * l + 2925 * t ^ 5 + 144 * t ^ 4 * l ^ 6
    + 3024 * t ^ 4 * l ^ 5 + 14904 * t ^ 4 * l ^ 4 + 29448 * t ^ 4 * l ^ 3 + 26649 * t ^ 4 * l ^ 2
    + 10737 * t ^ 4 * l + 1512 * t ^ 4 + 576 * t ^ 3 * l ^ 6 + 5184 * t ^ 3 * l ^ 5
    + 15264 * t ^ 3 * l ^ 4 + 20160 * t ^ 3 * l ^ 3 + 12708 * t ^ 3 * l ^ 2 + 3564 * t ^ 3 * l
    + 324 * t ^ 3 + 576 * t ^ 2 * l ^ 6 + 2880 * t ^ 2 * l ^ 5 + 5472 * t ^ 2 * l ^ 4
    + 4896 * t ^ 2 * l ^ 3 + 2052 * t ^ 2 * l ^ 2 + 324 * t ^ 2 * l

/-- Part of the `u^1` coefficient of `rpGap4` (G₄). -/
def rpGap4C1 (t l : ℝ) : ℝ :=
  72 * t ^ 9 + 648 * t ^ 8 * l + 912 * t ^ 8 + 2376 * t ^ 7 * l ^ 2 + 7080 * t ^ 7 * l
    + 4752 * t ^ 7 + 4536 * t ^ 6 * l ^ 3 + 21984 * t ^ 6 * l ^ 2 + 31224 * t ^ 6 * l
    + 13152 * t ^ 6 + 4752 * t ^ 5 * l ^ 4 + 34728 * t ^ 5 * l ^ 3 + 80064 * t ^ 5 * l ^ 2
    + 71208 * t ^ 5 * l + 20808 * t ^ 5 + 2592 * t ^ 4 * l ^ 5 + 29184 * t ^ 4 * l ^ 4
    + 100968 * t ^ 4 * l ^ 3 + 145152 * t ^ 4 * l ^ 2 + 89088 * t ^ 4 * l + 18768 * t ^ 4
    + 576 * t ^ 3 * l ^ 6 + 12192 * t ^ 3 * l ^ 5 + 64272 * t ^ 3 * l ^ 4 + 137688 * t ^ 3 * l ^ 3
    + 135672 * t ^ 3 * l ^ 2 + 59376 * t ^ 3 * l + 8928 * t ^ 3 + 1920 * t ^ 2 * l ^ 6
    + 18432 * t ^ 2 * l ^ 5 + 59424 * t ^ 2 * l ^ 4 + 86592 * t ^ 2 * l ^ 3 + 60288 * t ^ 2 * l ^ 2
    + 18432 * t ^ 2 * l + 1728 * t ^ 2 + 1536 * t * l ^ 6 + 8832 * t * l ^ 5 + 19200 * t * l ^ 4
    + 19680 * t * l ^ 3 + 9504 * t * l ^ 2 + 1728 * t * l

/-- Part of the `u^2` coefficient of `rpGap4` (G₄). -/
def rpGap4C2 (t l : ℝ) : ℝ :=
  168 * t ^ 8 + 1344 * t ^ 7 * l + 2064 * t ^ 7 + 4368 * t ^ 6 * l ^ 2 + 14112 * t ^ 6 * l
    + 10336 * t ^ 6 + 7392 * t ^ 5 * l ^ 3 + 38400 * t ^ 5 * l ^ 2 + 59088 * t ^ 5 * l
    + 27152 * t ^ 5 + 6888 * t ^ 4 * l ^ 4 + 52896 * t ^ 4 * l ^ 3 + 130872 * t ^ 4 * l ^ 2
    + 126064 * t ^ 4 * l + 40088 * t ^ 4 + 3360 * t ^ 3 * l ^ 5 + 38448 * t ^ 3 * l ^ 4
    + 141056 * t ^ 3 * l ^ 3 + 218384 * t ^ 3 * l ^ 2 + 145136 * t ^ 3 * l + 32992 * t ^ 3
    + 672 * t ^ 2 * l ^ 6 + 13632 * t ^ 2 * l ^ 5 + 75192 * t ^ 2 * l ^ 4 + 173120 * t ^ 2 * l ^ 3
    + 185016 * t ^ 2 * l ^ 2 + 87696 * t ^ 2 * l + 13920 * t ^ 2 + 1728 * t * l ^ 6
    + 17280 * t * l ^ 5 + 60304 * t * l ^ 4 + 96416 * t * l ^ 3 + 73968 * t * l ^ 2 + 24672 * t * l
    + 2304 * t + 1024 * l ^ 6 + 6656 * l ^ 5 + 16448 * l ^ 4 + 19264 * l ^ 3 + 10752 * l ^ 2
    + 2304 * l

/-- Part of the `u^3` coefficient of `rpGap4` (G₄). -/
def rpGap4C3 (t l : ℝ) : ℝ :=
  96 * t ^ 7 + 672 * t ^ 6 * l + 1120 * t ^ 6 + 1920 * t ^ 5 * l ^ 2 + 6624 * t ^ 5 * l
    + 5216 * t ^ 5 + 2880 * t ^ 4 * l ^ 3 + 15552 * t ^ 4 * l ^ 2 + 25312 * t ^ 4 * l
    + 12320 * t ^ 4 + 2400 * t ^ 3 * l ^ 4 + 18368 * t ^ 3 * l ^ 3 + 46880 * t ^ 3 * l ^ 2
    + 47072 * t ^ 3 * l + 15424 * t ^ 3 + 1056 * t ^ 2 * l ^ 5 + 11232 * t ^ 2 * l ^ 4
    + 40928 * t ^ 2 * l ^ 3 + 64608 * t ^ 2 * l ^ 2 + 43584 * t ^ 2 * l + 9600 * t ^ 2
    + 192 * t * l ^ 6 + 3168 * t * l ^ 5 + 16384 * t * l ^ 4 + 37280 * t * l ^ 3 + 39744 * t * l ^ 2
    + 18048 * t * l + 2304 * t + 256 * l ^ 6 + 2240 * l ^ 5 + 7424 * l ^ 4 + 11584 * l ^ 3
    + 8448 * l ^ 2 + 2304 * l

/-- Part of the `u^4` coefficient of `rpGap4` (G₄). -/
def rpGap4C4 (t l : ℝ) : ℝ :=
  16 * t ^ 6 + 96 * t ^ 5 * l + 176 * t ^ 5 + 240 * t ^ 4 * l ^ 2 + 880 * t ^ 4 * l + 752 * t ^ 4
    + 320 * t ^ 3 * l ^ 3 + 1760 * t ^ 3 * l ^ 2 + 3008 * t ^ 3 * l + 1552 * t ^ 3
    + 240 * t ^ 2 * l ^ 4 + 1760 * t ^ 2 * l ^ 3 + 4512 * t ^ 2 * l ^ 2 + 4656 * t ^ 2 * l
    + 1536 * t ^ 2 + 96 * t * l ^ 5 + 880 * t * l ^ 4 + 3008 * t * l ^ 3 + 4656 * t * l ^ 2
    + 3072 * t * l + 576 * t + 16 * l ^ 6 + 176 * l ^ 5 + 752 * l ^ 4 + 1552 * l ^ 3 + 1536 * l ^ 2
    + 576 * l

/-- `G₄(t, l, u) = 6 D₈ (b₄^{RP} - b₂^{RP})` at `Δ = t + l + 1`, `u = δ²`; every coefficient is
nonnegative. -/
def rpGap4 (t l u : ℝ) : ℝ :=
  rpGap4C0 t l + u * rpGap4C1 t l + u ^ 2 * rpGap4C2 t l + u ^ 3 * rpGap4C3 t l
    + u ^ 4 * rpGap4C4 t l

/-- Part of the `u^1` coefficient of `rpGap5` (G₅). -/
def rpGap5C1a (t l : ℝ) : ℝ :=
  225 * t ^ 11 + 2475 * t ^ 10 * l + 4575 * t ^ 10 + 11475 * t ^ 9 * l ^ 2 + 44850 * t ^ 9 * l
    + 39880 * t ^ 9 + 29025 * t ^ 8 * l ^ 3 + 183375 * t ^ 8 * l ^ 2 + 344520 * t ^ 8 * l
    + 195110 * t ^ 8 + 43200 * t ^ 7 * l ^ 4 + 404100 * t ^ 7 * l ^ 3 + 1224970 * t ^ 7 * l ^ 2
    + 1464020 * t ^ 7 * l + 589221 * t ^ 7 + 37800 * t ^ 6 * l ^ 5 + 516600 * t ^ 6 * l ^ 4
    + 2309650 * t ^ 6 * l ^ 3 + 4444150 * t ^ 6 * l ^ 2 + 3767887 * t ^ 6 * l + 1138087 * t ^ 6
    + 18000 * t ^ 5 * l ^ 6 + 381600 * t ^ 5 * l ^ 5 + 2473600 * t ^ 5 * l ^ 4
    + 6994800 * t ^ 5 * l ^ 3 + 9526611 * t ^ 5 * l ^ 2 + 6046922 * t ^ 5 * l + 1408682 * t ^ 5
    + 3600 * t ^ 4 * l ^ 7 + 150000 * t ^ 4 * l ^ 6 + 1485880 * t ^ 4 * l ^ 5
    + 6057800 * t ^ 4 * l ^ 4 + 12096585 * t ^ 4 * l ^ 3 + 12313455 * t ^ 4 * l ^ 2

/-- Part of the `u^1` coefficient of `rpGap5` (G₅). -/
def rpGap5C1b (t l : ℝ) : ℝ :=
  6010710 * t ^ 4 * l + 1087380 * t ^ 4 + 24000 * t ^ 3 * l ^ 7 + 453120 * t ^ 3 * l ^ 6
    + 2798560 * t ^ 3 * l ^ 5 + 8047360 * t ^ 3 * l ^ 4 + 12020140 * t ^ 3 * l ^ 3
    + 9413280 * t ^ 3 * l ^ 2 + 3560880 * t ^ 3 * l + 490824 * t ^ 3 + 51520 * t ^ 2 * l ^ 7
    + 598720 * t ^ 2 * l ^ 6 + 2622816 * t ^ 2 * l ^ 5 + 5686880 * t ^ 2 * l ^ 4
    + 6586100 * t ^ 2 * l ^ 3 + 4023420 * t ^ 2 * l ^ 2 + 1165032 * t ^ 2 * l + 114048 * t ^ 2
    + 38400 * t * l ^ 7 + 333312 * t * l ^ 6 + 1135872 * t * l ^ 5 + 1954560 * t * l ^ 4
    + 1803360 * t * l ^ 3 + 863712 * t * l ^ 2 + 184896 * t * l + 10368 * t + 9216 * l ^ 7
    + 64512 * l ^ 6 + 179712 * l ^ 5 + 253440 * l ^ 4 + 189504 * l ^ 3 + 70848 * l ^ 2 + 10368 * l

/-- Part of the `u^2` coefficient of `rpGap5` (G₅). -/
def rpGap5C2a (t l : ℝ) : ℝ :=
  600 * t ^ 10 + 6000 * t ^ 9 * l + 11800 * t ^ 9 + 25200 * t ^ 8 * l ^ 2 + 104400 * t ^ 8 * l
    + 98640 * t ^ 8 + 57600 * t ^ 7 * l ^ 3 + 383200 * t ^ 7 * l ^ 2 + 761920 * t ^ 7 * l
    + 457520 * t ^ 7 + 77400 * t ^ 6 * l ^ 4 + 754000 * t ^ 6 * l ^ 3 + 2403880 * t ^ 6 * l ^ 2
    + 3033200 * t ^ 6 * l + 1289560 * t ^ 6 + 61200 * t ^ 5 * l ^ 5 + 855400 * t ^ 5 * l ^ 4
    + 3984800 * t ^ 5 * l ^ 3 + 8047160 * t ^ 5 * l ^ 2 + 7174240 * t ^ 5 * l + 2273880 * t ^ 5
    + 26400 * t ^ 4 * l ^ 6 + 556000 * t ^ 4 * l ^ 5 + 3703800 * t ^ 4 * l ^ 4
    + 10905200 * t ^ 4 * l ^ 3 + 15529400 * t ^ 4 * l ^ 2 + 10293600 * t ^ 4 * l + 2485760 * t ^ 4
    + 4800 * t ^ 3 * l ^ 7 + 189600 * t ^ 3 * l ^ 6

/-- Part of the `u^2` coefficient of `rpGap5` (G₅). -/
def rpGap5C2b (t l : ℝ) : ℝ :=
  1890640 * t ^ 3 * l ^ 5 + 7940600 * t ^ 3 * l ^ 4 + 16465600 * t ^ 3 * l ^ 3
    + 17409000 * t ^ 3 * l ^ 2 + 8765040 * t ^ 3 * l + 1603680 * t ^ 3 + 25600 * t ^ 2 * l ^ 7
    + 470720 * t ^ 2 * l ^ 6 + 2952320 * t ^ 2 * l ^ 5 + 8741200 * t ^ 2 * l ^ 4
    + 13480800 * t ^ 2 * l ^ 3 + 10839600 * t ^ 2 * l ^ 2 + 4128480 * t ^ 2 * l + 541440 * t ^ 2
    + 39680 * t * l ^ 7 + 460800 * t * l ^ 6 + 2058560 * t * l ^ 5 + 4579200 * t * l ^ 4
    + 5424320 * t * l ^ 3 + 3335040 * t * l ^ 2 + 921600 * t * l + 69120 * t + 15360 * l ^ 7
    + 138240 * l ^ 6 + 487680 * l ^ 5 + 864000 * l ^ 4 + 810240 * l ^ 3 + 380160 * l ^ 2 + 69120 * l

/-- Part of the `u^3` coefficient of `rpGap5` (G₅). -/
def rpGap5C3a (t l : ℝ) : ℝ :=
  520 * t ^ 9 + 4680 * t ^ 8 * l + 9840 * t ^ 8 + 17680 * t ^ 7 * l ^ 2 + 77680 * t ^ 7 * l
    + 78288 * t ^ 7 + 36400 * t ^ 6 * l ^ 3 + 253600 * t ^ 6 * l ^ 2 + 533376 * t ^ 6 * l
    + 340416 * t ^ 6 + 44200 * t ^ 5 * l ^ 4 + 442400 * t ^ 5 * l ^ 3 + 1474328 * t ^ 5 * l ^ 2
    + 1960096 * t ^ 5 * l + 880296 * t ^ 5 + 31720 * t ^ 4 * l ^ 5 + 442800 * t ^ 4 * l ^ 4
    + 2120680 * t ^ 4 * l ^ 3 + 4462640 * t ^ 4 * l ^ 2 + 4165080 * t ^ 4 * l + 1379280 * t ^ 4
    + 12480 * t ^ 3 * l ^ 6 + 251440 * t ^ 3 * l ^ 5 + 1682680 * t ^ 3 * l ^ 4
    + 5089520 * t ^ 3 * l ^ 3 + 7510200 * t ^ 3 * l ^ 2

/-- Part of the `u^3` coefficient of `rpGap5` (G₅). -/
def rpGap5C3b (t l : ℝ) : ℝ :=
  5154160 * t ^ 3 * l + 1273472 * t ^ 3 + 2080 * t ^ 2 * l ^ 7 + 73280 * t ^ 2 * l ^ 6
    + 710648 * t ^ 2 * l ^ 5 + 3009040 * t ^ 2 * l ^ 4 + 6386280 * t ^ 2 * l ^ 3
    + 6926640 * t ^ 2 * l ^ 2 + 3538656 * t ^ 2 * l + 632064 * t ^ 2 + 8000 * t * l ^ 7
    + 136576 * t * l ^ 6 + 842096 * t * l ^ 5 + 2510880 * t * l ^ 4 + 3928080 * t * l ^ 3
    + 3180576 * t * l ^ 2 + 1177728 * t * l + 129024 * t + 7168 * l ^ 7 + 79616 * l ^ 6
    + 350016 * l ^ 5 + 776320 * l ^ 4 + 915392 * l ^ 3 + 545664 * l ^ 2 + 129024 * l

/-- Part of the `u^4` coefficient of `rpGap5` (G₅). -/
def rpGap5C4 (t l : ℝ) : ℝ :=
  160 * t ^ 8 + 1280 * t ^ 7 * l + 2880 * t ^ 7 + 4320 * t ^ 6 * l ^ 2 + 20000 * t ^ 6 * l
    + 21440 * t ^ 6 + 8000 * t ^ 5 * l ^ 3 + 57440 * t ^ 5 * l ^ 2 + 126560 * t ^ 5 * l
    + 85120 * t ^ 5 + 8800 * t ^ 4 * l ^ 4 + 88000 * t ^ 4 * l ^ 3 + 300800 * t ^ 4 * l ^ 2
    + 415200 * t ^ 4 * l + 193440 * t ^ 4 + 5760 * t ^ 3 * l ^ 5 + 76800 * t ^ 3 * l ^ 4
    + 366400 * t ^ 3 * l ^ 3 + 784800 * t ^ 3 * l ^ 2 + 748960 * t ^ 3 * l + 249920 * t ^ 3
    + 2080 * t ^ 2 * l ^ 6 + 37280 * t ^ 2 * l ^ 5 + 238400 * t ^ 2 * l ^ 4 + 714400 * t ^ 2 * l ^ 3
    + 1058400 * t ^ 2 * l ^ 2 + 721920 * t ^ 2 * l + 168960 * t ^ 2 + 320 * t * l ^ 7
    + 8800 * t * l ^ 6 + 76640 * t * l ^ 5 + 309600 * t * l ^ 4 + 643680 * t * l ^ 3
    + 682560 * t * l ^ 2 + 326400 * t * l + 46080 * t + 640 * l ^ 7 + 8960 * l ^ 6 + 49920 * l ^ 5
    + 140800 * l ^ 4 + 210560 * l ^ 3 + 157440 * l ^ 2 + 46080 * l

/-- Part of the `u^5` coefficient of `rpGap5` (G₅). -/
def rpGap5C5 (t l : ℝ) : ℝ :=
  16 * t ^ 7 + 112 * t ^ 6 * l + 272 * t ^ 6 + 336 * t ^ 5 * l ^ 2 + 1632 * t ^ 5 * l + 1872 * t ^ 5
    + 560 * t ^ 4 * l ^ 3 + 4080 * t ^ 4 * l ^ 2 + 9360 * t ^ 4 * l + 6640 * t ^ 4
    + 560 * t ^ 3 * l ^ 4 + 5440 * t ^ 3 * l ^ 3 + 18720 * t ^ 3 * l ^ 2 + 26560 * t ^ 3 * l
    + 12704 * t ^ 3 + 336 * t ^ 2 * l ^ 5 + 4080 * t ^ 2 * l ^ 4 + 18720 * t ^ 2 * l ^ 3
    + 39840 * t ^ 2 * l ^ 2 + 38112 * t ^ 2 * l + 12288 * t ^ 2 + 112 * t * l ^ 6 + 1632 * t * l ^ 5
    + 9360 * t * l ^ 4 + 26560 * t * l ^ 3 + 38112 * t * l ^ 2 + 24576 * t * l + 4608 * t
    + 16 * l ^ 7 + 272 * l ^ 6 + 1872 * l ^ 5 + 6640 * l ^ 4 + 12704 * l ^ 3 + 12288 * l ^ 2
    + 4608 * l

/-- `G₅(t, l, u) = 15 D₁₀ (b₅^{RP} - b₃^{RP})` at `Δ = t + l + 1`, `u = δ²`; every coefficient is
nonnegative. -/
def rpGap5 (t l u : ℝ) : ℝ :=
  u * (rpGap5C1a t l + rpGap5C1b t l) + u ^ 2 * (rpGap5C2a t l + rpGap5C2b t l)
    + u ^ 3 * (rpGap5C3a t l + rpGap5C3b t l) + u ^ 4 * rpGap5C4 t l + u ^ 5 * rpGap5C5 t l

theorem rpGap4_nonneg {t l u : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (hu : 0 ≤ u) : 0 ≤ rpGap4 t l u := by
  simp only [rpGap4, rpGap4C0, rpGap4C1, rpGap4C2, rpGap4C3, rpGap4C4]
  positivity

theorem rpGap5_nonneg {t l u : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (hu : 0 ≤ u) : 0 ≤ rpGap5 t l u := by
  simp only [rpGap5, rpGap5C1a, rpGap5C1b, rpGap5C2a, rpGap5C2b, rpGap5C3a, rpGap5C3b, rpGap5C4,
    rpGap5C5]
  positivity

/-- `b₄^{RP} - b₂^{RP} = G₄(Δ - ℓ - 1, ℓ, δ²) / (6 D₈)` above unitarity. -/
theorem rpB4_sub_rpB2 {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB4 Δ ℓ δ - rpB2 Δ ℓ δ = rpGap4 (Δ - ℓ - 1) ℓ (δ ^ 2) / (6 * rpD8 Δ ℓ) := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have a1 : Δ - ℓ - 1 ≠ 0 := by linarith
  have a2 : Δ - ℓ ≠ 0 := by linarith
  have a3 : Δ - ℓ + 1 ≠ 0 := by linarith
  have a4 : Δ - ℓ + 2 ≠ 0 := by linarith
  have a5 : Δ + ℓ ≠ 0 := by linarith
  have a6 : Δ + ℓ + 1 ≠ 0 := by linarith
  have a7 : Δ + ℓ + 2 ≠ 0 := by linarith
  have a8 : Δ + ℓ + 3 ≠ 0 := by linarith
  have a9 : 2 * Δ - 1 ≠ 0 := by linarith
  have a10 : 2 * Δ + 1 ≠ 0 := by linarith
  have hne : 6 * rpD8 Δ ℓ ≠ 0 := by have := rpD8_pos hΔ; positivity
  have hY : (Δ + ℓ + 1) * (2 * Δ - 1) * (Δ - ℓ) ≠ 0 := by positivity
  have hQ : (Δ - ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1) ≠ 0 := by positivity
  have hS : (Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1) ≠ 0 := by positivity
  rw [eq_div_iff hne, sub_mul, rpB4, div_mul_cancel₀ _ hne, rpB2,
    casimir3d_b2_closed_form Δ ℓ a9 a6 a2, add_mul, add_mul, add_mul, one_mul,
    rp_div_mul_cof hY (w := 6 * (Δ - ℓ - 1) * (Δ - ℓ + 1) * (Δ - ℓ + 2) * (Δ + ℓ) *
      (Δ + ℓ + 2) * (Δ + ℓ + 3) * (2 * Δ + 1)) (by unfold rpD8; ring),
    rp_div_mul_cof hQ (w := 6 * (Δ - ℓ - 1) * (Δ - ℓ + 1) * (Δ - ℓ + 2) * (Δ + ℓ) *
      (Δ + ℓ + 2) * (Δ + ℓ + 3) * (2 * Δ + 1)) (by unfold rpD8; ring),
    rp_div_mul_cof hS (w := 6 * (Δ - ℓ + 1) * (Δ - ℓ + 2) * (Δ + ℓ + 2) * (Δ + ℓ + 3) *
      (2 * Δ + 1)) (by unfold rpD8; ring)]
  simp only [rpN4, rpD8, rpGap4, rpGap4C0, rpGap4C1, rpGap4C2, rpGap4C3, rpGap4C4]
  ring

/-- `b₅^{RP} - b₃^{RP} = G₅(Δ - ℓ - 1, ℓ, δ²) / (15 D₁₀)` above unitarity. -/
theorem rpB5_sub_rpB3 {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB5 Δ ℓ δ - rpB3 Δ ℓ δ = rpGap5 (Δ - ℓ - 1) ℓ (δ ^ 2) / (15 * rpD10 Δ ℓ) := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have a1 : Δ - ℓ - 1 ≠ 0 := by linarith
  have a2 : Δ - ℓ ≠ 0 := by linarith
  have a3 : Δ - ℓ + 1 ≠ 0 := by linarith
  have a4 : Δ - ℓ + 2 ≠ 0 := by linarith
  have a11 : Δ - ℓ + 3 ≠ 0 := by linarith
  have a5 : Δ + ℓ ≠ 0 := by linarith
  have a6 : Δ + ℓ + 1 ≠ 0 := by linarith
  have a7 : Δ + ℓ + 2 ≠ 0 := by linarith
  have a8 : Δ + ℓ + 3 ≠ 0 := by linarith
  have a12 : Δ + ℓ + 4 ≠ 0 := by linarith
  have a9 : 2 * Δ - 1 ≠ 0 := by linarith
  have a10 : 2 * Δ + 1 ≠ 0 := by linarith
  have hne : 15 * rpD10 Δ ℓ ≠ 0 := by have := rpD10_pos hΔ; positivity
  have h6 : 3 * rpD6 Δ ℓ ≠ 0 := by
    have p1 : 0 < Δ - ℓ - 1 := by linarith
    have p2 : 0 < Δ - ℓ := by linarith
    have p3 : 0 < Δ - ℓ + 1 := by linarith
    have p5 : 0 < Δ + ℓ := by linarith
    have p9 : 0 < 2 * Δ - 1 := by linarith
    unfold rpD6
    positivity
  rw [eq_div_iff hne, sub_mul, rpB5, div_mul_cancel₀ _ hne, rpB3,
    rp_div_mul_cof h6 (w := 5 * (Δ - ℓ + 2) * (Δ + ℓ + 3) * (2 * Δ + 1) * (Δ - ℓ + 3) *
      (Δ + ℓ + 4)) (by unfold rpD10 rpD8 rpD6; ring)]
  simp only [rpN5, rpB3Num, rpP5, rpGap5, rpGap5C1a, rpGap5C1b, rpGap5C2a, rpGap5C2b, rpGap5C3a,
    rpGap5C3b, rpGap5C4, rpGap5C5]
  ring

/-- **`c₂ ≤ c₄` for spinning odd blocks:** `b₂^{RP} ≤ b₄^{RP}` for `Δ > ℓ + 1` and every `δ`. -/
theorem rpB2_le_rpB4 {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB2 Δ ℓ δ ≤ rpB4 Δ ℓ δ := by
  have h := rpB4_sub_rpB2 hΔ δ
  have hG := rpGap4_nonneg (t := Δ - ℓ - 1) (l := (ℓ : ℝ)) (u := δ ^ 2) (by linarith)
    (Nat.cast_nonneg ℓ) (sq_nonneg δ)
  have hD := rpD8_pos hΔ
  have : 0 ≤ rpGap4 (Δ - ℓ - 1) ℓ (δ ^ 2) / (6 * rpD8 Δ ℓ) := by positivity
  linarith

/-- **`c₃ ≤ c₅` for spinning odd blocks:** `b₃^{RP} ≤ b₅^{RP}` for `Δ > ℓ + 1` and every `δ`. -/
theorem rpB3_le_rpB5 {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB3 Δ ℓ δ ≤ rpB5 Δ ℓ δ := by
  have h := rpB5_sub_rpB3 hΔ δ
  have hG := rpGap5_nonneg (t := Δ - ℓ - 1) (l := (ℓ : ℝ)) (u := δ ^ 2) (by linarith)
    (Nat.cast_nonneg ℓ) (sq_nonneg δ)
  have hD := rpD10_pos hΔ
  have : 0 ≤ rpGap5 (Δ - ℓ - 1) ℓ (δ ^ 2) / (15 * rpD10 Δ ℓ) := by positivity
  linarith

/-- The scalar gap `b₄ - b₂ = Q₄² / (6Δ(Δ + 3)(2Δ - 1)(2Δ + 1))`. -/
theorem rpB4Scalar_sub_rpB2Scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB4Scalar Δ δ - rpB2Scalar Δ δ =
      (3 * Δ ^ 2 + 12 * Δ * δ ^ 2 - 3 * Δ + 4 * δ ^ 4 - 4 * δ ^ 2) ^ 2 /
        (6 * Δ * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1)) := by
  have h0 : Δ ≠ 0 := by linarith
  have h2 : Δ + 1 ≠ 0 := by linarith
  have h4 : Δ + 3 ≠ 0 := by linarith
  have h5 : 2 * Δ - 1 ≠ 0 := by linarith
  have h6 : 2 * Δ + 1 ≠ 0 := by linarith
  have p0 : 0 < Δ := by linarith
  have p5 : 0 < 2 * Δ - 1 := by linarith
  rw [rpB4Scalar, rpB2Scalar, one_add_div, div_sub_div, div_eq_div_iff]
  · simp only [rpN4Scalar]
    ring
  all_goals positivity

/-- The scalar gap `b₅ - b₃ = δ² Q₅² / (15Δ(Δ + 1)(Δ + 4)(2Δ - 1)(2Δ + 1))`. -/
theorem rpB5Scalar_sub_rpB3Scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB5Scalar Δ δ - rpB3Scalar Δ δ =
      δ ^ 2 * (15 * Δ ^ 2 + 20 * Δ * δ ^ 2 - 5 * Δ + 4 * δ ^ 4 - 4) ^ 2 /
        (15 * Δ * (Δ + 1) * (Δ + 4) * (2 * Δ - 1) * (2 * Δ + 1)) := by
  have h0 : Δ ≠ 0 := by linarith
  have h2 : Δ + 1 ≠ 0 := by linarith
  have h3 : Δ + 2 ≠ 0 := by linarith
  have h4 : Δ + 4 ≠ 0 := by linarith
  have h5 : 2 * Δ - 1 ≠ 0 := by linarith
  have h6 : 2 * Δ + 1 ≠ 0 := by linarith
  simp only [rpB5Scalar, rpN5Scalar, rpB3Scalar]
  field_simp
  ring

/-- **`c₂ ≤ c₄` for scalar odd blocks:** `b₂^{RP} ≤ b₄^{RP}` at spin `0`, `Δ > 1/2`, every `δ`. -/
theorem rpB2Scalar_le_rpB4Scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB2Scalar Δ δ ≤ rpB4Scalar Δ δ := by
  have h := rpB4Scalar_sub_rpB2Scalar hΔ δ
  have a0 : 0 < Δ := by linarith
  have a1 : 0 < 2 * Δ - 1 := by linarith
  have : 0 ≤ (3 * Δ ^ 2 + 12 * Δ * δ ^ 2 - 3 * Δ + 4 * δ ^ 4 - 4 * δ ^ 2) ^ 2 /
      (6 * Δ * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1)) := by positivity
  linarith

/-- **`c₃ ≤ c₅` for scalar odd blocks:** `b₃^{RP} ≤ b₅^{RP}` at spin `0`, `Δ > 1/2`, every `δ`. -/
theorem rpB3Scalar_le_rpB5Scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB3Scalar Δ δ ≤ rpB5Scalar Δ δ := by
  have h := rpB5Scalar_sub_rpB3Scalar hΔ δ
  have a0 : 0 < Δ := by linarith
  have a1 : 0 < 2 * Δ - 1 := by linarith
  have : 0 ≤ δ ^ 2 * (15 * Δ ^ 2 + 20 * Δ * δ ^ 2 - 5 * Δ + 4 * δ ^ 4 - 4) ^ 2 /
      (15 * Δ * (Δ + 1) * (Δ + 4) * (2 * Δ - 1) * (2 * Δ + 1)) := by positivity
  linarith

end MixedRadialInequalities45

/-! ## C. Exact Odd Block Data to Order Five -/

section MixedExactOddBlocks5

/-- `MixedOddBlockDataExact` with the fourth and fifth radial ratios of `G^{RP}` also exact:
`rpB4Scalar`/`rpB5Scalar` at spin `0`, `rpB4`/`rpB5` at spin `ℓ ≥ 1`. -/
structure MixedOddBlockDataExact5 (ds de Δ : ℝ) (ℓ : ℕ) extends
    MixedOddBlockDataExact ds de Δ ℓ where
  /-- Exact scalar fourth coefficient. -/
  hc4_scalar : ℓ = 0 → c 4 = rpB4Scalar Δ (de - ds) * c 0
  /-- Exact spinning fourth coefficient. -/
  hc4_spin : 1 ≤ ℓ → c 4 = rpB4 Δ ℓ (de - ds) * c 0
  /-- Exact scalar fifth coefficient. -/
  hc5_scalar : ℓ = 0 → c 5 = rpB5Scalar Δ (de - ds) * c 0
  /-- Exact spinning fifth coefficient. -/
  hc5_spin : 1 ≤ ℓ → c 5 = rpB5 Δ ℓ (de - ds) * c 0

namespace MixedOddBlockDataExact5

variable {ds de Δ : ℝ} {ℓ : ℕ}

/-- **`c₂ ≤ c₄`**, from the exact second and fourth ratios. -/
theorem c2_le_c4 (B : MixedOddBlockDataExact5 ds de Δ ℓ) : B.c 2 ≤ B.c 4 := by
  have h0 := B.hc0_pos
  rcases B.hunit with ⟨hl, hΔ⟩ | ⟨hl, hΔ⟩
  · rw [B.hc2_scalar hl, B.hc4_scalar hl]
    nlinarith [rpB2Scalar_le_rpB4Scalar hΔ (de - ds)]
  · rw [B.hc2_spin hl, B.hc4_spin hl]
    nlinarith [rpB2_le_rpB4 hΔ (de - ds)]

/-- **`c₃ ≤ c₅`**, from the exact third and fifth ratios. -/
theorem c3_le_c5 (B : MixedOddBlockDataExact5 ds de Δ ℓ) : B.c 3 ≤ B.c 5 := by
  have h0 := B.hc0_pos
  rcases B.hunit with ⟨hl, hΔ⟩ | ⟨hl, hΔ⟩
  · rw [B.hc3_scalar hl, B.hc5_scalar hl]
    nlinarith [rpB3Scalar_le_rpB5Scalar hΔ (de - ds)]
  · rw [B.hc3_spin hl, B.hc5_spin hl]
    nlinarith [rpB3_le_rpB5 hΔ (de - ds)]

/-- **Pairing to order five:** `c_k ≤ c_{k+2}` for `k ≤ 3`. -/
theorem c_le_c_add_two (B : MixedOddBlockDataExact5 ds de Δ ℓ) {k : ℕ} (hk : k ≤ 3) :
    B.c k ≤ B.c (k + 2) := by
  rcases k with _ | _ | _ | _ | k
  · exact B.c0_le_c2
  · exact B.c1_le_c3
  · exact B.c2_le_c4
  · exact B.c3_le_c5
  · omega

end MixedOddBlockDataExact5

end MixedExactOddBlocks5

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
