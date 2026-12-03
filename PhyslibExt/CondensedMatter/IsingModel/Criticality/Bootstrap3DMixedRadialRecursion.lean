/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCorrelator

/-!
# Exact Low-Order Radial Recursion for Mixed (`σ × ε`) Blocks, All Spins

For a `ℤ₂`-odd operator `O ∈ σ × ε` of dimension `Δ` and spin `ℓ`, write the diagonal
reflection-positive block as `G^{RP}(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + k}` and `δ = Δ_ε - Δ_σ`. This
module gives the exact ratios `c_k / c₀` for `k = 1, 2, 3` at every spin, and proves the two
pairing inequalities that `MixedOddBlockData` (packet P9) took as numerically checked hypotheses:
`c₀ ≤ c₂` and `c₁ ≤ c₃`.

## Contents

1. **Section A (`MixedRadialCoefficients`):** closed forms
   * `rpB1_eq`: `b₁^{RP} = 2 δ² (Δ - 1) / ((Δ + ℓ)(Δ - ℓ - 1))` (the existing `rpB1`);
   * `rpB2`: `b₂^{RP} = b₂(Δ, ℓ) + 4 δ² Δ (Δ - 1) / ((Δ - ℓ)(Δ + ℓ + 1)(2Δ - 1))
     + 4 δ⁴ Δ² (Δ - 1) / ((Δ - ℓ - 1)(Δ - ℓ)(Δ + ℓ)(Δ + ℓ + 1)(2Δ - 1))`, where `b₂(Δ, ℓ)` is the
     equal-external `casimir3d_b2`;
   * `rpB3`: `b₃^{RP} = δ² N₃(Δ, ℓ, δ) / (3 D₆(Δ, ℓ))` with
     `D₆ = (Δ-ℓ-1)(Δ-ℓ)(Δ-ℓ+1)(Δ+ℓ)(Δ+ℓ+1)(Δ+ℓ+2)(2Δ-1)` and `N₃` below;
   * the scalar forms `rpB3Scalar`, and the consistency theorems `rpB2_zero_delta`
     (`δ = 0` gives `casimir3d_b2`), `rpB2_scalar` and `rpB3_scalar` (spin `0`, `Δ ≠ 1`, gives
     `rpB2Scalar`, `rpB3Scalar`).
2. **Section B (`MixedRadialInequalities`):** `one_le_rpB2` (`ℓ ≥ 1`, `Δ > ℓ + 1`),
   `rpB1_le_rpB3` (`ℓ ≥ 1`, `Δ > ℓ + 1`, every `δ`), `rpB1_le_rpB3Scalar` (`Δ > 1/2`, every `δ`;
   the gap is `2 δ² (3Δ - 2 + 2δ²)² / (3Δ(Δ + 2)(2Δ - 1))`), and the polynomial identity behind
   `rpB1_le_rpB3`: with `t = Δ - ℓ - 1`, `P₅ - 3(Δ-ℓ)(Δ-ℓ+1)(Δ+ℓ+1)(Δ+ℓ+2)(2Δ-1)` is a polynomial
   in `(t, ℓ)` with nonnegative coefficients (`rpP5_sub_eq`).
3. **Section C (`MixedExactOddBlocks`):** `MixedOddBlockDataExact`, odd block data whose first
   three radial ratios are the exact ones above, with no pairing hypothesis; `toMixedOddBlockData`
   derives `c₀ ≤ c₂` and `c₁ ≤ c₃`.
4. **Section D (`MixedExactSolution`):** `MixedCorrelator3DSolutionExact` and its forgetful map,
   and the P9 headlines restated under it: `mixedCert1_excludes_exact`,
   `mixedCert2_excludes_exact`, `MixedCorrelator3DSolutionExact.ising_combined`.

## Provenance of the closed forms

`rpB2` and `rpB3` were obtained by solving the 3D Dolan–Osborn Casimir equation for
`g^{δ/2, δ/2}` level by level in `(ρ, ρ̄)` monomials in exact rational arithmetic, multiplying by
`((1 - ρ)/(1 + ρ))^{2δ}`, and fitting. The fit matches the solver exactly at 384 random rational
points `(Δ, ℓ, δ)` with `ℓ ≤ 15`, and at `ℓ = 25, 40`; the same solver reproduces `rpB1`,
`rpB2Scalar` and `casimir3d_b2` exactly. The recursion itself is not formalised here: like
`hc1_eq` in `MixedEvenBlockData`, the exact ratios enter as block-data fields.

## Scope note

The fields of `MixedOddBlockDataExact` are exact Casimir consequences rather than numerically
observed inequalities, so the P9 exclusions restated in Section D no longer rest on the
`ℓ ≤ 24` numerical check. Reflection positivity `c_k ≥ 0` and summability remain hypotheses, as
in P9. Nothing here derives conformal invariance of the lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. Closed Forms -/

section MixedRadialCoefficients

/-- `b₁^{RP}` in factored form: `2 δ² (Δ - 1) / ((Δ + ℓ)(Δ - ℓ - 1))`. -/
theorem rpB1_eq (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (h1 : Δ + (ℓ : ℝ) ≠ 0) (h2 : Δ - (ℓ : ℝ) - 1 ≠ 0) :
    rpB1 Δ ℓ δ = 2 * δ ^ 2 * (Δ - 1) / ((Δ + ℓ) * (Δ - ℓ - 1)) := by
  have h3 : 2 * (ℓ : ℝ) + 1 ≠ 0 := by positivity
  unfold rpB1
  field_simp
  ring

/-- Exact second radial ratio `c₂ / c₀` of `G^{RP}` at spin `ℓ ≥ 1`. -/
def rpB2 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  casimir3d_b2 Δ ℓ + 4 * δ ^ 2 * Δ * (Δ - 1) / ((Δ - ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) +
    4 * δ ^ 4 * Δ ^ 2 * (Δ - 1) /
      ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1))

/-- At `δ = 0` the reflection-positive ratio is the equal-external `casimir3d_b2`. -/
theorem rpB2_zero_delta (Δ : ℝ) (ℓ : ℕ) : rpB2 Δ ℓ 0 = casimir3d_b2 Δ ℓ := by
  simp [rpB2]

/-- At spin `0` (and `Δ ≠ 1`, where the spin formula has a removable `0/0`) `rpB2` is the scalar
coefficient `rpB2Scalar`. -/
theorem rpB2_scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (hΔ1 : Δ ≠ 1) (δ : ℝ) :
    rpB2 Δ 0 δ = rpB2Scalar Δ δ := by
  rw [rpB2, casimir3d_b2_scalar_exact hΔ]
  have h0 : Δ ≠ 0 := by linarith
  have h1 : Δ - 1 ≠ 0 := sub_ne_zero.mpr hΔ1
  have h2 : Δ + 1 ≠ 0 := by linarith
  have h3 : 2 * Δ - 1 ≠ 0 := by linarith
  simp only [rpB2Scalar, Nat.cast_zero, sub_zero, add_zero]
  field_simp
  ring

/-- The spin-dependent quintic `P₅(Δ, ℓ)` of `b₃^{RP}`, with `L = ℓ(ℓ + 1)`. -/
def rpP5 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  15 * Δ ^ 5 + 27 * Δ ^ 4 + (7 - 30 * ((ℓ : ℝ) * (ℓ + 1))) * Δ ^ 3 +
    (-7 - 24 * ((ℓ : ℝ) * (ℓ + 1))) * Δ ^ 2 +
    (15 * ((ℓ : ℝ) * (ℓ + 1)) ^ 2 + 12 * ((ℓ : ℝ) * (ℓ + 1)) - 2) * Δ -
    3 * ((ℓ : ℝ) * (ℓ + 1)) * ((ℓ : ℝ) * (ℓ + 1) - 2)

/-- Numerator `N₃ = 2(Δ-1)P₅ + 8δ²Δ(Δ-1)(Δ+1)(3Δ²+Δ-2-3L) + 8δ⁴Δ(Δ-1)(Δ+1)²` of `b₃^{RP} / δ²`. -/
def rpB3Num (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  2 * (Δ - 1) * rpP5 Δ ℓ +
    8 * δ ^ 2 * Δ * (Δ - 1) * (Δ + 1) * (3 * Δ ^ 2 + Δ - 2 - 3 * ((ℓ : ℝ) * (ℓ + 1))) +
    8 * δ ^ 4 * Δ * (Δ - 1) * (Δ + 1) ^ 2

/-- Denominator `D₆ = (Δ-ℓ-1)(Δ-ℓ)(Δ-ℓ+1)(Δ+ℓ)(Δ+ℓ+1)(Δ+ℓ+2)(2Δ-1)`. -/
def rpD6 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  (Δ - ℓ - 1) * (Δ - ℓ) * (Δ - ℓ + 1) * (Δ + ℓ) * (Δ + ℓ + 1) * (Δ + ℓ + 2) * (2 * Δ - 1)

/-- Exact third radial ratio `c₃ / c₀` of `G^{RP}` at spin `ℓ ≥ 1`. -/
def rpB3 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ := δ ^ 2 * rpB3Num Δ ℓ δ / (3 * rpD6 Δ ℓ)

/-- Exact third radial ratio `c₃ / c₀` of `G^{RP}` at spin `0`. -/
def rpB3Scalar (Δ δ : ℝ) : ℝ :=
  δ ^ 2 * (2 * (15 * Δ ^ 2 - 3 * Δ - 2) + 8 * (3 * Δ - 2) * δ ^ 2 + 8 * δ ^ 4) /
    (3 * Δ * (Δ + 2) * (2 * Δ - 1))

/-- At spin `0` (and `Δ ≠ 1`) `rpB3` is `rpB3Scalar`. -/
theorem rpB3_scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (hΔ1 : Δ ≠ 1) (δ : ℝ) :
    rpB3 Δ 0 δ = rpB3Scalar Δ δ := by
  have h0 : Δ ≠ 0 := by linarith
  have h1 : Δ - 1 ≠ 0 := sub_ne_zero.mpr hΔ1
  have h2 : Δ + 1 ≠ 0 := by linarith
  have h3 : 2 * Δ - 1 ≠ 0 := by linarith
  have h4 : Δ + 2 ≠ 0 := by linarith
  simp only [rpB3, rpB3Num, rpP5, rpD6, rpB3Scalar, Nat.cast_zero, sub_zero, add_zero, zero_mul,
    mul_zero]
  field_simp
  ring

/-- At `δ = 0` there is no third-order term. -/
theorem rpB3_zero_delta (Δ : ℝ) (ℓ : ℕ) : rpB3 Δ ℓ 0 = 0 := by simp [rpB3]

end MixedRadialCoefficients

/-! ## B. The Pairing Inequalities -/

section MixedRadialInequalities

/-- `b₂^{RP}(Δ, ℓ; δ) ≥ 1` for every spinning operator above unitarity and every `δ`. -/
theorem one_le_rpB2 {Δ : ℝ} {ℓ : ℕ} (hl : 1 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    1 ≤ rpB2 Δ ℓ δ := by
  have hb := casimir3d_b2_ge_one (Δ := Δ) (ℓ := ℓ) (Or.inr ⟨hl, hΔ.le⟩)
  have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have a1 : 0 < Δ - ℓ - 1 := by linarith
  have a2 : 0 < Δ - ℓ := by linarith
  have a3 : 0 < Δ + ℓ := by linarith
  have a4 : 0 < Δ + ℓ + 1 := by linarith
  have a5 : 0 < 2 * Δ - 1 := by linarith
  have a6 : 0 < Δ - 1 := by linarith
  have a7 : 0 < Δ := by linarith
  have t1 : 0 ≤ 4 * δ ^ 2 * Δ * (Δ - 1) / ((Δ - ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) := by positivity
  have t2 : 0 ≤ 4 * δ ^ 4 * Δ ^ 2 * (Δ - 1) /
      ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) := by positivity
  unfold rpB2
  linarith

/-- With `t = Δ - ℓ - 1`, `P₅ - 3(Δ-ℓ)(Δ-ℓ+1)(Δ+ℓ+1)(Δ+ℓ+2)(2Δ-1)` has nonnegative coefficients
in `(t, ℓ)`. -/
theorem rpP5_sub_eq (Δ : ℝ) (ℓ : ℕ) :
    rpP5 Δ ℓ - 3 * (Δ - ℓ) * (Δ - ℓ + 1) * (Δ + ℓ + 1) * (Δ + ℓ + 2) * (2 * Δ - 1) =
      let t := Δ - ℓ - 1
      let l : ℝ := ℓ
      36 * l ^ 3 * t ^ 2 + 48 * l ^ 3 * t + 16 * l ^ 3 + 72 * l ^ 2 * t ^ 3 +
        192 * l ^ 2 * t ^ 2 + 144 * l ^ 2 * t + 32 * l ^ 2 + 45 * l * t ^ 4 + 186 * l * t ^ 3 +
        249 * l * t ^ 2 + 124 * l * t + 20 * l + 9 * t ^ 5 + 51 * t ^ 4 + 103 * t ^ 3 +
        89 * t ^ 2 + 32 * t + 4 := by
  simp only [rpP5]
  ring

/-- The cubic numerator dominates: `3(Δ-ℓ)(Δ-ℓ+1)(Δ+ℓ+1)(Δ+ℓ+2)(2Δ-1) ≤ P₅` above unitarity. -/
theorem rpP5_ge {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) + 1 ≤ Δ) :
    3 * (Δ - ℓ) * (Δ - ℓ + 1) * (Δ + ℓ + 1) * (Δ + ℓ + 2) * (2 * Δ - 1) ≤ rpP5 Δ ℓ := by
  have h := rpP5_sub_eq Δ ℓ
  have ht : 0 ≤ Δ - ℓ - 1 := by linarith
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have : 0 ≤ rpP5 Δ ℓ - 3 * (Δ - ℓ) * (Δ - ℓ + 1) * (Δ + ℓ + 1) * (Δ + ℓ + 2) * (2 * Δ - 1) := by
    rw [h]; positivity
  linarith

/-- **`c₁ ≤ c₃` for spinning odd blocks:** `b₁^{RP} ≤ b₃^{RP}` for `ℓ ≥ 1`, `Δ > ℓ + 1` and every
`δ`. -/
theorem rpB1_le_rpB3 {Δ : ℝ} {ℓ : ℕ} (hl : 1 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    rpB1 Δ ℓ δ ≤ rpB3 Δ ℓ δ := by
  have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have a1 : 0 < Δ - ℓ - 1 := by linarith
  have a2 : 0 < Δ - ℓ := by linarith
  have a3 : 0 < Δ - ℓ + 1 := by linarith
  have a4 : 0 < Δ + ℓ := by linarith
  have a5 : 0 < Δ + ℓ + 1 := by linarith
  have a6 : 0 < Δ + ℓ + 2 := by linarith
  have a7 : 0 < 2 * Δ - 1 := by linarith
  have a8 : 0 < Δ - 1 := by linarith
  have a9 : 0 < Δ := by linarith
  have hP := rpP5_ge (Δ := Δ) (ℓ := ℓ) hΔ.le
  have hq : 0 ≤ 3 * Δ ^ 2 + Δ - 2 - 3 * ((ℓ : ℝ) * (ℓ + 1)) := by nlinarith
  have hD : 0 < rpD6 Δ ℓ := by unfold rpD6; positivity
  -- `b₃ - b₁ = δ² · G / (3 D₆)` with `G ≥ 0`.
  have hdiff : rpB3 Δ ℓ δ - rpB1 Δ ℓ δ =
      δ ^ 2 * (2 * (Δ - 1) * (rpP5 Δ ℓ -
          3 * (Δ - ℓ) * (Δ - ℓ + 1) * (Δ + ℓ + 1) * (Δ + ℓ + 2) * (2 * Δ - 1)) +
        8 * δ ^ 2 * Δ * (Δ - 1) * (Δ + 1) * (3 * Δ ^ 2 + Δ - 2 - 3 * ((ℓ : ℝ) * (ℓ + 1))) +
        8 * δ ^ 4 * Δ * (Δ - 1) * (Δ + 1) ^ 2) / (3 * rpD6 Δ ℓ) := by
    rw [rpB1_eq Δ ℓ δ a4.ne' a1.ne']
    simp only [rpB3, rpB3Num, rpD6]
    field_simp
    ring
  have hG : 0 ≤ δ ^ 2 * (2 * (Δ - 1) * (rpP5 Δ ℓ -
          3 * (Δ - ℓ) * (Δ - ℓ + 1) * (Δ + ℓ + 1) * (Δ + ℓ + 2) * (2 * Δ - 1)) +
        8 * δ ^ 2 * Δ * (Δ - 1) * (Δ + 1) * (3 * Δ ^ 2 + Δ - 2 - 3 * ((ℓ : ℝ) * (ℓ + 1))) +
        8 * δ ^ 4 * Δ * (Δ - 1) * (Δ + 1) ^ 2) / (3 * rpD6 Δ ℓ) := by
    have e1 : 0 ≤ rpP5 Δ ℓ -
        3 * (Δ - ℓ) * (Δ - ℓ + 1) * (Δ + ℓ + 1) * (Δ + ℓ + 2) * (2 * Δ - 1) := by linarith
    positivity
  linarith

/-- The scalar gap `b₃ - b₁ = 2 δ² (3Δ - 2 + 2δ²)² / (3Δ(Δ + 2)(2Δ - 1))`. -/
theorem rpB3Scalar_sub_rpB1 {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) :
    rpB3Scalar Δ δ - rpB1 Δ 0 δ =
      2 * δ ^ 2 * (3 * Δ - 2 + 2 * δ ^ 2) ^ 2 / (3 * Δ * (Δ + 2) * (2 * Δ - 1)) := by
  have h0 : Δ ≠ 0 := by linarith
  have h3 : 2 * Δ - 1 ≠ 0 := by linarith
  have h4 : Δ + 2 ≠ 0 := by linarith
  rw [rpB1_scalar, rpB3Scalar]
  field_simp
  ring

/-- **`c₁ ≤ c₃` for scalar odd blocks:** `b₁^{RP}(Δ, 0; δ) ≤ b₃^{RP}(Δ, 0; δ)` for `Δ > 1/2` and
every `δ`. -/
theorem rpB1_le_rpB3Scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) (δ : ℝ) : rpB1 Δ 0 δ ≤ rpB3Scalar Δ δ := by
  have h := rpB3Scalar_sub_rpB1 hΔ δ
  have a0 : 0 < Δ := by linarith
  have a1 : 0 < 2 * Δ - 1 := by linarith
  have : 0 ≤ 2 * δ ^ 2 * (3 * Δ - 2 + 2 * δ ^ 2) ^ 2 / (3 * Δ * (Δ + 2) * (2 * Δ - 1)) := by
    positivity
  linarith

end MixedRadialInequalities

/-! ## C. Exact Odd Block Data -/

section MixedExactOddBlocks

/-- Unitary `ℤ₂`-odd block of `O ∈ σ × ε` with the exact radial ratios `c₁, c₂, c₃` of
`G^{RP}`: `rpB1` at every spin, `rpB2Scalar`/`rpB3Scalar` at spin `0` and `rpB2`/`rpB3` at spin
`ℓ ≥ 1`. Unlike `MixedOddBlockData`, it carries no pairing inequality. -/
structure MixedOddBlockDataExact (ds de Δ : ℝ) (ℓ : ℕ) where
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
  /-- Exact scalar second coefficient. -/
  hc2_scalar : ℓ = 0 → c 2 = rpB2Scalar Δ (de - ds) * c 0
  /-- Exact spinning second coefficient. -/
  hc2_spin : 1 ≤ ℓ → c 2 = rpB2 Δ ℓ (de - ds) * c 0
  /-- Exact scalar third coefficient. -/
  hc3_scalar : ℓ = 0 → c 3 = rpB3Scalar Δ (de - ds) * c 0
  /-- Exact spinning third coefficient. -/
  hc3_spin : 1 ≤ ℓ → c 3 = rpB3 Δ ℓ (de - ds) * c 0
  /-- Summability of the termwise crossing series. -/
  hsumm : ∀ e j, Summable (fun k : ℕ => c k * radialPow (Δ + k) 0 *
    oddTermVec ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j)

namespace MixedOddBlockDataExact

variable {ds de Δ : ℝ} {ℓ : ℕ}

/-- **`c₀ ≤ c₂`**, from the exact second ratio. -/
theorem c0_le_c2 (B : MixedOddBlockDataExact ds de Δ ℓ) : B.c 0 ≤ B.c 2 := by
  rcases B.hunit with ⟨h0, hΔ⟩ | ⟨hl, hΔ⟩
  · rw [B.hc2_scalar h0]
    nlinarith [one_le_rpB2Scalar hΔ (de - ds), B.hc0_pos]
  · rw [B.hc2_spin hl]
    nlinarith [one_le_rpB2 hl hΔ (de - ds), B.hc0_pos]

/-- **`c₁ ≤ c₃`**, from the exact first and third ratios. -/
theorem c1_le_c3 (B : MixedOddBlockDataExact ds de Δ ℓ) : B.c 1 ≤ B.c 3 := by
  rw [B.hc1_eq]
  rcases B.hunit with ⟨rfl, hΔ⟩ | ⟨hl, hΔ⟩
  · rw [B.hc3_scalar rfl]
    nlinarith [rpB1_le_rpB3Scalar hΔ (de - ds), B.hc0_pos]
  · rw [B.hc3_spin hl]
    nlinarith [rpB1_le_rpB3 hl hΔ (de - ds), B.hc0_pos]

/-- Forget to the P9 block data: the pairing fields are now theorems. -/
def toMixedOddBlockData (B : MixedOddBlockDataExact ds de Δ ℓ) : MixedOddBlockData ds de Δ ℓ where
  c := B.c
  hunit := B.hunit
  hc0_pos := B.hc0_pos
  hc_nonneg := B.hc_nonneg
  hc02 := B.c0_le_c2
  hc13 := B.c1_le_c3
  hc1_scalar := fun h => by subst h; exact B.hc1_eq
  hc2_scalar := B.hc2_scalar
  hsumm := B.hsumm

/-- The forgetful map keeps the crossing vector. -/
theorem toMixedOddBlockData_vec (B : MixedOddBlockDataExact ds de Δ ℓ) :
    B.toMixedOddBlockData.vec = fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + k) 0 *
      oddTermVec ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j := rfl

end MixedOddBlockDataExact

end MixedExactOddBlocks

/-! ## D. Mixed Crossing Solutions with Exact Odd Blocks -/

section MixedExactSolution

/-- `MixedCorrelator3DSolution` with every `ℤ₂`-odd block (continuum and isolated `σ`) given by
`MixedOddBlockDataExact`. -/
structure MixedCorrelator3DSolutionExact (ds de : ℝ) where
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
  /-- `ℤ₂`-odd dimensions, spins, exact blocks and squared OPE coefficients. -/
  ΔO : ιO → ℝ
  ℓO : ιO → ℕ
  blockO : ∀ k, MixedOddBlockDataExact ds de (ΔO k) (ℓO k)
  pO : ιO → ℝ
  hpO : ∀ k, 0 ≤ pO k
  /-- `ℤ₂`-odd scalar gap `Δ_{σ'} ≥ 3`. -/
  gapO : ∀ k, ℓO k = 0 → 3 ≤ ΔO k
  /-- Isolated `ε` and its OPE coefficients. -/
  epsBlock : MixedEvenBlockData ds de de 0
  heps_norm : epsBlock.c 0 = (4 : ℝ) ^ de
  lamSSE : ℝ
  lamEEE : ℝ
  /-- Isolated `σ` in `σ × ε`, exact block. -/
  sigBlock : MixedOddBlockDataExact ds de ds 0
  hsig_norm : sigBlock.c 0 = (4 : ℝ) ^ ds
  /-- Summability of the operator sums. -/
  hsummE : ∀ e j, Summable (fun i => (blockE i).vec (lamSS i) (lamEE i) e j)
  hsummO : ∀ e j, Summable (fun k => pO k * (blockO k).toMixedOddBlockData.vec e j)
  /-- The fifteen crossing equations. -/
  hcross : ∀ e j, mixedIdentityVec ds de e j +
      (epsBlock.vec lamSSE lamEEE e j + lamSSE ^ 2 * sigBlock.toMixedOddBlockData.vec e j) +
      ∑' i, (blockE i).vec (lamSS i) (lamEE i) e j +
      ∑' k, pO k * (blockO k).toMixedOddBlockData.vec e j = 0

/-- Forget to the P9 solution structure. -/
def MixedCorrelator3DSolutionExact.toSolution {ds de : ℝ}
    (S : MixedCorrelator3DSolutionExact ds de) : MixedCorrelator3DSolution ds de where
  ιE := S.ιE
  ιO := S.ιO
  ΔE := S.ΔE
  ℓE := S.ℓE
  blockE := S.blockE
  lamSS := S.lamSS
  lamEE := S.lamEE
  gapE := S.gapE
  ΔO := S.ΔO
  ℓO := S.ℓO
  blockO := fun k => (S.blockO k).toMixedOddBlockData
  pO := S.pO
  hpO := S.hpO
  gapO := S.gapO
  epsBlock := S.epsBlock
  heps_norm := S.heps_norm
  lamSSE := S.lamSSE
  lamEEE := S.lamEEE
  sigBlock := S.sigBlock.toMixedOddBlockData
  hsig_norm := S.hsig_norm
  hsummE := S.hsummE
  hsummO := S.hsummO
  hcross := S.hcross

/-- **P9 certificate 1 with exact odd blocks:** no solution at `(Δ_σ, Δ_ε) = (0.51815, 1)`. -/
theorem mixedCert1_excludes_exact (S : MixedCorrelator3DSolutionExact (51815 / 100000) 1) :
    False :=
  mixedCert1_excludes S.toSolution

/-- **P9 certificate 2 with exact odd blocks:** no solution at `(0.51815, 1.01815)`. -/
theorem mixedCert2_excludes_exact
    (S : MixedCorrelator3DSolutionExact (51815 / 100000) (101815 / 100000)) : False :=
  mixedCert2_excludes S.toSolution

/-- **P9 combined corollary with exact odd blocks:** `Δ_ε < 42/25`, `ν < 25/33`, `Δ_ε ≠ 1`,
`Δ_ε ≠ 1.01815`, with no pairing hypothesis on the odd blocks. -/
theorem MixedCorrelator3DSolutionExact.ising_combined {de : ℝ}
    (S : MixedCorrelator3DSolutionExact (51815 / 100000) de) :
    de < 42 / 25 ∧ 1 / (3 - de) < 25 / 33 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 :=
  S.toSolution.ising_combined

end MixedExactSolution

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
