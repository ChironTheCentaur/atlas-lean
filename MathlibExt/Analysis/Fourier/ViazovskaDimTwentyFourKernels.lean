/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ViazovskaDimEightEigenfuncs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Dimension-24 CKMRV modular-form kernels, asymptotics, and imaginary-axis positivity

This file constructs the modular and quasimodular kernels underlying the Cohn–Kumar–Miller–
Radchenko–Viazovska (Ann. of Math. 185 (2017), 1017–1033, arXiv:1603.06518) optimal Cohn–Elkies
magic function in dimension 24 (the Leech lattice `Λ₂₄`):

1. **Section 1** defines the `+1`-eigenfunction kernels `phi24`, `phiM10`, `phiM12` (weight `-8`
   depth `2` quasimodular family) and the `-1`-eigenfunction kernels `psiI24`, `psiS24`, `psiT24`
   (weight `-10` modular forms on `Γ(2)`), proves their `T` and `S` transformation laws
   (`z¹⁰ φ₂₄(-1/z) = z² φ₂₄(z) - (12i/π) z φ₋₁₀(z) - (36/π²) φ₋₁₂(z)` and
   `z¹⁰ ψ_T(-1/z) = -ψ_T`, `z¹⁰ ψ_S(-1/z) = -ψ_I`, `ψ_T - ψ_S = ψ_I`), reflection symmetry
   under `z ↦ -conj z`, and holomorphy on `ℍ`.
2. **Section 2** proves sharp uniform `q`-series asymptotics on `{Im z ≥ 1/2}` for all six
   kernels and the cancelled combination `ψ_S24 - (1/12) φ₋₁₂ + 5600 q⁻¹ = O(1)`.
3. **Section 3** proves the imaginary-axis positivity theorems required for both `g₂₄(x) ≤ 0`
   (`‖x‖ ≥ 2`) and `ĝ₂₄(ξ) ≥ 0` (for all `ξ ∈ ℝ²⁴`, including the subtracted-pole positivity on
   `[1, ∞)` that yields `ĝ₂₄(ξ) ≥ 0` on `0 < ‖ξ‖ < √2`).
-/

open Complex Real Filter Topology MeasureTheory
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup SlashInvariantForm
open MathlibExt.Analysis.Fourier.ViazovskaDimEight
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane

noncomputable section

namespace MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour

@[expose] public section

/-! ### Section 1: Dimension-24 modular kernels `φ₂₄`, `φ₋₁₀`, `φ₋₁₂` and `ψ_I`, `ψ_S`, `ψ_T` -/

/-- Quasimodular kernel `φ₂₄(z) = (49 E₄ (E₂ E₄ - E₆)² - 25 (E₂ E₆ - E₄²)²) / Δ²` of weight `-8`
and depth `2` (vanishes to order `q` at `i∞`). -/
def phi24 (z : ℍ) : ℂ :=
  (49 * E₄ z * (E2 z * E₄ z - E₆ z) ^ 2 - 25 * (E2 z * E₆ z - E₄ z ^ 2) ^ 2) /
    ModularForm.discriminant z ^ 2

/-- Depth-`1` partner `φ₋₁₀(z) = (49 E₄² (E₂ E₄ - E₆) - 25 E₆ (E₂ E₆ - E₄²)) / Δ²` of weight
`-10`, satisfying `φ₋₁₀(z) = 60480 q⁻¹ + 9434880 + O(q)`. -/
def phiM10 (z : ℍ) : ℂ :=
  (49 * E₄ z ^ 2 * (E2 z * E₄ z - E₆ z) - 25 * E₆ z * (E2 z * E₆ z - E₄ z ^ 2)) /
    ModularForm.discriminant z ^ 2

/-- Weight-`(-12)` modular form `φ₋₁₂(z) = (49 E₄³ - 25 E₆²) / Δ²`, satisfying
`φ₋₁₂(z) = 24 q⁻² + 61632 q⁻¹ + O(1)`. -/
def phiM12 (z : ℍ) : ℂ :=
  (49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) / ModularForm.discriminant z ^ 2

/-- Weight-`(-10)` `Γ(2)` kernel `ψ_I24(z) = θ₂²⁰ (2 θ₂⁸ + 7 θ₂⁴ θ₄⁴ + 7 θ₄⁸) / Δ²`
(written with `θ₂¹⁶` cancelled against `Δ² = (θ₂ θ₃ θ₄)¹⁶ / 65536`). -/
def psiI24 (z : ℍ) : ℂ :=
  65536 * theta2 z ^ 4 *
    (2 * theta2 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta4 z ^ 8) /
    (theta3 z ^ 16 * theta4 z ^ 16)

/-- Weight-`(-10)` `Γ(2)` kernel `ψ_S24(z) = θ₄²⁰ (2 θ₄⁸ + 7 θ₂⁴ θ₄⁴ + 7 θ₂⁸) / Δ²`
(written with `θ₄¹⁶` cancelled against `Δ²`). -/
def psiS24 (z : ℍ) : ℂ :=
  65536 * theta4 z ^ 4 *
    (2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta2 z ^ 8) /
    (theta2 z ^ 16 * theta3 z ^ 16)

/-- Weight-`(-10)` `Γ(2)` kernel `ψ_T24(z) = ψ_S24(z + 1) = ψ_S24(z) + ψ_I24(z)`. -/
def psiT24 (z : ℍ) : ℂ :=
  65536 * theta3 z ^ 4 *
    (2 * theta2 z ^ 8 - 3 * theta2 z ^ 4 * theta4 z ^ 4 + 2 * theta4 z ^ 8) /
    (theta2 z ^ 16 * theta4 z ^ 16)

/-- `1`-periodicity of `φ₂₄`. -/
theorem phi24_vadd_one (z : ℍ) : phi24 ((1 : ℝ) +ᵥ z) = phi24 z := by
  simp only [phi24, E2_vadd_one, E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one]

/-- `1`-periodicity of `φ₋₁₀`. -/
theorem phiM10_vadd_one (z : ℍ) : phiM10 ((1 : ℝ) +ᵥ z) = phiM10 z := by
  simp only [phiM10, E2_vadd_one, E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one]

/-- `1`-periodicity of `φ₋₁₂`. -/
theorem phiM12_vadd_one (z : ℍ) : phiM12 ((1 : ℝ) +ᵥ z) = phiM12 z := by
  simp only [phiM12, E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one]

/-- `(-1)`-periodicity of `φ₂₄`. -/
theorem phi24_vadd_neg_one (z : ℍ) : phi24 ((-1 : ℝ) +ᵥ z) = phi24 z := by
  have h := phi24_vadd_one ((-1 : ℝ) +ᵥ z)
  rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
  exact h.symm

/-- `(-1)`-periodicity of `φ₋₁₀`. -/
theorem phiM10_vadd_neg_one (z : ℍ) : phiM10 ((-1 : ℝ) +ᵥ z) = phiM10 z := by
  have h := phiM10_vadd_one ((-1 : ℝ) +ᵥ z)
  rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
  exact h.symm

/-- `(-1)`-periodicity of `φ₋₁₂`. -/
theorem phiM12_vadd_neg_one (z : ℍ) : phiM12 ((-1 : ℝ) +ᵥ z) = phiM12 z := by
  have h := phiM12_vadd_one ((-1 : ℝ) +ᵥ z)
  rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
  exact h.symm

/-- Quasimodular inversion identity for `φ₂₄`:
`z¹⁰ φ₂₄(-1/z) = z² φ₂₄(z) - (12i / π) z φ₋₁₀(z) - (36 / π²) φ₋₁₂(z)`. -/
theorem z_pow_ten_mul_phi24_S_smul (z : ℍ) :
    (z : ℂ) ^ 10 * phi24 (ModularGroup.S • z) =
      (z : ℂ) ^ 2 * phi24 z - (12 * I / π) * (z : ℂ) * phiM10 z -
        (36 / (π : ℂ) ^ 2) * phiM12 z := by
  simp only [phi24, phiM10, phiM12, E2_S_smul, E₄_S_smul, E₆_S_smul, discriminant_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hΔ : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Key second-difference cancellation identity for the dimension-24 `+1`-eigenfunction kernel:
`(z + 1)¹⁰ φ₂₄(-1/(z+1)) + (z - 1)¹⁰ φ₂₄(-1/(z-1)) - 2 z¹⁰ φ₂₄(-1/z) = 2 φ₂₄(z)`. -/
theorem phi24_S_second_diff (z : ℍ) :
    ((z : ℂ) + 1) ^ 10 * phi24 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) +
      ((z : ℂ) - 1) ^ 10 * phi24 (ModularGroup.S • ((-1 : ℝ) +ᵥ z)) -
      2 * (z : ℂ) ^ 10 * phi24 (ModularGroup.S • z) = 2 * phi24 z := by
  have h1 := z_pow_ten_mul_phi24_S_smul ((1 : ℝ) +ᵥ z)
  have h2 := z_pow_ten_mul_phi24_S_smul ((-1 : ℝ) +ᵥ z)
  have h0 := z_pow_ten_mul_phi24_S_smul z
  have hv1 : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    simp [UpperHalfPlane.coe_vadd, add_comm]
  have hv2 : (((-1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) - 1 := by
    simp [UpperHalfPlane.coe_vadd, sub_eq_add_neg, add_comm]
  rw [hv1, phi24_vadd_one, phiM10_vadd_one, phiM12_vadd_one] at h1
  rw [hv2, phi24_vadd_neg_one, phiM10_vadd_neg_one, phiM12_vadd_neg_one] at h2
  rw [h1, h2, mul_assoc (2 : ℂ), h0]
  ring

/-- Fundamental linear relation `ψ_T24(z) - ψ_S24(z) = ψ_I24(z)`. -/
theorem psiT24_sub_psiS24 (z : ℍ) : psiT24 z - psiS24 z = psiI24 z := by
  unfold psiT24 psiS24 psiI24
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  have hj := jacobi_abstruse_identity z
  have h3_20 : theta3 z ^ 20 = (theta3 z ^ 4) ^ 5 := by ring
  have h2_20 : theta2 z ^ 20 = (theta2 z ^ 4) ^ 5 := by ring
  have h4_20 : theta4 z ^ 20 = (theta4 z ^ 4) ^ 5 := by ring
  have h2_8 : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  have h4_8 : theta4 z ^ 8 = (theta4 z ^ 4) ^ 2 := by ring
  field_simp
  rw [h3_20, h2_20, h4_20, h2_8, h4_8, hj]
  ring

/-- Translation `ψ_S24(z + 1) = ψ_T24(z)`. -/
theorem psiS24_vadd_one (z : ℍ) : psiS24 ((1 : ℝ) +ᵥ z) = psiT24 z := by
  unfold psiS24 psiT24
  have h2_8 : theta2 ((1 : ℝ) +ᵥ z) ^ 8 = theta2 z ^ 8 := by
    calc theta2 ((1 : ℝ) +ᵥ z) ^ 8 = (theta2 ((1 : ℝ) +ᵥ z) ^ 4) ^ 2 := by ring
      _ = (-(theta2 z ^ 4)) ^ 2 := by rw [theta2_pow_four_vadd_one]
      _ = theta2 z ^ 8 := by ring
  have h2_16 : theta2 ((1 : ℝ) +ᵥ z) ^ 16 = theta2 z ^ 16 := by
    calc theta2 ((1 : ℝ) +ᵥ z) ^ 16 = (theta2 ((1 : ℝ) +ᵥ z) ^ 8) ^ 2 := by ring
      _ = (theta2 z ^ 8) ^ 2 := by rw [h2_8]
      _ = theta2 z ^ 16 := by ring
  rw [theta3_vadd_one, theta4_vadd_one, theta2_pow_four_vadd_one, h2_8, h2_16]
  have h3_8 : theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 := by ring
  have h2_8' : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  have h4_8 : theta4 z ^ 8 = (theta4 z ^ 4) ^ 2 := by ring
  congr 1
  rw [h3_8, h2_8', h4_8, jacobi_abstruse_identity z]
  ring

/-- Translation `ψ_T24(z + 1) = ψ_S24(z)`. -/
theorem psiT24_vadd_one (z : ℍ) : psiT24 ((1 : ℝ) +ᵥ z) = psiS24 z := by
  unfold psiT24 psiS24
  have h2_8 : theta2 ((1 : ℝ) +ᵥ z) ^ 8 = theta2 z ^ 8 := by
    calc theta2 ((1 : ℝ) +ᵥ z) ^ 8 = (theta2 ((1 : ℝ) +ᵥ z) ^ 4) ^ 2 := by ring
      _ = (-(theta2 z ^ 4)) ^ 2 := by rw [theta2_pow_four_vadd_one]
      _ = theta2 z ^ 8 := by ring
  have h2_16 : theta2 ((1 : ℝ) +ᵥ z) ^ 16 = theta2 z ^ 16 := by
    calc theta2 ((1 : ℝ) +ᵥ z) ^ 16 = (theta2 ((1 : ℝ) +ᵥ z) ^ 8) ^ 2 := by ring
      _ = (theta2 z ^ 8) ^ 2 := by rw [h2_8]
      _ = theta2 z ^ 16 := by ring
  rw [theta3_vadd_one, theta4_vadd_one, theta2_pow_four_vadd_one, h2_8, h2_16]
  have h3_8 : theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 := by ring
  have h2_8' : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  have h4_8 : theta4 z ^ 8 = (theta4 z ^ 4) ^ 2 := by ring
  congr 1
  rw [h3_8, h2_8', h4_8, jacobi_abstruse_identity z]
  ring

/-- Translation `ψ_T24(z - 1) = ψ_S24(z)`. -/
theorem psiT24_vadd_neg_one (z : ℍ) : psiT24 ((-1 : ℝ) +ᵥ z) = psiS24 z := by
  have h := psiS24_vadd_one ((-1 : ℝ) +ᵥ z)
  rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
  exact h.symm

/-- Translation `ψ_I24(z + 1) = -ψ_I24(z)`. -/
theorem psiI24_vadd_one (z : ℍ) : psiI24 ((1 : ℝ) +ᵥ z) = -psiI24 z := by
  rw [← psiT24_sub_psiS24, psiT24_vadd_one, psiS24_vadd_one, ← psiT24_sub_psiS24]
  ring

/-- Weight-`(-10)` anti-invariance `z¹⁰ ψ_T24(-1/z) = -ψ_T24(z)`. -/
theorem z_pow_ten_mul_psiT24_S_smul (z : ℍ) :
    (z : ℂ) ^ 10 * psiT24 (ModularGroup.S • z) = -psiT24 z := by
  unfold psiT24
  have h2_8 : theta2 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta4 z ^ 8 := by
    calc theta2 (ModularGroup.S • z) ^ 8 = (theta2 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta4 z ^ 4) ^ 2 := by rw [theta2_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta4 z ^ 8 := by ring
  have h4_8 : theta4 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta2 z ^ 8 := by
    calc theta4 (ModularGroup.S • z) ^ 8 = (theta4 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta2 z ^ 4) ^ 2 := by rw [theta4_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta2 z ^ 8 := by ring
  have h2_16 : theta2 (ModularGroup.S • z) ^ 16 = (z : ℂ) ^ 8 * theta4 z ^ 16 := by
    calc theta2 (ModularGroup.S • z) ^ 16 = (theta2 (ModularGroup.S • z) ^ 8) ^ 2 := by ring
      _ = ((z : ℂ) ^ 4 * theta4 z ^ 8) ^ 2 := by rw [h2_8]
      _ = (z : ℂ) ^ 8 * theta4 z ^ 16 := by ring
  have h4_16 : theta4 (ModularGroup.S • z) ^ 16 = (z : ℂ) ^ 8 * theta2 z ^ 16 := by
    calc theta4 (ModularGroup.S • z) ^ 16 = (theta4 (ModularGroup.S • z) ^ 8) ^ 2 := by ring
      _ = ((z : ℂ) ^ 4 * theta2 z ^ 8) ^ 2 := by rw [h4_8]
      _ = (z : ℂ) ^ 8 * theta2 z ^ 16 := by ring
  rw [theta3_S_smul_pow_four, theta2_S_smul_pow_four, theta4_S_smul_pow_four,
    h2_8, h4_8, h2_16, h4_16]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  field_simp
  ring

/-- Weight-`(-10)` inversion `z¹⁰ ψ_S24(-1/z) = -ψ_I24(z)`. -/
theorem z_pow_ten_mul_psiS24_S_smul (z : ℍ) :
    (z : ℂ) ^ 10 * psiS24 (ModularGroup.S • z) = -psiI24 z := by
  unfold psiS24 psiI24
  have h2_8 : theta2 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta4 z ^ 8 := by
    calc theta2 (ModularGroup.S • z) ^ 8 = (theta2 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta4 z ^ 4) ^ 2 := by rw [theta2_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta4 z ^ 8 := by ring
  have h3_8 : theta3 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta3 z ^ 8 := by
    calc theta3 (ModularGroup.S • z) ^ 8 = (theta3 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta3 z ^ 4) ^ 2 := by rw [theta3_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta3 z ^ 8 := by ring
  have h4_8 : theta4 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta2 z ^ 8 := by
    calc theta4 (ModularGroup.S • z) ^ 8 = (theta4 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta2 z ^ 4) ^ 2 := by rw [theta4_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta2 z ^ 8 := by ring
  have h2_16 : theta2 (ModularGroup.S • z) ^ 16 = (z : ℂ) ^ 8 * theta4 z ^ 16 := by
    calc theta2 (ModularGroup.S • z) ^ 16 = (theta2 (ModularGroup.S • z) ^ 8) ^ 2 := by ring
      _ = ((z : ℂ) ^ 4 * theta4 z ^ 8) ^ 2 := by rw [h2_8]
      _ = (z : ℂ) ^ 8 * theta4 z ^ 16 := by ring
  have h3_16 : theta3 (ModularGroup.S • z) ^ 16 = (z : ℂ) ^ 8 * theta3 z ^ 16 := by
    calc theta3 (ModularGroup.S • z) ^ 16 = (theta3 (ModularGroup.S • z) ^ 8) ^ 2 := by ring
      _ = ((z : ℂ) ^ 4 * theta3 z ^ 8) ^ 2 := by rw [h3_8]
      _ = (z : ℂ) ^ 8 * theta3 z ^ 16 := by ring
  rw [theta2_S_smul_pow_four, theta4_S_smul_pow_four, h2_8, h4_8, h2_16, h3_16]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  field_simp

/-- Weight-`(-10)` inversion `z¹⁰ ψ_I24(-1/z) = -ψ_S24(z)`. -/
theorem z_pow_ten_mul_psiI24_S_smul (z : ℍ) :
    (z : ℂ) ^ 10 * psiI24 (ModularGroup.S • z) = -psiS24 z := by
  rw [← psiT24_sub_psiS24, mul_sub, z_pow_ten_mul_psiT24_S_smul, z_pow_ten_mul_psiS24_S_smul,
    ← psiT24_sub_psiS24]
  ring

/-- Uncancelled numerator identity `Δ(z)² ψ_S24(z) = θ₄²⁰ (2 θ₄⁸ + 7 θ₂⁴ θ₄⁴ + 7 θ₂⁸)`. -/
theorem discriminant_sq_mul_psiS24 (z : ℍ) :
    ModularForm.discriminant z ^ 2 * psiS24 z =
      theta4 z ^ 20 * (2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta2 z ^ 8) := by
  unfold psiS24
  rw [discriminant_eq_theta]
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  field_simp
  ring

/-- Uncancelled numerator identity `Δ(z)² ψ_I24(z) = θ₂²⁰ (2 θ₂⁸ + 7 θ₂⁴ θ₄⁴ + 7 θ₄⁸)`. -/
theorem discriminant_sq_mul_psiI24 (z : ℍ) :
    ModularForm.discriminant z ^ 2 * psiI24 z =
      theta2 z ^ 20 * (2 * theta2 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta4 z ^ 8) := by
  unfold psiI24
  rw [discriminant_eq_theta]
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  field_simp
  ring

/-! #### Reflection symmetry `z ↦ -conj z` and holomorphy on `ℍ` -/

lemma phi24_negConj (z : ℍ) : phi24 (negConj z) = starRingEnd ℂ (phi24 z) := by
  simp only [phi24, E2_negConj, E₄_negConj, E₆_negConj, discriminant_negConj, map_div₀, map_sub,
    map_mul, map_pow, map_ofNat]

lemma phiM10_negConj (z : ℍ) : phiM10 (negConj z) = starRingEnd ℂ (phiM10 z) := by
  simp only [phiM10, E2_negConj, E₄_negConj, E₆_negConj, discriminant_negConj, map_div₀, map_sub,
    map_mul, map_pow, map_ofNat]

lemma phiM12_negConj (z : ℍ) : phiM12 (negConj z) = starRingEnd ℂ (phiM12 z) := by
  simp only [phiM12, E₄_negConj, E₆_negConj, discriminant_negConj, map_div₀, map_sub,
    map_mul, map_pow, map_ofNat]

lemma psiI24_negConj (z : ℍ) : psiI24 (negConj z) = starRingEnd ℂ (psiI24 z) := by
  simp only [psiI24, theta2_negConj, theta3_negConj, theta4_negConj, map_div₀, map_add,
    map_mul, map_pow, map_ofNat]

lemma psiS24_negConj (z : ℍ) : psiS24 (negConj z) = starRingEnd ℂ (psiS24 z) := by
  simp only [psiS24, theta2_negConj, theta3_negConj, theta4_negConj, map_div₀, map_add,
    map_mul, map_pow, map_ofNat]

lemma psiT24_negConj (z : ℍ) : psiT24 (negConj z) = starRingEnd ℂ (psiT24 z) := by
  simp only [psiT24, theta2_negConj, theta3_negConj, theta4_negConj, map_div₀, map_add,
    map_sub, map_mul, map_pow, map_ofNat]

private lemma theta3_mdiff : MDiff theta3 := mdifferentiable_jacobiTheta

private lemma theta4_mdiff : MDiff theta4 :=
  fun z => (differentiableAt_jacobiTheta₂_snd (1 / 2) z.2).mdifferentiableAt.comp z
    z.mdifferentiable_coe

private lemma theta2_mdiff : MDiff theta2 := by
  intro z
  have h1 : DifferentiableAt ℂ (fun w : ℂ => cexp (π * I * w / 4)) (z : ℂ) := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta₂ (w / 2) w) (z : ℂ) := by
    have hf := hasFDerivAt_jacobiTheta₂ ((z : ℂ) / 2) z.2
    have hdiv : HasFDerivAt (fun w : ℂ => w / 2)
        ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) (z : ℂ) := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_id (z : ℂ)).const_mul (2 : ℂ)⁻¹
    have hg : HasFDerivAt (fun w : ℂ => (w / 2, w))
        (((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) (z : ℂ) :=
      hdiv.prodMk (hasFDerivAt_id (z : ℂ))
    exact (HasFDerivAt.comp (f := fun w : ℂ => (w / 2, w)) (z : ℂ) hf hg).differentiableAt
  exact (h1.mul h2).mdifferentiableAt.comp z z.mdifferentiable_coe

lemma phi24_mdifferentiable : MDiff phi24 :=
  ((((mdifferentiable_const.mul E₄.holo').mul
      (((E2_mdifferentiable.mul E₄.holo').sub E₆.holo').pow 2)).sub
    (mdifferentiable_const.mul
      (((E2_mdifferentiable.mul E₆.holo').sub (E₄.holo'.pow 2)).pow 2))).div
    (CuspForm.discriminant.holo'.pow 2))
    (fun z => pow_ne_zero 2 (ModularForm.discriminant_ne_zero z))

lemma phiM10_mdifferentiable : MDiff phiM10 :=
  ((((mdifferentiable_const.mul (E₄.holo'.pow 2)).mul
      ((E2_mdifferentiable.mul E₄.holo').sub E₆.holo')).sub
    ((mdifferentiable_const.mul E₆.holo').mul
      ((E2_mdifferentiable.mul E₆.holo').sub (E₄.holo'.pow 2)))).div
    (CuspForm.discriminant.holo'.pow 2))
    (fun z => pow_ne_zero 2 (ModularForm.discriminant_ne_zero z))

lemma phiM12_mdifferentiable : MDiff phiM12 :=
  (((mdifferentiable_const.mul (E₄.holo'.pow 3)).sub
    (mdifferentiable_const.mul (E₆.holo'.pow 2))).div
    (CuspForm.discriminant.holo'.pow 2))
    (fun z => pow_ne_zero 2 (ModularForm.discriminant_ne_zero z))

lemma psiI24_mdifferentiable : MDiff psiI24 :=
  (((mdifferentiable_const.mul (theta2_mdiff.pow 4)).mul
    (((mdifferentiable_const.mul (theta2_mdiff.pow 8)).add
      ((mdifferentiable_const.mul (theta2_mdiff.pow 4)).mul (theta4_mdiff.pow 4))).add
      (mdifferentiable_const.mul (theta4_mdiff.pow 8)))).div
    ((theta3_mdiff.pow 16).mul (theta4_mdiff.pow 16)))
    (fun z => mul_ne_zero (pow_ne_zero 16 (theta3_ne_zero z))
      (pow_ne_zero 16 (theta4_ne_zero z)))

lemma psiS24_mdifferentiable : MDiff psiS24 :=
  (((mdifferentiable_const.mul (theta4_mdiff.pow 4)).mul
    (((mdifferentiable_const.mul (theta4_mdiff.pow 8)).add
      ((mdifferentiable_const.mul (theta2_mdiff.pow 4)).mul (theta4_mdiff.pow 4))).add
      (mdifferentiable_const.mul (theta2_mdiff.pow 8)))).div
    ((theta2_mdiff.pow 16).mul (theta3_mdiff.pow 16)))
    (fun z => mul_ne_zero (pow_ne_zero 16 (theta2_ne_zero z))
      (pow_ne_zero 16 (theta3_ne_zero z)))

lemma psiT24_mdifferentiable : MDiff psiT24 :=
  (((mdifferentiable_const.mul (theta3_mdiff.pow 4)).mul
    (((mdifferentiable_const.mul (theta2_mdiff.pow 8)).sub
      ((mdifferentiable_const.mul (theta2_mdiff.pow 4)).mul (theta4_mdiff.pow 4))).add
      (mdifferentiable_const.mul (theta4_mdiff.pow 8)))).div
    ((theta2_mdiff.pow 16).mul (theta4_mdiff.pow 16)))
    (fun z => mul_ne_zero (pow_ne_zero 16 (theta2_ne_zero z))
      (pow_ne_zero 16 (theta4_ne_zero z)))

/-! ### Section 2: Sharp `q`-series expansions and uniform asymptotics on `{Im z ≥ 1 / 2}` -/

private lemma exp_neg_pi_div_two_lt : Real.exp (-π / 2) < 1 / 4 := by
  have hpi : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have h1 : (4 : ℝ) < Real.exp (π / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (15707 / 10000 : ℝ)) (by norm_num) 5
    have hmono : Real.exp (15707 / 10000) ≤ Real.exp (π / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  rw [show -π / 2 = -(π / 2) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma exp_neg_pi_lt : Real.exp (-π) < 4324 / 100000 := by
  have hpi : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have h1 : (100000 / 4324 : ℝ) < Real.exp π := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (31415 / 10000 : ℝ)) (by norm_num) 11
    have hmono : Real.exp (31415 / 10000) ≤ Real.exp π := Real.exp_le_exp.mpr hpi.le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h1 ⊢
  linarith

private lemma exp_neg_ten_pi_div_eleven_lt : Real.exp (-10 * π / 11) < 576 / 10000 := by
  have hpi : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hx : (28559 / 10000 : ℝ) < 10 * π / 11 := by linarith
  have h1 : (10000 / 576 : ℝ) < Real.exp (10 * π / 11) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (28559 / 10000 : ℝ)) (by norm_num) 10
    have hmono : Real.exp (28559 / 10000) ≤ Real.exp (10 * π / 11) := Real.exp_le_exp.mpr hx.le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  rw [show -10 * π / 11 = -(10 * π / 11) by ring, Real.exp_neg,
    inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h1 ⊢
  linarith

private lemma exp_neg_eleven_pi_div_ten_lt : Real.exp (-11 * π / 10) < 316 / 10000 := by
  have hpi : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hx : (34556 / 10000 : ℝ) < 11 * π / 10 := by linarith
  have h1 : (10000 / 316 : ℝ) < Real.exp (11 * π / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (34556 / 10000 : ℝ)) (by norm_num) 11
    have hmono : Real.exp (34556 / 10000) ≤ Real.exp (11 * π / 10) := Real.exp_le_exp.mpr hx.le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  rw [show -11 * π / 10 = -(11 * π / 10) by ring, Real.exp_neg,
    inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h1 ⊢
  linarith

private lemma exp_neg_pi_mul_lt_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-π * z.im) < 1 / 4 :=
  lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_pi_div_two_lt

private lemma exp_neg_two_pi_mul_lt_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-2 * π * z.im) < 4324 / 100000 :=
  lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_pi_lt

private lemma norm_cexp_pi_I_mul (z : ℍ) :
    ‖cexp (π * I * (z : ℂ))‖ = Real.exp (-π * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have : π * I * (z : ℂ) = ((π : ℝ) : ℂ) * (I * (z : ℂ)) := by ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma norm_cexp_two_pi_I_mul (z : ℍ) :
    ‖cexp (2 * π * I * (z : ℂ))‖ = Real.exp (-2 * π * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have : 2 * π * I * (z : ℂ) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

/-! #### Sharp theta-constant approximations on `{Im z ≥ 1 / 2}` -/

private lemma norm_theta3_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta3 z - 1‖ ≤ 3 * Real.exp (-π * z.im) := by
  have h1 := norm_jacobiTheta_sub_one_le z.2
  have hlt := exp_neg_pi_mul_lt_of_half_le hz
  have hpos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have hden : 2 / (1 - Real.exp (-π * z.im)) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hden hpos.le)

private lemma norm_theta4_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta4 z - 1‖ ≤ 3 * Real.exp (-π * z.im) := by
  rw [← theta3_vadd_one]
  simpa [UpperHalfPlane.vadd_im] using
    norm_theta3_sub_one_le_of_half_le (z := (1 : ℝ) +ᵥ z) (by rw [UpperHalfPlane.vadd_im]; exact hz)

private lemma norm_theta3_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    1 / 4 ≤ ‖theta3 z‖ ∧ ‖theta3 z‖ ≤ 2 := by
  have h1 := norm_theta3_sub_one_le_of_half_le hz
  have hlt := exp_neg_pi_mul_lt_of_half_le hz
  have hle : ‖theta3 z - 1‖ ≤ 3 / 4 := by linarith
  refine ⟨?_, ?_⟩
  · have hrev := norm_sub_norm_le (1 : ℂ) (theta3 z)
    rw [norm_one, norm_sub_rev] at hrev
    linarith
  · have htri := norm_add_le (theta3 z - 1) 1
    simp only [sub_add_cancel, norm_one] at htri
    linarith

private lemma norm_theta4_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    1 / 4 ≤ ‖theta4 z‖ ∧ ‖theta4 z‖ ≤ 2 := by
  rw [← theta3_vadd_one]
  exact norm_theta3_bounds_of_half_le (z := (1 : ℝ) +ᵥ z) (by rw [UpperHalfPlane.vadd_im]; exact hz)

private lemma theta2_eq_two_mul_tsum_nat (z : ℍ) :
    theta2 z = 2 * cexp (π * I * (z : ℂ) / 4) *
      ∑' n : ℕ, cexp (π * I * (n * (n + 1) : ℂ) * (z : ℂ)) := by
  rw [theta2_eq_tsum]
  have hterm : ∀ n : ℤ,
      cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) =
        cexp (π * I * (z : ℂ) / 4) * cexp (π * I * ((n * (n + 1) : ℤ) : ℂ) * (z : ℂ)) := by
    intro n; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm, tsum_mul_left]
  rw [show (2 : ℂ) * cexp (π * I * (z : ℂ) / 4) *
      ∑' n : ℕ, cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * (z : ℂ)) =
      cexp (π * I * (z : ℂ) / 4) *
        (2 * ∑' n : ℕ, cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * (z : ℂ))) by ring]
  congr 1
  set f : ℤ → ℂ := fun n => cexp (π * I * ((n * (n + 1) : ℤ) : ℂ) * (z : ℂ))
  have hpz : 0 < π * z.im := mul_pos Real.pi_pos z.2
  have hnorm_f : ∀ n : ℕ, ‖f n‖ = Real.exp (-π * z.im * (n * (n + 1) : ℝ)) := by
    intro n
    simp only [f, Complex.norm_exp]
    congr 1
    have h1 : π * I * (((n : ℤ) * ((n : ℤ) + 1) : ℤ) : ℂ) * (z : ℂ) =
        ((π * ((n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hsumm_nat : Summable fun n : ℕ => f n := by
    have hlt1 : Real.exp (-π * z.im) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_norm_bounded (g := fun n : ℕ => Real.exp (-π * z.im) ^ n)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1) fun n => ?_
    rw [hnorm_f n, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
    nlinarith
  have hsymm : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f n := by
    intro n; simp only [f]; congr 3; push_cast; ring
  have hsumm_neg : Summable fun n : ℕ => f (-((n : ℤ) + 1)) :=
    hsumm_nat.congr fun n => (hsymm n).symm
  have hsplit := tsum_of_nat_of_neg_add_one hsumm_nat hsumm_neg
  have hneg : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f n := tsum_congr hsymm
  rw [hsplit, hneg]
  have heq : (∑' n : ℕ, f n) = ∑' n : ℕ, cexp (π * I * (n * (n + 1) : ℂ) * (z : ℂ)) := by
    refine tsum_congr fun n => ?_; simp only [f]; push_cast; rfl
  rw [heq]; ring

private lemma norm_theta2_div_sub_quad_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - (1 + cexp (2 * π * I * (z : ℂ)))‖ ≤
      2 * Real.exp (-6 * π * z.im) := by
  have hne : (2 : ℂ) * cexp (π * I * (z : ℂ) / 4) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [theta2_eq_two_mul_tsum_nat, mul_div_cancel_left₀ _ hne]
  set g : ℕ → ℂ := fun n => cexp (π * I * (n * (n + 1) : ℂ) * (z : ℂ))
  have hpz : 0 < π * z.im := mul_pos Real.pi_pos z.2
  have hnorm_g : ∀ n : ℕ, ‖g n‖ = Real.exp (-π * z.im * (n * (n + 1) : ℝ)) := by
    intro n
    simp only [g, Complex.norm_exp]
    congr 1
    have h1 : π * I * ((n : ℂ) * ((n : ℂ) + 1)) * (z : ℂ) =
        ((π * ((n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hlt1 : Real.exp (-π * z.im) < 1 / 4 := exp_neg_pi_mul_lt_of_half_le hz
  have hsumm : Summable g := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => Real.exp (-π * z.im) ^ n)
      (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)) fun n => ?_
    rw [hnorm_g n, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
    nlinarith
  have hstep1 := hsumm.tsum_eq_zero_add
  have hsumm1 : Summable (fun n : ℕ => g (n + 1)) := (summable_nat_add_iff 1).mpr hsumm
  have hstep2 := hsumm1.tsum_eq_zero_add
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = cexp (2 * π * I * (z : ℂ)) := by simp [g]; congr 1; ring
  have hsub : (∑' n : ℕ, g n) - (1 + cexp (2 * π * I * (z : ℂ))) =
      ∑' n : ℕ, g (n + 2) := by
    rw [hstep1, hstep2, hg0, zero_add, hg1]; ring
  rw [hsub]
  have hbd : ∀ n : ℕ, ‖g (n + 2)‖ ≤ Real.exp (-6 * π * z.im) * Real.exp (-π * z.im) ^ n := by
    intro n
    rw [hnorm_g (n + 2), ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpoly : (6 : ℝ) + (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) + 1) := by
      push_cast; nlinarith
    nlinarith
  have hgeom : Summable fun n : ℕ => Real.exp (-6 * π * z.im) * Real.exp (-π * z.im) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
  have hns : Summable fun n : ℕ => ‖g (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgeom
  calc ‖∑' n : ℕ, g (n + 2)‖
      ≤ ∑' n : ℕ, ‖g (n + 2)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, Real.exp (-6 * π * z.im) * Real.exp (-π * z.im) ^ n :=
        hns.tsum_le_tsum hbd hgeom
    _ = Real.exp (-6 * π * z.im) / (1 - Real.exp (-π * z.im)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]; ring
    _ ≤ 2 * Real.exp (-6 * π * z.im) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.exp_pos (-6 * π * z.im)]

private lemma norm_theta2_div_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - 1‖ ≤ 2 * Real.exp (-2 * π * z.im) := by
  have hq := norm_theta2_div_sub_quad_le_of_half_le hz
  have htri := norm_add_le
    (theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - (1 + cexp (2 * π * I * (z : ℂ))))
    (cexp (2 * π * I * (z : ℂ)))
  have heq : (theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - (1 + cexp (2 * π * I * (z : ℂ)))) +
      cexp (2 * π * I * (z : ℂ)) = theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - 1 := by ring
  rw [heq, norm_cexp_two_pi_I_mul] at htri
  have hexp : Real.exp (-6 * π * z.im) ≤ (1 / 2) * Real.exp (-2 * π * z.im) := by
    have hsplit : Real.exp (-6 * π * z.im) =
        Real.exp (-2 * π * z.im) ^ 2 * Real.exp (-2 * π * z.im) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hlt := exp_neg_two_pi_mul_lt_of_half_le hz
    have hpos := Real.exp_pos (-2 * π * z.im)
    rw [hsplit]; nlinarith
  linarith

private lemma norm_theta2_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta2 z‖ ≤ 3 * Real.exp (-π * z.im / 4) := by
  have hdiv := norm_theta2_div_sub_one_le_of_half_le hz
  have hlt := exp_neg_two_pi_mul_lt_of_half_le hz
  have htri := norm_add_le (theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - 1) 1
  simp only [sub_add_cancel, norm_one] at htri
  have hne : (2 : ℂ) * cexp (π * I * (z : ℂ) / 4) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hnorm_fac : ‖(2 : ℂ) * cexp (π * I * (z : ℂ) / 4)‖ = 2 * Real.exp (-π * z.im / 4) := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp]; congr 2
    have h1 : π * I * (z : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  rw [← mul_div_cancel₀ (theta2 z) hne, norm_mul, hnorm_fac]
  nlinarith [Real.exp_pos (-π * z.im / 4)]

private lemma norm_theta2_ge_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-π * z.im / 4) ≤ ‖theta2 z‖ := by
  have hdiv := norm_theta2_div_sub_one_le_of_half_le hz
  have hlt := exp_neg_two_pi_mul_lt_of_half_le hz
  have hrev := norm_sub_norm_le (1 : ℂ) (theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)))
  rw [norm_one, norm_sub_rev] at hrev
  have hne : (2 : ℂ) * cexp (π * I * (z : ℂ) / 4) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hnorm_fac : ‖(2 : ℂ) * cexp (π * I * (z : ℂ) / 4)‖ = 2 * Real.exp (-π * z.im / 4) := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp]; congr 2
    have h1 : π * I * (z : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  rw [← mul_div_cancel₀ (theta2 z) hne, norm_mul, hnorm_fac]
  nlinarith [Real.exp_pos (-π * z.im / 4)]

private lemma norm_discriminant_ge_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    (1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im) ≤ ‖ModularForm.discriminant z‖ := by
  rw [discriminant_eq_theta, norm_div, Complex.norm_ofNat, norm_pow, norm_mul, norm_mul]
  have h2 := norm_theta2_ge_of_half_le hz
  have h3 := (norm_theta3_bounds_of_half_le hz).1
  have h4 := (norm_theta4_bounds_of_half_le hz).1
  have hprod : (1 / 16 : ℝ) * Real.exp (-π * z.im / 4) ≤
      ‖theta2 z‖ * ‖theta3 z‖ * ‖theta4 z‖ := by
    have h1 : Real.exp (-π * z.im / 4) * (1 / 4) * (1 / 4) ≤
        ‖theta2 z‖ * ‖theta3 z‖ * ‖theta4 z‖ := by gcongr
    linarith
  have hpow : ((1 / 16 : ℝ) * Real.exp (-π * z.im / 4)) ^ 8 ≤
      (‖theta2 z‖ * ‖theta3 z‖ * ‖theta4 z‖) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hprod 8
  have hlhs : ((1 / 16 : ℝ) * Real.exp (-π * z.im / 4)) ^ 8 / 256 =
      (1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have harg : (8 : ℕ) * (-π * z.im / 4) = -2 * π * z.im := by push_cast; ring
    rw [harg]; norm_num; ring
  rw [← hlhs]
  exact div_le_div_of_nonneg_right hpow (by norm_num)

private lemma norm_theta4_sub_lin_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta4 z - (1 - 2 * cexp (π * I * (z : ℂ)))‖ ≤ 3 * Real.exp (-4 * π * z.im) := by
  rw [theta4_eq_tsum]
  set f : ℤ → ℂ := fun n => (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * (z : ℂ))
  have hpz : 0 < π * z.im := mul_pos Real.pi_pos z.2
  have hnorm_f : ∀ n : ℕ, ‖f (n : ℤ)‖ = Real.exp (-π * z.im * (n : ℝ) ^ 2) := by
    intro n
    simp only [f, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
    congr 1
    have h1 : π * I * ((n : ℤ) : ℂ) ^ 2 * (z : ℂ) =
        ((π * (n : ℝ) ^ 2 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hlt := exp_neg_pi_mul_lt_of_half_le hz
  have hsumm_nat : Summable fun n : ℕ => f (n : ℤ) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => Real.exp (-π * z.im) ^ n)
      (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)) fun n => ?_
    rw [hnorm_f n, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | k
      · simp
      · push_cast; nlinarith
    nlinarith
  have hsymm : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f ((n + 1 : ℕ) : ℤ) := by
    intro n
    simp only [f]
    have h1 : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = (-1 : ℂ) ^ ((n + 1 : ℕ) : ℤ) := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, Int.natCast_add, Int.natCast_one]
    rw [h1]
    congr 2; push_cast; ring
  have hsumm_neg : Summable fun n : ℕ => f (-((n : ℤ) + 1)) := by
    have h1 : Summable fun n : ℕ => f ((n + 1 : ℕ) : ℤ) := (summable_nat_add_iff 1).mpr hsumm_nat
    exact h1.congr fun n => (hsymm n).symm
  have hsplit := tsum_of_nat_of_neg_add_one hsumm_nat hsumm_neg
  have hstep1 := hsumm_nat.tsum_eq_zero_add
  have hsumm1 : Summable fun n : ℕ => f ((n + 1 : ℕ) : ℤ) := (summable_nat_add_iff 1).mpr hsumm_nat
  have hstep2 := hsumm1.tsum_eq_zero_add
  have hneg : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := tsum_congr hsymm
  have hf0 : f ((0 : ℕ) : ℤ) = 1 := by simp [f]
  have hf1 : f ((1 : ℕ) : ℤ) = -cexp (π * I * (z : ℂ)) := by simp [f]
  have hsub : (∑' n : ℤ, f n) - (1 - 2 * cexp (π * I * (z : ℂ))) =
      2 * ∑' n : ℕ, f ((n + 2 : ℕ) : ℤ) := by
    rw [hsplit, hneg, hstep1, hf0, hstep2, zero_add, hf1]
    have hshift : (∑' n : ℕ, f ((n + 1 + 1 : ℕ) : ℤ)) = ∑' n : ℕ, f ((n + 2 : ℕ) : ℤ) :=
      tsum_congr fun _ => rfl
    rw [hshift]; ring
  rw [hsub, norm_mul, Complex.norm_ofNat]
  have hbd : ∀ n : ℕ, ‖f ((n + 2 : ℕ) : ℤ)‖ ≤
      Real.exp (-4 * π * z.im) * Real.exp (-π * z.im) ^ n := by
    intro n
    rw [hnorm_f (n + 2), ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpoly : (4 : ℝ) + (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    nlinarith
  have hgeom : Summable fun n : ℕ => Real.exp (-4 * π * z.im) * Real.exp (-π * z.im) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
  have hns : Summable fun n : ℕ => ‖f ((n + 2 : ℕ) : ℤ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgeom
  calc 2 * ‖∑' n : ℕ, f ((n + 2 : ℕ) : ℤ)‖
      ≤ 2 * ∑' n : ℕ, ‖f ((n + 2 : ℕ) : ℤ)‖ := by gcongr; exact norm_tsum_le_tsum_norm hns
    _ ≤ 2 * ∑' n : ℕ, Real.exp (-4 * π * z.im) * Real.exp (-π * z.im) ^ n :=
        mul_le_mul_of_nonneg_left (hns.tsum_le_tsum hbd hgeom) (by norm_num)
    _ = 2 * (Real.exp (-4 * π * z.im) / (1 - Real.exp (-π * z.im))) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]; ring
    _ ≤ 3 * Real.exp (-4 * π * z.im) := by
        rw [show 2 * (Real.exp (-4 * π * z.im) / (1 - Real.exp (-π * z.im))) =
          (2 / (1 - Real.exp (-π * z.im))) * Real.exp (-4 * π * z.im) by ring]
        have hden : 2 / (1 - Real.exp (-π * z.im)) ≤ 3 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_right hden (Real.exp_pos _).le

/-! #### Sharp Eisenstein `q`-series expansions up to `q²` (`O(q³)` remainder) -/

private lemma nat_pow_two_le_9_mul_2_pow (n : ℕ) : (n + 3 : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 + 3 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    have h1 : ((k + 1 : ℕ) + 3 : ℝ) = ((k + 1 + 3 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((k : ℝ) + 3) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [h1]
    calc ((k + 1 + 3 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := hstep
      _ = 2 * ((k : ℝ) + 3) ^ 2 := by rw [h2]
      _ ≤ 2 * (9 * (2 : ℝ) ^ k) := by gcongr
      _ = 9 * (2 : ℝ) ^ (k + 1) := by ring

private lemma nat_pow_four_le_81_mul_4_pow (n : ℕ) : (n + 3 : ℝ) ^ 4 ≤ 81 * (4 : ℝ) ^ n := by
  have h := pow_le_pow_left₀ (by positivity) (nat_pow_two_le_9_mul_2_pow n) 2
  calc (n + 3 : ℝ) ^ 4 = ((n + 3 : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (9 * (2 : ℝ) ^ n) ^ 2 := h
    _ = 81 * (4 : ℝ) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num

private lemma nat_pow_six_le_729_mul_8_pow (n : ℕ) : (n + 3 : ℝ) ^ 6 ≤ 729 * (8 : ℝ) ^ n := by
  have h := pow_le_pow_left₀ (by positivity) (nat_pow_two_le_9_mul_2_pow n) 3
  calc (n + 3 : ℝ) ^ 6 = ((n + 3 : ℝ) ^ 2) ^ 3 := by ring
    _ ≤ (9 * (2 : ℝ) ^ n) ^ 3 := h
    _ = 729 * (8 : ℝ) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]; norm_num

private lemma norm_tsum_sigma_tail3_le {k : ℕ} {C r : ℝ}
    (hpow : ∀ n : ℕ, (n + 3 : ℝ) ^ (k + 1) ≤ C * r ^ n)
    (hC : 0 ≤ C) (hr : 0 ≤ r) {z : ℍ} (hsmall : r * Real.exp (-2 * π * z.im) ≤ 1 / 2) :
    ‖∑' n : ℕ, (ArithmeticFunction.sigma k (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3)‖ ≤ 2 * C * Real.exp (-6 * π * z.im) := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := norm_cexp_two_pi_I_mul z
  have hq3 : ‖q‖ ^ 3 = Real.exp (-6 * π * z.im) := by
    rw [hqn, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hle : ∀ n : ℕ,
      ‖(ArithmeticFunction.sigma k (n + 3) : ℂ) * q ^ (n + 3)‖ ≤
        C * ‖q‖ ^ 3 * (r * ‖q‖) ^ n := by
    intro n
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hsig : (ArithmeticFunction.sigma k (n + 3) : ℝ) ≤ (n + 3 : ℝ) ^ (k + 1) := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ k (n + 3)
    calc (ArithmeticFunction.sigma k (n + 3) : ℝ) * ‖q‖ ^ (n + 3)
        ≤ (C * r ^ n) * ‖q‖ ^ (n + 3) := by gcongr; exact hsig.trans (hpow n)
      _ = C * ‖q‖ ^ 3 * (r * ‖q‖) ^ n := by rw [pow_add, mul_pow]; ring
  have hrq : r * ‖q‖ ≤ 1 / 2 := by rw [hqn]; exact hsmall
  have hgeom : Summable fun n : ℕ => C * ‖q‖ ^ 3 * (r * ‖q‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hns : Summable fun n : ℕ => ‖(ArithmeticFunction.sigma k (n + 3) : ℂ) * q ^ (n + 3)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  calc ‖∑' n : ℕ, (ArithmeticFunction.sigma k (n + 3) : ℂ) * q ^ (n + 3)‖
      ≤ ∑' n : ℕ, ‖(ArithmeticFunction.sigma k (n + 3) : ℂ) * q ^ (n + 3)‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, C * ‖q‖ ^ 3 * (r * ‖q‖) ^ n := hns.tsum_le_tsum hle hgeom
    _ = C * ‖q‖ ^ 3 / (1 - r * ‖q‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]; ring
    _ ≤ 2 * C * ‖q‖ ^ 3 := by
        rw [div_le_iff₀ (by linarith)]
        have hCq : 0 ≤ C * ‖q‖ ^ 3 := by positivity
        nlinarith
    _ = 2 * C * Real.exp (-6 * π * z.im) := by rw [hq3]

private lemma E2_sub_quad_eq_tail (z : ℍ) :
    E2 z - (1 - 24 * cexp (2 * π * I * (z : ℂ)) - 72 * cexp (2 * π * I * (z : ℂ)) ^ 2) =
      -24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := by
  rw [E2_eq_tsum_cexp]
  have hS1 : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 2) (by norm_num) z)
  have hS2 : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 1 (n + 2) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr (summable_sigma_mul_cexp_pow (k := 2) (by norm_num) z)
  rw [tsum_pnat_eq_tsum_succ (f := fun n =>
    (ArithmeticFunction.sigma 1 n : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ n),
    hS1.tsum_eq_zero_add]
  have hshift : (∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1 + 1) : ℂ) *
      cexp (2 * π * I * (z : ℂ)) ^ (n + 1 + 1)) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 2) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2) := tsum_congr fun _ => rfl
  rw [hshift, hS2.tsum_eq_zero_add]
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  simp only [zero_add, hs1, hs2, Nat.cast_one, Nat.cast_ofNat, one_mul, pow_one]
  have hshift3 : (∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1 + 2) : ℂ) *
      cexp (2 * π * I * (z : ℂ)) ^ (n + 1 + 2)) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := tsum_congr fun _ => rfl
  rw [hshift3]; ring

private lemma E₄_sub_quad_eq_tail (z : ℍ) :
    E₄ z - (1 + 240 * cexp (2 * π * I * (z : ℂ)) + 2160 * cexp (2 * π * I * (z : ℂ)) ^ 2) =
      240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ z
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hcoeff : (2 * ((4 : ℕ) : ℂ) / (bernoulli 4 : ℂ)) = -240 := by
    rw [hb4]; push_cast; norm_num
  change E (by norm_num : 3 ≤ 4) z - _ = _
  rw [h, hcoeff]
  simp_rw [zpow_natCast]
  have hS1 : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 4) (by norm_num) z)
  have hS2 : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 3 (n + 2) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr (summable_sigma_mul_cexp_pow (k := 4) (by norm_num) z)
  rw [tsum_pnat_eq_tsum_succ (f := fun n =>
    (ArithmeticFunction.sigma 3 n : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ n),
    hS1.tsum_eq_zero_add]
  have hshift : (∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1 + 1) : ℂ) *
      cexp (2 * π * I * (z : ℂ)) ^ (n + 1 + 1)) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 2) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2) := tsum_congr fun _ => rfl
  rw [hshift, hS2.tsum_eq_zero_add]
  have hs1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
  simp only [zero_add, hs1, hs2, Nat.cast_one, Nat.cast_ofNat, one_mul, pow_one]
  have hshift3 : (∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1 + 2) : ℂ) *
      cexp (2 * π * I * (z : ℂ)) ^ (n + 1 + 2)) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := tsum_congr fun _ => rfl
  rw [hshift3]; ring

private lemma E₆_sub_quad_eq_tail (z : ℍ) :
    E₆ z - (1 - 504 * cexp (2 * π * I * (z : ℂ)) - 16632 * cexp (2 * π * I * (z : ℂ)) ^ 2) =
      -504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ z
  have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
  have hcoeff : (2 * ((6 : ℕ) : ℂ) / (bernoulli 6 : ℂ)) = 504 := by
    rw [hb6]; push_cast; norm_num
  change E (by norm_num : 3 ≤ 6) z - _ = _
  rw [h, hcoeff]
  simp_rw [zpow_natCast]
  have hS1 : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 6) (by norm_num) z)
  have hS2 : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 5 (n + 2) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr (summable_sigma_mul_cexp_pow (k := 6) (by norm_num) z)
  rw [tsum_pnat_eq_tsum_succ (f := fun n =>
    (ArithmeticFunction.sigma 5 n : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ n),
    hS1.tsum_eq_zero_add]
  have hshift : (∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1 + 1) : ℂ) *
      cexp (2 * π * I * (z : ℂ)) ^ (n + 1 + 1)) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 2) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2) := tsum_congr fun _ => rfl
  rw [hshift, hS2.tsum_eq_zero_add]
  have hs1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 5 2 = 33 := by decide
  simp only [zero_add, hs1, hs2, Nat.cast_one, Nat.cast_ofNat, one_mul, pow_one]
  have hshift3 : (∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1 + 2) : ℂ) *
      cexp (2 * π * I * (z : ℂ)) ^ (n + 1 + 2)) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := tsum_congr fun _ => rfl
  rw [hshift3]; ring

private lemma norm_E2_sub_quad_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖E2 z - (1 - 24 * cexp (2 * π * I * (z : ℂ)) - 72 * cexp (2 * π * I * (z : ℂ)) ^ 2)‖ ≤
      432 * Real.exp (-6 * π * z.im) := by
  rw [E2_sub_quad_eq_tail, norm_mul, norm_neg, Complex.norm_ofNat]
  have hlt := exp_neg_two_pi_mul_lt_of_half_le hz
  have ht := norm_tsum_sigma_tail3_le (k := 1) nat_pow_two_le_9_mul_2_pow
    (by norm_num) (by norm_num) (z := z) (by linarith)
  linarith

private lemma norm_E₄_sub_quad_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖E₄ z - (1 + 240 * cexp (2 * π * I * (z : ℂ)) + 2160 * cexp (2 * π * I * (z : ℂ)) ^ 2)‖ ≤
      38880 * Real.exp (-6 * π * z.im) := by
  rw [E₄_sub_quad_eq_tail, norm_mul, Complex.norm_ofNat]
  have hlt := exp_neg_two_pi_mul_lt_of_half_le hz
  have ht := norm_tsum_sigma_tail3_le (k := 3) nat_pow_four_le_81_mul_4_pow
    (by norm_num) (by norm_num) (z := z) (by linarith)
  linarith

private lemma norm_E₆_sub_quad_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖E₆ z - (1 - 504 * cexp (2 * π * I * (z : ℂ)) - 16632 * cexp (2 * π * I * (z : ℂ)) ^ 2)‖ ≤
      734832 * Real.exp (-6 * π * z.im) := by
  rw [E₆_sub_quad_eq_tail, norm_mul, norm_neg, Complex.norm_ofNat]
  have hlt := exp_neg_two_pi_mul_lt_of_half_le hz
  have ht := norm_tsum_sigma_tail3_le (k := 5) nat_pow_six_le_729_mul_8_pow
    (by norm_num) (by norm_num) (z := z) (by linarith)
  linarith

/-! #### Generic truncated power-series multiplication helpers -/

/-- Multiplying two degree-2 expansions `f = a₀ + a₁ q + a₂ q² + O(q³)` and
`g = b₀ + b₁ q + b₂ q² + O(q³)` on `‖q‖ ≤ 1` yields a degree-2 expansion with an explicit `O(q³)`
remainder bound. -/
private lemma norm_mul_quad_approx {q f g a₀ a₁ a₂ b₀ b₁ b₂ : ℂ} {Cf Cg : ℝ}
    (hq : ‖q‖ ≤ 1) (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : ‖f - (a₀ + a₁ * q + a₂ * q ^ 2)‖ ≤ Cf * ‖q‖ ^ 3)
    (hg : ‖g - (b₀ + b₁ * q + b₂ * q ^ 2)‖ ≤ Cg * ‖q‖ ^ 3) :
    ‖f * g - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * q + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * q ^ 2)‖ ≤
      (‖a₁ * b₂ + a₂ * b₁‖ + ‖a₂ * b₂‖ +
        Cf * (‖b₀‖ + ‖b₁‖ + ‖b₂‖ + Cg) + Cg * (‖a₀‖ + ‖a₁‖ + ‖a₂‖)) * ‖q‖ ^ 3 := by
  set rf := f - (a₀ + a₁ * q + a₂ * q ^ 2)
  set rg := g - (b₀ + b₁ * q + b₂ * q ^ 2)
  have hf_eq : f = a₀ + a₁ * q + a₂ * q ^ 2 + rf := by simp [rf]
  have hg_eq : g = b₀ + b₁ * q + b₂ * q ^ 2 + rg := by simp [rg]
  have hid : f * g - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * q + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * q ^ 2) =
      ((a₁ * b₂ + a₂ * b₁) + (a₂ * b₂) * q) * q ^ 3 +
        rf * (b₀ + b₁ * q + b₂ * q ^ 2 + rg) + (a₀ + a₁ * q + a₂ * q ^ 2) * rg := by
    rw [hf_eq, hg_eq]; ring
  rw [hid]
  have hqn : 0 ≤ ‖q‖ := norm_nonneg q
  have hq2 : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ hqn hq
  have hq3 : ‖q‖ ^ 3 ≤ 1 := pow_le_one₀ hqn hq
  have hp1 : ‖(a₁ * b₂ + a₂ * b₁) + (a₂ * b₂) * q‖ ≤ ‖a₁ * b₂ + a₂ * b₁‖ + ‖a₂ * b₂‖ := by
    have h := norm_add_le (a₁ * b₂ + a₂ * b₁) ((a₂ * b₂) * q)
    rw [norm_mul] at h
    have hm : ‖a₂ * b₂‖ * ‖q‖ ≤ ‖a₂ * b₂‖ := mul_le_of_le_one_right (norm_nonneg _) hq
    linarith
  have hgb : ‖b₀ + b₁ * q + b₂ * q ^ 2 + rg‖ ≤ ‖b₀‖ + ‖b₁‖ + ‖b₂‖ + Cg := by
    have h1 := norm_add_le (b₀ + b₁ * q + b₂ * q ^ 2) rg
    have h2 := norm_add_le (b₀ + b₁ * q) (b₂ * q ^ 2)
    have h3 := norm_add_le b₀ (b₁ * q)
    simp only [norm_mul, norm_pow] at h1 h2 h3
    have m1 : ‖b₁‖ * ‖q‖ ≤ ‖b₁‖ := mul_le_of_le_one_right (norm_nonneg _) hq
    have m2 : ‖b₂‖ * ‖q‖ ^ 2 ≤ ‖b₂‖ := mul_le_of_le_one_right (norm_nonneg _) hq2
    have m3 : ‖rg‖ ≤ Cg := hg.trans (mul_le_of_le_one_right hCg hq3)
    linarith
  have hab : ‖a₀ + a₁ * q + a₂ * q ^ 2‖ ≤ ‖a₀‖ + ‖a₁‖ + ‖a₂‖ := by
    have h2 := norm_add_le (a₀ + a₁ * q) (a₂ * q ^ 2)
    have h3 := norm_add_le a₀ (a₁ * q)
    simp only [norm_mul, norm_pow] at h2 h3
    have m1 : ‖a₁‖ * ‖q‖ ≤ ‖a₁‖ := mul_le_of_le_one_right (norm_nonneg _) hq
    have m2 : ‖a₂‖ * ‖q‖ ^ 2 ≤ ‖a₂‖ := mul_le_of_le_one_right (norm_nonneg _) hq2
    linarith
  have t1 := norm_add_le
    (((a₁ * b₂ + a₂ * b₁) + (a₂ * b₂) * q) * q ^ 3 + rf * (b₀ + b₁ * q + b₂ * q ^ 2 + rg))
    ((a₀ + a₁ * q + a₂ * q ^ 2) * rg)
  have t2 := norm_add_le (((a₁ * b₂ + a₂ * b₁) + (a₂ * b₂) * q) * q ^ 3)
    (rf * (b₀ + b₁ * q + b₂ * q ^ 2 + rg))
  simp only [norm_mul, norm_pow] at t1 t2
  have m1 := mul_le_mul_of_nonneg_right hp1 (pow_nonneg hqn 3)
  have m2 := mul_le_mul hf hgb (norm_nonneg _) (by positivity)
  have m3 := mul_le_mul hab hg (norm_nonneg _) (by positivity)
  linarith

/-- Multiplying two degree-3 expansions `f = a₀ + a₁ x + a₂ x² + a₃ x³ + O(x⁴)` and
`g = b₀ + b₁ x + b₂ x² + b₃ x³ + O(x⁴)` on `‖x‖ ≤ 1` yields a degree-3 expansion with an explicit
`O(x⁴)` remainder bound. -/
private lemma norm_mul_cubic_approx {x f g a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ} {Cf Cg : ℝ}
    (hx : ‖x‖ ≤ 1) (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : ‖f - (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3)‖ ≤ Cf * ‖x‖ ^ 4)
    (hg : ‖g - (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3)‖ ≤ Cg * ‖x‖ ^ 4) :
    ‖f * g - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * x + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * x ^ 2 +
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) * x ^ 3)‖ ≤
      (‖a₁ * b₃ + a₂ * b₂ + a₃ * b₁‖ + ‖a₂ * b₃ + a₃ * b₂‖ + ‖a₃ * b₃‖ +
        Cf * (‖b₀‖ + ‖b₁‖ + ‖b₂‖ + ‖b₃‖ + Cg) + Cg * (‖a₀‖ + ‖a₁‖ + ‖a₂‖ + ‖a₃‖)) *
        ‖x‖ ^ 4 := by
  set rf := f - (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3)
  set rg := g - (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3)
  have hf_eq : f = a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + rf := by simp [rf]
  have hg_eq : g = b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3 + rg := by simp [rg]
  have hid : f * g - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * x + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * x ^ 2 +
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) * x ^ 3) =
      ((a₁ * b₃ + a₂ * b₂ + a₃ * b₁) + (a₂ * b₃ + a₃ * b₂) * x + (a₃ * b₃) * x ^ 2) * x ^ 4 +
        rf * (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3 + rg) +
        (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) * rg := by
    rw [hf_eq, hg_eq]; ring
  rw [hid]
  have hxn : 0 ≤ ‖x‖ := norm_nonneg x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ hxn hx
  have hx3 : ‖x‖ ^ 3 ≤ 1 := pow_le_one₀ hxn hx
  have hx4 : ‖x‖ ^ 4 ≤ 1 := pow_le_one₀ hxn hx
  have hp1 : ‖(a₁ * b₃ + a₂ * b₂ + a₃ * b₁) + (a₂ * b₃ + a₃ * b₂) * x + (a₃ * b₃) * x ^ 2‖ ≤
      ‖a₁ * b₃ + a₂ * b₂ + a₃ * b₁‖ + ‖a₂ * b₃ + a₃ * b₂‖ + ‖a₃ * b₃‖ := by
    have h1 := norm_add_le ((a₁ * b₃ + a₂ * b₂ + a₃ * b₁) + (a₂ * b₃ + a₃ * b₂) * x)
      ((a₃ * b₃) * x ^ 2)
    have h2 := norm_add_le (a₁ * b₃ + a₂ * b₂ + a₃ * b₁) ((a₂ * b₃ + a₃ * b₂) * x)
    rw [norm_mul, norm_pow] at h1
    rw [norm_mul] at h2
    have m1 : ‖a₂ * b₃ + a₃ * b₂‖ * ‖x‖ ≤ ‖a₂ * b₃ + a₃ * b₂‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hx
    have m2 : ‖a₃ * b₃‖ * ‖x‖ ^ 2 ≤ ‖a₃ * b₃‖ := mul_le_of_le_one_right (norm_nonneg _) hx2
    linarith
  have hgb : ‖b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3 + rg‖ ≤
      ‖b₀‖ + ‖b₁‖ + ‖b₂‖ + ‖b₃‖ + Cg := by
    have h1 := norm_add_le (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3) rg
    have h2 := norm_add_le (b₀ + b₁ * x + b₂ * x ^ 2) (b₃ * x ^ 3)
    have h3 := norm_add_le (b₀ + b₁ * x) (b₂ * x ^ 2)
    have h4 := norm_add_le b₀ (b₁ * x)
    simp only [norm_mul, norm_pow] at h1 h2 h3 h4
    have m1 : ‖b₁‖ * ‖x‖ ≤ ‖b₁‖ := mul_le_of_le_one_right (norm_nonneg _) hx
    have m2 : ‖b₂‖ * ‖x‖ ^ 2 ≤ ‖b₂‖ := mul_le_of_le_one_right (norm_nonneg _) hx2
    have m3 : ‖b₃‖ * ‖x‖ ^ 3 ≤ ‖b₃‖ := mul_le_of_le_one_right (norm_nonneg _) hx3
    have m4 : ‖rg‖ ≤ Cg := hg.trans (mul_le_of_le_one_right hCg hx4)
    linarith
  have hab : ‖a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3‖ ≤ ‖a₀‖ + ‖a₁‖ + ‖a₂‖ + ‖a₃‖ := by
    have h2 := norm_add_le (a₀ + a₁ * x + a₂ * x ^ 2) (a₃ * x ^ 3)
    have h3 := norm_add_le (a₀ + a₁ * x) (a₂ * x ^ 2)
    have h4 := norm_add_le a₀ (a₁ * x)
    simp only [norm_mul, norm_pow] at h2 h3 h4
    have m1 : ‖a₁‖ * ‖x‖ ≤ ‖a₁‖ := mul_le_of_le_one_right (norm_nonneg _) hx
    have m2 : ‖a₂‖ * ‖x‖ ^ 2 ≤ ‖a₂‖ := mul_le_of_le_one_right (norm_nonneg _) hx2
    have m3 : ‖a₃‖ * ‖x‖ ^ 3 ≤ ‖a₃‖ := mul_le_of_le_one_right (norm_nonneg _) hx3
    linarith
  have t1 := norm_add_le
    (((a₁ * b₃ + a₂ * b₂ + a₃ * b₁) + (a₂ * b₃ + a₃ * b₂) * x + (a₃ * b₃) * x ^ 2) * x ^ 4 +
      rf * (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3 + rg))
    ((a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) * rg)
  have t2 := norm_add_le
    (((a₁ * b₃ + a₂ * b₂ + a₃ * b₁) + (a₂ * b₃ + a₃ * b₂) * x + (a₃ * b₃) * x ^ 2) * x ^ 4)
    (rf * (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3 + rg))
  simp only [norm_mul, norm_pow] at t1 t2
  have m1 := mul_le_mul_of_nonneg_right hp1 (pow_nonneg hxn 4)
  have m2 := mul_le_mul hf hgb (norm_nonneg _) (by positivity)
  have m3 := mul_le_mul hab hg (norm_nonneg _) (by positivity)
  linarith

private lemma exists_mul_quad_approx {f g : ℍ → ℂ} {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℂ}
    (h0 : a₀ * b₀ = c₀) (h1 : a₀ * b₁ + a₁ * b₀ = c₁)
    (h2 : a₀ * b₂ + a₁ * b₁ + a₂ * b₀ = c₂)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖f z - (a₀ + a₁ * q + a₂ * q ^ 2)‖ ≤ C * ‖q‖ ^ 3)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖g z - (b₀ + b₁ * q + b₂ * q ^ 2)‖ ≤ C * ‖q‖ ^ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖f z * g z - (c₀ + c₁ * q + c₂ * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 := by
  obtain ⟨Cf, hCf, hfb⟩ := hf
  obtain ⟨Cg, hCg, hgb⟩ := hg
  refine ⟨‖a₁ * b₂ + a₂ * b₁‖ + ‖a₂ * b₂‖ +
    Cf * (‖b₀‖ + ‖b₁‖ + ‖b₂‖ + Cg) + Cg * (‖a₀‖ + ‖a₁‖ + ‖a₂‖), by positivity, fun z hz => ?_⟩
  have hq : ‖cexp (2 * π * I * (z : ℂ))‖ ≤ 1 := by
    rw [norm_cexp_two_pi_I_mul]; linarith [exp_neg_two_pi_mul_lt_of_half_le hz]
  simpa [h0, h1, h2] using norm_mul_quad_approx hq hCf hCg (hfb z hz) (hgb z hz)

private lemma exists_mul_cubic_approx {f g : ℍ → ℂ}
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℂ}
    (h0 : a₀ * b₀ = c₀) (h1 : a₀ * b₁ + a₁ * b₀ = c₁)
    (h2 : a₀ * b₂ + a₁ * b₁ + a₂ * b₀ = c₂)
    (h3 : a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀ = c₃)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let x := cexp (π * I * (z : ℂ))
      ‖f z - (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3)‖ ≤ C * ‖x‖ ^ 4)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let x := cexp (π * I * (z : ℂ))
      ‖g z - (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3)‖ ≤ C * ‖x‖ ^ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let x := cexp (π * I * (z : ℂ))
      ‖f z * g z - (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
  obtain ⟨Cf, hCf, hfb⟩ := hf
  obtain ⟨Cg, hCg, hgb⟩ := hg
  refine ⟨‖a₁ * b₃ + a₂ * b₂ + a₃ * b₁‖ + ‖a₂ * b₃ + a₃ * b₂‖ + ‖a₃ * b₃‖ +
    Cf * (‖b₀‖ + ‖b₁‖ + ‖b₂‖ + ‖b₃‖ + Cg) + Cg * (‖a₀‖ + ‖a₁‖ + ‖a₂‖ + ‖a₃‖),
    by positivity, fun z hz => ?_⟩
  have hx : ‖cexp (π * I * (z : ℂ))‖ ≤ 1 := by
    rw [norm_cexp_pi_I_mul]; linarith [exp_neg_pi_mul_lt_of_half_le hz]
  simpa [h0, h1, h2, h3] using norm_mul_cubic_approx hx hCf hCg (hfb z hz) (hgb z hz)

/-! #### Uniform asymptotic bounds for all six dimension-24 kernels on `{Im z ≥ 1 / 2}` -/

private lemma exists_E4_E6_Delta_quad_bounds_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖E₄ z ^ 2 - (1 + 480 * q + 61920 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 ∧
      ‖E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 ∧
      ‖E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 ∧
      ‖E2 z * E₄ z - E₆ z - (0 + 720 * q + 12960 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 ∧
      ‖E2 z * E₆ z - E₄ z ^ 2 - (0 + (-1008) * q + (-66528) * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 ∧
      ‖ModularForm.discriminant z - (0 + 1 * q + (-24) * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 := by
  have hq3_eq : ∀ z : ℍ, Real.exp (-6 * π * z.im) = ‖cexp (2 * π * I * (z : ℂ))‖ ^ 3 := fun z => by
    rw [norm_cexp_two_pi_I_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖E2 z - (1 + (-24) * q + (-72) * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨432, by norm_num, fun z hz => by
      have h := norm_E2_sub_quad_le_of_half_le hz; rw [hq3_eq] at h; convert h using 2; ring⟩
  have hE4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖E₄ z - (1 + 240 * q + 2160 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨38880, by norm_num, fun z hz => by
      have h := norm_E₄_sub_quad_le_of_half_le hz; rw [hq3_eq] at h; exact h⟩
  have hE6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖E₆ z - (1 + (-504) * q + (-16632) * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨734832, by norm_num, fun z hz => by
      have h := norm_E₆_sub_quad_le_of_half_le hz; rw [hq3_eq] at h; convert h using 2; ring⟩
  have hE4_2 := exists_mul_quad_approx (c₀ := 1) (c₁ := 480) (c₂ := 61920)
    (by norm_num) (by norm_num) (by norm_num) hE4 hE4
  have hE4_3 := exists_mul_quad_approx (c₀ := 1) (c₁ := 720) (c₂ := 179280)
    (by norm_num) (by norm_num) (by norm_num) hE4_2 hE4
  have hE6_2 := exists_mul_quad_approx (c₀ := 1) (c₁ := -1008) (c₂ := 220752)
    (by norm_num) (by norm_num) (by norm_num) hE6 hE6
  have hE2E4 := exists_mul_quad_approx (c₀ := 1) (c₁ := 216) (c₂ := -3672)
    (by norm_num) (by norm_num) (by norm_num) hE2 hE4
  have hE2E6 := exists_mul_quad_approx (c₀ := 1) (c₁ := -528) (c₂ := -4608)
    (by norm_num) (by norm_num) (by norm_num) hE2 hE6
  obtain ⟨C42, hC42, hb42⟩ := hE4_2
  obtain ⟨C43, hC43, hb43⟩ := hE4_3
  obtain ⟨C62, hC62, hb62⟩ := hE6_2
  obtain ⟨C24, hC24, hb24⟩ := hE2E4
  obtain ⟨C26, hC26, hb26⟩ := hE2E6
  set C : ℝ := C42 + C43 + C62 + C24 + C26 + 734832 + 1
  refine ⟨C, by positivity, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have hq3n : 0 ≤ ‖q‖ ^ 3 := pow_nonneg (norm_nonneg q) 3
  have b42 : ‖E₄ z ^ 2 - (1 + 480 * q + 61920 * q ^ 2)‖ ≤ C42 * ‖q‖ ^ 3 := by
    simpa [sq] using hb42 z hz
  have b43 : ‖E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2)‖ ≤ C43 * ‖q‖ ^ 3 := by
    have h := hb43 z hz; convert h using 2; ring
  have b62 : ‖E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2)‖ ≤ C62 * ‖q‖ ^ 3 := by
    have h := hb62 z hz; convert h using 2; ring
  have b6 : ‖E₆ z - (1 + (-504) * q + (-16632) * q ^ 2)‖ ≤ 734832 * ‖q‖ ^ 3 := by
    have h := norm_E₆_sub_quad_le_of_half_le hz; rw [hq3_eq] at h; convert h using 2; ring
  have bA : ‖E2 z * E₄ z - E₆ z - (0 + 720 * q + 12960 * q ^ 2)‖ ≤ (C24 + 734832) * ‖q‖ ^ 3 := by
    have heq : E2 z * E₄ z - E₆ z - (0 + 720 * q + 12960 * q ^ 2) =
        (E2 z * E₄ z - (1 + 216 * q + (-3672) * q ^ 2)) -
        (E₆ z - (1 + (-504) * q + (-16632) * q ^ 2)) := by ring
    rw [heq]
    have h24 := hb24 z hz
    have ht := norm_sub_le (E2 z * E₄ z - (1 + 216 * q + (-3672) * q ^ 2))
      (E₆ z - (1 + (-504) * q + (-16632) * q ^ 2))
    linarith
  have bB : ‖E2 z * E₆ z - E₄ z ^ 2 - (0 + (-1008) * q + (-66528) * q ^ 2)‖ ≤
      (C26 + C42) * ‖q‖ ^ 3 := by
    have heq : E2 z * E₆ z - E₄ z ^ 2 - (0 + (-1008) * q + (-66528) * q ^ 2) =
        (E2 z * E₆ z - (1 + (-528) * q + (-4608) * q ^ 2)) -
        (E₄ z ^ 2 - (1 + 480 * q + 61920 * q ^ 2)) := by ring
    rw [heq]
    have h26 := hb26 z hz
    have ht := norm_sub_le (E2 z * E₆ z - (1 + (-528) * q + (-4608) * q ^ 2))
      (E₄ z ^ 2 - (1 + 480 * q + 61920 * q ^ 2))
    linarith
  have bΔ : ‖ModularForm.discriminant z - (0 + 1 * q + (-24) * q ^ 2)‖ ≤
      (C43 + C62) * ‖q‖ ^ 3 := by
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    have heq : (E₄ z ^ 3 - E₆ z ^ 2) / 1728 - (0 + 1 * q + (-24) * q ^ 2) =
        ((E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2)) -
          (E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2))) / 1728 := by ring
    rw [heq, norm_div, Complex.norm_ofNat]
    have ht := norm_sub_le (E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2))
      (E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2))
    have hnum : ‖(E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2)) -
        (E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2))‖ ≤ (C43 + C62) * ‖q‖ ^ 3 := by linarith
    calc _ ≤ (C43 + C62) * ‖q‖ ^ 3 / 1728 := by gcongr
      _ ≤ (C43 + C62) * ‖q‖ ^ 3 := by
          have : 0 ≤ (C43 + C62) * ‖q‖ ^ 3 := by positivity
          linarith
  refine ⟨b42.trans (mul_le_mul_of_nonneg_right (by linarith) hq3n),
    b43.trans (mul_le_mul_of_nonneg_right (by linarith) hq3n),
    b62.trans (mul_le_mul_of_nonneg_right (by linarith) hq3n),
    bA.trans (mul_le_mul_of_nonneg_right (by linarith) hq3n),
    bB.trans (mul_le_mul_of_nonneg_right (by linarith) hq3n),
    bΔ.trans (mul_le_mul_of_nonneg_right (by linarith) hq3n)⟩

/-- Uniform exponential decay of `φ₂₄(z)` on `{Im z ≥ 1 / 2}`: `‖φ₂₄(z)‖ ≤ C exp(-2π Im z)`. -/
theorem exists_bound_phi24_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖phi24 z‖ ≤ C * Real.exp (-2 * π * z.im) := by
  obtain ⟨C₀, hC₀, hbase⟩ := exists_E4_E6_Delta_quad_bounds_of_half_le
  have hq3_eq : ∀ z : ℍ, Real.exp (-6 * π * z.im) = ‖cexp (2 * π * I * (z : ℂ))‖ ^ 3 := fun z => by
    rw [norm_cexp_two_pi_I_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖E₄ z - (1 + 240 * q + 2160 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨38880, by norm_num, fun z hz => by
      have h := norm_E₄_sub_quad_le_of_half_le hz; rw [hq3_eq] at h; exact h⟩
  have hA : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖(E2 z * E₄ z - E₆ z) - (0 + 720 * q + 12960 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨C₀, hC₀.le, fun z hz => (hbase z hz).2.2.2.1⟩
  have hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖(E2 z * E₆ z - E₄ z ^ 2) - (0 + (-1008) * q + (-66528) * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨C₀, hC₀.le, fun z hz => (hbase z hz).2.2.2.2.1⟩
  have hA2 := exists_mul_quad_approx (c₀ := 0) (c₁ := 0) (c₂ := 518400)
    (by norm_num) (by norm_num) (by norm_num) hA hA
  have hE4A2 := exists_mul_quad_approx (c₀ := 0) (c₁ := 0) (c₂ := 518400)
    (by norm_num) (by norm_num) (by norm_num) hE4 hA2
  have hB2 := exists_mul_quad_approx (c₀ := 0) (c₁ := 0) (c₂ := 1016064)
    (by norm_num) (by norm_num) (by norm_num) hB hB
  obtain ⟨CE4A2, hCE4A2, hbE4A2⟩ := hE4A2
  obtain ⟨CB2, hCB2, hbB2⟩ := hB2
  refine ⟨(2 : ℝ) ^ 80 * (49 * CE4A2 + 25 * CB2 + 1), by positivity, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := norm_cexp_two_pi_I_mul z
  have hq_pos : 0 < ‖q‖ := by rw [hqn]; exact Real.exp_pos _
  have bE4A2 : ‖E₄ z * (E2 z * E₄ z - E₆ z) ^ 2 - (0 + 0 * q + 518400 * q ^ 2)‖ ≤
      CE4A2 * ‖q‖ ^ 3 := by simpa [sq] using hbE4A2 z hz
  have bB2 : ‖(E2 z * E₆ z - E₄ z ^ 2) ^ 2 - (0 + 0 * q + 1016064 * q ^ 2)‖ ≤
      CB2 * ‖q‖ ^ 3 := by simpa [sq] using hbB2 z hz
  have hP16 : ‖49 * E₄ z * (E2 z * E₄ z - E₆ z) ^ 2 - 25 * (E2 z * E₆ z - E₄ z ^ 2) ^ 2‖ ≤
      (49 * CE4A2 + 25 * CB2) * ‖q‖ ^ 3 := by
    have heq : 49 * E₄ z * (E2 z * E₄ z - E₆ z) ^ 2 - 25 * (E2 z * E₆ z - E₄ z ^ 2) ^ 2 =
        49 * (E₄ z * (E2 z * E₄ z - E₆ z) ^ 2 - (0 + 0 * q + 518400 * q ^ 2)) -
          25 * ((E2 z * E₆ z - E₄ z ^ 2) ^ 2 - (0 + 0 * q + 1016064 * q ^ 2)) := by ring
    rw [heq]
    have htri := norm_sub_le
      (49 * (E₄ z * (E2 z * E₄ z - E₆ z) ^ 2 - (0 + 0 * q + 518400 * q ^ 2)))
      (25 * ((E2 z * E₆ z - E₄ z ^ 2) ^ 2 - (0 + 0 * q + 1016064 * q ^ 2)))
    simp only [norm_mul, Complex.norm_ofNat] at htri
    linarith
  have hΔ2 : (1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2 ≤ ‖ModularForm.discriminant z ^ 2‖ := by
    rw [norm_pow]
    have hΔ := norm_discriminant_ge_of_half_le hz
    rw [← hqn] at hΔ
    have hp := pow_le_pow_left₀ (by positivity) hΔ 2
    have heq : ((1 / (2 : ℝ) ^ 40) * ‖q‖) ^ 2 = (1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2 := by
      rw [mul_pow]; norm_num
    linarith
  unfold phi24
  rw [norm_div]
  calc ‖49 * E₄ z * (E2 z * E₄ z - E₆ z) ^ 2 - 25 * (E2 z * E₆ z - E₄ z ^ 2) ^ 2‖ /
          ‖ModularForm.discriminant z ^ 2‖
      ≤ ((49 * CE4A2 + 25 * CB2) * ‖q‖ ^ 3) / ((1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2) := by gcongr
    _ = (2 : ℝ) ^ 80 * (49 * CE4A2 + 25 * CB2) * ‖q‖ := by field_simp
    _ ≤ (2 : ℝ) ^ 80 * (49 * CE4A2 + 25 * CB2 + 1) * Real.exp (-2 * π * z.im) := by
        rw [hqn]; nlinarith [Real.exp_pos (-2 * π * z.im)]

/-- Uniform exponential decay of `φ₋₁₀(z) - 60480 q⁻¹ - 9434880` on `{Im z ≥ 1 / 2}`. -/
theorem exists_bound_phiM10_sub_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      ‖phiM10 z - 60480 * cexp (-2 * π * I * (z : ℂ)) - 9434880‖ ≤
        C * Real.exp (-2 * π * z.im) := by
  obtain ⟨C₀, hC₀, hbase⟩ := exists_E4_E6_Delta_quad_bounds_of_half_le
  have hq3_eq : ∀ z : ℍ, Real.exp (-6 * π * z.im) = ‖cexp (2 * π * I * (z : ℂ))‖ ^ 3 := fun z => by
    rw [norm_cexp_two_pi_I_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖E₆ z - (1 + (-504) * q + (-16632) * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨734832, by norm_num, fun z hz => by
      have h := norm_E₆_sub_quad_le_of_half_le hz; rw [hq3_eq] at h; convert h using 2; ring⟩
  have hE4_2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖E₄ z ^ 2 - (1 + 480 * q + 61920 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨C₀, hC₀.le, fun z hz => (hbase z hz).1⟩
  have hA : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖(E2 z * E₄ z - E₆ z) - (0 + 720 * q + 12960 * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨C₀, hC₀.le, fun z hz => (hbase z hz).2.2.2.1⟩
  have hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖(E2 z * E₆ z - E₄ z ^ 2) - (0 + (-1008) * q + (-66528) * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨C₀, hC₀.le, fun z hz => (hbase z hz).2.2.2.2.1⟩
  have hΔ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := cexp (2 * π * I * (z : ℂ))
      ‖ModularForm.discriminant z - (0 + 1 * q + (-24) * q ^ 2)‖ ≤ C * ‖q‖ ^ 3 :=
    ⟨C₀, hC₀.le, fun z hz => (hbase z hz).2.2.2.2.2⟩
  obtain ⟨CP1a, hCP1a, hbP1a⟩ := exists_mul_quad_approx (c₀ := 0) (c₁ := 720) (c₂ := 358560)
    (by norm_num) (by norm_num) (by norm_num) hE4_2 hA
  obtain ⟨CP1b, hCP1b, hbP1b⟩ := exists_mul_quad_approx (c₀ := 0) (c₁ := -1008) (c₂ := 441504)
    (by norm_num) (by norm_num) (by norm_num) hE6 hB
  obtain ⟨CD2, hCD2, hbD2⟩ := exists_mul_quad_approx (c₀ := 0) (c₁ := 0) (c₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) hΔ hΔ
  set CDq : ℝ := 576 + 2 * 25 * C₀ + C₀ ^ 2
  set Cnum : ℝ := 49 * CP1a + 25 * CP1b + 60480 * CDq + 9434880 * CD2
  refine ⟨(2 : ℝ) ^ 80 * (Cnum + 1), by positivity, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hq_inv : cexp (-2 * π * I * (z : ℂ)) = q⁻¹ := by
    simp only [q, ← Complex.exp_neg]; congr 1; ring
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := norm_cexp_two_pi_I_mul z
  have hq_le : ‖q‖ ≤ 1 := by rw [hqn]; linarith [exp_neg_two_pi_mul_lt_of_half_le hz]
  have hq_pos : 0 < ‖q‖ := by rw [hqn]; exact Real.exp_pos _
  have hP1a : ‖E₄ z ^ 2 * (E2 z * E₄ z - E₆ z) - (0 + 720 * q + 358560 * q ^ 2)‖ ≤
      CP1a * ‖q‖ ^ 3 := hbP1a z hz
  have hP1b : ‖E₆ z * (E2 z * E₆ z - E₄ z ^ 2) - (0 + (-1008) * q + 441504 * q ^ 2)‖ ≤
      CP1b * ‖q‖ ^ 3 := hbP1b z hz
  have hD2 : ‖ModularForm.discriminant z ^ 2 - (0 + 0 * q + 1 * q ^ 2)‖ ≤ CD2 * ‖q‖ ^ 3 := by
    simpa [sq] using hbD2 z hz
  have hΔz := (hbase z hz).2.2.2.2.2
  have hDq : ‖q⁻¹ * ModularForm.discriminant z ^ 2 - (q - 48 * q ^ 2)‖ ≤ CDq * ‖q‖ ^ 3 := by
    set R := (ModularForm.discriminant z - (q - 24 * q ^ 2)) / q
    have hR : ‖R‖ ≤ C₀ * ‖q‖ ^ 2 := by
      rw [norm_div]
      have hΔ' : ‖ModularForm.discriminant z - (q - 24 * q ^ 2)‖ ≤ C₀ * ‖q‖ ^ 3 := by
        convert hΔz using 2; ring
      rw [div_le_iff₀ hq_pos]; calc _ ≤ C₀ * ‖q‖ ^ 3 := hΔ'
        _ = C₀ * ‖q‖ ^ 2 * ‖q‖ := by ring
    have hΔR : ModularForm.discriminant z = q * (1 - 24 * q + R) := by
      simp only [R]; field_simp; ring
    have hid : q⁻¹ * ModularForm.discriminant z ^ 2 - (q - 48 * q ^ 2) =
        q * (576 * q ^ 2 + 2 * (1 - 24 * q) * R + R ^ 2) := by
      rw [hΔR]; field_simp; ring
    rw [hid, norm_mul]
    have h124 : ‖(1 : ℂ) - 24 * q‖ ≤ 25 := by
      have ht := norm_sub_le (1 : ℂ) (24 * q)
      rw [norm_one, norm_mul, Complex.norm_ofNat] at ht; linarith
    have hq2_le1 : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ hq_pos.le hq_le
    have hR2 : ‖R‖ ^ 2 ≤ C₀ ^ 2 * ‖q‖ ^ 2 := by
      calc ‖R‖ ^ 2 ≤ (C₀ * ‖q‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
        _ = C₀ ^ 2 * ‖q‖ ^ 2 * ‖q‖ ^ 2 := by ring
        _ ≤ C₀ ^ 2 * ‖q‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hq2_le1 (by positivity)
        _ = C₀ ^ 2 * ‖q‖ ^ 2 := mul_one _
    have htri1 := norm_add_le (576 * q ^ 2 + 2 * (1 - 24 * q) * R) (R ^ 2)
    have htri2 := norm_add_le (576 * q ^ 2) (2 * (1 - 24 * q) * R)
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at htri1 htri2
    have hm2 : 2 * ‖(1 : ℂ) - 24 * q‖ * ‖R‖ ≤ 2 * 25 * C₀ * ‖q‖ ^ 2 := by
      have := mul_le_mul h124 hR (norm_nonneg _) (by norm_num); linarith
    have htot : ‖576 * q ^ 2 + 2 * (1 - 24 * q) * R + R ^ 2‖ ≤ CDq * ‖q‖ ^ 2 := by
      simp only [CDq]; linarith
    calc ‖q‖ * ‖576 * q ^ 2 + 2 * (1 - 24 * q) * R + R ^ 2‖
        ≤ ‖q‖ * (CDq * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left htot hq_pos.le
      _ = CDq * ‖q‖ ^ 3 := by ring
  have hΔ_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hnum : ‖ModularForm.discriminant z ^ 2 *
      (phiM10 z - 60480 * q⁻¹ - 9434880)‖ ≤ Cnum * ‖q‖ ^ 3 := by
    have hmul_eq : ModularForm.discriminant z ^ 2 * (phiM10 z - 60480 * q⁻¹ - 9434880) =
        49 * (E₄ z ^ 2 * (E2 z * E₄ z - E₆ z) - (0 + 720 * q + 358560 * q ^ 2)) -
        25 * (E₆ z * (E2 z * E₆ z - E₄ z ^ 2) - (0 + (-1008) * q + 441504 * q ^ 2)) -
        60480 * (q⁻¹ * ModularForm.discriminant z ^ 2 - (q - 48 * q ^ 2)) -
        9434880 * (ModularForm.discriminant z ^ 2 - (0 + 0 * q + 1 * q ^ 2)) := by
      unfold phiM10; field_simp; ring
    rw [hmul_eq]
    have t1 := norm_sub_le
      (49 * (E₄ z ^ 2 * (E2 z * E₄ z - E₆ z) - (0 + 720 * q + 358560 * q ^ 2)) -
        25 * (E₆ z * (E2 z * E₆ z - E₄ z ^ 2) - (0 + (-1008) * q + 441504 * q ^ 2)) -
        60480 * (q⁻¹ * ModularForm.discriminant z ^ 2 - (q - 48 * q ^ 2)))
      (9434880 * (ModularForm.discriminant z ^ 2 - (0 + 0 * q + 1 * q ^ 2)))
    have t2 := norm_sub_le
      (49 * (E₄ z ^ 2 * (E2 z * E₄ z - E₆ z) - (0 + 720 * q + 358560 * q ^ 2)) -
        25 * (E₆ z * (E2 z * E₆ z - E₄ z ^ 2) - (0 + (-1008) * q + 441504 * q ^ 2)))
      (60480 * (q⁻¹ * ModularForm.discriminant z ^ 2 - (q - 48 * q ^ 2)))
    have t3 := norm_sub_le
      (49 * (E₄ z ^ 2 * (E2 z * E₄ z - E₆ z) - (0 + 720 * q + 358560 * q ^ 2)))
      (25 * (E₆ z * (E2 z * E₆ z - E₄ z ^ 2) - (0 + (-1008) * q + 441504 * q ^ 2)))
    simp only [norm_mul, Complex.norm_ofNat] at t1 t2 t3
    simp only [Cnum]; linarith
  have hΔ2 : (1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2 ≤ ‖ModularForm.discriminant z ^ 2‖ := by
    rw [norm_pow]
    have hΔ := norm_discriminant_ge_of_half_le hz
    rw [← hqn] at hΔ
    have hp := pow_le_pow_left₀ (by positivity) hΔ 2
    have heq : ((1 / (2 : ℝ) ^ 40) * ‖q‖) ^ 2 = (1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2 := by
      rw [mul_pow]; norm_num
    linarith
  rw [hq_inv, ← mul_div_cancel_left₀ (phiM10 z - 60480 * q⁻¹ - 9434880) (pow_ne_zero 2 hΔ_ne),
    norm_div]
  calc ‖ModularForm.discriminant z ^ 2 * (phiM10 z - 60480 * q⁻¹ - 9434880)‖ /
          ‖ModularForm.discriminant z ^ 2‖
      ≤ (Cnum * ‖q‖ ^ 3) / ((1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2) := by gcongr
    _ = (2 : ℝ) ^ 80 * Cnum * ‖q‖ := by field_simp
    _ ≤ (2 : ℝ) ^ 80 * (Cnum + 1) * Real.exp (-2 * π * z.im) := by
        rw [hqn]; nlinarith [Real.exp_pos (-2 * π * z.im)]

/-- Uniform exponential bound on `φ₋₁₂(z)` on `{Im z ≥ 1 / 2}`: `‖φ₋₁₂(z)‖ ≤ C exp(4π Im z)`. -/
theorem exists_bound_phiM12_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖phiM12 z‖ ≤ C * Real.exp (4 * π * z.im) := by
  obtain ⟨C₀, hC₀, hbase⟩ := exists_E4_E6_Delta_quad_bounds_of_half_le
  set M : ℝ := 49 * (1 + 720 + 179280 + C₀) + 25 * (1 + 1008 + 220752 + C₀)
  refine ⟨(2 : ℝ) ^ 80 * M, by positivity, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := norm_cexp_two_pi_I_mul z
  have hq_le : ‖q‖ ≤ 1 := by rw [hqn]; linarith [exp_neg_two_pi_mul_lt_of_half_le hz]
  have hq_pos : 0 < ‖q‖ := by rw [hqn]; exact Real.exp_pos _
  have hq2_le : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ hq_pos.le hq_le
  have hq3_le : ‖q‖ ^ 3 ≤ 1 := pow_le_one₀ hq_pos.le hq_le
  obtain ⟨_, hE4_3, hE6_2, _, _, _⟩ := hbase z hz
  have h4b : ‖E₄ z ^ 3‖ ≤ 1 + 720 + 179280 + C₀ := by
    have h1 := norm_add_le (E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2))
      (1 + 720 * q + 179280 * q ^ 2)
    simp only [sub_add_cancel] at h1
    have h2 := norm_add_le ((1 : ℂ) + 720 * q) (179280 * q ^ 2)
    have h3 := norm_add_le (1 : ℂ) (720 * q)
    simp only [norm_one, norm_mul, Complex.norm_ofNat, norm_pow] at h2 h3
    nlinarith
  have h6b : ‖E₆ z ^ 2‖ ≤ 1 + 1008 + 220752 + C₀ := by
    have h1 := norm_add_le (E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2))
      (1 - 1008 * q + 220752 * q ^ 2)
    simp only [sub_add_cancel] at h1
    have h2 := norm_add_le ((1 : ℂ) - 1008 * q) (220752 * q ^ 2)
    have h3 := norm_sub_le (1 : ℂ) (1008 * q)
    simp only [norm_one, norm_mul, Complex.norm_ofNat, norm_pow] at h2 h3
    nlinarith
  have hnum : ‖49 * E₄ z ^ 3 - 25 * E₆ z ^ 2‖ ≤ M := by
    have ht := norm_sub_le (49 * E₄ z ^ 3) (25 * E₆ z ^ 2)
    simp only [norm_mul, Complex.norm_ofNat] at ht
    simp only [M]; linarith
  have hΔ2 : (1 / (2 : ℝ) ^ 80) * Real.exp (-4 * π * z.im) ≤ ‖ModularForm.discriminant z ^ 2‖ := by
    rw [norm_pow]
    have hΔ := norm_discriminant_ge_of_half_le hz
    have hp := pow_le_pow_left₀ (by positivity) hΔ 2
    have heq : ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im)) ^ 2 =
        (1 / (2 : ℝ) ^ 80) * Real.exp (-4 * π * z.im) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (-2 * π * z.im) = -4 * π * z.im := by push_cast; ring
      rw [harg]; norm_num
    linarith
  unfold phiM12
  rw [norm_div]
  calc ‖49 * E₄ z ^ 3 - 25 * E₆ z ^ 2‖ / ‖ModularForm.discriminant z ^ 2‖
      ≤ M / ((1 / (2 : ℝ) ^ 80) * Real.exp (-4 * π * z.im)) := by gcongr
    _ = (2 : ℝ) ^ 80 * M * Real.exp (4 * π * z.im) := by
        rw [show -4 * π * z.im = -(4 * π * z.im) by ring, Real.exp_neg]
        field_simp

/-- Uniform exponential decay of `ψ_I24(z)` on `{Im z ≥ 1 / 2}`: `‖ψ_I24(z)‖ ≤ C exp(-π Im z)`. -/
theorem exists_bound_psiI24_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiI24 z‖ ≤ C * Real.exp (-π * z.im) := by
  refine ⟨(2 : ℝ) ^ 80 * (10 : ℝ) ^ 8, by positivity, fun z hz => ?_⟩
  have h2 := norm_theta2_le_of_half_le hz
  have h3 := norm_theta3_bounds_of_half_le hz
  have h4 := norm_theta4_bounds_of_half_le hz
  have h2le : ‖theta2 z‖ ≤ 3 := by
    have : Real.exp (-π * z.im / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have h2_4 : ‖theta2 z ^ 4‖ ≤ 81 * Real.exp (-π * z.im) := by
    rw [norm_pow]
    calc ‖theta2 z‖ ^ 4 ≤ (3 * Real.exp (-π * z.im / 4)) ^ 4 := by gcongr
      _ = 81 * Real.exp (-π * z.im) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 1
          · norm_num
          · congr 1; push_cast; ring
  have hmid : ‖2 * theta2 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta4 z ^ 8‖ ≤ 50000 := by
    have ha := norm_add_le (2 * theta2 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4) (7 * theta4 z ^ 8)
    have hb := norm_add_le (2 * theta2 z ^ 8) (7 * theta2 z ^ 4 * theta4 z ^ 4)
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at ha hb
    have p24 : ‖theta2 z‖ ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h2le 4
    have p28 : ‖theta2 z‖ ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h2le 8
    have p44 : ‖theta4 z‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h4.2 4
    have p48 : ‖theta4 z‖ ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h4.2 8
    have pmul : ‖theta2 z‖ ^ 4 * ‖theta4 z‖ ^ 4 ≤ 3 ^ 4 * 2 ^ 4 := by gcongr
    norm_num at p28 p48 pmul; linarith
  have hden : (1 / (2 : ℝ) ^ 64) ≤ ‖theta3 z ^ 16 * theta4 z ^ 16‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have p3 : (1 / 4 : ℝ) ^ 16 ≤ ‖theta3 z‖ ^ 16 := pow_le_pow_left₀ (by norm_num) h3.1 16
    have p4 : (1 / 4 : ℝ) ^ 16 ≤ ‖theta4 z‖ ^ 16 := pow_le_pow_left₀ (by norm_num) h4.1 16
    have hmul := mul_le_mul p3 p4 (by positivity) (by positivity)
    norm_num at hmul ⊢; linarith
  unfold psiI24
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 65536 * ‖theta2 z ^ 4‖ *
          ‖2 * theta2 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta4 z ^ 8‖ /
          ‖theta3 z ^ 16 * theta4 z ^ 16‖
      ≤ 65536 * (81 * Real.exp (-π * z.im)) * 50000 / (1 / (2 : ℝ) ^ 64) := by gcongr
    _ = (65536 * 81 * 50000 * (2 : ℝ) ^ 64) * Real.exp (-π * z.im) := by ring
    _ ≤ (2 : ℝ) ^ 80 * (10 : ℝ) ^ 8 * Real.exp (-π * z.im) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

/-- Uniform exponential bound on `ψ_S24(z)` on `{Im z ≥ 1 / 2}`: `‖ψ_S24(z)‖ ≤ C exp(4π Im z)`. -/
theorem exists_bound_psiS24_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiS24 z‖ ≤ C * Real.exp (4 * π * z.im) := by
  refine ⟨(2 : ℝ) ^ 60 * (10 : ℝ) ^ 9, by positivity, fun z hz => ?_⟩
  have h2g := norm_theta2_ge_of_half_le hz
  have h2l := norm_theta2_le_of_half_le hz
  have h3 := norm_theta3_bounds_of_half_le hz
  have h4 := norm_theta4_bounds_of_half_le hz
  have h2le : ‖theta2 z‖ ≤ 3 := by
    have : Real.exp (-π * z.im / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hmid : ‖2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta2 z ^ 8‖ ≤ 70000 := by
    have ha := norm_add_le (2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4) (7 * theta2 z ^ 8)
    have hb := norm_add_le (2 * theta4 z ^ 8) (7 * theta2 z ^ 4 * theta4 z ^ 4)
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at ha hb
    have p24 : ‖theta2 z‖ ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h2le 4
    have p28 : ‖theta2 z‖ ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h2le 8
    have p44 : ‖theta4 z‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h4.2 4
    have p48 : ‖theta4 z‖ ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h4.2 8
    have pmul : ‖theta2 z‖ ^ 4 * ‖theta4 z‖ ^ 4 ≤ 3 ^ 4 * 2 ^ 4 := by gcongr
    norm_num at p28 p48 pmul; linarith
  have hden : (1 / (2 : ℝ) ^ 32) * Real.exp (-4 * π * z.im) ≤ ‖theta2 z ^ 16 * theta3 z ^ 16‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have p2 : Real.exp (-π * z.im / 4) ^ 16 ≤ ‖theta2 z‖ ^ 16 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2g 16
    have p3 : (1 / 4 : ℝ) ^ 16 ≤ ‖theta3 z‖ ^ 16 := pow_le_pow_left₀ (by norm_num) h3.1 16
    have hmul := mul_le_mul p2 p3 (by positivity) (by positivity)
    have heq : Real.exp (-π * z.im / 4) ^ 16 = Real.exp (-4 * π * z.im) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq] at hmul
    norm_num at hmul ⊢; linarith
  have h44 : ‖theta4 z ^ 4‖ ≤ 16 := by
    rw [norm_pow]; calc ‖theta4 z‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h4.2 4
      _ = 16 := by norm_num
  unfold psiS24
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 65536 * ‖theta4 z ^ 4‖ *
          ‖2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta2 z ^ 8‖ /
          ‖theta2 z ^ 16 * theta3 z ^ 16‖
      ≤ 65536 * 16 * 70000 / ((1 / (2 : ℝ) ^ 32) * Real.exp (-4 * π * z.im)) := by gcongr
    _ = (65536 * 16 * 70000 * (2 : ℝ) ^ 32) * Real.exp (4 * π * z.im) := by
        rw [show -4 * π * z.im = -(4 * π * z.im) by ring, Real.exp_neg]
        field_simp
    _ ≤ (2 : ℝ) ^ 60 * (10 : ℝ) ^ 9 * Real.exp (4 * π * z.im) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

/-- Uniform boundedness of `ψ_S24(z) - (1 / 12) φ₋₁₂(z) + 5600 q⁻¹` on `{Im z ≥ 1 / 2}`
(exact cancellation of both `q⁻²` and `q⁻¹` poles!). -/
theorem exists_bound_psiS24_sub_twelfth_phiM12_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      ‖(psiS24 z - (1 / 12 : ℂ) * phiM12 z) + 5600 * cexp (-2 * π * I * (z : ℂ))‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbase⟩ := exists_E4_E6_Delta_quad_bounds_of_half_le
  have hNpsi : ∃ Cpsi : ℝ, 0 < Cpsi ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      ‖ModularForm.discriminant z ^ 2 * psiS24 z - (2 - 560 * cexp (2 * π * I * (z : ℂ)))‖ ≤
        Cpsi * Real.exp (-4 * π * z.im) := by
    have hx4_eq : ∀ z : ℍ, ‖cexp (π * I * (z : ℂ))‖ ^ 4 = Real.exp (-4 * π * z.im) := fun z => by
      rw [norm_cexp_pi_I_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hx2_eq : ∀ z : ℍ, cexp (π * I * (z : ℂ)) ^ 2 = cexp (2 * π * I * (z : ℂ)) := fun z => by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have ht4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta4 z - (1 + (-2) * x + 0 * x ^ 2 + 0 * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 :=
      ⟨3, by norm_num, fun z hz => by
        have h := norm_theta4_sub_lin_le_of_half_le hz; rw [← hx4_eq] at h
        convert h using 2; ring⟩
    have hW2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta4 z ^ 2 - (1 + (-4) * x + 4 * x ^ 2 + 0 * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 1) (c₁ := -4) (c₂ := 4) (c₃ := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht4 ht4
      exact ⟨C, hC, fun z hz => by simpa only [sq] using h z hz⟩
    have hW : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta4 z ^ 4 - (1 + (-8) * x + 24 * x ^ 2 + (-32) * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 1) (c₁ := -8) (c₂ := 24) (c₃ := -32)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW2 hW2
      exact ⟨C, hC, fun z hz => by
        have hz' := h z hz; dsimp only at hz' ⊢; convert hz' using 2; ring⟩
    have ht2_fac : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) -
          (1 + 0 * x + 1 * x ^ 2 + 0 * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      refine ⟨2, by norm_num, fun z hz => ?_⟩
      intro x
      have hxn : ‖x‖ = Real.exp (-π * z.im) := norm_cexp_pi_I_mul z
      have hx_le : ‖x‖ ≤ 1 := by rw [hxn]; linarith [exp_neg_pi_mul_lt_of_half_le hz]
      have h := norm_theta2_div_sub_quad_le_of_half_le hz
      have hx6 : Real.exp (-6 * π * z.im) ≤ ‖x‖ ^ 4 := by
        have heq : Real.exp (-6 * π * z.im) = ‖x‖ ^ 2 * ‖x‖ ^ 4 := by
          rw [hxn, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
        rw [heq]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) 4)
          (pow_le_one₀ (norm_nonneg x) hx_le)
      have h1 : theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - (1 + 0 * x + 1 * x ^ 2 + 0 * x ^ 3) =
          theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - (1 + cexp (2 * π * I * (z : ℂ))) := by
        dsimp only [x]; rw [hx2_eq]; ring
      rw [h1]; exact h.trans (by linarith)
    have hU2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖(theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))) ^ 2 -
          (1 + 0 * x + 2 * x ^ 2 + 0 * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 1) (c₁ := 0) (c₂ := 2) (c₃ := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht2_fac ht2_fac
      exact ⟨C, hC, fun z hz => by simpa only [sq] using h z hz⟩
    have hU4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖(theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))) ^ 4 -
          (1 + 0 * x + 4 * x ^ 2 + 0 * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 1) (c₁ := 0) (c₂ := 4) (c₃ := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU2 hU2
      exact ⟨C, hC, fun z hz => by
        have hz' := h z hz; dsimp only at hz' ⊢; convert hz' using 2; ring⟩
    have hU : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta2 z ^ 4 - (0 + 16 * x + 0 * x ^ 2 + 64 * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨CU4, hCU4, hbU4⟩ := hU4
      refine ⟨16 * CU4, by positivity, fun z hz => ?_⟩
      intro x
      have hx_le : ‖x‖ ≤ 1 := by
        rw [norm_cexp_pi_I_mul]; linarith [exp_neg_pi_mul_lt_of_half_le hz]
      have hne : (2 : ℂ) * cexp (π * I * (z : ℂ) / 4) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
      have h16x : ((2 : ℂ) * cexp (π * I * (z : ℂ) / 4)) ^ 4 = 16 * x := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        have harg : (4 : ℕ) * (π * I * (z : ℂ) / 4) = π * I * (z : ℂ) := by push_cast; ring
        rw [harg]; norm_num; rfl
      have heq : theta2 z ^ 4 - (0 + 16 * x + 0 * x ^ 2 + 64 * x ^ 3) =
          16 * x * ((theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))) ^ 4 -
            (1 + 0 * x + 4 * x ^ 2 + 0 * x ^ 3)) := by
        have hth : theta2 z ^ 4 =
            16 * x * (theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))) ^ 4 := by
          rw [← h16x, ← mul_pow, mul_div_cancel₀ _ hne]
        rw [hth]; ring
      rw [heq, norm_mul, norm_mul, Complex.norm_ofNat]
      have h4z := hbU4 z hz
      dsimp only at h4z
      calc 16 * ‖x‖ * ‖(theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))) ^ 4 -
              (1 + 0 * x + 4 * x ^ 2 + 0 * x ^ 3)‖
          ≤ 16 * 1 * (CU4 * ‖x‖ ^ 4) := by gcongr
        _ = 16 * CU4 * ‖x‖ ^ 4 := by ring
    have hWW : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta4 z ^ 8 - (1 + (-16) * x + 112 * x ^ 2 + (-448) * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 1) (c₁ := -16) (c₂ := 112) (c₃ := -448)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW hW
      exact ⟨C, hC, fun z hz => by
        have hz' := h z hz; dsimp only at hz' ⊢; convert hz' using 2; ring⟩
    have hW4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta4 z ^ 16 - (1 + (-32) * x + 480 * x ^ 2 + (-4480) * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 1) (c₁ := -32) (c₂ := 480) (c₃ := -4480)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWW hWW
      exact ⟨C, hC, fun z hz => by
        have hz' := h z hz; dsimp only at hz' ⊢; convert hz' using 2; ring⟩
    have hW5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta4 z ^ 20 - (1 + (-40) * x + 760 * x ^ 2 + (-9120) * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 1) (c₁ := -40) (c₂ := 760) (c₃ := -9120)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW4 hW
      exact ⟨C, hC, fun z hz => by
        have hz' := h z hz; dsimp only at hz' ⊢; convert hz' using 2; ring⟩
    have hWU : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta2 z ^ 4 * theta4 z ^ 4 - (0 + 16 * x + (-128) * x ^ 2 + 448 * x ^ 3)‖ ≤
          C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 0) (c₁ := 16) (c₂ := -128) (c₃ := 448)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW hU
      exact ⟨C, hC, fun z hz => by
        have hz' := h z hz; dsimp only at hz' ⊢; convert hz' using 2; ring⟩
    have hUU : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖theta2 z ^ 8 - (0 + 0 * x + 256 * x ^ 2 + 0 * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨C, hC, h⟩ := exists_mul_cubic_approx (c₀ := 0) (c₁ := 0) (c₂ := 256) (c₃ := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU hU
      exact ⟨C, hC, fun z hz => by
        have hz' := h z hz; dsimp only at hz' ⊢; convert hz' using 2; ring⟩
    have hmid : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
        let x := cexp (π * I * (z : ℂ))
        ‖(2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta2 z ^ 8) -
          (2 + 80 * x + 1120 * x ^ 2 + 2240 * x ^ 3)‖ ≤ C * ‖x‖ ^ 4 := by
      obtain ⟨CWW, hCWW, bWW⟩ := hWW
      obtain ⟨CWU, hCWU, bWU⟩ := hWU
      obtain ⟨CUU, hCUU, bUU⟩ := hUU
      refine ⟨2 * CWW + 7 * CWU + 7 * CUU, by positivity, fun z hz => ?_⟩
      intro x
      have heq : (2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta2 z ^ 8) -
          (2 + 80 * x + 1120 * x ^ 2 + 2240 * x ^ 3) =
          2 * (theta4 z ^ 8 - (1 + (-16) * x + 112 * x ^ 2 + (-448) * x ^ 3)) +
          7 * (theta2 z ^ 4 * theta4 z ^ 4 - (0 + 16 * x + (-128) * x ^ 2 + 448 * x ^ 3)) +
          7 * (theta2 z ^ 8 - (0 + 0 * x + 256 * x ^ 2 + 0 * x ^ 3)) := by ring
      rw [heq]
      have t1 := norm_add_le
        (2 * (theta4 z ^ 8 - (1 + (-16) * x + 112 * x ^ 2 + (-448) * x ^ 3)) +
          7 * (theta2 z ^ 4 * theta4 z ^ 4 - (0 + 16 * x + (-128) * x ^ 2 + 448 * x ^ 3)))
        (7 * (theta2 z ^ 8 - (0 + 0 * x + 256 * x ^ 2 + 0 * x ^ 3)))
      have t2 := norm_add_le
        (2 * (theta4 z ^ 8 - (1 + (-16) * x + 112 * x ^ 2 + (-448) * x ^ 3)))
        (7 * (theta2 z ^ 4 * theta4 z ^ 4 - (0 + 16 * x + (-128) * x ^ 2 + 448 * x ^ 3)))
      simp only [norm_mul, Complex.norm_ofNat] at t1 t2
      have h1 := bWW z hz; have h2 := bWU z hz; have h3 := bUU z hz
      dsimp only at h1 h2 h3
      linarith
    obtain ⟨Ctot, hCtot, hbtot⟩ := exists_mul_cubic_approx
      (c₀ := 2) (c₁ := 0) (c₂ := -560) (c₃ := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW5 hmid
    refine ⟨Ctot + 1, by positivity, fun z hz => ?_⟩
    rw [discriminant_sq_mul_psiS24, ← hx2_eq, ← hx4_eq]
    have h := hbtot z hz
    have hrew : theta4 z ^ 20 *
        (2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta2 z ^ 8) -
          (2 - 560 * cexp (π * I * (z : ℂ)) ^ 2) =
        theta4 z ^ 20 *
          (2 * theta4 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta2 z ^ 8) -
          (2 + 0 * cexp (π * I * (z : ℂ)) + (-560) * cexp (π * I * (z : ℂ)) ^ 2 +
            0 * cexp (π * I * (z : ℂ)) ^ 3) := by ring
    rw [hrew]
    exact h.trans (by nlinarith [pow_nonneg (norm_nonneg (cexp (π * I * (z : ℂ)))) 4])
  obtain ⟨Cpsi, hCpsi, hNpsi_b⟩ := hNpsi
  set CP2 : ℝ := 49 * (179280 + C₀) + 25 * (220752 + C₀)
  set CDq : ℝ := 48 + 576 + 2 * 25 * C₀ + C₀ ^ 2
  set Cnum : ℝ := Cpsi + (1 / 12) * CP2 + 5600 * CDq
  refine ⟨(2 : ℝ) ^ 80 * (Cnum + 1), by positivity, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hq_inv : cexp (-2 * π * I * (z : ℂ)) = q⁻¹ := by
    simp only [q, ← Complex.exp_neg]; congr 1; ring
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := norm_cexp_two_pi_I_mul z
  have hq_le : ‖q‖ ≤ 1 := by rw [hqn]; linarith [exp_neg_two_pi_mul_lt_of_half_le hz]
  have hq_pos : 0 < ‖q‖ := by rw [hqn]; exact Real.exp_pos _
  have hq2_eq : Real.exp (-4 * π * z.im) = ‖q‖ ^ 2 := by
    rw [hqn, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨_, hE4_3, hE6_2, _, _, hΔ⟩ := hbase z hz
  have hP2_sub : ‖(49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) - (24 + 60480 * q)‖ ≤ CP2 * ‖q‖ ^ 2 := by
    have heq : (49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) - (24 + 60480 * q) =
        49 * ((E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2)) + 179280 * q ^ 2) -
        25 * ((E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2)) + 220752 * q ^ 2) := by ring
    rw [heq]
    have t1 := norm_sub_le
      (49 * ((E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2)) + 179280 * q ^ 2))
      (25 * ((E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2)) + 220752 * q ^ 2))
    simp only [norm_mul, Complex.norm_ofNat] at t1
    have h4 : ‖(E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2)) + 179280 * q ^ 2‖ ≤
        (179280 + C₀) * ‖q‖ ^ 2 := by
      have ht := norm_add_le (E₄ z ^ 3 - (1 + 720 * q + 179280 * q ^ 2)) (179280 * q ^ 2)
      simp only [norm_mul, Complex.norm_ofNat, norm_pow] at ht
      have hq3_le : ‖q‖ ^ 3 ≤ ‖q‖ ^ 2 := by
        calc ‖q‖ ^ 3 = ‖q‖ * ‖q‖ ^ 2 := by ring
          _ ≤ 1 * ‖q‖ ^ 2 := mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
          _ = ‖q‖ ^ 2 := one_mul _
      nlinarith
    have h6 : ‖(E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2)) + 220752 * q ^ 2‖ ≤
        (220752 + C₀) * ‖q‖ ^ 2 := by
      have ht := norm_add_le (E₆ z ^ 2 - (1 - 1008 * q + 220752 * q ^ 2)) (220752 * q ^ 2)
      simp only [norm_mul, Complex.norm_ofNat, norm_pow] at ht
      have hq3_le : ‖q‖ ^ 3 ≤ ‖q‖ ^ 2 := by
        calc ‖q‖ ^ 3 = ‖q‖ * ‖q‖ ^ 2 := by ring
          _ ≤ 1 * ‖q‖ ^ 2 := mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
          _ = ‖q‖ ^ 2 := one_mul _
      nlinarith
    simp only [CP2]; linarith
  have hDq_sub : ‖q⁻¹ * ModularForm.discriminant z ^ 2 - q‖ ≤ CDq * ‖q‖ ^ 2 := by
    set R := (ModularForm.discriminant z - (q - 24 * q ^ 2)) / q
    have hR : ‖R‖ ≤ C₀ * ‖q‖ ^ 2 := by
      rw [norm_div, div_le_iff₀ hq_pos]
      have hΔ' : ‖ModularForm.discriminant z - (q - 24 * q ^ 2)‖ ≤ C₀ * ‖q‖ ^ 3 := by
        convert hΔ using 2; ring
      calc _ ≤ C₀ * ‖q‖ ^ 3 := hΔ'
        _ = C₀ * ‖q‖ ^ 2 * ‖q‖ := by ring
    have hΔR : ModularForm.discriminant z = q * (1 - 24 * q + R) := by
      simp only [R]; field_simp; ring
    have hid : q⁻¹ * ModularForm.discriminant z ^ 2 - q =
        -48 * q ^ 2 + q * (576 * q ^ 2 + 2 * (1 - 24 * q) * R + R ^ 2) := by
      rw [hΔR]; field_simp; ring
    rw [hid]
    have h124 : ‖(1 : ℂ) - 24 * q‖ ≤ 25 := by
      have ht := norm_sub_le (1 : ℂ) (24 * q)
      rw [norm_one, norm_mul, Complex.norm_ofNat] at ht; linarith
    have hq2_le1 : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ hq_pos.le hq_le
    have hR2 : ‖R‖ ^ 2 ≤ C₀ ^ 2 * ‖q‖ ^ 2 := by
      calc ‖R‖ ^ 2 ≤ (C₀ * ‖q‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
        _ = C₀ ^ 2 * ‖q‖ ^ 2 * ‖q‖ ^ 2 := by ring
        _ ≤ C₀ ^ 2 * ‖q‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hq2_le1 (by positivity)
        _ = C₀ ^ 2 * ‖q‖ ^ 2 := mul_one _
    have htri := norm_add_le (-48 * q ^ 2) (q * (576 * q ^ 2 + 2 * (1 - 24 * q) * R + R ^ 2))
    have htri1 := norm_add_le (576 * q ^ 2 + 2 * (1 - 24 * q) * R) (R ^ 2)
    have htri2 := norm_add_le (576 * q ^ 2) (2 * (1 - 24 * q) * R)
    simp only [norm_neg, norm_mul, Complex.norm_ofNat, norm_pow] at htri htri1 htri2
    have hm2 : 2 * ‖(1 : ℂ) - 24 * q‖ * ‖R‖ ≤ 2 * 25 * C₀ * ‖q‖ ^ 2 := by
      have := mul_le_mul h124 hR (norm_nonneg _) (by norm_num); linarith
    have hinner : ‖576 * q ^ 2 + 2 * (1 - 24 * q) * R + R ^ 2‖ ≤
        (576 + 2 * 25 * C₀ + C₀ ^ 2) * ‖q‖ ^ 2 := by linarith
    have hq3_le : ‖q‖ * ‖q‖ ^ 2 ≤ ‖q‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hq_le
    have hprod : ‖q‖ * ‖576 * q ^ 2 + 2 * (1 - 24 * q) * R + R ^ 2‖ ≤
        (576 + 2 * 25 * C₀ + C₀ ^ 2) * ‖q‖ ^ 2 := by
      calc ‖q‖ * ‖576 * q ^ 2 + 2 * (1 - 24 * q) * R + R ^ 2‖
          ≤ ‖q‖ * ((576 + 2 * 25 * C₀ + C₀ ^ 2) * ‖q‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hinner hq_pos.le
        _ = (576 + 2 * 25 * C₀ + C₀ ^ 2) * (‖q‖ * ‖q‖ ^ 2) := by ring
        _ ≤ (576 + 2 * 25 * C₀ + C₀ ^ 2) * ‖q‖ ^ 2 := by gcongr
    simp only [CDq]; linarith
  have hΔ_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hnum : ‖ModularForm.discriminant z ^ 2 *
      ((psiS24 z - (1 / 12 : ℂ) * phiM12 z) + 5600 * q⁻¹)‖ ≤ Cnum * ‖q‖ ^ 2 := by
    have heq : ModularForm.discriminant z ^ 2 *
        ((psiS24 z - (1 / 12 : ℂ) * phiM12 z) + 5600 * q⁻¹) =
        (ModularForm.discriminant z ^ 2 * psiS24 z - (2 - 560 * q)) -
        (1 / 12 : ℂ) * ((49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) - (24 + 60480 * q)) +
        5600 * (q⁻¹ * ModularForm.discriminant z ^ 2 - q) := by
      unfold phiM12; field_simp; ring
    rw [heq]
    have t1 := norm_add_le
      ((ModularForm.discriminant z ^ 2 * psiS24 z - (2 - 560 * q)) -
        (1 / 12 : ℂ) * ((49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) - (24 + 60480 * q)))
      (5600 * (q⁻¹ * ModularForm.discriminant z ^ 2 - q))
    have t2 := norm_sub_le
      (ModularForm.discriminant z ^ 2 * psiS24 z - (2 - 560 * q))
      ((1 / 12 : ℂ) * ((49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) - (24 + 60480 * q)))
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat] at t1 t2
    have hpsi := hNpsi_b z hz
    rw [hq2_eq] at hpsi
    simp only [Cnum]; linarith
  have hΔ2 : (1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2 ≤ ‖ModularForm.discriminant z ^ 2‖ := by
    rw [norm_pow]
    have hΔ := norm_discriminant_ge_of_half_le hz
    rw [← hqn] at hΔ
    have hp := pow_le_pow_left₀ (by positivity) hΔ 2
    have heq : ((1 / (2 : ℝ) ^ 40) * ‖q‖) ^ 2 = (1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2 := by
      rw [mul_pow]; norm_num
    linarith
  rw [hq_inv,
    ← mul_div_cancel_left₀ ((psiS24 z - (1 / 12 : ℂ) * phiM12 z) + 5600 * q⁻¹)
      (pow_ne_zero 2 hΔ_ne),
    norm_div]
  calc ‖ModularForm.discriminant z ^ 2 *
          ((psiS24 z - (1 / 12 : ℂ) * phiM12 z) + 5600 * q⁻¹)‖ /
          ‖ModularForm.discriminant z ^ 2‖
      ≤ (Cnum * ‖q‖ ^ 2) / ((1 / (2 : ℝ) ^ 80) * ‖q‖ ^ 2) := by gcongr
    _ = (2 : ℝ) ^ 80 * Cnum := by field_simp
    _ ≤ (2 : ℝ) ^ 80 * (Cnum + 1) := by linarith

/-! ### Section 3: Imaginary-axis positivity for `d = 24` -/

/-- Quadratic lower bound for `θ₂(it)` on the positive imaginary axis:
`2 exp(-πt / 4) (1 + exp(-2πt)) ≤ (θ₂(it)).re`. -/
private lemma theta2_imPt_ge_quad (t : ℝ) (ht : 0 < t) :
    (theta2 (imPt t ht)).im = 0 ∧
      2 * Real.exp (-π * t / 4) * (1 + Real.exp (-2 * π * t)) ≤ (theta2 (imPt t ht)).re := by
  have him : (theta2 (imPt t ht)).im = 0 := im_eq_zero_of_negConj_eq theta2_negConj t ht
  refine ⟨him, ?_⟩
  have hpz : 0 < π * t := mul_pos Real.pi_pos ht
  have hterm : ∀ n : ℕ, cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * (imPt t ht : ℂ)) =
      ((Real.exp (-π * ((n : ℝ) * ((n : ℝ) + 1)) * t) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1; simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hr_lt : Real.exp (-π * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_r : Summable fun n : ℕ => Real.exp (-π * ((n : ℝ) * ((n : ℝ) + 1)) * t) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
    nlinarith
  have hfac : cexp (π * I * (imPt t ht : ℂ) / 4) = ((Real.exp (-π * t / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hval : theta2 (imPt t ht) =
      ((2 * Real.exp (-π * t / 4) *
        ∑' n : ℕ, Real.exp (-π * ((n : ℝ) * ((n : ℝ) + 1)) * t) : ℝ) : ℂ) := by
    rw [theta2_eq_two_mul_tsum_nat, hfac]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum]
    push_cast; rfl
  rw [hval, Complex.ofReal_re]
  have h1 := hsum_r.tsum_eq_zero_add
  have hsum1 : Summable fun n : ℕ =>
      Real.exp (-π * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) * t) :=
    (summable_nat_add_iff 1).mpr hsum_r
  have h2 := hsum1.tsum_eq_zero_add
  have hnn : 0 ≤ ∑' n : ℕ,
      Real.exp (-π * (((n + 1 + 1 : ℕ) : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) + 1)) * t) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have h0_eq : Real.exp (-π * ((0 : ℝ) * ((0 : ℝ) + 1)) * t) = 1 := by simp
  have h1_eq : Real.exp (-π * (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) + 1)) * t) =
      Real.exp (-2 * π * t) := by congr 1; push_cast; ring
  have htsum_ge : 1 + Real.exp (-2 * π * t) ≤
      ∑' n : ℕ, Real.exp (-π * ((n : ℝ) * ((n : ℝ) + 1)) * t) := by
    rw [h1, h2]; simp only [Nat.cast_zero] at *; linarith [h0_eq, h1_eq]
  exact mul_le_mul_of_nonneg_left htsum_ge (by positivity)

private lemma theta3_imPt_ge (t : ℝ) (ht : 0 < t) :
    (theta3 (imPt t ht)).im = 0 ∧ 1 + 2 * Real.exp (-π * t) ≤ (theta3 (imPt t ht)).re := by
  have him : (theta3 (imPt t ht)).im = 0 := im_eq_zero_of_negConj_eq theta3_negConj t ht
  refine ⟨him, ?_⟩
  have hpz : 0 < π * t := mul_pos Real.pi_pos ht
  have hterm : ∀ n : ℕ, cexp (π * I * ((n : ℂ) + 1) ^ 2 * (imPt t ht : ℂ)) =
      ((Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1; simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hr_lt : Real.exp (-π * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_r : Summable fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hsq : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    push_cast; nlinarith
  have hhs := hasSum_nat_jacobiTheta (imPt t ht).2
  have hval : theta3 (imPt t ht) =
      ((1 + 2 * ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) : ℝ) : ℂ) := by
    have hts := hhs.tsum_eq
    change (∑' n : ℕ, cexp (π * I * ((n : ℂ) + 1) ^ 2 * (imPt t ht : ℂ))) =
        (theta3 (imPt t ht) - 1) / 2 at hts
    simp_rw [hterm] at hts
    rw [← Complex.ofReal_tsum] at hts
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination -2 * hts
  rw [hval, Complex.ofReal_re]
  have hle : Real.exp (-π * t) ≤ ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) := by
    have h0 := hsum_r.le_tsum 0 (fun n _ => (Real.exp_pos _).le)
    convert h0 using 2; ring
  linarith

/-- Sharp alternating-series bounds `1 - 2 exp(-πt) ≤ (θ₄(it)).re ≤ 1` for all `t > 0`. -/
private lemma theta4_imPt_bounds (t : ℝ) (ht : 0 < t) :
    (theta4 (imPt t ht)).im = 0 ∧
      1 - 2 * Real.exp (-π * t) ≤ (theta4 (imPt t ht)).re ∧ (theta4 (imPt t ht)).re ≤ 1 := by
  have him : (theta4 (imPt t ht)).im = 0 := im_eq_zero_of_negConj_eq theta4_negConj t ht
  refine ⟨him, ?_⟩
  have hpz : 0 < π * t := mul_pos Real.pi_pos ht
  have hr_lt : Real.exp (-π * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set f : ℤ → ℂ := fun n => (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * (imPt t ht : ℂ))
  set g : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * Real.exp (-π * (n : ℝ) ^ 2 * t)
  have hf_nat : ∀ n : ℕ, f (n : ℤ) = (g n : ℂ) := by
    intro n
    simp only [f, g, zpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_exp]
    congr 2; simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hsum_abs : Summable fun n : ℕ => Real.exp (-π * (n : ℝ) ^ 2 * t) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | k
      · simp
      · push_cast; nlinarith
    nlinarith
  have hsum_g : Summable g := by
    refine Summable.of_norm_bounded (g := fun n => Real.exp (-π * (n : ℝ) ^ 2 * t)) hsum_abs ?_
    intro n; simp only [g, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (Real.exp_pos _), le_refl]
  have hsumm_nat : Summable fun n : ℕ => f (n : ℤ) := by
    simpa [hf_nat] using Complex.ofRealCLM.summable hsum_g
  have hsymm : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f ((n + 1 : ℕ) : ℤ) := by
    intro n
    simp only [f]
    have h1 : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = (-1 : ℂ) ^ ((n + 1 : ℕ) : ℤ) := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, Int.natCast_add, Int.natCast_one]
    rw [h1]; congr 2; push_cast; ring
  have hsumm_neg : Summable fun n : ℕ => f (-((n : ℤ) + 1)) :=
    ((summable_nat_add_iff 1).mpr hsumm_nat).congr fun n => (hsymm n).symm
  have hval : theta4 (imPt t ht) =
      ((1 + 2 * ∑' n : ℕ, g (n + 1) : ℝ) : ℂ) := by
    rw [theta4_eq_tsum]
    change ∑' n : ℤ, f n = _
    rw [tsum_of_nat_of_neg_add_one hsumm_nat hsumm_neg, tsum_congr hsymm,
      hsumm_nat.tsum_eq_zero_add]
    have hf0 : f ((0 : ℕ) : ℤ) = 1 := by simp [f]
    rw [hf0]
    simp_rw [hf_nat]
    rw [← Complex.ofReal_tsum]
    push_cast; ring
  rw [hval, Complex.ofReal_re]
  have hsum_g1 : Summable fun n : ℕ => g (n + 1) := (summable_nat_add_iff 1).mpr hsum_g
  have hsum_g2 : Summable fun n : ℕ => g (n + 2) := (summable_nat_add_iff 2).mpr hsum_g
  have hg1 : g 1 = -Real.exp (-π * t) := by simp [g]
  -- Upper bound `∑' n, g (n + 1) ≤ 0` by pairing `(2k+1, 2k+2)`:
  have hupper : ∑' n : ℕ, g (n + 1) ≤ 0 := by
    have he : Summable fun k : ℕ => g (2 * k + 1) :=
      hsum_g1.comp_injective (fun a b hab => by omega)
    have ho : Summable fun k : ℕ => g (2 * k + 1 + 1) :=
      hsum_g1.comp_injective (fun a b hab => by omega)
    rw [← tsum_even_add_odd (f := fun n => g (n + 1)) he ho, ← he.tsum_add ho]
    refine tsum_nonpos fun k => ?_
    have hm1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    have hp1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by simp [pow_add, pow_mul]
    simp only [g, hm1, hp1, neg_one_mul, one_mul]
    have hexp : Real.exp (-π * ((2 * k + 1 + 1 : ℕ) : ℝ) ^ 2 * t) ≤
        Real.exp (-π * ((2 * k + 1 : ℕ) : ℝ) ^ 2 * t) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * k + 1 + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    linarith
  -- Lower bound `0 ≤ ∑' n, g (n + 2)` by pairing `(2k+2, 2k+3)`:
  have hlower : 0 ≤ ∑' n : ℕ, g (n + 2) := by
    have he : Summable fun k : ℕ => g (2 * k + 2) :=
      hsum_g2.comp_injective (fun a b hab => by omega)
    have ho : Summable fun k : ℕ => g (2 * k + 1 + 2) :=
      hsum_g2.comp_injective (fun a b hab => by omega)
    rw [← tsum_even_add_odd (f := fun n => g (n + 2)) he ho, ← he.tsum_add ho]
    refine tsum_nonneg fun k => ?_
    have hp2 : (-1 : ℝ) ^ (2 * k + 2) = 1 := by simp [pow_add, pow_mul]
    have hm2 : (-1 : ℝ) ^ (2 * k + 1 + 2) = -1 := by simp [pow_add, pow_mul]
    simp only [g, hp2, hm2, one_mul, neg_one_mul]
    have hexp : Real.exp (-π * ((2 * k + 1 + 2 : ℕ) : ℝ) ^ 2 * t) ≤
        Real.exp (-π * ((2 * k + 2 : ℕ) : ℝ) ^ 2 * t) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ((2 * k + 2 : ℕ) : ℝ) ^ 2 ≤ ((2 * k + 1 + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    linarith
  have hpeel := hsum_g1.tsum_eq_zero_add
  rw [zero_add, hg1] at hpeel
  have hshift : (∑' b : ℕ, g (b + 1 + 1)) = ∑' n : ℕ, g (n + 2) := tsum_congr fun _ => rfl
  rw [hshift] at hpeel
  exact ⟨by linarith, by linarith⟩

private lemma theta4_pow_four_imPt_pos (t : ℝ) (ht : 0 < t) :
    (theta4 (imPt t ht) ^ 4).im = 0 ∧ 0 < (theta4 (imPt t ht) ^ 4).re := by
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hS : ModularGroup.S • imPt t⁻¹ hinv_pos = imPt t ht := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.modular_S_smul, coe_imPt]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp; simp [Complex.I_sq]
  have h4 := theta4_S_smul_pow_four (imPt t⁻¹ hinv_pos)
  rw [hS] at h4
  have h2 := theta2_imPt_ge_quad t⁻¹ hinv_pos
  have h2_coe : theta2 (imPt t⁻¹ hinv_pos) = ((theta2 (imPt t⁻¹ hinv_pos)).re : ℂ) :=
    Complex.ext rfl h2.1
  have h2_pos : 0 < (theta2 (imPt t⁻¹ hinv_pos)).re := lt_of_lt_of_le (by positivity) h2.2
  have h4_eq : theta4 (imPt t ht) ^ 4 =
      (((t⁻¹) ^ 2 * (theta2 (imPt t⁻¹ hinv_pos)).re ^ 4 : ℝ) : ℂ) := by
    rw [h4]; nth_rw 1 [h2_coe]
    simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [h4_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

/-- Strict positivity of the modular discriminant `Δ(it) > 0` on the imaginary axis. -/
theorem discriminant_imPt_pos (t : ℝ) (ht : 0 < t) :
    (ModularForm.discriminant (imPt t ht)).im = 0 ∧
      0 < (ModularForm.discriminant (imPt t ht)).re := by
  have h2 := theta2_imPt_ge_quad t ht
  have h3 := theta3_imPt_ge t ht
  have h4 := theta4_pow_four_imPt_pos t ht
  have h2_pos : 0 < (theta2 (imPt t ht)).re := lt_of_lt_of_le (by positivity) h2.2
  have h3_pos : 0 < (theta3 (imPt t ht)).re := lt_of_lt_of_le (by positivity) h3.2
  have h2_c : theta2 (imPt t ht) = ((theta2 (imPt t ht)).re : ℂ) := Complex.ext rfl h2.1
  have h3_c : theta3 (imPt t ht) = ((theta3 (imPt t ht)).re : ℂ) := Complex.ext rfl h3.1
  have h4_c : theta4 (imPt t ht) ^ 4 = ((theta4 (imPt t ht) ^ 4).re : ℂ) := Complex.ext rfl h4.1
  have hΔ : ModularForm.discriminant (imPt t ht) =
      (((theta2 (imPt t ht)).re ^ 8 * (theta3 (imPt t ht)).re ^ 8 *
        (theta4 (imPt t ht) ^ 4).re ^ 2 / 256 : ℝ) : ℂ) := by
    rw [discriminant_eq_theta,
      show (theta2 (imPt t ht) * theta3 (imPt t ht) * theta4 (imPt t ht)) ^ 8 =
        theta2 (imPt t ht) ^ 8 * theta3 (imPt t ht) ^ 8 * (theta4 (imPt t ht) ^ 4) ^ 2 by ring,
      h2_c, h3_c, h4_c]
    push_cast; rfl
  rw [hΔ, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by have := h4.2; positivity⟩

/-- Strict positivity of `ψ_I24(it) > 0` on the positive imaginary axis. -/
theorem psiI24_imPt_pos (t : ℝ) (ht : 0 < t) :
    (psiI24 (imPt t ht)).im = 0 ∧ 0 < (psiI24 (imPt t ht)).re := by
  have h2 := theta2_imPt_ge_quad t ht
  have h3 := theta3_imPt_ge t ht
  have h4 := theta4_pow_four_imPt_pos t ht
  have h2_pos : 0 < (theta2 (imPt t ht)).re := lt_of_lt_of_le (by positivity) h2.2
  have h3_pos : 0 < (theta3 (imPt t ht)).re := lt_of_lt_of_le (by positivity) h3.2
  set U : ℝ := (theta2 (imPt t ht)).re ^ 4
  set V : ℝ := (theta3 (imPt t ht)).re ^ 4
  set W : ℝ := (theta4 (imPt t ht) ^ 4).re
  have hU : 0 < U := by positivity
  have hV : 0 < V := by positivity
  have hW : 0 < W := h4.2
  have h2c : theta2 (imPt t ht) ^ 4 = (U : ℂ) := by
    have : theta2 (imPt t ht) = ((theta2 (imPt t ht)).re : ℂ) := Complex.ext rfl h2.1
    rw [this]; simp [U]
  have h3c : theta3 (imPt t ht) ^ 4 = (V : ℂ) := by
    have : theta3 (imPt t ht) = ((theta3 (imPt t ht)).re : ℂ) := Complex.ext rfl h3.1
    rw [this]; simp [V]
  have h4c : theta4 (imPt t ht) ^ 4 = (W : ℂ) := Complex.ext rfl h4.1
  have hpsi : psiI24 (imPt t ht) =
      (((65536 * U * (2 * U ^ 2 + 7 * U * W + 7 * W ^ 2) / (V ^ 4 * W ^ 4) : ℝ)) : ℂ) := by
    unfold psiI24
    rw [show theta2 (imPt t ht) ^ 8 = (theta2 (imPt t ht) ^ 4) ^ 2 by ring,
      show theta3 (imPt t ht) ^ 16 = (theta3 (imPt t ht) ^ 4) ^ 4 by ring,
      show theta4 (imPt t ht) ^ 8 = (theta4 (imPt t ht) ^ 4) ^ 2 by ring,
      show theta4 (imPt t ht) ^ 16 = (theta4 (imPt t ht) ^ 4) ^ 4 by ring,
      h2c, h3c, h4c]
    push_cast; rfl
  rw [hpsi, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

/-- Inversion relation `ψ_S24(it) = t¹⁰ ψ_I24(i/t)` on the positive imaginary axis. -/
theorem psiS24_imPt_eq_pow_ten_mul_psiI24 (t : ℝ) (ht : 0 < t) :
    psiS24 (imPt t ht) = ((t ^ 10 : ℝ) : ℂ) * psiI24 (imPt t⁻¹ (inv_pos.mpr ht)) := by
  have hS : ModularGroup.S • imPt t ht = imPt t⁻¹ (inv_pos.mpr ht) := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.modular_S_smul, coe_imPt]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp; simp [Complex.I_sq]
  have h := z_pow_ten_mul_psiI24_S_smul (imPt t ht)
  rw [hS] at h
  have hz10 : (imPt t ht : ℂ) ^ 10 = ((-(t ^ 10) : ℝ) : ℂ) := by
    simp only [coe_imPt]; push_cast
    have hI10 : (I : ℂ) ^ 10 = -1 := by
      calc (I : ℂ) ^ 10 = ((I : ℂ) ^ 2) ^ 5 := by ring
        _ = (-1) ^ 5 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    rw [mul_pow, hI10]; ring
  rw [hz10] at h; push_cast at h ⊢; linear_combination h

/-- Strict positivity of `ψ_S24(it) > 0` on the positive imaginary axis. -/
theorem psiS24_imPt_pos (t : ℝ) (ht : 0 < t) :
    (psiS24 (imPt t ht)).im = 0 ∧ 0 < (psiS24 (imPt t ht)).re := by
  have hI := psiI24_imPt_pos t⁻¹ (inv_pos.mpr ht)
  rw [psiS24_imPt_eq_pow_ten_mul_psiI24 t ht, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
    hI.1, mul_zero]
  exact ⟨rfl, mul_pos (pow_pos ht 10) hI.2⟩

/-- Real-part `S`-inversion identity for `φ₂₄` on the positive imaginary axis:
`-t¹⁰ φ₂₄(i/t) = -t² φ₂₄(it) + (12 / π) t φ₋₁₀(it) - (36 / π²) φ₋₁₂(it)`. -/
theorem phi24_S_imPt_re (t : ℝ) (ht : 0 < t) :
    -(t ^ 10) * (phi24 (imPt t⁻¹ (inv_pos.mpr ht))).re =
      -(t ^ 2) * (phi24 (imPt t ht)).re + (12 / π) * t * (phiM10 (imPt t ht)).re -
        (36 / π ^ 2) * (phiM12 (imPt t ht)).re := by
  have hS : ModularGroup.S • imPt t ht = imPt t⁻¹ (inv_pos.mpr ht) := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.modular_S_smul, coe_imPt]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp; simp [Complex.I_sq]
  have h := z_pow_ten_mul_phi24_S_smul (imPt t ht)
  rw [hS] at h
  have hz10 : (imPt t ht : ℂ) ^ 10 = ((-(t ^ 10) : ℝ) : ℂ) := by
    simp only [coe_imPt]; push_cast
    have hI10 : (I : ℂ) ^ 10 = -1 := by
      calc (I : ℂ) ^ 10 = ((I : ℂ) ^ 2) ^ 5 := by ring
        _ = (-1) ^ 5 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    rw [mul_pow, hI10]; ring
  have hz2 : (imPt t ht : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
    simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hz1 : (12 * I / (π : ℂ)) * (imPt t ht : ℂ) = (((-(12 / π) * t : ℝ)) : ℂ) := by
    simp only [coe_imPt]; push_cast
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp; ring_nf; simp only [Complex.I_sq]; ring
  have h36 : (36 / (π : ℂ) ^ 2) = (((36 / π ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
  rw [hz10, hz2, hz1, h36] at h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.re_ofReal_mul] at hre
  linarith

/-- Imaginary-axis Laplace kernel for `ĝ₂₄`:
`B24(t) = (π / 113218560) (-t¹⁰ φ₂₄(i/t)) + (1 / (262080 π)) ψ_S24(it)`. -/
def B24 (t : ℝ) (ht : 0 < t) : ℝ :=
  (π / 113218560) * (-(t ^ 10) * (phi24 (imPt t⁻¹ (inv_pos.mpr ht))).re) +
    (1 / (262080 * π)) * (psiS24 (imPt t ht)).re

/-- Imaginary-axis Laplace kernel for `g₂₄`:
`G24(t) = (π / 113218560) (-t¹⁰ φ₂₄(i/t)) - (1 / (262080 π)) ψ_S24(it)`. -/
def G24 (t : ℝ) (ht : 0 < t) : ℝ :=
  (π / 113218560) * (-(t ^ 10) * (phi24 (imPt t⁻¹ (inv_pos.mpr ht))).re) -
    (1 / (262080 * π)) * (psiS24 (imPt t ht)).re

/-! #### Tight imaginary-axis Eisenstein bounds for `s ≥ 10 / 11` -/

private lemma nat_add4_sq_le (n : ℕ) : (n + 4 : ℝ) ^ 2 ≤ 16 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) + 4 : ℝ) ^ 2 ≤ 2 * (k + 4 : ℝ) ^ 2 := by
      push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    calc ((k + 1 : ℕ) + 4 : ℝ) ^ 2 ≤ 2 * (k + 4 : ℝ) ^ 2 := hstep
      _ ≤ 2 * (16 * (2 : ℝ) ^ k) := by gcongr
      _ = 16 * (2 : ℝ) ^ (k + 1) := by ring

private lemma nat_add4_pow4_le (n : ℕ) : (n + 4 : ℝ) ^ 4 ≤ 256 * (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) + 4 : ℝ) ^ 4 ≤ 3 * (k + 4 : ℝ) ^ 4 := by
      push_cast
      have hdiff : 3 * ((k : ℝ) + 4) ^ 4 - ((k : ℝ) + 1 + 4) ^ 4 =
          2 * (k : ℝ) ^ 4 + 28 * (k : ℝ) ^ 3 + 138 * (k : ℝ) ^ 2 + 268 * (k : ℝ) + 143 := by ring
      have hnn : 0 ≤ 2 * (k : ℝ) ^ 4 + 28 * (k : ℝ) ^ 3 + 138 * (k : ℝ) ^ 2 +
          268 * (k : ℝ) + 143 := by positivity
      linarith
    calc ((k + 1 : ℕ) + 4 : ℝ) ^ 4 ≤ 3 * (k + 4 : ℝ) ^ 4 := hstep
      _ ≤ 3 * (256 * (3 : ℝ) ^ k) := by gcongr
      _ = 256 * (3 : ℝ) ^ (k + 1) := by ring

private lemma nat_add4_pow6_le (n : ℕ) : (n + 4 : ℝ) ^ 6 ≤ 4096 * (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) + 4 : ℝ) ^ 6 ≤ 4 * (k + 4 : ℝ) ^ 6 := by
      push_cast
      have hdiff : 4 * ((k : ℝ) + 4) ^ 6 - ((k : ℝ) + 1 + 4) ^ 6 =
          3 * (k : ℝ) ^ 6 + 66 * (k : ℝ) ^ 5 + 585 * (k : ℝ) ^ 4 + 2620 * (k : ℝ) ^ 3 +
          5985 * (k : ℝ) ^ 2 + 5826 * (k : ℝ) + 759 := by ring
      have hnn : 0 ≤ 3 * (k : ℝ) ^ 6 + 66 * (k : ℝ) ^ 5 + 585 * (k : ℝ) ^ 4 +
          2620 * (k : ℝ) ^ 3 + 5985 * (k : ℝ) ^ 2 + 5826 * (k : ℝ) + 759 := by positivity
      linarith
    calc ((k + 1 : ℕ) + 4 : ℝ) ^ 6 ≤ 4 * (k + 4 : ℝ) ^ 6 := hstep
      _ ≤ 4 * (4096 * (4 : ℝ) ^ k) := by gcongr
      _ = 4096 * (4 : ℝ) ^ (k + 1) := by ring

private lemma tsum_sigma_tail3_real_bounds {k : ℕ} {C r : ℝ}
    (hpow : ∀ n : ℕ, (n + 4 : ℝ) ^ (k + 1) ≤ C * r ^ n) (hr : 0 ≤ r)
    {s : ℝ} (hsmall : r * Real.exp (-2 * π * s) < 1) :
    let q := Real.exp (-2 * π * s)
    let S := ∑' n : ℕ, (ArithmeticFunction.sigma k (n + 3) : ℝ) * q ^ (n + 3)
    (ArithmeticFunction.sigma k 3 : ℝ) * q ^ 3 ≤ S ∧
      S ≤ ((ArithmeticFunction.sigma k 3 : ℝ) + C * q / (1 - r * q)) * q ^ 3 := by
  intro q S
  have hq_pos : 0 < q := Real.exp_pos _
  have hle4 : ∀ n : ℕ, (ArithmeticFunction.sigma k (n + 4) : ℝ) * q ^ (n + 4) ≤
      C * q ^ 4 * (r * q) ^ n := by
    intro n
    have hsig : (ArithmeticFunction.sigma k (n + 4) : ℝ) ≤ (n + 4 : ℝ) ^ (k + 1) := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ k (n + 4)
    calc (ArithmeticFunction.sigma k (n + 4) : ℝ) * q ^ (n + 4)
        ≤ (C * r ^ n) * q ^ (n + 4) := by gcongr; exact hsig.trans (hpow n)
      _ = C * q ^ 4 * (r * q) ^ n := by rw [pow_add, mul_pow]; ring
  have hgeom : Summable fun n : ℕ => C * q ^ 4 * (r * q) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hsmall).mul_left _
  have hsum4 : Summable fun n : ℕ => (ArithmeticFunction.sigma k (n + 4) : ℝ) * q ^ (n + 4) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle4 hgeom
  have hsum3 : Summable fun n : ℕ => (ArithmeticFunction.sigma k (n + 3) : ℝ) * q ^ (n + 3) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.add_assoc] using hsum4)
  have hsplit : S = (ArithmeticFunction.sigma k 3 : ℝ) * q ^ 3 +
      ∑' n : ℕ, (ArithmeticFunction.sigma k (n + 4) : ℝ) * q ^ (n + 4) := by
    simpa only [S, zero_add] using hsum3.tsum_eq_zero_add
  rw [hsplit]
  have htail_nn : 0 ≤ ∑' n : ℕ, (ArithmeticFunction.sigma k (n + 4) : ℝ) * q ^ (n + 4) :=
    tsum_nonneg fun _ => by positivity
  have htail_ub : ∑' n : ℕ, (ArithmeticFunction.sigma k (n + 4) : ℝ) * q ^ (n + 4) ≤
      C * q ^ 4 / (1 - r * q) := by
    calc ∑' n : ℕ, (ArithmeticFunction.sigma k (n + 4) : ℝ) * q ^ (n + 4)
        ≤ ∑' n : ℕ, C * q ^ 4 * (r * q) ^ n := hsum4.tsum_le_tsum hle4 hgeom
      _ = C * q ^ 4 / (1 - r * q) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hsmall]; ring
  refine ⟨by linarith, ?_⟩
  have heq : C * q ^ 4 / (1 - r * q) = (C * q / (1 - r * q)) * q ^ 3 := by ring
  linarith

private lemma E2_E4_E6_imPt_tail3_bounds {s : ℝ} (hs : 10 / 11 ≤ s) :
    let z : ℍ := imPt s (by linarith)
    let q : ℝ := Real.exp (-2 * π * s)
    ∃ r2 r4 r6 : ℝ,
      (96 ≤ r2 ∧ r2 ≤ 98) ∧ (6720 ≤ r4 ∧ r4 ≤ 7000) ∧ (122976 ≤ r6 ∧ r6 ≤ 131000) ∧
      (E2 z).re = 1 - 24 * q - 72 * q ^ 2 - r2 * q ^ 3 ∧
      (E₄ z).re = 1 + 240 * q + 2160 * q ^ 2 + r4 * q ^ 3 ∧
      (E₆ z).re = 1 - 504 * q - 16632 * q ^ 2 - r6 * q ^ 3 := by
  intro z q
  have ha_lt : Real.exp (-π * s) < 576 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_ten_pi_div_eleven_lt
  have ha_pos : 0 < Real.exp (-π * s) := Real.exp_pos _
  have hq_sq : q = Real.exp (-π * s) ^ 2 := by
    simp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_lt : q < 332 / 100000 := by rw [hq_sq]; nlinarith
  have hq_pos : 0 < q := Real.exp_pos _
  have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
  have hqc : cexp (2 * π * I * (z : ℂ)) = (q : ℂ) := by
    simp only [q, z, coe_imPt, Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  set S1 : ℝ := ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 3) : ℝ) * q ^ (n + 3)
  set S3 : ℝ := ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℝ) * q ^ (n + 3)
  set S5 : ℝ := ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℝ) * q ^ (n + 3)
  have hS1 := tsum_sigma_tail3_real_bounds (k := 1) nat_add4_sq_le (by norm_num) (by linarith)
  have hS3 := tsum_sigma_tail3_real_bounds (k := 3) nat_add4_pow4_le (by norm_num) (by linarith)
  have hS5 := tsum_sigma_tail3_real_bounds (k := 5) nat_add4_pow6_le (by norm_num) (by linarith)
  have hs13 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have hs33 : ArithmeticFunction.sigma 3 3 = 28 := by decide
  have hs53 : ArithmeticFunction.sigma 5 3 = 244 := by decide
  dsimp only at hS1 hS3 hS5
  rw [hs13] at hS1; rw [hs33] at hS3; rw [hs53] at hS5
  change ((4 : ℕ) : ℝ) * q ^ 3 ≤ S1 ∧ S1 ≤ (((4 : ℕ) : ℝ) + 16 * q / (1 - 2 * q)) * q ^ 3 at hS1
  change ((28 : ℕ) : ℝ) * q ^ 3 ≤ S3 ∧ S3 ≤ (((28 : ℕ) : ℝ) + 256 * q / (1 - 3 * q)) * q ^ 3 at hS3
  change ((244 : ℕ) : ℝ) * q ^ 3 ≤ S5 ∧
    S5 ≤ (((244 : ℕ) : ℝ) + 4096 * q / (1 - 4 * q)) * q ^ 3 at hS5
  rw [Nat.cast_ofNat] at hS1 hS3 hS5
  have hE2_re : (E2 z).re = 1 - 24 * q - 72 * q ^ 2 - 24 * S1 := by
    have h := E2_sub_quad_eq_tail z
    rw [hqc] at h
    have hts : (∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 3) : ℂ) * (q : ℂ) ^ (n + 3)) =
        (S1 : ℂ) := by simp only [S1]; rw [Complex.ofReal_tsum]; push_cast; rfl
    rw [hts] at h
    have hre := congrArg Complex.re h
    have h1 : (1 - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2) = (((1 - 24 * q - 72 * q ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    have h2 : (-24 * (S1 : ℂ)) = (((-24 * S1 : ℝ)) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    linarith
  have hE4_re : (E₄ z).re = 1 + 240 * q + 2160 * q ^ 2 + 240 * S3 := by
    have h := E₄_sub_quad_eq_tail z
    rw [hqc] at h
    have hts : (∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) * (q : ℂ) ^ (n + 3)) =
        (S3 : ℂ) := by simp only [S3]; rw [Complex.ofReal_tsum]; push_cast; rfl
    rw [hts] at h
    have hre := congrArg Complex.re h
    have h1 : (1 + 240 * (q : ℂ) + 2160 * (q : ℂ) ^ 2) =
        (((1 + 240 * q + 2160 * q ^ 2 : ℝ)) : ℂ) := by push_cast; ring
    have h2 : (240 * (S3 : ℂ)) = (((240 * S3 : ℝ)) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    linarith
  have hE6_re : (E₆ z).re = 1 - 504 * q - 16632 * q ^ 2 - 504 * S5 := by
    have h := E₆_sub_quad_eq_tail z
    rw [hqc] at h
    have hts : (∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) * (q : ℂ) ^ (n + 3)) =
        (S5 : ℂ) := by simp only [S5]; rw [Complex.ofReal_tsum]; push_cast; rfl
    rw [hts] at h
    have hre := congrArg Complex.re h
    have h1 : (1 - 504 * (q : ℂ) - 16632 * (q : ℂ) ^ 2) =
        (((1 - 504 * q - 16632 * q ^ 2 : ℝ)) : ℂ) := by push_cast; ring
    have h2 : (-504 * (S5 : ℂ)) = (((-504 * S5 : ℝ)) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    linarith
  refine ⟨24 * S1 / q ^ 3, 240 * S3 / q ^ 3, 504 * S5 / q ^ 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hhi : 16 * q / (1 - 2 * q) ≤ 2 / 24 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    constructor
    · rw [le_div_iff₀ hq3_pos]; linarith [hS1.1]
    · rw [div_le_iff₀ hq3_pos]
      have h1 : S1 ≤ (4 + 2 / 24) * q ^ 3 :=
        hS1.2.trans (mul_le_mul_of_nonneg_right (by linarith) hq3_pos.le)
      linarith
  · have hhi : 256 * q / (1 - 3 * q) ≤ 280 / 240 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    constructor
    · rw [le_div_iff₀ hq3_pos]; linarith [hS3.1]
    · rw [div_le_iff₀ hq3_pos]
      have h1 : S3 ≤ (28 + 280 / 240) * q ^ 3 :=
        hS3.2.trans (mul_le_mul_of_nonneg_right (by linarith) hq3_pos.le)
      linarith
  · have hhi : 4096 * q / (1 - 4 * q) ≤ 8024 / 504 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    constructor
    · rw [le_div_iff₀ hq3_pos]; linarith [hS5.1]
    · rw [div_le_iff₀ hq3_pos]
      have h1 : S5 ≤ (244 + 8024 / 504) * q ^ 3 :=
        hS5.2.trans (mul_le_mul_of_nonneg_right (by linarith) hq3_pos.le)
      linarith
  · rw [div_mul_cancel₀ _ hq3_pos.ne']; exact hE2_re
  · rw [div_mul_cancel₀ _ hq3_pos.ne']; exact hE4_re
  · rw [div_mul_cancel₀ _ hq3_pos.ne']; exact hE6_re

private lemma A_B_P16_imPt_bounds {s : ℝ} (hs : 10 / 11 ≤ s) :
    let z : ℍ := imPt s (by linarith)
    let q : ℝ := Real.exp (-2 * π * s)
    let A : ℝ := (E2 z).re * (E₄ z).re - (E₆ z).re
    let B : ℝ := (E2 z).re * (E₆ z).re - (E₄ z).re ^ 2
    let P16 : ℝ := 49 * (E₄ z).re * A ^ 2 - 25 * B ^ 2
    ∃ A3 B3 : ℝ,
      (59000 ≤ A3 ∧ A3 ≤ 69000) ∧ (-760000 ≤ B3 ∧ B3 ≤ -737000) ∧
      A = q * (720 + 12960 * q + A3 * q ^ 2) ∧
      B = q * (-1008 - 66528 * q + B3 * q ^ 2) ∧
      3100000000 * q ^ 3 ≤ P16 ∧ P16 ≤ 4660000000 * q ^ 3 := by
  intro z q A B P16
  have ha_lt : Real.exp (-π * s) < 576 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_ten_pi_div_eleven_lt
  have ha_pos : 0 < Real.exp (-π * s) := Real.exp_pos _
  have hq_sq : q = Real.exp (-π * s) ^ 2 := by
    simp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_lt : q < 332 / 100000 := by rw [hq_sq]; nlinarith
  have hq_pos : 0 < q := Real.exp_pos _
  have hq2_lt : q ^ 2 < 12 / 1000000 := by nlinarith
  have hq3_lt : q ^ 3 < 4 / 100000000 := by nlinarith [sq_nonneg q]
  obtain ⟨r2, r4, r6, ⟨hr2l, hr2h⟩, ⟨hr4l, hr4h⟩, ⟨hr6l, hr6h⟩, hE2, hE4, hE6⟩ :=
    E2_E4_E6_imPt_tail3_bounds hs
  change (E2 z).re = 1 - 24 * q - 72 * q ^ 2 - r2 * q ^ 3 at hE2
  change (E₄ z).re = 1 + 240 * q + 2160 * q ^ 2 + r4 * q ^ 3 at hE4
  change (E₆ z).re = 1 - 504 * q - 16632 * q ^ 2 - r6 * q ^ 3 at hE6
  set A3 : ℝ := (r4 - r2 + r6 - 69120) + (-155520 - 24 * r4 - 240 * r2) * q +
    (-72 * r4 - 2160 * r2) * q ^ 2 - r2 * r4 * q ^ 3
  set B3 : ℝ := (-601344 - r6 - r2 - 2 * r4) + (-3468096 + 24 * r6 + 504 * r2 - 480 * r4) * q +
    (72 * r6 + 16632 * r2 - 4320 * r4) * q ^ 2 + (r2 * r6 - r4 ^ 2) * q ^ 3
  have hA_eq : A = q * (720 + 12960 * q + A3 * q ^ 2) := by
    simp only [A, A3, hE2, hE4, hE6]; ring
  have hB_eq : B = q * (-1008 - 66528 * q + B3 * q ^ 2) := by
    simp only [B, B3, hE2, hE4, hE6]; ring
  have hA3_bounds : 59000 ≤ A3 ∧ A3 ≤ 69000 := by
    have h0_lo : 60478 ≤ r4 - r2 + r6 - 69120 := by linarith
    have h0_hi : r4 - r2 + r6 - 69120 ≤ 68784 := by linarith
    have h1_lo : -350000 ≤ -155520 - 24 * r4 - 240 * r2 := by linarith
    have h1_hi : -155520 - 24 * r4 - 240 * r2 ≤ 0 := by linarith
    have h2_lo : -800000 ≤ -72 * r4 - 2160 * r2 := by linarith
    have h2_hi : -72 * r4 - 2160 * r2 ≤ 0 := by linarith
    have h3_hi : r2 * r4 ≤ 98 * 7000 := mul_le_mul hr2h hr4h (by linarith) (by norm_num)
    have ht1_lo : -350000 * (332 / 100000) ≤ (-155520 - 24 * r4 - 240 * r2) * q :=
      le_trans (mul_le_mul_of_nonpos_left hq_lt.le (by norm_num))
        (mul_le_mul_of_nonneg_right h1_lo hq_pos.le)
    have ht1_hi : (-155520 - 24 * r4 - 240 * r2) * q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1_hi hq_pos.le
    have ht2_lo : -800000 * (12 / 1000000) ≤ (-72 * r4 - 2160 * r2) * q ^ 2 :=
      le_trans (mul_le_mul_of_nonpos_left hq2_lt.le (by norm_num))
        (mul_le_mul_of_nonneg_right h2_lo (sq_nonneg q))
    have ht2_hi : (-72 * r4 - 2160 * r2) * q ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h2_hi (sq_nonneg q)
    have ht3_lo : 0 ≤ r2 * r4 * q ^ 3 := by positivity
    have ht3_hi : r2 * r4 * q ^ 3 ≤ 98 * 7000 * (4 / 100000000) :=
      mul_le_mul h3_hi hq3_lt.le (pow_nonneg hq_pos.le 3) (by norm_num)
    exact ⟨by simp only [A3]; linarith, by simp only [A3]; linarith⟩
  have hB3_bounds : -760000 ≤ B3 ∧ B3 ≤ -737000 := by
    have h0_lo : -746442 ≤ -601344 - r6 - r2 - 2 * r4 := by linarith
    have h0_hi : -601344 - r6 - r2 - 2 * r4 ≤ -737856 := by linarith
    have h1_lo : -3900000 ≤ -3468096 + 24 * r6 + 504 * r2 - 480 * r4 := by linarith
    have h1_hi : -3468096 + 24 * r6 + 504 * r2 - 480 * r4 ≤ 0 := by linarith
    have h2_lo : -25000000 ≤ 72 * r6 + 16632 * r2 - 4320 * r4 := by linarith
    have h2_hi : 72 * r6 + 16632 * r2 - 4320 * r4 ≤ 0 := by linarith
    have hr26_lo : 96 * 122976 ≤ r2 * r6 := mul_le_mul hr2l hr6l (by norm_num) (by linarith)
    have hr26_hi : r2 * r6 ≤ 98 * 131000 := mul_le_mul hr2h hr6h (by linarith) (by norm_num)
    have hr4sq_lo : 6720 ^ 2 ≤ r4 ^ 2 := pow_le_pow_left₀ (by norm_num) hr4l 2
    have hr4sq_hi : r4 ^ 2 ≤ 7000 ^ 2 := pow_le_pow_left₀ (by linarith) hr4h 2
    have h3_lo : -50000000 ≤ r2 * r6 - r4 ^ 2 := by linarith
    have h3_hi : r2 * r6 - r4 ^ 2 ≤ 0 := by linarith
    have ht1_lo : -3900000 * (332 / 100000) ≤
        (-3468096 + 24 * r6 + 504 * r2 - 480 * r4) * q :=
      le_trans (mul_le_mul_of_nonpos_left hq_lt.le (by norm_num))
        (mul_le_mul_of_nonneg_right h1_lo hq_pos.le)
    have ht1_hi : (-3468096 + 24 * r6 + 504 * r2 - 480 * r4) * q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1_hi hq_pos.le
    have ht2_lo : -25000000 * (12 / 1000000) ≤
        (72 * r6 + 16632 * r2 - 4320 * r4) * q ^ 2 :=
      le_trans (mul_le_mul_of_nonpos_left hq2_lt.le (by norm_num))
        (mul_le_mul_of_nonneg_right h2_lo (sq_nonneg q))
    have ht2_hi : (72 * r6 + 16632 * r2 - 4320 * r4) * q ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h2_hi (sq_nonneg q)
    have ht3_lo : -50000000 * (4 / 100000000) ≤ (r2 * r6 - r4 ^ 2) * q ^ 3 :=
      le_trans (mul_le_mul_of_nonpos_left hq3_lt.le (by norm_num))
        (mul_le_mul_of_nonneg_right h3_lo (pow_nonneg hq_pos.le 3))
    have ht3_hi : (r2 * r6 - r4 ^ 2) * q ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h3_hi (pow_nonneg hq_pos.le 3)
    exact ⟨by simp only [B3]; linarith, by simp only [B3]; linarith⟩
  set Aq : ℝ := 720 + 12960 * q + A3 * q ^ 2
  set Bq : ℝ := -1008 - 66528 * q + B3 * q ^ 2
  set E4q : ℝ := 240 + 2160 * q + r4 * q ^ 2
  set C75 : ℝ := -241920 + (7 * A3 + 5 * B3) * q
  have hP16_eq : P16 = q ^ 3 * (49 * E4q * Aq ^ 2 + (7 * Aq - 5 * Bq) * C75) := by
    have hE4_q : (E₄ z).re = 1 + q * E4q := by simp only [E4q, hE4]; ring
    have h7A5B : 7 * A + 5 * B = q ^ 2 * C75 := by
      rw [hA_eq, hB_eq]; simp only [C75]; ring
    have h7A5Bm : 7 * A - 5 * B = q * (7 * Aq - 5 * Bq) := by
      rw [hA_eq, hB_eq]; simp only [Aq, Bq]; ring
    have hid : P16 = 49 * ((E₄ z).re - 1) * A ^ 2 + (7 * A - 5 * B) * (7 * A + 5 * B) := by
      simp only [P16]; ring
    rw [hid, hE4_q, h7A5B, h7A5Bm, hA_eq]
    simp only [Aq]; ring
  have hAq_lo : 720 ≤ Aq := by
    have h1 : 0 ≤ A3 * q ^ 2 := mul_nonneg (by linarith [hA3_bounds.1]) (sq_nonneg q)
    simp only [Aq]; linarith
  have hAq_hi : Aq ≤ 764 := by
    have h1 : A3 * q ^ 2 ≤ 69000 * (12 / 1000000) :=
      mul_le_mul hA3_bounds.2 hq2_lt.le (sq_nonneg q) (by norm_num)
    simp only [Aq]; linarith
  have hBq_lo : -1238 ≤ Bq := by
    have h1 : -760000 * (12 / 1000000) ≤ B3 * q ^ 2 :=
      le_trans (mul_le_mul_of_nonpos_left hq2_lt.le (by norm_num))
        (mul_le_mul_of_nonneg_right hB3_bounds.1 (sq_nonneg q))
    simp only [Bq]; linarith
  have hBq_hi : Bq ≤ -1008 := by
    have h1 : B3 * q ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hB3_bounds.2]) (sq_nonneg q)
    simp only [Bq]; linarith
  have hE4q_lo : 240 ≤ E4q := by
    have h1 : 0 ≤ r4 * q ^ 2 := mul_nonneg (by linarith) (sq_nonneg q)
    simp only [E4q]; linarith
  have hE4q_hi : E4q ≤ 248 := by
    have h1 : r4 * q ^ 2 ≤ 7000 * (12 / 1000000) :=
      mul_le_mul hr4h hq2_lt.le (sq_nonneg q) (by norm_num)
    simp only [E4q]; linarith
  have hC75_lo : -253200 ≤ C75 := by
    have hcoef : -3387000 ≤ 7 * A3 + 5 * B3 := by linarith [hA3_bounds.1, hB3_bounds.1]
    have h1 : -3387000 * (332 / 100000) ≤ (7 * A3 + 5 * B3) * q :=
      le_trans (mul_le_mul_of_nonpos_left hq_lt.le (by norm_num))
        (mul_le_mul_of_nonneg_right hcoef hq_pos.le)
    simp only [C75]; linarith
  have hC75_hi : C75 ≤ -241920 := by
    have hcoef : 7 * A3 + 5 * B3 ≤ 0 := by linarith [hA3_bounds.2, hB3_bounds.2]
    have h1 : (7 * A3 + 5 * B3) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoef hq_pos.le
    simp only [C75]; linarith
  have hD75_lo : 10080 ≤ 7 * Aq - 5 * Bq := by linarith
  have hD75_hi : 7 * Aq - 5 * Bq ≤ 11538 := by linarith
  have hT1_lo : 6096384000 ≤ 49 * E4q * Aq ^ 2 := by
    have hsq : 720 ^ 2 ≤ Aq ^ 2 := pow_le_pow_left₀ (by norm_num) hAq_lo 2
    have h1 : (49 * 240) * 720 ^ 2 ≤ (49 * E4q) * Aq ^ 2 :=
      mul_le_mul (by linarith) hsq (by norm_num) (by linarith)
    linarith
  have hT1_hi : 49 * E4q * Aq ^ 2 ≤ 7094000000 := by
    have hsq : Aq ^ 2 ≤ 764 ^ 2 := pow_le_pow_left₀ (by linarith) hAq_hi 2
    have h1 : (49 * E4q) * Aq ^ 2 ≤ (49 * 248) * 764 ^ 2 :=
      mul_le_mul (by linarith) hsq (sq_nonneg Aq) (by norm_num)
    linarith
  have hT2_lo : -2921500000 ≤ (7 * Aq - 5 * Bq) * C75 := by
    have h1 : 11538 * (-253200) ≤ (7 * Aq - 5 * Bq) * C75 :=
      le_trans (mul_le_mul_of_nonpos_right hD75_hi (by norm_num))
        (mul_le_mul_of_nonneg_left hC75_lo (by linarith))
    linarith
  have hT2_hi : (7 * Aq - 5 * Bq) * C75 ≤ -2438500000 := by
    have h1 : (7 * Aq - 5 * Bq) * C75 ≤ 10080 * (-241920) :=
      le_trans (mul_le_mul_of_nonneg_left hC75_hi (by linarith))
        (mul_le_mul_of_nonpos_right hD75_lo (by norm_num))
    linarith
  refine ⟨A3, B3, hA3_bounds, hB3_bounds, hA_eq, hB_eq, ?_, ?_⟩
  · rw [hP16_eq]
    have hsum : 3100000000 ≤ 49 * E4q * Aq ^ 2 + (7 * Aq - 5 * Bq) * C75 := by linarith
    linarith [mul_le_mul_of_nonneg_left hsum (pow_nonneg hq_pos.le 3)]
  · rw [hP16_eq]
    have hsum : 49 * E4q * Aq ^ 2 + (7 * Aq - 5 * Bq) * C75 ≤ 4660000000 := by
      linarith only [hT1_hi, hT2_hi]
    linarith only [mul_le_mul_of_nonneg_left hsum (pow_nonneg hq_pos.le 3)]

/-! #### Small-`t` positivity (`0 < t ≤ 11 / 10`) for both `B24` and `G24` -/

private lemma B24_and_G24_small_t {t : ℝ} (ht : 0 < t) (hle : t ≤ 11 / 10) :
    0 ≤ B24 t ht ∧ G24 t ht ≤ 0 := by
  have hpi_hi : π < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  set s : ℝ := t⁻¹
  have hs0 : 0 < s := inv_pos.mpr ht
  have hs : 10 / 11 ≤ s := by
    have h1 : (10 / 11 : ℝ) = (11 / 10)⁻¹ := by norm_num
    rw [h1]; exact inv_anti₀ ht hle
  set z : ℍ := imPt s hs0
  set a : ℝ := Real.exp (-π * s)
  set q : ℝ := a ^ 2
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 576 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_ten_pi_div_eleven_lt
  have hq_eq : q = Real.exp (-2 * π * s) := by
    simp only [q, a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_lt : q < 332 / 100000 := by nlinarith
  have h2 := theta2_imPt_ge_quad s hs0
  have h3 := theta3_imPt_ge s hs0
  have h4 := theta4_imPt_bounds s hs0
  have hΔ := discriminant_imPt_pos s hs0
  set U : ℝ := (theta2 z).re ^ 4
  set V : ℝ := (theta3 z).re ^ 4
  set W : ℝ := (theta4 z).re ^ 4
  have h2_pos : 0 < (theta2 z).re := lt_of_lt_of_le (by positivity) h2.2
  have h3_pos : 0 < (theta3 z).re := lt_of_lt_of_le (by positivity) h3.2
  have h4_pos : 0 < (theta4 z).re := by linarith [h4.2.1]
  have hU_ge : 16 * a ≤ U := by
    have h2_simple : 2 * Real.exp (-π * s / 4) ≤ (theta2 z).re := by
      have : 2 * Real.exp (-π * s / 4) ≤
          2 * Real.exp (-π * s / 4) * (1 + Real.exp (-2 * π * s)) := by
        nlinarith [Real.exp_pos (-π * s / 4), Real.exp_pos (-2 * π * s)]
      exact this.trans h2.2
    have hp : (2 * Real.exp (-π * s / 4)) ^ 4 ≤ U := pow_le_pow_left₀ (by positivity) h2_simple 4
    have heq : (2 * Real.exp (-π * s / 4)) ^ 4 = 16 * a := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : (4 : ℕ) * (-π * s / 4) = -π * s := by push_cast; ring
      rw [harg, show (2 : ℝ) ^ 4 = 16 by norm_num]
    linarith
  have hVW_ge : 1 - 32 * q ≤ V * W := by
    have hprod : 1 - 4 * q ≤ (theta3 z).re * (theta4 z).re := by
      have h1 : (1 + 2 * a) * (1 - 2 * a) ≤ (theta3 z).re * (theta4 z).re :=
        mul_le_mul h3.2 h4.2.1 (by linarith) (by linarith)
      have heq : (1 + 2 * a) * (1 - 2 * a) = 1 - 4 * q := by simp only [q]; ring
      linarith
    have hpow : (1 - 4 * q) ^ 4 ≤ ((theta3 z).re * (theta4 z).re) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hprod 4
    have hbern : 1 - 32 * q ≤ (1 - 4 * q) ^ 4 := by
      have hid : (1 - 4 * q) ^ 4 - (1 - 32 * q) =
          16 * q + 96 * q ^ 2 - 256 * q ^ 3 + 256 * q ^ 4 := by ring
      nlinarith [sq_nonneg q, pow_nonneg ha_pos.le 4]
    have hmul : ((theta3 z).re * (theta4 z).re) ^ 4 = V * W := by simp only [V, W]; ring
    linarith
  have h2c : theta2 z = ((theta2 z).re : ℂ) := Complex.ext rfl h2.1
  have h3c : theta3 z = ((theta3 z).re : ℂ) := Complex.ext rfl h3.1
  have h4c : theta4 z = ((theta4 z).re : ℂ) := Complex.ext rfl h4.1
  have hjac : V = U + W := by
    have hj := jacobi_abstruse_identity z
    rw [h2c, h3c, h4c] at hj
    have hre := congrArg Complex.re hj
    simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  -- Express `Δ(is)² * psiI24(is)` and `Δ(is)² * phi24(is)` in ℝ!
  have hΔc : ModularForm.discriminant z = ((ModularForm.discriminant z).re : ℂ) :=
    Complex.ext rfl hΔ.1
  have hE2im := im_eq_zero_of_negConj_eq E2_negConj s hs0
  have hE4im := im_eq_zero_of_negConj_eq E₄_negConj s hs0
  have hE6im := im_eq_zero_of_negConj_eq E₆_negConj s hs0
  have hE2c : E2 z = ((E2 z).re : ℂ) := Complex.ext rfl hE2im
  have hE4c : E₄ z = ((E₄ z).re : ℂ) := Complex.ext rfl hE4im
  have hE6c : E₆ z = ((E₆ z).re : ℂ) := Complex.ext rfl hE6im
  set P16 : ℝ := 49 * (E₄ z).re * ((E2 z).re * (E₄ z).re - (E₆ z).re) ^ 2 -
    25 * ((E2 z).re * (E₆ z).re - (E₄ z).re ^ 2) ^ 2
  set NpsiI : ℝ := U ^ 5 * (2 * U ^ 2 + 7 * U * W + 7 * W ^ 2)
  have hphi_re : (phi24 z).re = P16 / (ModularForm.discriminant z).re ^ 2 := by
    have h : phi24 z = (((P16 / (ModularForm.discriminant z).re ^ 2 : ℝ)) : ℂ) := by
      unfold phi24; rw [hE2c, hE4c, hE6c, hΔc]; simp only [P16]; push_cast; rfl
    rw [h, Complex.ofReal_re]
  have hpsiI_re : (psiI24 z).re = NpsiI / (ModularForm.discriminant z).re ^ 2 := by
    have h := discriminant_sq_mul_psiI24 z
    have hpsiI_im : (psiI24 z).im = 0 := (psiI24_imPt_pos s hs0).1
    have hpsiI_c : psiI24 z = ((psiI24 z).re : ℂ) := Complex.ext rfl hpsiI_im
    rw [hΔc, hpsiI_c, h2c, h4c] at h
    have hre := congrArg Complex.re h
    have hrhs : ((theta2 z).re : ℂ) ^ 20 * (2 * ((theta2 z).re : ℂ) ^ 8 +
        7 * ((theta2 z).re : ℂ) ^ 4 * ((theta4 z).re : ℂ) ^ 4 + 7 * ((theta4 z).re : ℂ) ^ 8) =
        (NpsiI : ℂ) := by simp only [NpsiI, U, W]; push_cast; ring
    rw [hrhs, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re] at hre
    have hΔ2_pos : 0 < (ModularForm.discriminant z).re ^ 2 := sq_pos_of_pos hΔ.2
    rw [eq_div_iff hΔ2_pos.ne']; linarith
  have hpsiS_re : (psiS24 (imPt t ht)).re = t ^ 10 * (psiI24 z).re := by
    have h := psiS24_imPt_eq_pow_ten_mul_psiI24 t ht
    rw [h, Complex.re_ofReal_mul]
  obtain ⟨_, _, _, _, _, _, hP16_lo, hP16_hi⟩ := A_B_P16_imPt_bounds hs
  change 3100000000 * Real.exp (-2 * π * s) ^ 3 ≤ P16 at hP16_lo
  change P16 ≤ 4660000000 * Real.exp (-2 * π * s) ^ 3 at hP16_hi
  rw [← hq_eq] at hP16_lo hP16_hi
  have hP16_pos : 0 < P16 := lt_of_lt_of_le (by positivity) hP16_lo
  have hpsiS_pos : 0 < (psiS24 (imPt t ht)).re := (psiS24_imPt_pos t ht).2
  have hphi_pos : 0 < (phi24 z).re := by
    rw [hphi_re]; exact div_pos hP16_pos (sq_pos_of_pos hΔ.2)
  -- For `G24`: BOTH terms are strictly negative!
  have hG24 : G24 t ht ≤ 0 := by
    unfold G24
    have h1 : 0 < (π / 113218560) * (t ^ 10 * (phi24 z).re) := by positivity
    have h2 : 0 < (1 / (262080 * π)) * (psiS24 (imPt t ht)).re := by positivity
    linarith only [h1, h2]
  -- For `B24`: compare `432 * NpsiI` vs `π² * P16`!
  have hNpsiI_ge : (16 : ℝ) ^ 5 * 7 * (1 - 32 * (332 / 100000)) * a ^ 5 ≤ NpsiI := by
    have hU5 : (16 * a) ^ 5 ≤ U ^ 5 := pow_le_pow_left₀ (by positivity) hU_ge 5
    have hmid : 7 * (1 - 32 * (332 / 100000)) ≤ 2 * U ^ 2 + 7 * U * W + 7 * W ^ 2 := by
      have hid : 2 * U ^ 2 + 7 * U * W + 7 * W ^ 2 = 2 * U ^ 2 + 7 * (V * W) := by
        rw [hjac]; ring
      have hU2 : 0 ≤ 2 * U ^ 2 := by positivity
      linarith only [hid, hU2, hVW_ge, hq_lt]
    have hmul := mul_le_mul hU5 hmid (by norm_num) (by positivity)
    calc (16 : ℝ) ^ 5 * 7 * (1 - 32 * (332 / 100000)) * a ^ 5
        = (16 * a) ^ 5 * (7 * (1 - 32 * (332 / 100000))) := by ring
      _ ≤ U ^ 5 * (2 * U ^ 2 + 7 * U * W + 7 * W ^ 2) := hmul
  have hP16_a5 : P16 ≤ (4660000000 * (576 / 10000)) * a ^ 5 := by
    have hq3_eq : q ^ 3 = a * a ^ 5 := by simp only [q]; ring
    rw [hq3_eq] at hP16_hi
    have h1 : a * a ^ 5 ≤ (576 / 10000) * a ^ 5 :=
      mul_le_mul_of_nonneg_right ha_lt.le (pow_nonneg ha_pos.le 5)
    linarith only [hP16_hi, h1]
  have hmain : π ^ 2 * P16 ≤ 432 * NpsiI := by
    have hpi2 : π ^ 2 ≤ (31416 / 10000) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
    have h1 : π ^ 2 * P16 ≤ (31416 / 10000) ^ 2 * ((4660000000 * (576 / 10000)) * a ^ 5) :=
      mul_le_mul hpi2 hP16_a5 hP16_pos.le (by positivity)
    have h2 : (31416 / 10000 : ℝ) ^ 2 * (4660000000 * (576 / 10000)) ≤
        432 * ((16 : ℝ) ^ 5 * 7 * (1 - 32 * (332 / 100000))) := by norm_num
    have h3 : (31416 / 10000 : ℝ) ^ 2 * (4660000000 * (576 / 10000)) * a ^ 5 ≤
        432 * ((16 : ℝ) ^ 5 * 7 * (1 - 32 * (332 / 100000)) * a ^ 5) := by
      have hm := mul_le_mul_of_nonneg_right h2 (pow_nonneg ha_pos.le 5)
      linarith only [hm]
    linarith only [h1, h3, hNpsiI_ge]
  have hB24 : 0 ≤ B24 t ht := by
    unfold B24
    rw [hpsiS_re, hphi_re, hpsiI_re]
    have hfac : (π / 113218560) * (-(t ^ 10) * (P16 / (ModularForm.discriminant z).re ^ 2)) +
        (1 / (262080 * π)) * (t ^ 10 * (NpsiI / (ModularForm.discriminant z).re ^ 2)) =
        t ^ 10 / (113218560 * π * (ModularForm.discriminant z).re ^ 2) *
          (432 * NpsiI - π ^ 2 * P16) := by
      have hpi0 : π ≠ 0 := Real.pi_ne_zero
      have hΔ0 : (ModularForm.discriminant z).re ≠ 0 := hΔ.2.ne'
      field_simp; ring
    rw [hfac]
    exact mul_nonneg (div_nonneg (pow_nonneg ht.le 10)
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)))
      (by linarith only [hmain])
  exact ⟨hB24, hG24⟩

/-! #### Exact SOS lower bound `Δ(it)² ψ_S24(it) ≥ 2 - 560 q` for `t ≥ 1` -/

private lemma N_psiS24_imPt_ge {t : ℝ} (ht : 1 ≤ t) :
    let z : ℍ := imPt t (by linarith)
    let q : ℝ := Real.exp (-2 * π * t)
    2 - 560 * q ≤ (ModularForm.discriminant z ^ 2 * psiS24 z).re := by
  intro z q
  have ht0 : 0 < t := by linarith
  set a : ℝ := Real.exp (-π * t)
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 4324 / 100000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_pi_lt
  have hq_sq : q = a ^ 2 := by
    simp only [q, a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 := theta2_imPt_ge_quad t ht0
  have h4 := theta4_imPt_bounds t ht0
  have h2c : theta2 z = ((theta2 z).re : ℂ) := Complex.ext rfl h2.1
  have h4c : theta4 z = ((theta4 z).re : ℂ) := Complex.ext rfl h4.1
  set U : ℝ := (theta2 z).re ^ 4
  set W : ℝ := (theta4 z).re ^ 4
  have hN_eq : (ModularForm.discriminant z ^ 2 * psiS24 z).re =
      W ^ 5 * (2 * W ^ 2 + 7 * U * W + 7 * U ^ 2) := by
    rw [discriminant_sq_mul_psiS24, h2c, h4c]
    have hc : ((theta4 z).re : ℂ) ^ 20 * (2 * ((theta4 z).re : ℂ) ^ 8 +
        7 * ((theta2 z).re : ℂ) ^ 4 * ((theta4 z).re : ℂ) ^ 4 + 7 * ((theta2 z).re : ℂ) ^ 8) =
        (((W ^ 5 * (2 * W ^ 2 + 7 * U * W + 7 * U ^ 2) : ℝ)) : ℂ) := by
      simp only [U, W]; push_cast; ring
    rw [hc, Complex.ofReal_re]
  rw [hN_eq]
  set W0 : ℝ := (1 - 2 * a) ^ 4
  set U1 : ℝ := 16 * a + 64 * a ^ 3
  have hW0_nn : 0 ≤ W0 := by positivity
  have hU1_nn : 0 ≤ U1 := by positivity
  have hW_ge : W0 ≤ W := pow_le_pow_left₀ (by linarith) h4.2.1 4
  have hU_ge : U1 ≤ U := by
    have hp : (2 * Real.exp (-π * t / 4) * (1 + q)) ^ 4 ≤ U :=
      pow_le_pow_left₀ (by positivity) h2.2 4
    have h16a : (2 * Real.exp (-π * t / 4)) ^ 4 = 16 * a := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : (4 : ℕ) * (-π * t / 4) = -π * t := by push_cast; ring
      rw [harg, show (2 : ℝ) ^ 4 = 16 by norm_num]
    have hlow : U1 ≤ (2 * Real.exp (-π * t / 4) * (1 + q)) ^ 4 := by
      rw [mul_pow, h16a, hq_sq]
      have hid : 16 * a * (1 + a ^ 2) ^ 4 - U1 =
          16 * a ^ 5 * (6 + 4 * a ^ 2 + a ^ 4) := by simp only [U1]; ring
      have hnn : 0 ≤ 16 * a ^ 5 * (6 + 4 * a ^ 2 + a ^ 4) := by positivity
      linarith
    exact hlow.trans hp
  -- Monotonicity: `W0⁵ (2 W0² + 7 W0 U1 + 7 U1²) ≤ W⁵ (2 W² + 7 U W + 7 U²)`:
  have hmono : W0 ^ 5 * (2 * W0 ^ 2 + 7 * U1 * W0 + 7 * U1 ^ 2) ≤
      W ^ 5 * (2 * W ^ 2 + 7 * U * W + 7 * U ^ 2) := by
    have hW5 : W0 ^ 5 ≤ W ^ 5 := pow_le_pow_left₀ hW0_nn hW_ge 5
    have hW2 : W0 ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hW0_nn hW_ge 2
    have hU2 : U1 ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hU1_nn hU_ge 2
    have hUW : U1 * W0 ≤ U * W := mul_le_mul hU_ge hW_ge hW0_nn (by linarith)
    exact mul_le_mul hW5 (by linarith) (by positivity) (by positivity)
  -- Iterated degree-4 polynomial lower bounds for `W0²`, `W0⁴`, `W0⁵`, `mid`:
  set pW2 : ℝ := 1 - 16 * a + 112 * a ^ 2 - 448 * a ^ 3 + 1042 * a ^ 4
  set pW4 : ℝ := 1 - 32 * a + 480 * a ^ 2 - 4480 * a ^ 3 + 23107 * a ^ 4
  set pW5 : ℝ := 1 - 40 * a + 760 * a ^ 2 - 9120 * a ^ 3 + 58112 * a ^ 4
  set pMid : ℝ := 2 + 80 * a + 1120 * a ^ 2 + 2240 * a ^ 3 + 9408 * a ^ 4
  have hpW2_nn : 0 ≤ pW2 := by
    have h1 : 0 ≤ 1 - 16 * a := by linarith
    have h2 : 0 ≤ a ^ 2 * (112 - 448 * a) := mul_nonneg (sq_nonneg a) (by linarith)
    have h3 : 0 ≤ 1042 * a ^ 4 := by positivity
    have hid : pW2 = (1 - 16 * a) + a ^ 2 * (112 - 448 * a) + 1042 * a ^ 4 := by
      simp only [pW2]; ring
    linarith
  have hpW4_nn : 0 ≤ pW4 := by
    have h1 : 0 ≤ (1 - 16 * a) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ a ^ 2 * (224 - 4480 * a) := mul_nonneg (sq_nonneg a) (by linarith only [ha_lt])
    have h3 : 0 ≤ 23107 * a ^ 4 := by positivity
    have hid : pW4 = (1 - 16 * a) ^ 2 + a ^ 2 * (224 - 4480 * a) + 23107 * a ^ 4 := by
      simp only [pW4]; ring
    linarith only [hid, h1, h2, h3]
  have hpW5_nn : 0 ≤ pW5 := by
    have h1 : 0 ≤ (1 - 20 * a) ^ 2 := sq_nonneg _
    have hq : 0 ≤ 360 - 9120 * a + 58112 * a ^ 2 := by
      have hsq : 4 * 58112 * (360 - 9120 * a + 58112 * a ^ 2) =
          (2 * 58112 * a - 9120) ^ 2 + 506880 := by ring
      have hnn : 0 ≤ (2 * 58112 * a - 9120) ^ 2 := sq_nonneg _
      linarith only [hsq, hnn]
    have h2 : 0 ≤ a ^ 2 * (360 - 9120 * a + 58112 * a ^ 2) := mul_nonneg (sq_nonneg a) hq
    have hid : pW5 = (1 - 20 * a) ^ 2 + a ^ 2 * (360 - 9120 * a + 58112 * a ^ 2) := by
      simp only [pW5]; ring
    linarith only [hid, h1, h2]
  have hW0_2_ge : pW2 ≤ W0 ^ 2 := by
    have hid : W0 ^ 2 - pW2 =
        a ^ 4 * ((78 - 1792 * a) + a ^ 2 * (1792 - 1024 * a) + 256 * a ^ 4) := by
      simp only [W0, pW2]; ring
    have hnn : 0 ≤ (78 - 1792 * a) + a ^ 2 * (1792 - 1024 * a) + 256 * a ^ 4 := by
      have h1 : 0 ≤ 78 - 1792 * a := by linarith
      have h2 : 0 ≤ a ^ 2 * (1792 - 1024 * a) := mul_nonneg (sq_nonneg a) (by linarith)
      have h3 : 0 ≤ 256 * a ^ 4 := by positivity
      linarith
    have hmul : 0 ≤ a ^ 4 * ((78 - 1792 * a) + a ^ 2 * (1792 - 1024 * a) + 256 * a ^ 4) :=
      mul_nonneg (pow_nonneg ha_pos.le 4) hnn
    linarith
  have hW0_4_ge : pW4 ≤ W0 ^ 4 := by
    have hsq : pW2 ^ 2 ≤ (W0 ^ 2) ^ 2 := pow_le_pow_left₀ hpW2_nn hW0_2_ge 2
    have hid : pW2 ^ 2 - pW4 =
        a ^ 4 * ((5857 - 133696 * a) + a ^ 2 * (434112 - 933632 * a) + 1085764 * a ^ 4) := by
      simp only [pW2, pW4]; ring
    have hnn : 0 ≤ (5857 - 133696 * a) + a ^ 2 * (434112 - 933632 * a) + 1085764 * a ^ 4 := by
      have h1 : 0 ≤ 5857 - 133696 * a := by linarith
      have h2 : 0 ≤ a ^ 2 * (434112 - 933632 * a) := mul_nonneg (sq_nonneg a) (by linarith)
      have h3 : 0 ≤ 1085764 * a ^ 4 := by positivity
      linarith
    have hmul : 0 ≤ a ^ 4 *
        ((5857 - 133696 * a) + a ^ 2 * (434112 - 933632 * a) + 1085764 * a ^ 4) :=
      mul_nonneg (pow_nonneg ha_pos.le 4) hnn
    have hpow4 : (W0 ^ 2) ^ 2 = W0 ^ 4 := by ring
    linarith
  have hW0_5_ge : pW5 ≤ W0 ^ 5 := by
    have hmul1 : pW4 * W0 ≤ W0 ^ 4 * W0 := mul_le_mul_of_nonneg_right hW0_4_ge hW0_nn
    have hid : pW4 * W0 - pW5 =
        a ^ 4 * ((13395 - 308248 * a) + a ^ 2 * (705608 - 811104 * a) + 369712 * a ^ 4) := by
      simp only [W0, pW4, pW5]; ring
    have hnn : 0 ≤ (13395 - 308248 * a) + a ^ 2 * (705608 - 811104 * a) + 369712 * a ^ 4 := by
      have h1 : 0 ≤ 13395 - 308248 * a := by linarith
      have h2 : 0 ≤ a ^ 2 * (705608 - 811104 * a) := mul_nonneg (sq_nonneg a) (by linarith)
      have h3 : 0 ≤ 369712 * a ^ 4 := by positivity
      linarith
    have hmul2 : 0 ≤ a ^ 4 *
        ((13395 - 308248 * a) + a ^ 2 * (705608 - 811104 * a) + 369712 * a ^ 4) :=
      mul_nonneg (pow_nonneg ha_pos.le 4) hnn
    have hpow5 : W0 ^ 4 * W0 = W0 ^ 5 := by ring
    linarith
  have hMid_ge : pMid ≤ 2 * W0 ^ 2 + 7 * U1 * W0 + 7 * U1 ^ 2 := by
    have hid : (2 * W0 ^ 2 + 7 * U1 * W0 + 7 * U1 ^ 2) - pMid =
        a ^ 5 * (8960 + 17920 * a + 5120 * a ^ 2 + 512 * a ^ 3) := by
      simp only [W0, U1, pMid]; ring
    have hnn : 0 ≤ a ^ 5 * (8960 + 17920 * a + 5120 * a ^ 2 + 512 * a ^ 3) := by positivity
    linarith
  -- Exact SOS identity: `pW5 * pMid ≥ 2 - 560 a²` for ALL `a ≥ 0`!
  have hSOS : 2 - 560 * a ^ 2 ≤ pW5 * pMid := by
    have hid : pW5 * pMid - (2 - 560 * a ^ 2) =
        a ^ 4 * (157632 - 4239360 * a + 51806720 * a ^ 2 +
          44369920 * a ^ 3 + 546717696 * a ^ 4) := by
      simp only [pW5, pMid]; ring
    have hquad : 0 ≤ 157632 - 4239360 * a + 51806720 * a ^ 2 := by
      have hsq : 4 * 51806720 * (157632 - 4239360 * a + 51806720 * a ^ 2) =
          (2 * 51806720 * a - 4239360) ^ 2 + 14693414338560 := by ring
      nlinarith [sq_nonneg (2 * 51806720 * a - 4239360)]
    have htail : 0 ≤ 44369920 * a ^ 3 + 546717696 * a ^ 4 := by positivity
    have hmul : 0 ≤ a ^ 4 * (157632 - 4239360 * a + 51806720 * a ^ 2 +
        44369920 * a ^ 3 + 546717696 * a ^ 4) :=
      mul_nonneg (pow_nonneg ha_pos.le 4) (by linarith)
    linarith
  have hprod_ge : pW5 * pMid ≤ W0 ^ 5 * (2 * W0 ^ 2 + 7 * U1 * W0 + 7 * U1 ^ 2) :=
    mul_le_mul hW0_5_ge hMid_ge (by positivity) (by positivity)
  rw [hq_sq]
  linarith

/-! #### Large-`t` subtracted-pole positivity (`t ≥ 1`) for `ĝ₂₄` and global positivity of `B24` -/

/-- Subtracted-pole positivity for `ĝ₂₄` on `[1, ∞)`:
`B24(t) - (1 / 156) (t - 10 / (3π)) exp(2πt) ≥ 0` for all `t ≥ 1`.
This single inequality implies both `B24(t) ≥ 0` on `[11/10, ∞)` and `ĝ₂₄(ξ) ≥ 0` on
`0 < ‖ξ‖ < √2`. -/
theorem B24_sub_sing_imPt_nonneg {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ B24 t (by linarith) - (1 / 156) * (t - 10 / (3 * π)) * Real.exp (2 * π * t) := by
  have ht0 : 0 < t := by linarith
  have hpi_lo : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hpi_hi : π < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  set z : ℍ := imPt t ht0
  set a : ℝ := Real.exp (-π * t)
  set q : ℝ := Real.exp (-2 * π * t)
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 4324 / 100000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_pi_lt
  have hq_sq : q = a ^ 2 := by
    simp only [q, a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 187 / 100000 := by rw [hq_sq]; nlinarith
  have hq2_lt : q ^ 2 < 4 / 1000000 := by nlinarith
  have hq3_lt : q ^ 3 < 8 / 1000000000 := by nlinarith [sq_nonneg q]
  have hq_inv : Real.exp (2 * π * t) = q⁻¹ := by
    simp only [q, ← Real.exp_neg]; congr 1; ring
  have ht10_11 : 10 / 11 ≤ t := by linarith
  obtain ⟨r2, r4, r6, ⟨hr2l, hr2h⟩, ⟨hr4l, hr4h⟩, ⟨hr6l, hr6h⟩, hE2, hE4, hE6⟩ :=
    E2_E4_E6_imPt_tail3_bounds ht10_11
  obtain ⟨A3, B3, ⟨hA3l, hA3h⟩, ⟨hB3l, hB3h⟩, hA_eq, hB_eq, hP16_lo, hP16_hi⟩ :=
    A_B_P16_imPt_bounds ht10_11
  have hΔ := discriminant_imPt_pos t ht0
  have hE2c : E2 z = ((E2 z).re : ℂ) := Complex.ext rfl (im_eq_zero_of_negConj_eq E2_negConj t ht0)
  have hE4c : E₄ z = ((E₄ z).re : ℂ) := Complex.ext rfl (im_eq_zero_of_negConj_eq E₄_negConj t ht0)
  have hE6c : E₆ z = ((E₆ z).re : ℂ) := Complex.ext rfl (im_eq_zero_of_negConj_eq E₆_negConj t ht0)
  have hΔc : ModularForm.discriminant z = ((ModularForm.discriminant z).re : ℂ) :=
    Complex.ext rfl hΔ.1
  set Δr : ℝ := (ModularForm.discriminant z).re
  set A : ℝ := (E2 z).re * (E₄ z).re - (E₆ z).re
  set B : ℝ := (E2 z).re * (E₆ z).re - (E₄ z).re ^ 2
  set P16 : ℝ := 49 * (E₄ z).re * A ^ 2 - 25 * B ^ 2
  set P1 : ℝ := 49 * (E₄ z).re ^ 2 * A - 25 * (E₆ z).re * B
  set P2 : ℝ := 49 * (E₄ z).re ^ 3 - 25 * (E₆ z).re ^ 2
  set NpsiS : ℝ := (ModularForm.discriminant z ^ 2 * psiS24 z).re
  change (E2 z).re = 1 - 24 * q - 72 * q ^ 2 - r2 * q ^ 3 at hE2
  change (E₄ z).re = 1 + 240 * q + 2160 * q ^ 2 + r4 * q ^ 3 at hE4
  change (E₆ z).re = 1 - 504 * q - 16632 * q ^ 2 - r6 * q ^ 3 at hE6
  change A = q * (720 + 12960 * q + A3 * q ^ 2) at hA_eq
  change B = q * (-1008 - 66528 * q + B3 * q ^ 2) at hB_eq
  change 3100000000 * q ^ 3 ≤ P16 at hP16_lo
  change P16 ≤ 4660000000 * q ^ 3 at hP16_hi
  have hΔr_eq : Δr = ((E₄ z).re ^ 3 - (E₆ z).re ^ 2) / 1728 := by
    have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
    rw [hΔc, hE4c, hE6c] at h
    have hc : (((E₄ z).re : ℂ) ^ 3 - ((E₆ z).re : ℂ) ^ 2) / 1728 =
        (((((E₄ z).re ^ 3 - (E₆ z).re ^ 2) / 1728 : ℝ)) : ℂ) := by push_cast; rfl
    rw [hc] at h
    exact Complex.ofReal_injective h
  have hphi24_re : (phi24 z).re = P16 / Δr ^ 2 := by
    have h : phi24 z = (((P16 / Δr ^ 2 : ℝ)) : ℂ) := by
      unfold phi24; rw [hE2c, hE4c, hE6c, hΔc]; simp only [P16, A, B, Δr]; push_cast; rfl
    rw [h, Complex.ofReal_re]
  have hphiM10_re : (phiM10 z).re = P1 / Δr ^ 2 := by
    have h : phiM10 z = (((P1 / Δr ^ 2 : ℝ)) : ℂ) := by
      unfold phiM10; rw [hE2c, hE4c, hE6c, hΔc]; simp only [P1, A, B, Δr]; push_cast; rfl
    rw [h, Complex.ofReal_re]
  have hphiM12_re : (phiM12 z).re = P2 / Δr ^ 2 := by
    have h : phiM12 z = (((P2 / Δr ^ 2 : ℝ)) : ℂ) := by
      unfold phiM12; rw [hE4c, hE6c, hΔc]; simp only [P2, Δr]; push_cast; rfl
    rw [h, Complex.ofReal_re]
  have hpsiS_re : (psiS24 z).re = NpsiS / Δr ^ 2 := by
    have hpsi_c : psiS24 z = ((psiS24 z).re : ℂ) := Complex.ext rfl (psiS24_imPt_pos t ht0).1
    have hmul : ModularForm.discriminant z ^ 2 * psiS24 z =
        (((Δr ^ 2 * (psiS24 z).re : ℝ)) : ℂ) := by
      rw [hΔc, hpsi_c]; simp only [Δr]; push_cast; rfl
    have hN : NpsiS = Δr ^ 2 * (psiS24 z).re := by simp only [NpsiS, hmul, Complex.ofReal_re]
    rw [hN, mul_div_cancel_left₀ _ (sq_pos_of_pos hΔ.2).ne']
  -- Exact polynomial `q³`-coefficient intervals for `E₄²`, `E₄³`, `E₆²`, `Δ`, `Δ²/q`:
  obtain ⟨u2, hE4_2, hu2_lo, hu2_hi⟩ : ∃ u2 : ℝ,
      (E₄ z).re ^ 2 = 1 + 480 * q + 61920 * q ^ 2 + u2 * q ^ 3 ∧
      1050240 ≤ u2 ∧ u2 ≤ 1066000 := by
    refine ⟨(1036800 + 2 * r4) + (4665600 + 480 * r4) * q +
        4320 * r4 * q ^ 2 + r4 ^ 2 * q ^ 3, ?_, ?_, ?_⟩
    · rw [hE4]; ring
    · have hr4_nn : 0 ≤ r4 := by linarith only [hr4l]
      have h1 : 0 ≤ (4665600 + 480 * r4) * q + 4320 * r4 * q ^ 2 + r4 ^ 2 * q ^ 3 := by positivity
      linarith only [hr4l, h1]
    · have h1 : (4665600 + 480 * r4) * q ≤ (4665600 + 480 * 7000) * (187 / 100000) :=
        mul_le_mul (by linarith only [hr4h]) hq_lt.le hq_pos.le (by norm_num)
      have h2 : 4320 * r4 * q ^ 2 ≤ 4320 * 7000 * (4 / 1000000) :=
        mul_le_mul (by linarith only [hr4h]) hq2_lt.le (sq_nonneg q) (by norm_num)
      have h3 : r4 ^ 2 * q ^ 3 ≤ 7000 ^ 2 * (8 / 1000000000) := by
        have hr4sq : r4 ^ 2 ≤ 7000 ^ 2 := pow_le_pow_left₀ (by linarith only [hr4l]) hr4h 2
        exact mul_le_mul hr4sq hq3_lt.le (pow_nonneg hq_pos.le 3) (by norm_num)
      linarith only [hr4h, h1, h2, h3]
  obtain ⟨u3, hE4_3, hu3_lo, hu3_hi⟩ : ∃ u3 : ℝ,
      (E₄ z).re ^ 3 = 1 + 720 * q + 179280 * q ^ 2 + u3 * q ^ 3 ∧
      16954560 ≤ u3 ∧ u3 ≤ 17750000 := by
    refine ⟨(r4 + 480 * 2160 + 61920 * 240 + u2) +
        (480 * r4 + 61920 * 2160 + 240 * u2) * q +
        (61920 * r4 + 2160 * u2) * q ^ 2 + r4 * u2 * q ^ 3, ?_, ?_, ?_⟩
    · have : (E₄ z).re ^ 3 = (E₄ z).re ^ 2 * (E₄ z).re := by ring
      rw [this, hE4_2, hE4]; ring
    · have hr4_nn : 0 ≤ r4 := by linarith only [hr4l]
      have hu2_nn : 0 ≤ u2 := by linarith only [hu2_lo]
      have h1 : 0 ≤ (480 * r4 + 61920 * 2160 + 240 * u2) * q +
          (61920 * r4 + 2160 * u2) * q ^ 2 + r4 * u2 * q ^ 3 := by positivity
      linarith only [hr4l, hu2_lo, h1]
    · have h1 : (480 * r4 + 61920 * 2160 + 240 * u2) * q ≤
          (480 * 7000 + 61920 * 2160 + 240 * 1066000) * (187 / 100000) :=
        mul_le_mul (by linarith only [hr4h, hu2_hi]) hq_lt.le hq_pos.le (by norm_num)
      have h2 : (61920 * r4 + 2160 * u2) * q ^ 2 ≤
          (61920 * 7000 + 2160 * 1066000) * (4 / 1000000) :=
        mul_le_mul (by linarith only [hr4h, hu2_hi]) hq2_lt.le (sq_nonneg q) (by norm_num)
      have h3 : r4 * u2 * q ^ 3 ≤ 7000 * 1066000 * (8 / 1000000000) := by
        have hru : r4 * u2 ≤ 7000 * 1066000 :=
          mul_le_mul hr4h hu2_hi (by linarith only [hu2_lo]) (by norm_num)
        exact mul_le_mul hru hq3_lt.le (pow_nonneg hq_pos.le 3) (by norm_num)
      linarith only [hr4h, hu2_hi, h1, h2, h3]
  obtain ⟨v2, hE6_2, hv2_lo, hv2_hi⟩ : ∃ v2 : ℝ,
      (E₆ z).re ^ 2 = 1 - 1008 * q + 220752 * q ^ 2 + v2 * q ^ 3 ∧
      16503056 ≤ v2 ∧ v2 ≤ 17320000 := by
    refine ⟨(-2 * r6 + 2 * 504 * 16632) + (2 * 504 * r6 + 16632 ^ 2) * q +
        2 * 16632 * r6 * q ^ 2 + r6 ^ 2 * q ^ 3, ?_, ?_, ?_⟩
    · rw [hE6]; ring
    · have hr6_nn : 0 ≤ r6 := by linarith only [hr6l]
      have h1 : 0 ≤ (2 * 504 * r6 + 16632 ^ 2) * q + 2 * 16632 * r6 * q ^ 2 + r6 ^ 2 * q ^ 3 := by
        positivity
      linarith only [hr6h, h1]
    · have h1 : (2 * 504 * r6 + 16632 ^ 2) * q ≤
          (2 * 504 * 131000 + 16632 ^ 2) * (187 / 100000) :=
        mul_le_mul (by linarith only [hr6h]) hq_lt.le hq_pos.le (by norm_num)
      have h2 : 2 * 16632 * r6 * q ^ 2 ≤ 2 * 16632 * 131000 * (4 / 1000000) :=
        mul_le_mul (by linarith only [hr6h]) hq2_lt.le (sq_nonneg q) (by norm_num)
      have h3 : r6 ^ 2 * q ^ 3 ≤ 131000 ^ 2 * (8 / 1000000000) := by
        have hr6sq : r6 ^ 2 ≤ 131000 ^ 2 := pow_le_pow_left₀ (by linarith only [hr6l]) hr6h 2
        exact mul_le_mul hr6sq hq3_lt.le (pow_nonneg hq_pos.le 3) (by norm_num)
      linarith only [hr6l, h1, h2, h3]
  obtain ⟨d3, hΔ_poly, hd3_lo, hd3_hi⟩ : ∃ d3 : ℝ,
      Δr = q * (1 - 24 * q + d3 * q ^ 2) ∧ -220 ≤ d3 ∧ d3 ≤ 730 := by
    refine ⟨(u3 - v2) / 1728, ?_, by linarith only [hu3_lo, hv2_hi],
      by linarith only [hu3_hi, hv2_lo]⟩
    rw [hΔr_eq, hE4_3, hE6_2]; ring
  obtain ⟨D3, hΔ2q, hD3_lo, hD3_hi⟩ : ∃ D3 : ℝ,
      Δr ^ 2 * q⁻¹ = q - 48 * q ^ 2 + D3 * q ^ 3 ∧ 70 ≤ D3 ∧ D3 ≤ 2060 := by
    refine ⟨576 + 2 * d3 - 48 * d3 * q + d3 ^ 2 * q ^ 2, ?_, ?_, ?_⟩
    · rw [hΔ_poly]; field_simp [hq_pos.ne']; ring
    · have h1 : -48 * 730 * (187 / 100000) ≤ (-48 * d3) * q :=
        le_trans (mul_le_mul_of_nonpos_left hq_lt.le (by norm_num))
          (mul_le_mul_of_nonneg_right (by linarith only [hd3_hi]) hq_pos.le)
      have h2 : 0 ≤ d3 ^ 2 * q ^ 2 := by positivity
      linarith only [hd3_lo, h1, h2]
    · have h1 : (-48 * d3) * q ≤ (48 * 220) * (187 / 100000) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [hd3_lo]) hq_pos.le)
          (mul_le_mul_of_nonneg_left hq_lt.le (by norm_num))
      have h2 : d3 ^ 2 * q ^ 2 ≤ 730 ^ 2 * (4 / 1000000) := by
        have hd3sq : d3 ^ 2 ≤ 730 ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 730)]
          exact abs_le.mpr ⟨by linarith only [hd3_lo], hd3_hi⟩
        exact mul_le_mul hd3sq hq2_lt.le (sq_nonneg q) (by norm_num)
      linarith only [hd3_hi, h1, h2]
  -- Term 1: `432 * NpsiS - 36 * P2 + 2419200 * (Δr² * q⁻¹) ≥ -265000000 * q²`
  have hNpsiS_ge := N_psiS24_imPt_ge ht
  change 2 - 560 * q ≤ NpsiS at hNpsiS_ge
  have hTerm1 : -265000000 * q ^ 2 ≤ 432 * NpsiS - 36 * P2 + 2419200 * (Δr ^ 2 * q⁻¹) := by
    have hP2_eq : P2 = 24 + 60480 * q + 3265920 * q ^ 2 + (49 * u3 - 25 * v2) * q ^ 3 := by
      simp only [P2, hE4_3, hE6_2]; ring
    have hdiff : 432 * (2 - 560 * q) - 36 * P2 + 2419200 * (Δr ^ 2 * q⁻¹) =
        q ^ 2 * (-233694720 + (2419200 * D3 - 36 * (49 * u3 - 25 * v2)) * q) := by
      rw [hP2_eq, hΔ2q]; ring
    have hrem : -31305280 ≤ (2419200 * D3 - 36 * (49 * u3 - 25 * v2)) * q := by
      have hcoef : -16500000000 ≤ 2419200 * D3 - 36 * (49 * u3 - 25 * v2) := by
        linarith only [hD3_lo, hu3_hi, hv2_lo]
      have hmul := le_trans (mul_le_mul_of_nonpos_left hq_lt.le (by norm_num))
        (mul_le_mul_of_nonneg_right hcoef hq_pos.le)
      linarith only [hmul]
    have h1 : -265000000 * q ^ 2 ≤ 432 * (2 - 560 * q) - 36 * P2 + 2419200 * (Δr ^ 2 * q⁻¹) := by
      rw [hdiff]
      have hlin : -265000000 ≤ -233694720 + (2419200 * D3 - 36 * (49 * u3 - 25 * v2)) * q := by
        linarith only [hrem]
      linarith only [mul_le_mul_of_nonneg_left hlin (sq_nonneg q)]
    linarith only [h1, hNpsiS_ge]
  -- Term 2: `P1 - 60480 * (Δr² * q⁻¹) ≥ 9434880 * q²`
  have hP1_sub : 9434880 * q ^ 2 ≤ P1 - 60480 * (Δr ^ 2 * q⁻¹) := by
    have hE4A_ge : 720 * q + 358560 * q ^ 2 + 50862200 * q ^ 3 ≤ (E₄ z).re ^ 2 * A := by
      rw [hE4_2, hA_eq]
      have hid : (1 + 480 * q + 61920 * q ^ 2 + u2 * q ^ 3) *
            (q * (720 + 12960 * q + A3 * q ^ 2)) -
          (720 * q + 358560 * q ^ 2 + 50862200 * q ^ 3) =
          q ^ 3 * ((A3 - 59000) + (720 * u2 + 480 * A3 + 61920 * 12960) * q +
            (12960 * u2 + 61920 * A3) * q ^ 2 + u2 * A3 * q ^ 3) := by ring
      have hnn : 0 ≤ (A3 - 59000) + (720 * u2 + 480 * A3 + 61920 * 12960) * q +
          (12960 * u2 + 61920 * A3) * q ^ 2 + u2 * A3 * q ^ 3 := by
        have hA3_pos : 0 ≤ A3 := by linarith only [hA3l]
        have hu2_pos : 0 ≤ u2 := by linarith only [hu2_lo]
        have : 0 ≤ A3 - 59000 := by linarith only [hA3l]
        positivity
      have hmul := mul_nonneg (pow_nonneg hq_pos.le 3) hnn
      linarith only [hid, hmul]
    have hE6B_ge : 1008 * q - 441504 * q ^ 2 - 53000000 * q ^ 3 ≤ -((E₆ z).re * B) := by
      rw [hE6, hB_eq]
      have hid : -((1 - 504 * q - 16632 * q ^ 2 - r6 * q ^ 3) *
            (q * (-1008 - 66528 * q + B3 * q ^ 2))) -
          (1008 * q - 441504 * q ^ 2 - 53000000 * q ^ 3) =
          q ^ 3 * ((53000000 - B3 - 504 * 66528 - 16632 * 1008) +
            (504 * B3 - 16632 * 66528 - 1008 * r6) * q +
            (16632 * B3 - 66528 * r6) * q ^ 2 + B3 * r6 * q ^ 3) := by ring
      have hc0 : 3440000 ≤ 53000000 - B3 - 504 * 66528 - 16632 * 1008 := by linarith only [hB3h]
      have hc1 : -1700000000 ≤ 504 * B3 - 16632 * 66528 - 1008 * r6 := by
        linarith only [hB3l, hr6h]
      have hc2 : -22000000000 ≤ 16632 * B3 - 66528 * r6 := by linarith only [hB3l, hr6h]
      have hc3 : -100000000000 ≤ B3 * r6 := by
        have h1 : (-760000) * 131000 ≤ B3 * r6 :=
          le_trans (mul_le_mul_of_nonpos_left hr6h (by norm_num))
            (mul_le_mul_of_nonneg_right hB3l (by linarith only [hr6l]))
        linarith only [h1]
      have ht1 : -1700000000 * (187 / 100000) ≤
          (504 * B3 - 16632 * 66528 - 1008 * r6) * q :=
        le_trans (mul_le_mul_of_nonpos_left hq_lt.le (by norm_num))
          (mul_le_mul_of_nonneg_right hc1 hq_pos.le)
      have ht2 : -22000000000 * (4 / 1000000) ≤ (16632 * B3 - 66528 * r6) * q ^ 2 :=
        le_trans (mul_le_mul_of_nonpos_left hq2_lt.le (by norm_num))
          (mul_le_mul_of_nonneg_right hc2 (sq_nonneg q))
      have ht3 : -100000000000 * (8 / 1000000000) ≤ B3 * r6 * q ^ 3 :=
        le_trans (mul_le_mul_of_nonpos_left hq3_lt.le (by norm_num))
          (mul_le_mul_of_nonneg_right hc3 (pow_nonneg hq_pos.le 3))
      have hnn : 0 ≤ (53000000 - B3 - 504 * 66528 - 16632 * 1008) +
          (504 * B3 - 16632 * 66528 - 1008 * r6) * q +
          (16632 * B3 - 66528 * r6) * q ^ 2 + B3 * r6 * q ^ 3 := by
        linarith only [hc0, ht1, ht2, ht3]
      have hmul := mul_nonneg (pow_nonneg hq_pos.le 3) hnn
      linarith only [hid, hmul]
    have hP1_ge : 60480 * q + 6531840 * q ^ 2 + 1167247800 * q ^ 3 ≤ P1 := by
      simp only [P1]; linarith only [hE4A_ge, hE6B_ge]
    rw [hΔ2q]
    have hq3_pos : 0 ≤ q ^ 3 := pow_nonneg hq_pos.le 3
    have h1 : 60480 * D3 ≤ 1167247800 := by linarith only [hD3_hi]
    linarith only [hP1_ge, mul_le_mul_of_nonneg_right h1 hq3_pos]
  -- Term 3: `t² * q ≤ 187 / 100000` for ALL `t ≥ 1` (since `t ≤ 1 + π(t-1) ≤ exp(π(t-1))`)!
  have ht2_q : t ^ 2 * q ≤ 187 / 100000 := by
    have hlin : t ≤ Real.exp (π * (t - 1)) := by
      have h1 : 1 + π * (t - 1) ≤ Real.exp (π * (t - 1)) := by
        linarith only [Real.add_one_le_exp (π * (t - 1))]
      have h2 : t - 1 ≤ π * (t - 1) := by
        have hpi1 : (1 : ℝ) ≤ π := by linarith only [hpi_lo]
        linarith only [mul_le_mul_of_nonneg_right hpi1 (show 0 ≤ t - 1 by linarith only [ht])]
      linarith only [h1, h2]
    have hmul : t * Real.exp (-π * t) ≤ Real.exp (-π) := by
      have h2 := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-π * t)).le
      rw [← Real.exp_add] at h2
      have harg : π * (t - 1) + -π * t = -π := by ring
      rw [harg] at h2; exact h2
    have hsq : (t * Real.exp (-π * t)) ^ 2 ≤ Real.exp (-π) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    have hlhs : (t * Real.exp (-π * t)) ^ 2 = t ^ 2 * q := by
      rw [hq_sq]; simp only [a]; ring
    have hrhs : Real.exp (-π) ^ 2 ≤ (4324 / 100000) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le 2
    linarith only [hsq, hlhs, hrhs]
  have hTerm3 : π ^ 2 * t ^ 2 * P16 ≤ 87000000 * q ^ 2 := by
    have hpi2 : π ^ 2 ≤ (31416 / 10000) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
    have hq3_eq : q ^ 3 = q * q ^ 2 := by ring
    have h1 : t ^ 2 * P16 ≤ 4660000000 * (t ^ 2 * q) * q ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hP16_hi (sq_nonneg t)
      rw [hq3_eq] at hmul
      linarith only [hmul]
    have h2 : t ^ 2 * P16 ≤ 4660000000 * (187 / 100000) * q ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right ht2_q (sq_nonneg q)
      linarith only [h1, hmul]
    have h3 : (31416 / 10000 : ℝ) ^ 2 * (4660000000 * (187 / 100000)) ≤ 87000000 := by norm_num
    have hP16_nn : 0 ≤ t ^ 2 * P16 := by
      have : 0 ≤ P16 := le_trans (by positivity) hP16_lo
      positivity
    have hstep := mul_le_mul hpi2 h2 hP16_nn (by positivity)
    have hstep2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg q)
    linarith only [hstep, hstep2]
  -- Combine all 3 terms!
  have hTerm2 : 355000000 * q ^ 2 ≤ 12 * π * t * (P1 - 60480 * (Δr ^ 2 * q⁻¹)) := by
    have h1 : 12 * (31415 / 10000) ≤ 12 * π * t := by
      have hpit : 31415 / 10000 ≤ π * t :=
        le_trans (by linarith only [hpi_lo]) (le_mul_of_one_le_right Real.pi_pos.le ht)
      linarith only [hpit]
    have h2 : 12 * (31415 / 10000) * (9434880 * q ^ 2) ≤
        12 * π * t * (P1 - 60480 * (Δr ^ 2 * q⁻¹)) := by
      have hnn : 0 ≤ 9434880 * q ^ 2 := by positivity
      exact mul_le_mul h1 hP1_sub hnn (by positivity)
    have h3 : (355000000 : ℝ) ≤ 12 * (31415 / 10000) * 9434880 := by norm_num
    linarith only [h2, mul_le_mul_of_nonneg_right h3 (sq_nonneg q)]
  have hscaled : 0 ≤ 432 * NpsiS - 36 * P2 + 2419200 * (Δr ^ 2 * q⁻¹) +
      12 * π * t * (P1 - 60480 * (Δr ^ 2 * q⁻¹)) - π ^ 2 * t ^ 2 * P16 := by
    have hq2 : 0 ≤ 3000000 * q ^ 2 := by positivity
    linarith only [hTerm1, hTerm2, hTerm3, hq2]
  unfold B24
  rw [phi24_S_imPt_re t ht0, hphi24_re, hphiM10_re, hphiM12_re, hpsiS_re, hq_inv]
  have hfac : (π / 113218560) * (-(t ^ 2) * (P16 / Δr ^ 2) + (12 / π) * t * (P1 / Δr ^ 2) -
        (36 / π ^ 2) * (P2 / Δr ^ 2)) + (1 / (262080 * π)) * (NpsiS / Δr ^ 2) -
        (1 / 156) * (t - 10 / (3 * π)) * q⁻¹ =
      (1 / (113218560 * π * Δr ^ 2)) *
        (432 * NpsiS - 36 * P2 + 2419200 * (Δr ^ 2 * q⁻¹) +
          12 * π * t * (P1 - 60480 * (Δr ^ 2 * q⁻¹)) - π ^ 2 * t ^ 2 * P16) := by
    have hpi0 : π ≠ 0 := Real.pi_ne_zero
    have hΔ0 : Δr ≠ 0 := hΔ.2.ne'
    have hq0 : q ≠ 0 := hq_pos.ne'
    field_simp; ring
  rw [hfac]
  exact mul_nonneg (div_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _))) hscaled

/-- Global nonnegativity of the `ĝ₂₄` imaginary-axis kernel `B24(t) ≥ 0` for all `t > 0`. -/
theorem B24_imPt_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ B24 t ht := by
  by_cases hle : t ≤ 11 / 10
  · exact (B24_and_G24_small_t ht hle).1
  · push Not at hle
    have hge1 : 1 ≤ t := by linarith
    have hsub := B24_sub_sing_imPt_nonneg hge1
    have hpi_lo : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
    have hpos_fac : 0 ≤ t - 10 / (3 * π) := by
      have hdiv : 10 / (3 * π) < 11 / 10 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hsing_nn : 0 ≤ (1 / 156) * (t - 10 / (3 * π)) * Real.exp (2 * π * t) := by positivity
    linarith

/-- Global nonpositivity of the `g₂₄` imaginary-axis kernel `G24(t) ≤ 0` for all `t > 0`. -/
theorem G24_imPt_nonpos (t : ℝ) (ht : 0 < t) : G24 t ht ≤ 0 := by
  by_cases hle : t ≤ 11 / 10
  · exact (B24_and_G24_small_t ht hle).2
  · push Not at hle
    have hge1 : 1 ≤ t := by linarith
    have hge10_11 : 10 / 11 ≤ t := by linarith
    have hpi_hi : π < 31416 / 10000 := by linarith [Real.pi_lt_d4]
    set z : ℍ := imPt t ht
    set a : ℝ := Real.exp (-π * t)
    set q : ℝ := Real.exp (-2 * π * t)
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_lt : a < 316 / 10000 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
        exp_neg_eleven_pi_div_ten_lt
    have hq_sq : q = a ^ 2 := by
      simp only [q, a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt : q < 1 / 1000 := by rw [hq_sq]; nlinarith
    obtain ⟨r2, r4, r6, ⟨hr2l, hr2h⟩, ⟨hr4l, hr4h⟩, ⟨hr6l, hr6h⟩, hE2, hE4, hE6⟩ :=
      E2_E4_E6_imPt_tail3_bounds hge10_11
    obtain ⟨A3, B3, ⟨hA3l, hA3h⟩, ⟨hB3l, hB3h⟩, hA_eq, hB_eq, hP16_lo, _⟩ :=
      A_B_P16_imPt_bounds hge10_11
    have hΔ := discriminant_imPt_pos t ht
    have hE2c : E2 z = ((E2 z).re : ℂ) := Complex.ext rfl (im_eq_zero_of_negConj_eq E2_negConj t ht)
    have hE4c : E₄ z = ((E₄ z).re : ℂ) := Complex.ext rfl (im_eq_zero_of_negConj_eq E₄_negConj t ht)
    have hE6c : E₆ z = ((E₆ z).re : ℂ) := Complex.ext rfl (im_eq_zero_of_negConj_eq E₆_negConj t ht)
    have hΔc : ModularForm.discriminant z = ((ModularForm.discriminant z).re : ℂ) :=
      Complex.ext rfl hΔ.1
    set Δr : ℝ := (ModularForm.discriminant z).re
    set A : ℝ := (E2 z).re * (E₄ z).re - (E₆ z).re
    set B : ℝ := (E2 z).re * (E₆ z).re - (E₄ z).re ^ 2
    set P16 : ℝ := 49 * (E₄ z).re * A ^ 2 - 25 * B ^ 2
    set P1 : ℝ := 49 * (E₄ z).re ^ 2 * A - 25 * (E₆ z).re * B
    set P2 : ℝ := 49 * (E₄ z).re ^ 3 - 25 * (E₆ z).re ^ 2
    set NpsiS : ℝ := (ModularForm.discriminant z ^ 2 * psiS24 z).re
    change (E2 z).re = 1 - 24 * q - 72 * q ^ 2 - r2 * q ^ 3 at hE2
    change (E₄ z).re = 1 + 240 * q + 2160 * q ^ 2 + r4 * q ^ 3 at hE4
    change (E₆ z).re = 1 - 504 * q - 16632 * q ^ 2 - r6 * q ^ 3 at hE6
    change A = q * (720 + 12960 * q + A3 * q ^ 2) at hA_eq
    change B = q * (-1008 - 66528 * q + B3 * q ^ 2) at hB_eq
    change 3100000000 * q ^ 3 ≤ P16 at hP16_lo
    have hphi24_re : (phi24 z).re = P16 / Δr ^ 2 := by
      have h : phi24 z = (((P16 / Δr ^ 2 : ℝ)) : ℂ) := by
        unfold phi24; rw [hE2c, hE4c, hE6c, hΔc]; simp only [P16, A, B, Δr]; push_cast; rfl
      rw [h, Complex.ofReal_re]
    have hphiM10_re : (phiM10 z).re = P1 / Δr ^ 2 := by
      have h : phiM10 z = (((P1 / Δr ^ 2 : ℝ)) : ℂ) := by
        unfold phiM10; rw [hE2c, hE4c, hE6c, hΔc]; simp only [P1, A, B, Δr]; push_cast; rfl
      rw [h, Complex.ofReal_re]
    have hphiM12_re : (phiM12 z).re = P2 / Δr ^ 2 := by
      have h : phiM12 z = (((P2 / Δr ^ 2 : ℝ)) : ℂ) := by
        unfold phiM12; rw [hE4c, hE6c, hΔc]; simp only [P2, Δr]; push_cast; rfl
      rw [h, Complex.ofReal_re]
    have hpsiS_re : (psiS24 z).re = NpsiS / Δr ^ 2 := by
      have hpsi_c : psiS24 z = ((psiS24 z).re : ℂ) := Complex.ext rfl (psiS24_imPt_pos t ht).1
      have hmul : ModularForm.discriminant z ^ 2 * psiS24 z =
          (((Δr ^ 2 * (psiS24 z).re : ℝ)) : ℂ) := by
        rw [hΔc, hpsi_c]; simp only [Δr]; push_cast; rfl
      have hN : NpsiS = Δr ^ 2 * (psiS24 z).re := by simp only [NpsiS, hmul, Complex.ofReal_re]
      rw [hN, mul_div_cancel_left₀ _ (sq_pos_of_pos hΔ.2).ne']
    -- 1. `P16 ≥ 0`
    have hP16_nn : 0 ≤ P16 := le_trans (by positivity) hP16_lo
    -- 2. `NpsiS ≥ 2 - 560 * q`
    have hNpsiS_ge := N_psiS24_imPt_ge hge1
    change 2 - 560 * q ≤ NpsiS at hNpsiS_ge
    -- 3. `P2 ≥ 24 + 60480 * q`
    have hq2_le : q ^ 2 ≤ (1 / 1000) * q := by
      have h := mul_le_mul_of_nonneg_right hq_lt.le hq_pos.le
      linarith only [h]
    have hq3_le : q ^ 3 ≤ (1 / 1000) ^ 2 * q := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_pos.le hq_lt.le 2) hq_pos.le
      linarith only [h]
    have hE4_ge : 1 + 240 * q ≤ (E₄ z).re := by
      have hr4_nn : 0 ≤ r4 := by linarith only [hr4l]
      have h1 : 0 ≤ 2160 * q ^ 2 + r4 * q ^ 3 := by positivity
      linarith only [hE4, h1]
    have hE6_nn : 0 ≤ (E₆ z).re := by
      have h1 : 16632 * q ^ 2 ≤ 16632 * ((1 / 1000) * q) := by linarith only [hq2_le]
      have h2 : r6 * q ^ 3 ≤ 131000 * ((1 / 1000) ^ 2 * q) :=
        mul_le_mul hr6h hq3_le (pow_nonneg hq_pos.le 3) (by norm_num)
      linarith only [hE6, hq_lt, h1, h2]
    have hE6_le : (E₆ z).re ≤ 1 - 504 * q := by
      have hr6_nn : 0 ≤ r6 := by linarith only [hr6l]
      have h1 : 0 ≤ 16632 * q ^ 2 + r6 * q ^ 3 := by positivity
      linarith only [hE6, h1]
    have hP2_ge : 24 + 60480 * q ≤ P2 := by
      have h4_3 : (1 + 240 * q) ^ 3 ≤ (E₄ z).re ^ 3 :=
        pow_le_pow_left₀ (by positivity) hE4_ge 3
      have h6_2 : (E₆ z).re ^ 2 ≤ (1 - 504 * q) ^ 2 :=
        pow_le_pow_left₀ hE6_nn hE6_le 2
      have hpoly : 24 + 60480 * q ≤ 49 * (1 + 240 * q) ^ 3 - 25 * (1 - 504 * q) ^ 2 := by
        have hid : (49 * (1 + 240 * q) ^ 3 - 25 * (1 - 504 * q) ^ 2) - (24 + 60480 * q) =
            2116800 * q ^ 2 + 677376000 * q ^ 3 := by ring
        have hnn : 0 ≤ 2116800 * q ^ 2 + 677376000 * q ^ 3 := by positivity
        linarith only [hid, hnn]
      simp only [P2]; linarith only [h4_3, h6_2, hpoly]
    -- 4. `P1 ≤ 70000 * q`
    have hP1_le : P1 ≤ 70000 * q := by
      have hE4_le : (E₄ z).re ≤ 1 + 243 * q := by
        have h1 : 2160 * q ^ 2 ≤ 2160 * ((1 / 1000) * q) := by linarith only [hq2_le]
        have h2 : r4 * q ^ 3 ≤ 7000 * ((1 / 1000) ^ 2 * q) :=
          mul_le_mul hr4h hq3_le (pow_nonneg hq_pos.le 3) (by norm_num)
        linarith only [hE4, h1, h2, hq_pos]
      have hE4_2_le : (E₄ z).re ^ 2 ≤ 1 + 546 * q := by
        have hsq : (E₄ z).re ^ 2 ≤ (1 + 243 * q) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hE4_ge, hq_pos]) hE4_le 2
        have hexp : (1 + 243 * q) ^ 2 = 1 + 486 * q + 59049 * q ^ 2 := by ring
        linarith only [hsq, hexp, hq2_le, hq_pos]
      have hA_nn : 0 ≤ A := by
        have hA3_nn : 0 ≤ A3 := by linarith only [hA3l]
        rw [hA_eq]; positivity
      have hA_le : A ≤ q * (720 + 13030 * q) := by
        have h1 : A3 * q ^ 2 ≤ 69000 * ((1 / 1000) * q) :=
          mul_le_mul hA3h hq2_le (sq_nonneg q) (by norm_num)
        rw [hA_eq]
        exact mul_le_mul_of_nonneg_left (by linarith only [h1, hq_pos]) hq_pos.le
      have hB_np : 0 ≤ -B := by
        have h1 : B3 * q ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hB3h]) (sq_nonneg q)
        have h2 : 0 ≤ q * (1008 + 66528 * q - B3 * q ^ 2) :=
          mul_nonneg hq_pos.le (by linarith only [hq_pos, h1])
        have hid : -B = q * (1008 + 66528 * q - B3 * q ^ 2) := by rw [hB_eq]; ring
        linarith only [hid, h2]
      have hB_le : -B ≤ q * (1008 + 67290 * q) := by
        have h1 : (-B3) * q ^ 2 ≤ 760000 * ((1 / 1000) * q) :=
          mul_le_mul (by linarith only [hB3l]) hq2_le (sq_nonneg q) (by norm_num)
        have hid : -B = q * (1008 + 66528 * q + (-B3) * q ^ 2) := by rw [hB_eq]; ring
        rw [hid]
        exact mul_le_mul_of_nonneg_left (by linarith only [h1, hq_pos]) hq_pos.le
      have h1 : (E₄ z).re ^ 2 * A ≤ (1 + 546 * q) * (q * (720 + 13030 * q)) :=
        mul_le_mul hE4_2_le hA_le hA_nn (by positivity)
      have h2 : (E₆ z).re * (-B) ≤ (1 - 504 * q) * (q * (1008 + 67290 * q)) :=
        mul_le_mul hE6_le hB_le hB_np (by linarith only [hq_lt])
      have hcomb : 49 * ((1 + 546 * q) * (q * (720 + 13030 * q))) +
          25 * ((1 - 504 * q) * (q * (1008 + 67290 * q))) ≤ 70000 * q := by
        have hid : 70000 * q - (49 * ((1 + 546 * q) * (q * (720 + 13030 * q))) +
            25 * ((1 - 504 * q) * (q * (1008 + 67290 * q)))) =
            q * ((9520 - 8882800 * q) + 499249380 * q ^ 2) := by ring
        have hq2_nn : 0 ≤ 499249380 * q ^ 2 := by positivity
        have hnn : 0 ≤ (9520 - 8882800 * q) + 499249380 * q ^ 2 := by linarith only [hq_lt, hq2_nn]
        have hmul := mul_nonneg hq_pos.le hnn
        linarith only [hid, hmul]
      simp only [P1]; linarith only [h1, h2, hcomb]
    -- 5. Bound `12 * π * t * P1` via `t = 11/10 + u` (`12 π u exp(-2 π u) ≤ 3`):
    set u : ℝ := t - 11 / 10
    have hu_nn : 0 ≤ u := by simp only [u]; linarith only [hle]
    have hu_exp : 12 * π * u * q ≤ (1 / 1000) * 3 := by
      have h4pi : 4 * π * u ≤ Real.exp (2 * π * u) := by
        have hsum := Real.sum_le_exp_of_nonneg (x := 2 * π * u) (by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum
        have hid : 1 + 2 * π * u + (2 * π * u) ^ 2 / 2 - 4 * π * u =
            (1 - π * u) ^ 2 + (π * u) ^ 2 := by ring
        have hs1 : 0 ≤ (1 - π * u) ^ 2 := sq_nonneg _
        have hs2 : 0 ≤ (π * u) ^ 2 := sq_nonneg _
        linarith only [hsum, hid, hs1, hs2]
      have hq_split : q = Real.exp (-2 * π * (11 / 10)) * Real.exp (-(2 * π * u)) := by
        simp only [q, u]; rw [← Real.exp_add]; congr 1; ring
      have h11 : Real.exp (-2 * π * (11 / 10)) ≤ 1 / 1000 := by
        have hsq : Real.exp (-2 * π * (11 / 10)) = Real.exp (-11 * π / 10) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hsq]
        have h2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_eleven_pi_div_ten_lt.le 2
        linarith only [h2]
      have hstep : 12 * π * u * Real.exp (-(2 * π * u)) ≤ 3 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith only [h4pi]
      rw [hq_split, show 12 * π * u * (Real.exp (-2 * π * (11 / 10)) * Real.exp (-(2 * π * u))) =
        Real.exp (-2 * π * (11 / 10)) * (12 * π * u * Real.exp (-(2 * π * u))) by ring]
      exact mul_le_mul h11 hstep (by positivity) (by norm_num)
    have h12pi : 12 * π * t * P1 ≤ 12 * (31416 / 10000) * (11 / 10) * 70000 * q + 210 := by
      have h1 : 12 * π * t * P1 ≤ 12 * π * t * (70000 * q) :=
        mul_le_mul_of_nonneg_left hP1_le (by positivity)
      have hsplit : 12 * π * t * (70000 * q) =
          12 * π * (11 / 10) * 70000 * q + 70000 * (12 * π * u * q) := by
        simp only [u]; ring
      rw [hsplit] at h1
      have h2 : 12 * π * (11 / 10) * 70000 * q ≤ 12 * (31416 / 10000) * (11 / 10) * 70000 * q := by
        have hm := mul_le_mul_of_nonneg_right hpi_hi.le
          (show 0 ≤ 12 * (11 / 10) * 70000 * q by positivity)
        linarith only [hm]
      linarith only [h1, h2, hu_exp]
    have hscaled : 0 ≤ 432 * NpsiS + 36 * P2 - 12 * π * t * P1 + π ^ 2 * t ^ 2 * P16 := by
      have hP16_term : 0 ≤ π ^ 2 * t ^ 2 * P16 := by positivity
      linarith only [hNpsiS_ge, hP2_ge, h12pi, hq_lt, hP16_term]
    unfold G24
    rw [phi24_S_imPt_re t ht, hphi24_re, hphiM10_re, hphiM12_re, hpsiS_re]
    have hfac : (π / 113218560) * (-(t ^ 2) * (P16 / Δr ^ 2) + (12 / π) * t * (P1 / Δr ^ 2) -
          (36 / π ^ 2) * (P2 / Δr ^ 2)) - (1 / (262080 * π)) * (NpsiS / Δr ^ 2) =
        -(1 / (113218560 * π * Δr ^ 2)) *
          (432 * NpsiS + 36 * P2 - 12 * π * t * P1 + π ^ 2 * t ^ 2 * P16) := by
      have hpi0 : π ≠ 0 := Real.pi_ne_zero
      have hΔ0 : Δr ≠ 0 := hΔ.2.ne'
      field_simp; ring
    rw [hfac]
    have hpos : 0 ≤ (1 / (113218560 * π * Δr ^ 2)) *
        (432 * NpsiS + 36 * P2 - 12 * π * t * P1 + π ^ 2 * t ^ 2 * P16) :=
      mul_nonneg (div_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _))) hscaled
    linarith

end

end MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour
