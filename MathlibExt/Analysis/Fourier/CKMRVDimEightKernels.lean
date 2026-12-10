/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVModularTools

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dimension-8 CKMRV generating kernels

This file defines the plus-sector and minus-sector generating kernels `PhiPlus`, `PhiMinus`,
`g3Plus`, `g3Minus` (together with their `1`-periodic `A`/`B` decompositions) for radial Fourier
interpolation in dimension 8, and proves:
- their algebraic transformation laws under `τ ↦ τ + 1`, `τ ↦ -1/τ`, `z ↦ z + 1`, and the
  second-difference identities `g3(τ, z + 1) + g3(τ, z - 1) - 2 g3(τ, z) = 2 Phi(τ, z)`;
- removable singularities and simple-pole residues at `z = τ`, `z = -1/τ`, and `z = τ ± 1`;
- uniform exponential decay bounds on the contour rays and horizontal segments via cusp
  factorizations, compactness + asymptotics, and the Maximum Modulus Principle.
-/

open Complex Real Filter Topology MeasureTheory
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup SlashInvariantForm
open MathlibExt.Analysis.Fourier.ViazovskaDimEight hiding imPt imPt_im
open MathlibExt.Analysis.Fourier.CKMRVContourTools
open MathlibExt.Analysis.Fourier.CKMRVModularTools
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane

noncomputable section

namespace MathlibExt.Analysis.Fourier.CKMRVDimEightKernels

@[expose] public section

private lemma coe_S_smul (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = (-(z : ℂ))⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]

private lemma S_smul_S (z : ℍ) : ModularGroup.S • (ModularGroup.S • z) = z := by
  apply UpperHalfPlane.ext
  rw [coe_S_smul, coe_S_smul]; simp

/-! ### Section 1: Kernel definitions and algebraic transformation laws -/

/-- Plus-sector auxiliary kernel `H₆(τ, z) = (E₆(τ) E₄(z)² / Δ(z)) / (j(τ) - j(z))`. -/
def H6 (τ z : ℍ) : ℂ :=
  (E₆ τ * E₄ z ^ 2 / ModularForm.discriminant z) / (jInv τ - jInv z)

/-- Auxiliary kernel `H₄(τ, z) = (E₄(τ) E₄(z) E₆(z) / Δ(z)) / (j(τ) - j(z))`. -/
def H4 (τ z : ℍ) : ℂ :=
  (E₄ τ * E₄ z * E₆ z / ModularForm.discriminant z) / (jInv τ - jInv z)

/-- Plus-sector auxiliary kernel `H₂(τ, z) = (E₄(τ)² E₆(τ) / Δ(τ)) / (j(τ) - j(z))`. -/
def H2 (τ z : ℍ) : ℂ :=
  (E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ) / (jInv τ - jInv z)

/-- Plus-sector `A`-block `G_a(τ, z)`. -/
def Ga (τ z : ℍ) : ℂ :=
  E2 z * H4 τ z - E2 τ * H2 τ z + E₄ τ

/-- Plus-sector `B`-block `G_b(τ, z)`. -/
def Gb (τ z : ℍ) : ℂ :=
  E2 z ^ 2 * H6 τ z - 2 * E2 τ * E2 z * H4 τ z + E2 τ ^ 2 * H2 τ z +
    (E₆ τ - 2 * E2 τ * E₄ τ)

/-- `1`-periodic `A`-component of `PhiPlus` in `τ`. -/
def APlusKer (τ z : ℍ) : ℂ := (I * π / 3) * Ga τ z

/-- `1`-periodic `B`-component of `PhiPlus` in `τ`. -/
def BPlusKer (τ z : ℍ) : ℂ := (-I * π / 18) * Gb τ z

/-- Plus-sector generating kernel `Φ₊(τ, z) = A₊(τ, z) + πi τ B₊(τ, z)`. -/
def PhiPlus (τ z : ℍ) : ℂ := APlusKer τ z + π * I * (τ : ℂ) * BPlusKer τ z

/-- `S`-transformed plus-sector kernel `g_{3,+}(τ, z) = z² Φ₊(τ, -1/z)`. -/
def g3Plus (τ z : ℍ) : ℂ := (z : ℂ) ^ 2 * PhiPlus τ (ModularGroup.S • z)

/-- `S`-transformed `B`-component `g_{3,B,+}(τ, z) = z² B₊(τ, -1/z)`. -/
def g3BPlus (τ z : ℍ) : ℂ := (z : ℂ) ^ 2 * BPlusKer τ (ModularGroup.S • z)

/-- Minus-sector primitive kernel `M₀(τ, z) = θ₃(τ)⁴ θ₄(τ)⁴ ψ₀(z) / (K₂(τ) - K₂(z))`. -/
def M0 (τ z : ℍ) : ℂ :=
  theta3 τ ^ 4 * theta4 τ ^ 4 * psi0 z / (K2 τ - K2 z)

/-- `S`-transformed `M₀`: `Q₀(τ, w) = w² M₀(τ, -1/w)`. -/
def Q0 (τ w : ℍ) : ℂ := (w : ℂ) ^ 2 * M0 τ (ModularGroup.S • w)

/-- Minus-sector `B`-block `F_b(τ, z) = -Q₀(τ, z) + Q₀(τ, z + 1)`. -/
def Fb (τ z : ℍ) : ℂ := -Q0 τ z + Q0 τ ((1 : ℝ) +ᵥ z)

/-- `P₀(τ, z) = F_b(τ, z)`. -/
def P0 (τ z : ℍ) : ℂ := Fb τ z

/-- `P_S(τ, z) = τ⁻⁴ F_b(-1/τ, z)`. -/
def PS (τ z : ℍ) : ℂ := ((τ : ℂ) ^ 4)⁻¹ * Fb (ModularGroup.S • τ) z

/-- `P_T(τ, z) = (τ + 1)⁻⁴ F_b(-1/(τ + 1), z)`. -/
def PT (τ z : ℍ) : ℂ := (((τ : ℂ) + 1) ^ 4)⁻¹ * Fb (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) z

/-- `1`-periodic `A`-component of `PhiMinus` in `τ`. -/
def AMinusKer (τ z : ℍ) : ℂ :=
  (2 * I / π) * (L_S z * H4 τ z + (L τ - π * I * (τ : ℂ)) * P0 τ z + L_S τ * PS τ z)

/-- `1`-periodic `B`-component of `PhiMinus` in `τ`. -/
def BMinusKer (τ z : ℍ) : ℂ := (2 * I / π) * P0 τ z

/-- Minus-sector generating kernel `Φ₋(τ, z) = A₋(τ, z) + πi τ B₋(τ, z)`. -/
def PhiMinus (τ z : ℍ) : ℂ := AMinusKer τ z + π * I * (τ : ℂ) * BMinusKer τ z

/-- `S`-transformed minus-sector kernel `g_{3,-}(τ, z) = -z² Φ₋(τ, -1/z)`. -/
def g3Minus (τ z : ℍ) : ℂ := -((z : ℂ) ^ 2 * PhiMinus τ (ModularGroup.S • z))

/-- `S`-transformed `B`-component `g_{3,B,-}(τ, z) = -z² B₋(τ, -1/z)`. -/
def g3BMinus (τ z : ℍ) : ℂ := -((z : ℂ) ^ 2 * BMinusKer τ (ModularGroup.S • z))

theorem PhiPlus_eq (τ z : ℍ) :
    PhiPlus τ z = (I * π / 3) * Ga τ z + (π ^ 2 / 18) * (τ : ℂ) * Gb τ z := by
  unfold PhiPlus APlusKer BPlusKer
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination -(π : ℂ) ^ 2 * (τ : ℂ) * Gb τ z / 18 * hI2

theorem PhiMinus_eq (τ z : ℍ) :
    PhiMinus τ z = (2 * I / π) * (L_S z * H4 τ z + L τ * P0 τ z + L_S τ * PS τ z) := by
  unfold PhiMinus AMinusKer BMinusKer
  ring

/-! #### Basic `1`-periodicity and `S`-transformation laws of `H₆, H₄, H₂` -/

theorem H6_tau_vadd_one (τ z : ℍ) : H6 ((1 : ℝ) +ᵥ τ) z = H6 τ z := by
  unfold H6; rw [E₆_vadd_one, jInv_vadd_one]

theorem H4_tau_vadd_one (τ z : ℍ) : H4 ((1 : ℝ) +ᵥ τ) z = H4 τ z := by
  unfold H4; rw [E₄_vadd_one, jInv_vadd_one]

theorem H2_tau_vadd_one (τ z : ℍ) : H2 ((1 : ℝ) +ᵥ τ) z = H2 τ z := by
  unfold H2; rw [E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one, jInv_vadd_one]

theorem H6_z_vadd_one (τ z : ℍ) : H6 τ ((1 : ℝ) +ᵥ z) = H6 τ z := by
  unfold H6; rw [E₄_vadd_one, discriminant_vadd_one, jInv_vadd_one]

theorem H4_z_vadd_one (τ z : ℍ) : H4 τ ((1 : ℝ) +ᵥ z) = H4 τ z := by
  unfold H4; rw [E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one, jInv_vadd_one]

theorem H2_z_vadd_one (τ z : ℍ) : H2 τ ((1 : ℝ) +ᵥ z) = H2 τ z := by
  unfold H2; rw [jInv_vadd_one]

theorem H6_tau_S_smul (τ z : ℍ) : H6 (ModularGroup.S • τ) z = (τ : ℂ) ^ 6 * H6 τ z := by
  unfold H6; rw [E₆_S_smul, jInv_S_smul]; ring

theorem H4_tau_S_smul (τ z : ℍ) : H4 (ModularGroup.S • τ) z = (τ : ℂ) ^ 4 * H4 τ z := by
  unfold H4; rw [E₄_S_smul, jInv_S_smul]; ring

theorem H2_tau_S_smul (τ z : ℍ) : H2 (ModularGroup.S • τ) z = (τ : ℂ) ^ 2 * H2 τ z := by
  unfold H2; rw [E₄_S_smul, E₆_S_smul, discriminant_S_smul, jInv_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

theorem H6_z_S_smul (τ z : ℍ) : H6 τ (ModularGroup.S • z) = ((z : ℂ) ^ 4)⁻¹ * H6 τ z := by
  unfold H6; rw [E₄_S_smul, discriminant_S_smul, jInv_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp

theorem H4_z_S_smul (τ z : ℍ) : H4 τ (ModularGroup.S • z) = ((z : ℂ) ^ 2)⁻¹ * H4 τ z := by
  unfold H4; rw [E₄_S_smul, E₆_S_smul, discriminant_S_smul, jInv_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp

theorem H2_z_S_smul (τ z : ℍ) : H2 τ (ModularGroup.S • z) = H2 τ z := by
  unfold H2; rw [jInv_S_smul]

/-! #### Plus-sector `T`-laws, `S`-laws, and second-difference identity -/

theorem Ga_tau_vadd_one (τ z : ℍ) : Ga ((1 : ℝ) +ᵥ τ) z = Ga τ z := by
  unfold Ga; rw [H4_tau_vadd_one, E2_vadd_one, H2_tau_vadd_one, E₄_vadd_one]

theorem Gb_tau_vadd_one (τ z : ℍ) : Gb ((1 : ℝ) +ᵥ τ) z = Gb τ z := by
  unfold Gb
  rw [H6_tau_vadd_one, E2_vadd_one, H4_tau_vadd_one, H2_tau_vadd_one, E₆_vadd_one, E₄_vadd_one]

theorem APlusKer_tau_vadd_one (τ z : ℍ) : APlusKer ((1 : ℝ) +ᵥ τ) z = APlusKer τ z := by
  unfold APlusKer; rw [Ga_tau_vadd_one]

theorem BPlusKer_tau_vadd_one (τ z : ℍ) : BPlusKer ((1 : ℝ) +ᵥ τ) z = BPlusKer τ z := by
  unfold BPlusKer; rw [Gb_tau_vadd_one]

theorem PhiPlus_tau_vadd_one (τ z : ℍ) :
    PhiPlus ((1 : ℝ) +ᵥ τ) z = PhiPlus τ z + π * I * BPlusKer τ z := by
  unfold PhiPlus
  rw [APlusKer_tau_vadd_one, BPlusKer_tau_vadd_one, UpperHalfPlane.coe_vadd]
  push_cast; ring

theorem Ga_z_vadd_one (τ z : ℍ) : Ga τ ((1 : ℝ) +ᵥ z) = Ga τ z := by
  unfold Ga; rw [E2_vadd_one, H4_z_vadd_one, H2_z_vadd_one]

theorem Gb_z_vadd_one (τ z : ℍ) : Gb τ ((1 : ℝ) +ᵥ z) = Gb τ z := by
  unfold Gb; rw [E2_vadd_one, H6_z_vadd_one, H4_z_vadd_one, H2_z_vadd_one]

theorem APlusKer_z_vadd_one (τ z : ℍ) : APlusKer τ ((1 : ℝ) +ᵥ z) = APlusKer τ z := by
  unfold APlusKer; rw [Ga_z_vadd_one]

theorem BPlusKer_z_vadd_one (τ z : ℍ) : BPlusKer τ ((1 : ℝ) +ᵥ z) = BPlusKer τ z := by
  unfold BPlusKer; rw [Gb_z_vadd_one]

theorem PhiPlus_z_vadd_one (τ z : ℍ) : PhiPlus τ ((1 : ℝ) +ᵥ z) = PhiPlus τ z := by
  unfold PhiPlus; rw [APlusKer_z_vadd_one, BPlusKer_z_vadd_one]

theorem PhiPlus_tau_S_smul (τ z : ℍ) :
    PhiPlus (ModularGroup.S • τ) z = -(τ : ℂ) ^ 4 * PhiPlus τ z := by
  rw [PhiPlus_eq, PhiPlus_eq]
  unfold Ga Gb
  rw [H6_tau_S_smul, H4_tau_S_smul, H2_tau_S_smul, E2_S_smul, E₄_S_smul, E₆_S_smul, coe_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

theorem g3Plus_tau_S_smul (τ z : ℍ) :
    g3Plus (ModularGroup.S • τ) z = -(τ : ℂ) ^ 4 * g3Plus τ z := by
  unfold g3Plus; rw [PhiPlus_tau_S_smul]; ring

/-- Quadratic decomposition of `g₃₊(τ, w)` with `1`-periodic coefficients in `w`. -/
theorem g3Plus_eq_quad (τ w : ℍ) :
    g3Plus τ w = (w : ℂ) ^ 2 * PhiPlus τ w +
      (w : ℂ) * (2 * H4 τ w + (2 * I * π / 3) * (τ : ℂ) * (E2 τ * H4 τ w - E2 w * H6 τ w)) -
      2 * (τ : ℂ) * H6 τ w := by
  unfold g3Plus
  rw [PhiPlus_eq, PhiPlus_eq]
  unfold Ga Gb
  rw [E2_S_smul, H6_z_S_smul, H4_z_S_smul, H2_z_S_smul]
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem g3Plus_second_diff (τ w : ℍ) :
    g3Plus τ ((1 : ℝ) +ᵥ w) + g3Plus τ ((-1 : ℝ) +ᵥ w) - 2 * g3Plus τ w = 2 * PhiPlus τ w := by
  have hshift_neg : ∀ f : ℍ → ℂ, (∀ u, f ((1 : ℝ) +ᵥ u) = f u) →
      f ((-1 : ℝ) +ᵥ w) = f w := by
    intro f hf
    have heq : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w) = w := by
      apply UpperHalfPlane.ext; simp
    rw [← hf ((-1 : ℝ) +ᵥ w), heq]
  rw [g3Plus_eq_quad τ ((1 : ℝ) +ᵥ w), g3Plus_eq_quad τ ((-1 : ℝ) +ᵥ w), g3Plus_eq_quad τ w]
  rw [PhiPlus_z_vadd_one, H4_z_vadd_one, H6_z_vadd_one, E2_vadd_one]
  rw [hshift_neg (PhiPlus τ) (PhiPlus_z_vadd_one τ),
    hshift_neg (H4 τ) (H4_z_vadd_one τ),
    hshift_neg (H6 τ) (H6_z_vadd_one τ),
    hshift_neg E2 E2_vadd_one]
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-! #### Minus-sector algebraic identities, `M₀` partial fraction, and second-difference law -/

theorem E₄_mul_E₆_div_discriminant_eq (z : ℍ) :
    E₄ z * E₆ z / ModularForm.discriminant z =
      psi0 z * (K2 z + 256) * (K2 z - 512) / K2 z ^ 2 := by
  rw [E₄_eq_theta, E₆_eq_theta, discriminant_eq_theta]
  unfold psi0 K2
  have hj := jacobi_abstruse_identity z
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  have h28 : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  have h38 : theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 := by ring
  have h48 : theta4 z ^ 8 = (theta4 z ^ 4) ^ 2 := by ring
  have hprod : (theta2 z * theta3 z * theta4 z) ^ 8 =
      (theta2 z ^ 4) ^ 2 * (theta3 z ^ 4) ^ 2 * (theta4 z ^ 4) ^ 2 := by ring
  rw [h28, h38, h48, hprod, hj]
  have h24 : theta2 z ^ 4 ≠ 0 := pow_ne_zero 4 h2
  have h44 : theta4 z ^ 4 ≠ 0 := pow_ne_zero 4 h4
  have hsum : theta2 z ^ 4 + theta4 z ^ 4 ≠ 0 := by rw [← hj]; exact pow_ne_zero 4 h3
  field_simp
  ring

/-- Partial-fraction identity linking `M₀` and `H₄`. -/
theorem M0_sum_eq_H4 (τ z : ℍ)
    (h1 : K2 τ ≠ K2 z) (h2 : K2 (ModularGroup.S • τ) ≠ K2 z)
    (h3 : K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) ≠ K2 z) :
    M0 τ z + ((τ : ℂ) ^ 4)⁻¹ * M0 (ModularGroup.S • τ) z +
      (((τ : ℂ) + 1) ^ 4)⁻¹ * M0 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) z = H4 τ z := by
  have hfac : (K2 z + 256) ^ 3 - jInv τ * K2 z ^ 2 =
      (K2 z - K2 τ) * (K2 z - K2 (ModularGroup.S • τ)) *
        (K2 z - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ))) := by
    rw [jInv_eq_K2, K2_S_smul, K2_S_smul_vadd_one]
    unfold K2
    have ha : theta2 τ ≠ 0 := theta2_ne_zero τ
    have hb : theta3 τ ≠ 0 := theta3_ne_zero τ
    have hc : theta4 τ ≠ 0 := theta4_ne_zero τ
    have hj := jacobi_abstruse_identity τ
    have ha8 : theta2 τ ^ 8 = (theta2 τ ^ 4) ^ 2 := by ring
    have hb8 : theta3 τ ^ 8 = (theta3 τ ^ 4) ^ 2 := by ring
    have hc8 : theta4 τ ^ 8 = (theta4 τ ^ 4) ^ 2 := by ring
    rw [ha8, hb8, hc8, hj]
    have ha4 : theta2 τ ^ 4 ≠ 0 := pow_ne_zero 4 ha
    have hc4 : theta4 τ ^ 4 ≠ 0 := pow_ne_zero 4 hc
    have hsum : theta2 τ ^ 4 + theta4 τ ^ 4 ≠ 0 := by rw [← hj]; exact pow_ne_zero 4 hb
    field_simp; ring
  have hj_diff : jInv τ - jInv z =
      (K2 τ - K2 z) * (K2 (ModularGroup.S • τ) - K2 z) *
        (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) - K2 z) / K2 z ^ 2 := by
    rw [jInv_eq_K2 z]
    have hKz : K2 z ≠ 0 := K2_ne_zero z
    field_simp [hKz]
    linear_combination -hfac
  have hH4 : H4 τ z = E₄ τ * psi0 z * (K2 z + 256) * (K2 z - 512) /
      ((K2 τ - K2 z) * (K2 (ModularGroup.S • τ) - K2 z) *
        (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) - K2 z)) := by
    unfold H4
    rw [show E₄ τ * E₄ z * E₆ z / ModularForm.discriminant z =
        E₄ τ * (E₄ z * E₆ z / ModularForm.discriminant z) by ring,
      E₄_mul_E₆_div_discriminant_eq, hj_diff]
    have hKz : K2 z ≠ 0 := K2_ne_zero z
    have hK1 : K2 τ - K2 z ≠ 0 := sub_ne_zero.mpr h1
    have hK2 : K2 (ModularGroup.S • τ) - K2 z ≠ 0 := sub_ne_zero.mpr h2
    have hK3 : K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) - K2 z ≠ 0 := sub_ne_zero.mpr h3
    field_simp [hKz, hK1, hK2, hK3]
  rw [hH4]
  unfold M0
  rw [theta3_S_smul_pow_four, theta4_S_smul_pow_four, theta3_S_smul_pow_four,
    theta4_S_smul_pow_four, theta3_vadd_one, theta2_pow_four_vadd_one,
    UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hτ1 : (τ : ℂ) + 1 ≠ 0 := by
    have h := ((1 : ℝ) +ᵥ τ).ne_zero
    simpa [UpperHalfPlane.coe_vadd, add_comm] using h
  have hK1 : K2 τ - K2 z ≠ 0 := sub_ne_zero.mpr h1
  have hK2 : K2 (ModularGroup.S • τ) - K2 z ≠ 0 := sub_ne_zero.mpr h2
  have hK3 : K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) - K2 z ≠ 0 := sub_ne_zero.mpr h3
  set k : ℂ := K2 z
  field_simp [hτ, hτ1, hK1, hK2, hK3]
  rw [K2_S_smul, K2_S_smul_vadd_one, E₄_eq_theta]
  unfold K2
  have ha : theta2 τ ≠ 0 := theta2_ne_zero τ
  have hb : theta3 τ ≠ 0 := theta3_ne_zero τ
  have hc : theta4 τ ≠ 0 := theta4_ne_zero τ
  have hj := jacobi_abstruse_identity τ
  have ha8 : theta2 τ ^ 8 = (theta2 τ ^ 4) ^ 2 := by ring
  have hb8 : theta3 τ ^ 8 = (theta3 τ ^ 4) ^ 2 := by ring
  have hc8 : theta4 τ ^ 8 = (theta4 τ ^ 4) ^ 2 := by ring
  rw [ha8, hb8, hc8, hj]
  have ha4 : theta2 τ ^ 4 ≠ 0 := pow_ne_zero 4 ha
  have hc4 : theta4 τ ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hsum : theta2 τ ^ 4 + theta4 τ ^ 4 ≠ 0 := by rw [← hj]; exact pow_ne_zero 4 hb
  field_simp [ha4, hc4, hsum]
  ring

theorem M0_tau_vadd_one (τ z : ℍ) : M0 ((1 : ℝ) +ᵥ τ) z = M0 τ z := by
  unfold M0; rw [theta3_vadd_one, theta4_vadd_one, K2_vadd_one]; ring

theorem M0_z_vadd_one (τ z : ℍ) : M0 τ ((1 : ℝ) +ᵥ z) = M0 τ z := by
  unfold M0; rw [psi0_vadd_one, K2_vadd_one]

/-- Explicit closed form of `Q₀(τ, w) = w² M₀(τ, -1/w)` (no explicit `w` factor). -/
theorem Q0_eq (τ w : ℍ) :
    Q0 τ w = -128 * theta3 τ ^ 4 * theta4 τ ^ 4 *
      ((theta3 w ^ 4 + theta2 w ^ 4) / theta4 w ^ 8) / (K2 τ - K2 (ModularGroup.S • w)) := by
  unfold Q0 M0 psi0
  rw [theta3_S_smul_pow_four, theta4_S_smul_pow_four]
  have h28 : theta2 (ModularGroup.S • w) ^ 8 = (w : ℂ) ^ 4 * theta4 w ^ 8 := by
    calc theta2 (ModularGroup.S • w) ^ 8 = (theta2 (ModularGroup.S • w) ^ 4) ^ 2 := by ring
      _ = (-(w : ℂ) ^ 2 * theta4 w ^ 4) ^ 2 := by rw [theta2_S_smul_pow_four]
      _ = (w : ℂ) ^ 4 * theta4 w ^ 8 := by ring
  rw [h28]
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  have h4 : theta4 w ≠ 0 := theta4_ne_zero w
  field_simp; ring

/-- Explicit closed form of `Q₀(τ, w + 1)`. -/
theorem Q0_vadd_one_eq (τ w : ℍ) :
    Q0 τ ((1 : ℝ) +ᵥ w) = -128 * theta3 τ ^ 4 * theta4 τ ^ 4 *
      ((theta4 w ^ 4 - theta2 w ^ 4) / theta3 w ^ 8) /
        (K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ w))) := by
  rw [Q0_eq, theta3_vadd_one, theta2_pow_four_vadd_one]
  have h48 : theta4 ((1 : ℝ) +ᵥ w) ^ 8 = theta3 w ^ 8 := by
    calc theta4 ((1 : ℝ) +ᵥ w) ^ 8 = (theta4 ((1 : ℝ) +ᵥ w) ^ 4) ^ 2 := by ring
      _ = (theta3 w ^ 4) ^ 2 := by rw [theta4_vadd_one]
      _ = theta3 w ^ 8 := by ring
  rw [h48]; ring

/-- `Q₀(τ, w)` is `2`-periodic in `w`. -/
theorem Q0_z_vadd_two (τ w : ℍ) : Q0 τ ((2 : ℝ) +ᵥ w) = Q0 τ w := by
  have h2 : ((2 : ℝ) +ᵥ w : ℍ) = (1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ w) := by
    apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
  rw [h2, Q0_vadd_one_eq, Q0_eq]
  rw [theta4_vadd_one, theta2_pow_four_vadd_one]
  have h38 : theta3 ((1 : ℝ) +ᵥ w) ^ 8 = theta4 w ^ 8 := by
    calc theta3 ((1 : ℝ) +ᵥ w) ^ 8 = (theta3 ((1 : ℝ) +ᵥ w) ^ 4) ^ 2 := by ring
      _ = (theta4 w ^ 4) ^ 2 := by rw [theta3_vadd_one]
      _ = theta4 w ^ 8 := by ring
  have hK : K2 (ModularGroup.S • ((1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ w))) = K2 (ModularGroup.S • w) := by
    rw [K2_S_smul_vadd_one, K2_S_smul, theta4_vadd_one, theta2_pow_four_vadd_one, h38]; ring
  rw [h38, hK]; ring

theorem Q0_z_vadd_neg_one (τ w : ℍ) : Q0 τ ((-1 : ℝ) +ᵥ w) = Q0 τ ((1 : ℝ) +ᵥ w) := by
  have h : ((1 : ℝ) +ᵥ w : ℍ) = (2 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w) := by
    apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
  rw [h, Q0_z_vadd_two]

theorem Fb_tau_vadd_one (τ z : ℍ) : Fb ((1 : ℝ) +ᵥ τ) z = Fb τ z := by
  unfold Fb Q0; rw [M0_tau_vadd_one, M0_tau_vadd_one]

theorem Fb_z_vadd_one (τ z : ℍ) : Fb τ ((1 : ℝ) +ᵥ z) = -Fb τ z := by
  unfold Fb
  have h2 : ((1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ z) : ℍ) = (2 : ℝ) +ᵥ z := by
    apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
  rw [h2, Q0_z_vadd_two]; ring

theorem P0_tau_vadd_one (τ z : ℍ) : P0 ((1 : ℝ) +ᵥ τ) z = P0 τ z := Fb_tau_vadd_one τ z

theorem BMinusKer_tau_vadd_one (τ z : ℍ) : BMinusKer ((1 : ℝ) +ᵥ τ) z = BMinusKer τ z := by
  unfold BMinusKer; rw [P0_tau_vadd_one]

theorem PS_tau_vadd_one (τ z : ℍ) : PS ((1 : ℝ) +ᵥ τ) z = PT τ z := by
  unfold PS PT
  rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm (1 : ℂ) (τ : ℂ)]

/-- `P₀ + P_S + P_T = 0` whenever `z` is not in the `SL(2, ℤ)`-orbit of `τ`. -/
theorem P0_add_PS_add_PT (τ z : ℍ) (hne : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    P0 τ z + PS τ z + PT τ z = 0 := by
  have hK_ne : ∀ w : ℍ, (∀ γ : SL(2, ℤ), w ≠ γ • τ) →
      K2 τ ≠ K2 w ∧ K2 (ModularGroup.S • τ) ≠ K2 w ∧
        K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) ≠ K2 w := by
    intro w hw
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨γ, hγ⟩ := K2_eq_imp_orbit h.symm; exact hw γ hγ
    · obtain ⟨γ, hγ⟩ := K2_eq_imp_orbit h.symm
      exact hw (γ * ModularGroup.S) (by rw [mul_smul]; exact hγ)
    · obtain ⟨γ, hγ⟩ := K2_eq_imp_orbit h.symm
      have h1 : (1 : ℝ) +ᵥ τ = ModularGroup.T • τ := by
        apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_T_smul]
      rw [h1] at hγ
      exact hw (γ * ModularGroup.S * ModularGroup.T) (by rw [mul_smul, mul_smul]; exact hγ)
  have hSw : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ := fun γ h => by
    have h1 := congrArg (ModularGroup.S • ·) h
    rw [S_smul_S, ← mul_smul] at h1
    exact hne (ModularGroup.S * γ) h1
  have hSTw : ∀ γ : SL(2, ℤ), ModularGroup.S • ((1 : ℝ) +ᵥ z) ≠ γ • τ := fun γ h => by
    have h1 : (1 : ℝ) +ᵥ z = ModularGroup.T • z := by
      apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_T_smul]
    rw [h1] at h
    have h2 := congrArg (ModularGroup.T⁻¹ • ·) (congrArg (ModularGroup.S • ·) h)
    rw [S_smul_S, inv_smul_smul, ← mul_smul, ← mul_smul] at h2
    exact hne (ModularGroup.T⁻¹ * ModularGroup.S * γ) h2
  obtain ⟨hS1, hS2, hS3⟩ := hK_ne (ModularGroup.S • z) hSw
  obtain ⟨hT1, hT2, hT3⟩ := hK_ne (ModularGroup.S • ((1 : ℝ) +ᵥ z)) hSTw
  have hsumS := M0_sum_eq_H4 τ (ModularGroup.S • z) hS1 hS2 hS3
  have hsumT := M0_sum_eq_H4 τ (ModularGroup.S • ((1 : ℝ) +ᵥ z)) hT1 hT2 hT3
  have hH4S : (z : ℂ) ^ 2 * H4 τ (ModularGroup.S • z) = H4 τ z := by
    rw [H4_z_S_smul]; have hz : (z : ℂ) ≠ 0 := z.ne_zero; field_simp
  have hH4T : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) ^ 2 * H4 τ (ModularGroup.S • ((1 : ℝ) +ᵥ z)) = H4 τ z := by
    rw [H4_z_S_smul, H4_z_vadd_one]
    have hz1 : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) ≠ 0 := ((1 : ℝ) +ᵥ z).ne_zero
    field_simp
  unfold P0 PS PT Fb Q0
  linear_combination -(z : ℂ) ^ 2 * hsumS + (((1 : ℝ) +ᵥ z : ℍ) : ℂ) ^ 2 * hsumT - hH4S + hH4T

theorem AMinusKer_tau_vadd_one (τ z : ℍ) (hne : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    AMinusKer ((1 : ℝ) +ᵥ τ) z = AMinusKer τ z := by
  have hsum := P0_add_PS_add_PT τ z hne
  have hPS1 : PS ((1 : ℝ) +ᵥ τ) z = -P0 τ z - PS τ z := by
    rw [PS_tau_vadd_one]; linear_combination hsum
  unfold AMinusKer
  rw [H4_tau_vadd_one, L_vadd_one, P0_tau_vadd_one, L_S_vadd_one, hPS1,
    UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  ring

theorem PhiMinus_tau_vadd_one (τ z : ℍ) (hne : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    PhiMinus ((1 : ℝ) +ᵥ τ) z = PhiMinus τ z + π * I * BMinusKer τ z := by
  unfold PhiMinus
  rw [AMinusKer_tau_vadd_one τ z hne, BMinusKer_tau_vadd_one,
    UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  ring

theorem PhiMinus_z_vadd_one (τ z : ℍ) : PhiMinus τ ((1 : ℝ) +ᵥ z) = -PhiMinus τ z := by
  rw [PhiMinus_eq, PhiMinus_eq]
  unfold P0 PS
  rw [L_S_vadd_one, H4_z_vadd_one, Fb_z_vadd_one, Fb_z_vadd_one]
  ring

theorem PhiMinus_tau_S_smul (τ z : ℍ) :
    PhiMinus (ModularGroup.S • τ) z = (τ : ℂ) ^ 4 * PhiMinus τ z := by
  rw [PhiMinus_eq, PhiMinus_eq]
  have hP0S : P0 (ModularGroup.S • τ) z = (τ : ℂ) ^ 4 * PS τ z := by
    unfold P0 PS; have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero; field_simp
  have hPSS : PS (ModularGroup.S • τ) z = (τ : ℂ) ^ 4 * P0 τ z := by
    unfold PS P0
    rw [S_smul_S, coe_S_smul]
    have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
    field_simp
  have hLS : L_S (ModularGroup.S • τ) = L τ := by unfold L_S; rw [S_smul_S]
  have hL : L (ModularGroup.S • τ) = L_S τ := rfl
  rw [H4_tau_S_smul, hP0S, hPSS, hLS, hL]
  ring

theorem g3Minus_tau_S_smul (τ z : ℍ) :
    g3Minus (ModularGroup.S • τ) z = (τ : ℂ) ^ 4 * g3Minus τ z := by
  unfold g3Minus; rw [PhiMinus_tau_S_smul]; ring

/-- Exact `S`-transform of `F_b`: `-w² F_b(τ, -1/w) = M₀(τ, w) - Q₀(τ, w - 1)`. -/
theorem neg_z_sq_mul_Fb_S_smul (τ w : ℍ) :
    -((w : ℂ) ^ 2 * Fb τ (ModularGroup.S • w)) = M0 τ w - Q0 τ ((-1 : ℝ) +ᵥ w) := by
  have hS1S : ModularGroup.S • ((1 : ℝ) +ᵥ (ModularGroup.S • w)) =
      (-1 : ℝ) +ᵥ (ModularGroup.S • ((-1 : ℝ) +ᵥ w)) := by
    apply UpperHalfPlane.ext
    rw [coe_S_smul, UpperHalfPlane.coe_vadd, coe_S_smul,
      UpperHalfPlane.coe_vadd, coe_S_smul, UpperHalfPlane.coe_vadd]
    have hw : (w : ℂ) ≠ 0 := w.ne_zero
    have hw1 : (-1 : ℂ) + (w : ℂ) ≠ 0 := by
      have h := ((-1 : ℝ) +ᵥ w).ne_zero
      simpa [UpperHalfPlane.coe_vadd] using h
    have h1 : (1 : ℂ) + (-(w : ℂ))⁻¹ = (-1 + (w : ℂ)) / (w : ℂ) := by field_simp [hw]; ring
    push_cast
    rw [h1]
    field_simp [hw, hw1]
    ring
  have hM1 : M0 τ ((-1 : ℝ) +ᵥ (ModularGroup.S • ((-1 : ℝ) +ᵥ w))) =
      M0 τ (ModularGroup.S • ((-1 : ℝ) +ᵥ w)) := by
    have heq : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ (ModularGroup.S • ((-1 : ℝ) +ᵥ w))) =
        ModularGroup.S • ((-1 : ℝ) +ᵥ w) := by
      apply UpperHalfPlane.ext; simp
    rw [← M0_z_vadd_one, heq]
  unfold Fb Q0
  rw [S_smul_S, hS1S, hM1, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd, coe_S_smul]
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  push_cast
  field_simp
  ring

/-- Explicit expression for `g₃₋(τ, w)`. -/
theorem g3Minus_eq (τ w : ℍ) :
    g3Minus τ w = (2 * I / π) *
      (-L w * H4 τ w + L τ * (M0 τ w - Q0 τ ((-1 : ℝ) +ᵥ w)) +
        L_S τ * (((τ : ℂ) ^ 4)⁻¹ * (M0 (ModularGroup.S • τ) w -
          Q0 (ModularGroup.S • τ) ((-1 : ℝ) +ᵥ w)))) := by
  unfold g3Minus
  rw [PhiMinus_eq]
  have hLS : L_S (ModularGroup.S • w) = L w := by unfold L_S; rw [S_smul_S]
  have hH4 : (w : ℂ) ^ 2 * H4 τ (ModularGroup.S • w) = H4 τ w := by
    rw [H4_z_S_smul]; have hw : (w : ℂ) ≠ 0 := w.ne_zero; field_simp
  have hP0 : -((w : ℂ) ^ 2 * P0 τ (ModularGroup.S • w)) = M0 τ w - Q0 τ ((-1 : ℝ) +ᵥ w) :=
    neg_z_sq_mul_Fb_S_smul τ w
  have hPS : -((w : ℂ) ^ 2 * PS τ (ModularGroup.S • w)) =
      ((τ : ℂ) ^ 4)⁻¹ * (M0 (ModularGroup.S • τ) w -
        Q0 (ModularGroup.S • τ) ((-1 : ℝ) +ᵥ w)) := by
    unfold PS
    have h := neg_z_sq_mul_Fb_S_smul (ModularGroup.S • τ) w
    linear_combination ((τ : ℂ) ^ 4)⁻¹ * h
  rw [hLS]
  linear_combination (2 * I / π) * (-L w * hH4 + L τ * hP0 + L_S τ * hPS)

theorem g3Minus_second_diff (τ w : ℍ) :
    g3Minus τ ((1 : ℝ) +ᵥ w) + g3Minus τ ((-1 : ℝ) +ᵥ w) - 2 * g3Minus τ w = 2 * PhiMinus τ w := by
  have hL_diff : L ((1 : ℝ) +ᵥ w) + L ((-1 : ℝ) +ᵥ w) - 2 * L w = -2 * L_S w := by
    have h1 := L_vadd_one w
    have h2 := L_vadd_one ((-1 : ℝ) +ᵥ w)
    have h3 := L_S_vadd_one ((-1 : ℝ) +ᵥ w)
    have heq : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w) = w := by apply UpperHalfPlane.ext; simp
    rw [heq] at h2 h3
    linear_combination h1 - h2 + h3
  have hshift_neg : ∀ f : ℍ → ℂ, (∀ u, f ((1 : ℝ) +ᵥ u) = f u) →
      f ((-1 : ℝ) +ᵥ w) = f w := by
    intro f hf
    have heq : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w) = w := by apply UpperHalfPlane.ext; simp
    rw [← hf ((-1 : ℝ) +ᵥ w), heq]
  have hQ_diff : ∀ t : ℍ,
      Q0 t ((-1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ w)) + Q0 t ((-1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w)) -
        2 * Q0 t ((-1 : ℝ) +ᵥ w) = -2 * Fb t w := by
    intro t
    have ha : (-1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ w) = w := by apply UpperHalfPlane.ext; simp
    have hb : (2 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w)) = w := by
      apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
    have hQb : Q0 t ((-1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w)) = Q0 t w := by
      rw [← Q0_z_vadd_two t, hb]
    rw [ha, hQb, Q0_z_vadd_neg_one]
    unfold Fb; ring
  rw [g3Minus_eq τ ((1 : ℝ) +ᵥ w), g3Minus_eq τ ((-1 : ℝ) +ᵥ w), g3Minus_eq τ w, PhiMinus_eq]
  rw [H4_z_vadd_one, hshift_neg (H4 τ) (H4_z_vadd_one τ),
    M0_z_vadd_one, hshift_neg (M0 τ) (M0_z_vadd_one τ),
    M0_z_vadd_one, hshift_neg (M0 (ModularGroup.S • τ)) (M0_z_vadd_one (ModularGroup.S • τ))]
  unfold P0 PS
  linear_combination (2 * I / π) * (-H4 τ w * hL_diff - L τ * hQ_diff τ -
    L_S τ * ((τ : ℂ) ^ 4)⁻¹ * hQ_diff (ModularGroup.S • τ))

/-! #### Cusp factorizations of `Ga, Gb, Fb, PS` and `K₂`-separation -/

/-- Bounded cusp quotient `Ψ_a(z) = E₄(z) (E₂(z) E₆(z) - E₄(z)²) / Δ(z)`. -/
def psiA (z : ℍ) : ℂ := E₄ z * (E2 z * E₆ z - E₄ z ^ 2) / ModularForm.discriminant z

/-- Bounded cusp quotient `Ψ_{b,1}(z) = E₄(z)² (E₂(z)² - E₄(z)) / Δ(z)`. -/
def psiB1 (z : ℍ) : ℂ := E₄ z ^ 2 * (E2 z ^ 2 - E₄ z) / ModularForm.discriminant z

/-- Bounded cusp quotient `Ψ_{b,2}(τ)`. -/
def psiB2 (τ : ℍ) : ℂ :=
  E₄ τ ^ 2 * (E₆ τ * (E2 τ ^ 2 - E₄ τ) + 2 * E₄ τ * (E₆ τ - E2 τ * E₄ τ)) /
    ModularForm.discriminant τ

theorem Ga_eq_cusp_factor (τ z : ℍ) (hne : jInv τ ≠ jInv z) :
    Ga τ z = E₄ τ * (psiA z - psiA τ) / (jInv τ - jInv z) := by
  have hsub : jInv τ - jInv z ≠ 0 := sub_ne_zero.mpr hne
  have hΔτ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hΔz : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  unfold Ga H4 H2 psiA
  field_simp [hsub]
  unfold jInv
  field_simp [hΔτ, hΔz]
  ring

theorem Gb_eq_cusp_factor (τ z : ℍ) (hne : jInv τ ≠ jInv z) :
    Gb τ z = (E₆ τ * psiB1 z - 2 * E2 τ * E₄ τ * psiA z + psiB2 τ) / (jInv τ - jInv z) := by
  have hsub : jInv τ - jInv z ≠ 0 := sub_ne_zero.mpr hne
  have hΔτ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hΔz : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  unfold Gb H6 H4 H2 psiA psiB1 psiB2
  field_simp [hsub]
  unfold jInv
  field_simp [hΔτ, hΔz]
  ring

/-- Auxiliary `A`-quotient `128 (θ₃⁴ + θ₂⁴) / θ₄⁸` in `F_b` factorization. -/
def thetaQA (z : ℍ) : ℂ := 128 * (theta3 z ^ 4 + theta2 z ^ 4) / theta4 z ^ 8

/-- Auxiliary `B`-quotient `128 (θ₄⁴ - θ₂⁴) / θ₃⁸` in `F_b` factorization. -/
def thetaQB (z : ℍ) : ℂ := 128 * (theta4 z ^ 4 - theta2 z ^ 4) / theta3 z ^ 8

theorem thetaQA_sub_thetaQB (z : ℍ) : thetaQA z - thetaQB z = psiI z := by
  rw [psiI_eq_decomp]; unfold thetaQA thetaQB; ring

theorem Fb_eq_cusp_factor (τ z : ℍ)
    (h1 : K2 τ ≠ K2 (ModularGroup.S • z))
    (h2 : K2 τ ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))) :
    Fb τ z = theta3 τ ^ 4 * theta4 τ ^ 4 *
      (psiI z * K2 τ - (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
        thetaQB z * K2 (ModularGroup.S • z))) /
      ((K2 τ - K2 (ModularGroup.S • z)) *
        (K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))) := by
  unfold Fb
  rw [Q0_eq, Q0_vadd_one_eq, ← thetaQA_sub_thetaQB]
  unfold thetaQA thetaQB
  have hd1 : K2 τ - K2 (ModularGroup.S • z) ≠ 0 := sub_ne_zero.mpr h1
  have hd2 : K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) ≠ 0 := sub_ne_zero.mpr h2
  field_simp [hd1, hd2]
  ring

theorem PS_eq_cusp_factor (τ z : ℍ)
    (h1 : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • z))
    (h2 : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))) :
    PS τ z = theta3 τ ^ 4 * theta2 τ ^ 4 *
      (psiI z * K2 (ModularGroup.S • τ) -
        (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
          thetaQB z * K2 (ModularGroup.S • z))) /
      ((K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
        (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))) := by
  unfold PS
  rw [Fb_eq_cusp_factor (ModularGroup.S • τ) z h1 h2,
    theta3_S_smul_pow_four, theta4_S_smul_pow_four]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

/-- Pairwise distinctness of the three `K₂` coset values whenever `E₄(τ) ≠ 0` and `E₆(τ) ≠ 0`. -/
theorem K2_coset_ne_of_E₄_E₆_ne_zero {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    K2 τ ≠ K2 (ModularGroup.S • τ) ∧
    K2 τ ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) ∧
    K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ τ)) := by
  have hj := jacobi_abstruse_identity τ
  have h2 : theta2 τ ≠ 0 := theta2_ne_zero τ
  have h3 : theta3 τ ≠ 0 := theta3_ne_zero τ
  have h4t : theta4 τ ≠ 0 := theta4_ne_zero τ
  have h28 : theta2 τ ^ 8 = (theta2 τ ^ 4) ^ 2 := by ring
  have h38 : theta3 τ ^ 8 = (theta3 τ ^ 4) ^ 2 := by ring
  have h48 : theta4 τ ^ 8 = (theta4 τ ^ 4) ^ 2 := by ring
  have hE4' : (theta2 τ ^ 4) ^ 2 + theta2 τ ^ 4 * theta4 τ ^ 4 + (theta4 τ ^ 4) ^ 2 ≠ 0 := by
    intro h0; apply h4; rw [E₄_eq_theta, h28, h38, h48, hj]; linear_combination h0
  have hE6' : (theta4 τ ^ 4 - theta2 τ ^ 4) * (2 * theta2 τ ^ 4 + theta4 τ ^ 4) *
      (theta2 τ ^ 4 + 2 * theta4 τ ^ 4) ≠ 0 := by
    intro h0; apply h6; rw [E₆_eq_theta, hj]
    linear_combination (1 / 2 : ℂ) * h0
  have hfac1 : theta4 τ ^ 4 - theta2 τ ^ 4 ≠ 0 := fun h => hE6' (by simp [h])
  have hfac2 : 2 * theta2 τ ^ 4 + theta4 τ ^ 4 ≠ 0 := fun h => hE6' (by simp [h])
  have hfac3 : theta2 τ ^ 4 + 2 * theta4 τ ^ 4 ≠ 0 := fun h => hE6' (by simp [h])
  refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
  · rw [K2_S_smul] at heq; unfold K2 at heq
    rw [h28, h48, hj] at heq
    have h24 : theta2 τ ^ 4 ≠ 0 := pow_ne_zero 4 h2
    have h44 : theta4 τ ^ 4 ≠ 0 := pow_ne_zero 4 h4t
    have hsum : theta2 τ ^ 4 + theta4 τ ^ 4 ≠ 0 := by rw [← hj]; exact pow_ne_zero 4 h3
    field_simp at heq
    have h0 : (theta4 τ ^ 4 - theta2 τ ^ 4) *
        ((theta2 τ ^ 4) ^ 2 + theta2 τ ^ 4 * theta4 τ ^ 4 + (theta4 τ ^ 4) ^ 2) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact hfac1 ha
    · exact hE4' hb
  · rw [K2_S_smul_vadd_one] at heq; unfold K2 at heq
    rw [h28, h38, hj] at heq
    have h24 : theta2 τ ^ 4 ≠ 0 := pow_ne_zero 4 h2
    have h44 : theta4 τ ^ 4 ≠ 0 := pow_ne_zero 4 h4t
    have hsum : theta2 τ ^ 4 + theta4 τ ^ 4 ≠ 0 := by rw [← hj]; exact pow_ne_zero 4 h3
    field_simp at heq
    have h0 : (2 * theta2 τ ^ 4 + theta4 τ ^ 4) *
        ((theta2 τ ^ 4) ^ 2 + theta2 τ ^ 4 * theta4 τ ^ 4 + (theta4 τ ^ 4) ^ 2) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact hfac2 ha
    · exact hE4' hb
  · rw [K2_S_smul, K2_S_smul_vadd_one] at heq
    rw [h38, h48, hj] at heq
    have h24 : theta2 τ ^ 4 ≠ 0 := pow_ne_zero 4 h2
    have h44 : theta4 τ ^ 4 ≠ 0 := pow_ne_zero 4 h4t
    have hsum : theta2 τ ^ 4 + theta4 τ ^ 4 ≠ 0 := by rw [← hj]; exact pow_ne_zero 4 h3
    field_simp at heq
    have h0 : (theta2 τ ^ 4 + 2 * theta4 τ ^ 4) *
        ((theta2 τ ^ 4) ^ 2 + theta2 τ ^ 4 * theta4 τ ^ 4 + (theta4 τ ^ 4) ^ 2) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact hfac3 ha
    · exact hE4' hb

/-! ### Section 2: First-order removable singularities and residues -/

private lemma hasDerivAt_tendsto_div {f : ℂ → ℂ} {w₀ f' : ℂ} (hf : HasDerivAt f f' w₀) :
    Tendsto (fun w => (f w - f w₀) / (w - w₀)) (𝓝[≠] w₀) (𝓝 f') := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf
  have hfun : slope f w₀ = fun w => (f w - f w₀) / (w - w₀) := by
    ext w; exact slope_def_field f w₀ w
  rwa [hfun] at h

/-- First-order L'Hôpital removable singularity: if `num w₀ = 0`, `den w₀ = 0`, and `den' ≠ 0`,
then `num w / den w → num' / den'` as `w → w₀` (`w ≠ w₀`). -/
lemma tendsto_div_of_hasDerivAt {num den : ℂ → ℂ} {w₀ num' den' : ℂ}
    (hnum : HasDerivAt num num' w₀) (hden : HasDerivAt den den' w₀)
    (hnum0 : num w₀ = 0) (hden0 : den w₀ = 0) (hden' : den' ≠ 0) :
    Tendsto (fun w => num w / den w) (𝓝[≠] w₀) (𝓝 (num' / den')) := by
  have h1 := hasDerivAt_tendsto_div hnum
  have h2 := hasDerivAt_tendsto_div hden
  have hdiv := h1.div h2 hden'
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hsub : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
  simp only [Pi.div_apply, hnum0, hden0, sub_zero]
  field_simp

/-- First-order simple-pole subtraction: if `num` and `den` are analytic at `w₀`, `den w₀ = 0`,
and `den' ≠ 0`, then `num w / den w - (num w₀ / den') / (w - w₀)` has a finite limit as
`w → w₀` (`w ≠ w₀`). -/
lemma exists_tendsto_sub_simple_pole {num den : ℂ → ℂ} {w₀ den' : ℂ}
    (hnum : AnalyticAt ℂ num w₀) (hden : AnalyticAt ℂ den w₀)
    (hden0 : den w₀ = 0) (hden_d : HasDerivAt den den' w₀) (hden' : den' ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => num w / den w - (num w₀ / den') / (w - w₀))
      (𝓝[≠] w₀) (𝓝 L) := by
  let q : ℂ → ℂ := fun w => if w = w₀ then den' else den w / (w - w₀)
  have hq_lim : Tendsto (fun w => den w / (w - w₀)) (𝓝[≠] w₀) (𝓝 den') := by
    simpa [hden0, sub_zero] using hasDerivAt_tendsto_div hden_d
  have hq_anal : AnalyticAt ℂ q w₀ := by
    obtain ⟨U, hU_open, hw₀U, hU_diff⟩ :
        ∃ U, IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ den U :=
      ⟨{w | AnalyticAt ℂ den w}, isOpen_analyticAt ℂ den, hden,
        fun w hw => hw.differentiableAt.differentiableWithinAt⟩
    have hev_ball : ∀ᶠ w in 𝓝[≠] w₀, ‖den w / (w - w₀)‖ ≤ ‖den'‖ + 1 := by
      filter_upwards [hq_lim.eventually (Metric.ball_mem_nhds den' zero_lt_one)] with w hw
      have hdist : ‖den w / (w - w₀) - den'‖ < 1 := by simpa [Complex.dist_eq] using hw
      linarith [norm_sub_norm_le (den w / (w - w₀)) den']
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev_ball
    obtain ⟨W, hW_le, hW_open, hw₀W⟩ := hev_ball
    let V : Set ℂ := U ∩ W
    have hV_open : IsOpen V := hU_open.inter hW_open
    have hw₀V : w₀ ∈ V := ⟨hw₀U, hw₀W⟩
    have hdiff_punct : DifferentiableOn ℂ (fun w => den w / (w - w₀)) (V \ {w₀}) := by
      intro w ⟨⟨hwU, _⟩, hwne⟩
      exact ((hU_diff w hwU).mono (Set.sdiff_subset.trans Set.inter_subset_left)).div
        (differentiableAt_id.sub (differentiableAt_const w₀)).differentiableWithinAt
        (sub_ne_zero.mpr hwne)
    have hbdd : BddAbove ((Norm.norm ∘ fun w => den w / (w - w₀)) '' (V \ {w₀})) := by
      refine ⟨‖den'‖ + 1, ?_⟩
      rintro _ ⟨w, ⟨⟨_, hwW⟩, hwne⟩, rfl⟩
      exact hW_le w hwW hwne
    have hupd : Function.update (fun w => den w / (w - w₀)) w₀ den' = q := by
      ext w; by_cases h : w = w₀ <;> simp [q, h]
    have hdiff_on : DifferentiableOn ℂ q V := by
      rw [← hupd, ← hq_lim.limUnder_eq]
      exact Complex.differentiableOn_update_limUnder_of_bddAbove (hV_open.mem_nhds hw₀V)
        hdiff_punct hbdd
    exact hdiff_on.analyticAt (hV_open.mem_nhds hw₀V)
  let h : ℂ → ℂ := fun w => den' * num w - num w₀ * q w
  have hh_anal : AnalyticAt ℂ h w₀ :=
    (analyticAt_const.mul hnum).sub (analyticAt_const.mul hq_anal)
  have hh0 : h w₀ = 0 := by simp [h, q]; ring
  have h1 : Tendsto (fun w => h w / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv h w₀)) := by
    have hd := hh_anal.differentiableAt.hasDerivAt
    simpa [hh0, sub_zero] using hasDerivAt_tendsto_div hd
  have h2 : Tendsto (fun w => den' * q w) (𝓝[≠] w₀) (𝓝 (den' * den')) := by
    have hq_cont : Tendsto q (𝓝[≠] w₀) (𝓝 den') := by
      simpa [q] using hq_anal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {w₀}ᶜ))
    exact tendsto_const_nhds.mul hq_cont
  have hq_ne : ∀ᶠ w in 𝓝[≠] w₀, den w ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      hq_lim.eventually (isOpen_ne.mem_nhds hden')] with w hw hqw hdw
    rw [hdw, zero_div] at hqw; exact hqw rfl
  refine ⟨deriv h w₀ / (den' * den'), ?_⟩
  refine (h1.div h2 (mul_ne_zero hden' hden')).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hq_ne] with w hw hdw
  have hw_ne : w ≠ w₀ := hw
  have hsub : w - w₀ ≠ 0 := sub_ne_zero.mpr hw_ne
  simp only [Pi.div_apply, h, q, hw_ne, ↓reduceIte]
  field_simp [hsub, hden', hdw]

/-- Nonvanishing of `j'(z)` when `E₄(z) ≠ 0` and `E₆(z) ≠ 0`. -/
lemma deriv_jInv_ne_zero {z : ℍ} (h4 : E₄ z ≠ 0) (h6 : E₆ z ≠ 0) :
    2 * π * I * (-E₄ z ^ 2 * E₆ z / ModularForm.discriminant z) ≠ 0 :=
  mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h4)) h6)
      (ModularForm.discriminant_ne_zero z))

/-- Nonvanishing of `K₂'(z)` when `E₆(z) ≠ 0`. -/
lemma deriv_K2_ne_zero {z : ℍ} (h6 : E₆ z ≠ 0) :
    2 * π * I * (-psi0 z * theta3 z ^ 4 * theta4 z ^ 4) ≠ 0 := by
  have hpsi0_ne : psi0 z ≠ 0 := by
    unfold psi0
    intro h0
    have hsum0 : theta3 z ^ 4 + theta4 z ^ 4 = 0 := by
      have h28 : theta2 z ^ 8 ≠ 0 := pow_ne_zero 8 (theta2_ne_zero z)
      have hmul : 128 * (theta3 z ^ 4 + theta4 z ^ 4) = 0 := by
        simpa [div_eq_zero_iff, h28] using h0
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    apply h6
    rw [E₆_eq_theta, hsum0]; ring
  exact mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hpsi0_ne)
      (pow_ne_zero 4 (theta3_ne_zero z))) (pow_ne_zero 4 (theta4_ne_zero z)))

private lemma hasDerivAt_const_sub_jInv (τ : ℍ) :
    HasDerivAt (fun w : ℂ => jInv τ - jInv (ofComplex w))
      (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ))) (τ : ℂ) := by
  have h := (hasDerivAt_jInv τ).const_sub (jInv τ)
  exact h

private lemma hasDerivAt_const_sub_K2 (τ : ℍ) :
    HasDerivAt (fun w : ℂ => K2 τ - K2 (ofComplex w))
      (-(2 * π * I * (-psi0 τ * theta3 τ ^ 4 * theta4 τ ^ 4))) (τ : ℂ) := by
  have h := (hasDerivAt_K2 τ).const_sub (K2 τ)
  exact h

private lemma tendsto_S_punctured (τ : ℍ) :
    Tendsto (fun w : ℂ => (-w)⁻¹)
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝[≠] (τ : ℂ)) := by
  have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := coe_S_smul τ
  have hcont : ContinuousAt (fun w : ℂ => (-w)⁻¹) ((ModularGroup.S • τ : ℍ) : ℂ) :=
    (continuousAt_id.neg).inv₀ (neg_ne_zero.mpr (ModularGroup.S • τ).ne_zero)
  have hval : (-((ModularGroup.S • τ : ℍ) : ℂ))⁻¹ = (τ : ℂ) := by rw [hScoe]; simp
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw heq
  apply hw; rw [hScoe, ← heq]; simp

private lemma S_ofComplex_eq {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    ModularGroup.S • ofComplex w = ofComplex (-w)⁻¹ := by
  have hw_ne : w ≠ 0 := fun h => by
    have : 0 < w.im := hw; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hneg : (-w)⁻¹ ∈ upperHalfPlaneSet := by
    change 0 < (-w)⁻¹.im
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr (neg_ne_zero.mpr hw_ne))
  apply UpperHalfPlane.ext
  rw [coe_S_smul, UpperHalfPlane.ofComplex_apply_of_im_pos hneg,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma ST_ofComplex_eq {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    ModularGroup.S • ((1 : ℝ) +ᵥ ofComplex w) = ofComplex (-((1 : ℂ) + w))⁻¹ := by
  have hw1 : (1 : ℂ) + w ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hw
  have hw1_ne : (1 : ℂ) + w ≠ 0 := fun h => by
    have : 0 < ((1 : ℂ) + w).im := hw1; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hmem : (-((1 : ℂ) + w))⁻¹ ∈ upperHalfPlaneSet := by
    change 0 < (-((1 : ℂ) + w))⁻¹.im
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos hw1 (Complex.normSq_pos.mpr (neg_ne_zero.mpr hw1_ne))
  apply UpperHalfPlane.ext
  rw [coe_S_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos hmem]
  simp

/-- Removable singularity of `Ga(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_Ga_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => Ga τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  let num : ℂ → ℂ := fun w => E₄ τ * (psiA (ofComplex w) - psiA τ)
  let den : ℂ → ℂ := fun w => jInv τ - jInv (ofComplex w)
  have hpsiA_diff : DifferentiableOn ℂ (psiA ∘ ofComplex) upperHalfPlaneSet := by
    intro w hw
    exact ((differentiableOn_E₄ w hw).mul
      (((differentiableOn_E2 w hw).mul (differentiableOn_E₆ w hw)).sub
        ((differentiableOn_E₄ w hw).pow 2))).div
      (differentiableOn_discriminant w hw) (ModularForm.discriminant_ne_zero _)
  have hnum_d : HasDerivAt num (deriv num (τ : ℂ)) (τ : ℂ) := by
    have hdiff : DifferentiableOn ℂ num upperHalfPlaneSet :=
      (hpsiA_diff.sub (differentiableOn_const (psiA τ))).const_mul (E₄ τ)
    exact (hdiff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).hasDerivAt
  have hden_d : HasDerivAt den
      (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ))) (τ : ℂ) :=
    hasDerivAt_const_sub_jInv τ
  have hden' : -(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ)) ≠ 0 :=
    neg_ne_zero.mpr (deriv_jInv_ne_zero h4 h6)
  have hlim := tendsto_div_of_hasDerivAt hnum_d hden_d
    (by simp [num, UpperHalfPlane.ofComplex_apply])
    (by simp [den, UpperHalfPlane.ofComplex_apply]) hden'
  refine ⟨_, hlim.congr' ?_⟩
  have hne_ev : ∀ᶠ w in 𝓝[≠] (τ : ℂ), jInv τ ≠ jInv (ofComplex w) := by
    have hq_lim : Tendsto (fun w => den w / (w - (τ : ℂ))) (𝓝[≠] (τ : ℂ))
        (𝓝 (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ)))) := by
      simpa [den, UpperHalfPlane.ofComplex_apply] using hasDerivAt_tendsto_div hden_d
    filter_upwards [self_mem_nhdsWithin, hq_lim.eventually (isOpen_ne.mem_nhds hden')]
      with w hw hqw heq
    have hd0 : den w = 0 := sub_eq_zero.mpr heq
    rw [hd0, zero_div] at hqw; exact hqw rfl
  filter_upwards [hne_ev] with w hne
  exact (Ga_eq_cusp_factor τ (ofComplex w) hne).symm

/-- Removable singularity of `Gb(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_Gb_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => Gb τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  let num : ℂ → ℂ := fun w =>
    E₆ τ * psiB1 (ofComplex w) - 2 * E2 τ * E₄ τ * psiA (ofComplex w) + psiB2 τ
  let den : ℂ → ℂ := fun w => jInv τ - jInv (ofComplex w)
  have hpsiA_diff : DifferentiableOn ℂ (psiA ∘ ofComplex) upperHalfPlaneSet := by
    intro w hw
    exact ((differentiableOn_E₄ w hw).mul
      (((differentiableOn_E2 w hw).mul (differentiableOn_E₆ w hw)).sub
        ((differentiableOn_E₄ w hw).pow 2))).div
      (differentiableOn_discriminant w hw) (ModularForm.discriminant_ne_zero _)
  have hpsiB1_diff : DifferentiableOn ℂ (psiB1 ∘ ofComplex) upperHalfPlaneSet := by
    intro w hw
    exact (((differentiableOn_E₄ w hw).pow 2).mul
      (((differentiableOn_E2 w hw).pow 2).sub (differentiableOn_E₄ w hw))).div
      (differentiableOn_discriminant w hw) (ModularForm.discriminant_ne_zero _)
  have hnum_d : HasDerivAt num (deriv num (τ : ℂ)) (τ : ℂ) := by
    have hdiff : DifferentiableOn ℂ num upperHalfPlaneSet :=
      ((hpsiB1_diff.const_mul (E₆ τ)).sub
        (hpsiA_diff.const_mul (2 * E2 τ * E₄ τ))).add (differentiableOn_const (psiB2 τ))
    exact (hdiff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).hasDerivAt
  have hnum0 : num (τ : ℂ) = 0 := by
    simp only [num, UpperHalfPlane.ofComplex_apply]
    unfold psiA psiB1 psiB2
    have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
    field_simp; ring
  have hden_d : HasDerivAt den
      (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ))) (τ : ℂ) :=
    hasDerivAt_const_sub_jInv τ
  have hden' : -(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ)) ≠ 0 :=
    neg_ne_zero.mpr (deriv_jInv_ne_zero h4 h6)
  have hlim := tendsto_div_of_hasDerivAt hnum_d hden_d hnum0
    (by simp [den, UpperHalfPlane.ofComplex_apply]) hden'
  refine ⟨_, hlim.congr' ?_⟩
  have hne_ev : ∀ᶠ w in 𝓝[≠] (τ : ℂ), jInv τ ≠ jInv (ofComplex w) := by
    have hq_lim : Tendsto (fun w => den w / (w - (τ : ℂ))) (𝓝[≠] (τ : ℂ))
        (𝓝 (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ)))) := by
      simpa [den, UpperHalfPlane.ofComplex_apply] using hasDerivAt_tendsto_div hden_d
    filter_upwards [self_mem_nhdsWithin, hq_lim.eventually (isOpen_ne.mem_nhds hden')]
      with w hw hqw heq
    have hd0 : den w = 0 := sub_eq_zero.mpr heq
    rw [hd0, zero_div] at hqw; exact hqw rfl
  filter_upwards [hne_ev] with w hne
  exact (Gb_eq_cusp_factor τ (ofComplex w) hne).symm

/-- Removable singularity of `PhiPlus(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_PhiPlus_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => PhiPlus τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨La, hLa⟩ := exists_tendsto_Ga_at_self h4 h6
  obtain ⟨Lb, hLb⟩ := exists_tendsto_Gb_at_self h4 h6
  refine ⟨(I * π / 3) * La + (π ^ 2 / 18) * (τ : ℂ) * Lb, ?_⟩
  simp_rw [PhiPlus_eq]
  exact (tendsto_const_nhds.mul hLa).add (tendsto_const_nhds.mul hLb)

/-- Removable singularity of `g3BPlus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3BPlus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3BPlus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  obtain ⟨Lb, hLb⟩ := exists_tendsto_Gb_at_self h4 h6
  have hB_lim : Tendsto (fun w => BPlusKer τ (ModularGroup.S • ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 ((-I * π / 18) * Lb)) := by
    refine (tendsto_const_nhds.mul (hLb.comp (tendsto_S_punctured τ))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp only [Function.comp_apply, BPlusKer, S_ofComplex_eq hw]
  have hsq : Tendsto (fun w : ℂ => (ofComplex w : ℂ) ^ 2)
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 (((ModularGroup.S • τ : ℍ) : ℂ) ^ 2)) := by
    refine ((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact ⟨_, hsq.mul hB_lim⟩

/-- Removable singularity of `g3Plus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3Plus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3Plus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  obtain ⟨Lφ, hLφ⟩ := exists_tendsto_PhiPlus_at_self h4 h6
  have hcomp : Tendsto (fun w => PhiPlus τ (ModularGroup.S • ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 Lφ) := by
    refine (hLφ.comp (tendsto_S_punctured τ)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp only [Function.comp_apply, S_ofComplex_eq hw]
  have hsq : Tendsto (fun w : ℂ => (ofComplex w : ℂ) ^ 2)
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 (((ModularGroup.S • τ : ℍ) : ℂ) ^ 2)) := by
    refine ((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact ⟨_, hsq.mul hcomp⟩

/-- Simple-pole expansion of `H₄(τ, ·)` at `z = τ`: `H₄(τ, w) - (1 / (2πi)) / (w - τ)` has a
finite limit as `w → τ`. -/
lemma exists_tendsto_H4_sub_pole {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => H4 τ (ofComplex w) - (1 / (2 * π * I)) / (w - (τ : ℂ)))
      (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  let num : ℂ → ℂ := fun w => E₄ τ * E₄ (ofComplex w) * E₆ (ofComplex w) /
    ModularForm.discriminant (ofComplex w)
  let den : ℂ → ℂ := fun w => jInv τ - jInv (ofComplex w)
  have hnum_anal : AnalyticAt ℂ num (τ : ℂ) := by
    have hdiff : DifferentiableOn ℂ num upperHalfPlaneSet := fun w hw =>
      (((differentiableOn_E₄ w hw).const_mul (E₄ τ)).mul (differentiableOn_E₆ w hw)).div
        (differentiableOn_discriminant w hw) (ModularForm.discriminant_ne_zero _)
    exact hdiff.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hden_anal : AnalyticAt ℂ den (τ : ℂ) :=
    ((differentiableOn_const (jInv τ)).sub differentiableOn_jInv).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hden_d : HasDerivAt den
      (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ))) (τ : ℂ) :=
    hasDerivAt_const_sub_jInv τ
  have hden' : -(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ)) ≠ 0 :=
    neg_ne_zero.mpr (deriv_jInv_ne_zero h4 h6)
  have hres : num (τ : ℂ) / (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ))) =
      1 / (2 * π * I) := by
    simp only [num, UpperHalfPlane.ofComplex_apply]
    have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h4, h6, hΔ, h2pi]
  obtain ⟨L, hL⟩ := exists_tendsto_sub_simple_pole hnum_anal hden_anal
    (by simp [den, UpperHalfPlane.ofComplex_apply]) hden_d hden'
  rw [hres] at hL
  exact ⟨L, hL⟩

/-- Simple-pole expansion of `g3Plus(τ, ·)` at `z = τ + m` (`m : ℤ`):
`g3Plus(τ, w) - (m / (πi)) / (w - (τ + m))` has a finite limit as `w → τ + m`. -/
theorem exists_tendsto_g3Plus_sub_pole {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) (m : ℤ) :
    ∃ L : ℂ, Tendsto (fun w => g3Plus τ (ofComplex w) -
        ((m : ℂ) / (π * I)) / (w - ((τ : ℂ) + (m : ℂ))))
      (𝓝[≠] ((τ : ℂ) + (m : ℂ))) (𝓝 L) := by
  have hper : ∀ (f : ℍ → ℂ), (∀ u, f ((1 : ℝ) +ᵥ u) = f u) →
      ∀ (k : ℤ) (u : ℍ), f ((k : ℝ) +ᵥ u) = f u := by
    intro f hf k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      have h : ((((n : ℤ) + 1 : ℤ) : ℝ) +ᵥ u : ℍ) = (1 : ℝ) +ᵥ (((n : ℤ) : ℝ) +ᵥ u) := by
        apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
      rw [h, hf, ih]
    | pred n ih =>
      intro u
      have h : (1 : ℝ) +ᵥ (((-(n : ℤ) - 1 : ℤ) : ℝ) +ᵥ u : ℍ) = ((-(n : ℤ) : ℤ) : ℝ) +ᵥ u := by
        apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
      rw [← hf, h, ih]
  have hshift : Tendsto (fun w : ℂ => w - (m : ℂ)) (𝓝[≠] ((τ : ℂ) + (m : ℂ))) (𝓝[≠] (τ : ℂ)) := by
    have hcont : Tendsto (fun w : ℂ => w - (m : ℂ)) (𝓝[≠] ((τ : ℂ) + (m : ℂ))) (𝓝 (τ : ℂ)) := by
      have h1 : ContinuousAt (fun w : ℂ => w - (m : ℂ)) ((τ : ℂ) + (m : ℂ)) :=
        continuousAt_id.sub continuousAt_const
      simpa using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {((τ : ℂ) + (m : ℂ))}ᶜ))
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont ?_
    filter_upwards [self_mem_nhdsWithin] with w hw heq
    apply hw; exact Set.mem_singleton_iff.mpr (by linear_combination Set.mem_singleton_iff.mp heq)
  have hrem_diff : ∃ L1 : ℂ, Tendsto (fun u => H4 τ (ofComplex u) - H6 τ (ofComplex u))
      (𝓝[≠] (τ : ℂ)) (𝓝 L1) := by
    let num : ℂ → ℂ := fun u =>
      E₄ (ofComplex u) * (E₄ τ * E₆ (ofComplex u) - E₆ τ * E₄ (ofComplex u)) /
        ModularForm.discriminant (ofComplex u)
    let den : ℂ → ℂ := fun u => jInv τ - jInv (ofComplex u)
    have hnum_d : HasDerivAt num (deriv num (τ : ℂ)) (τ : ℂ) := by
      have hdiff : DifferentiableOn ℂ num upperHalfPlaneSet := fun w hw =>
        ((differentiableOn_E₄ w hw).mul
          (((differentiableOn_E₆ w hw).const_mul (E₄ τ)).sub
            ((differentiableOn_E₄ w hw).const_mul (E₆ τ)))).div
          (differentiableOn_discriminant w hw) (ModularForm.discriminant_ne_zero _)
      exact (hdiff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).hasDerivAt
    have hden_d : HasDerivAt den
        (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ))) (τ : ℂ) :=
      hasDerivAt_const_sub_jInv τ
    have hden' : -(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ)) ≠ 0 :=
      neg_ne_zero.mpr (deriv_jInv_ne_zero h4 h6)
    have hlim := tendsto_div_of_hasDerivAt hnum_d hden_d
      (by simp only [num, UpperHalfPlane.ofComplex_apply]; ring)
      (by simp [den, UpperHalfPlane.ofComplex_apply]) hden'
    refine ⟨_, hlim.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u _
    unfold H4 H6; simp only [num, den]; ring
  have hrem_E2 : ∃ L2 : ℂ,
      Tendsto (fun u => E2 τ * H4 τ (ofComplex u) - E2 (ofComplex u) * H6 τ (ofComplex u))
        (𝓝[≠] (τ : ℂ)) (𝓝 L2) := by
    let num : ℂ → ℂ := fun u =>
      ((E2 τ * E₄ τ * E₄ (ofComplex u)) * E₆ (ofComplex u) -
        (E₆ τ * E2 (ofComplex u)) * E₄ (ofComplex u) ^ 2) / ModularForm.discriminant (ofComplex u)
    let den : ℂ → ℂ := fun u => jInv τ - jInv (ofComplex u)
    have hnum_d : HasDerivAt num (deriv num (τ : ℂ)) (τ : ℂ) := by
      have hdiff : DifferentiableOn ℂ num upperHalfPlaneSet := fun w hw =>
        ((((differentiableOn_E₄ w hw).const_mul (E2 τ * E₄ τ)).mul (differentiableOn_E₆ w hw)).sub
          (((differentiableOn_E2 w hw).const_mul (E₆ τ)).mul
            ((differentiableOn_E₄ w hw).pow 2))).div
          (differentiableOn_discriminant w hw) (ModularForm.discriminant_ne_zero _)
      exact (hdiff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).hasDerivAt
    have hden_d : HasDerivAt den
        (-(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ))) (τ : ℂ) :=
      hasDerivAt_const_sub_jInv τ
    have hden' : -(2 * π * I * (-E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ)) ≠ 0 :=
      neg_ne_zero.mpr (deriv_jInv_ne_zero h4 h6)
    have hlim := tendsto_div_of_hasDerivAt hnum_d hden_d
      (by simp only [num, UpperHalfPlane.ofComplex_apply]; ring)
      (by simp [den, UpperHalfPlane.ofComplex_apply]) hden'
    refine ⟨_, hlim.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u _
    unfold H4 H6; simp only [num, den]; ring
  obtain ⟨Lφ, hLφ⟩ := exists_tendsto_PhiPlus_at_self h4 h6
  obtain ⟨L1, hL1⟩ := hrem_diff
  obtain ⟨L2, hL2⟩ := hrem_E2
  obtain ⟨Lh, hLh⟩ := exists_tendsto_H4_sub_pole h4 h6
  have huH4 : Tendsto (fun u => (u - (τ : ℂ)) * H4 τ (ofComplex u))
      (𝓝[≠] (τ : ℂ)) (𝓝 (1 / (2 * π * I))) := by
    have hsub0 : Tendsto (fun u : ℂ => u - (τ : ℂ)) (𝓝[≠] (τ : ℂ)) (𝓝 0) := by
      have h1 : ContinuousAt (fun u : ℂ => u - (τ : ℂ)) (τ : ℂ) :=
        continuousAt_id.sub continuousAt_const
      simpa using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
    have h1 := hsub0.mul hLh
    rw [zero_mul] at h1
    have h2 : Tendsto (fun u => (u - (τ : ℂ)) * H4 τ (ofComplex u) - 1 / (2 * π * I))
        (𝓝[≠] (τ : ℂ)) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hsub : u - (τ : ℂ) ≠ 0 := sub_ne_zero.mpr hu
      field_simp [hsub]
    simpa using h2.add (tendsto_const_nhds (x := 1 / (2 * π * I)))
  have hw_eq : ∀ᶠ w in 𝓝[≠] ((τ : ℂ) + (m : ℂ)),
      g3Plus τ (ofComplex w) - ((m : ℂ) / (π * I)) / (w - ((τ : ℂ) + (m : ℂ))) =
        w ^ 2 * PhiPlus τ (ofComplex (w - (m : ℂ))) +
        w * ((2 * I * π / 3) * (τ : ℂ) *
          (E2 τ * H4 τ (ofComplex (w - (m : ℂ))) -
            E2 (ofComplex (w - (m : ℂ))) * H6 τ (ofComplex (w - (m : ℂ))))) +
        2 * (((w - (m : ℂ)) - (τ : ℂ)) * H4 τ (ofComplex (w - (m : ℂ)))) +
        2 * (τ : ℂ) * (H4 τ (ofComplex (w - (m : ℂ))) - H6 τ (ofComplex (w - (m : ℂ)))) +
        2 * (m : ℂ) * (H4 τ (ofComplex (w - (m : ℂ))) -
          (1 / (2 * π * I)) / ((w - (m : ℂ)) - (τ : ℂ))) := by
    have hmem_im : 0 < ((τ : ℂ) + (m : ℂ)).im := by simp [τ.im_pos]
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hmem_im)] with w hw hwm
    have hwm' : w - (m : ℂ) ∈ upperHalfPlaneSet := by
      change 0 < (w - (m : ℂ)).im; simpa using hwm
    have hshift_pt : ofComplex w = (m : ℝ) +ᵥ ofComplex (w - (m : ℂ)) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hwm,
        UpperHalfPlane.ofComplex_apply_of_im_pos hwm']
      simp
    have hw_coe : (ofComplex w : ℂ) = w := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hwm]
    rw [g3Plus_eq_quad, hw_coe, hshift_pt,
      hper (PhiPlus τ) (PhiPlus_z_vadd_one τ),
      hper (H4 τ) (H4_z_vadd_one τ),
      hper (H6 τ) (H6_z_vadd_one τ),
      hper E2 E2_vadd_one]
    have hsub_eq : w - ((τ : ℂ) + (m : ℂ)) = (w - (m : ℂ)) - (τ : ℂ) := by ring
    rw [hsub_eq]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hsub : (w - (m : ℂ)) - (τ : ℂ) ≠ 0 := by rw [← hsub_eq]; exact sub_ne_zero.mpr hw
    field_simp [hpi, hI, hsub]
    ring
  have hid : Tendsto (fun w : ℂ => w) (𝓝[≠] ((τ : ℂ) + (m : ℂ))) (𝓝 ((τ : ℂ) + (m : ℂ))) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨_, ((((hid.pow 2).mul (hLφ.comp hshift)).add
    (hid.mul (tendsto_const_nhds.mul (hL2.comp hshift)))).add
    (tendsto_const_nhds.mul (huH4.comp hshift)) |>.add
    (tendsto_const_nhds.mul (hL1.comp hshift)) |>.add
    (tendsto_const_nhds.mul (hLh.comp hshift))).congr' (by
      filter_upwards [hw_eq] with w hw; exact hw.symm)⟩

private lemma differentiableOn_K2_S :
    DifferentiableOn ℂ (fun w => K2 (ModularGroup.S • ofComplex w)) upperHalfPlaneSet := by
  intro w hw
  have hw_ne : w ≠ 0 := fun h => by
    have : 0 < w.im := hw; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hneg : (-w)⁻¹ ∈ upperHalfPlaneSet := by
    change 0 < (-w)⁻¹.im
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr (neg_ne_zero.mpr hw_ne))
  have hev : (fun u => K2 (ModularGroup.S • ofComplex u)) =ᶠ[𝓝 w]
      ((K2 ∘ ofComplex) ∘ fun u : ℂ => (-u)⁻¹) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    simp only [Function.comp_apply, S_ofComplex_eq hu]
  have h1 : DifferentiableAt ℂ (K2 ∘ ofComplex) (-w)⁻¹ :=
    differentiableOn_K2.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hneg)
  have h2 : DifferentiableAt ℂ (fun u : ℂ => (-u)⁻¹) w :=
    (differentiableAt_id.neg).inv (neg_ne_zero.mpr hw_ne)
  exact ((h1.comp w h2).congr_of_eventuallyEq hev).differentiableWithinAt

private lemma differentiableOn_K2_ST :
    DifferentiableOn ℂ (fun w => K2 (ModularGroup.S • ((1 : ℝ) +ᵥ ofComplex w)))
      upperHalfPlaneSet := by
  intro w hw
  have hw1 : (1 : ℂ) + w ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hw
  have hev : (fun u => K2 (ModularGroup.S • ((1 : ℝ) +ᵥ ofComplex u))) =ᶠ[𝓝 w]
      ((fun u => K2 (ModularGroup.S • ofComplex u)) ∘ fun u : ℂ => (1 : ℂ) + u) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    have hu1 : (1 : ℂ) + u ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hu
    have heq : (1 : ℝ) +ᵥ ofComplex u = ofComplex ((1 : ℂ) + u) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hu,
        UpperHalfPlane.ofComplex_apply_of_im_pos hu1]
      simp
    simp only [Function.comp_apply, heq]
  have h1 := differentiableOn_K2_S.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw1)
  have h2 : DifferentiableAt ℂ (fun u : ℂ => (1 : ℂ) + u) w :=
    (differentiableAt_const (1 : ℂ)).add differentiableAt_id
  exact ((h1.comp w h2).congr_of_eventuallyEq hev).differentiableWithinAt

private lemma differentiableAt_Q0_of_ne {t z : ℍ} (hne : K2 t ≠ K2 (ModularGroup.S • z)) :
    DifferentiableAt ℂ (fun w => Q0 t (ofComplex w)) (z : ℂ) := by
  simp_rw [Q0_eq]
  refine ((((((differentiableOn_theta3.pow 4).add (differentiableOn_theta2.pow 4)).div
    (differentiableOn_theta4.pow 8) (fun w _ => pow_ne_zero 8 (theta4_ne_zero _))).const_mul
    (-128 * theta3 t ^ 4 * theta4 t ^ 4)).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).div ?_ ?_)
  · exact (differentiableAt_const (K2 t)).sub
      (differentiableOn_K2_S.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))
  · simp only [UpperHalfPlane.ofComplex_apply]; exact sub_ne_zero.mpr hne

private lemma differentiableAt_Q0_vadd_one_of_ne {t z : ℍ}
    (hne : K2 t ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))) :
    DifferentiableAt ℂ (fun w => Q0 t ((1 : ℝ) +ᵥ ofComplex w)) (z : ℂ) := by
  simp_rw [Q0_vadd_one_eq]
  refine ((((((differentiableOn_theta4.pow 4).sub (differentiableOn_theta2.pow 4)).div
    (differentiableOn_theta3.pow 8) (fun w _ => pow_ne_zero 8 (theta3_ne_zero _))).const_mul
    (-128 * theta3 t ^ 4 * theta4 t ^ 4)).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).div ?_ ?_)
  · exact (differentiableAt_const (K2 t)).sub
      (differentiableOn_K2_ST.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))
  · simp only [UpperHalfPlane.ofComplex_apply]; exact sub_ne_zero.mpr hne

/-- `Fb(τ, ·)` is holomorphic at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem differentiableAt_Fb_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    DifferentiableAt ℂ (fun w => Fb τ (ofComplex w)) (τ : ℂ) := by
  obtain ⟨hne1, hne2, _⟩ := K2_coset_ne_of_E₄_E₆_ne_zero h4 h6
  exact (differentiableAt_Q0_of_ne hne1).neg.add (differentiableAt_Q0_vadd_one_of_ne hne2)

/-- Removable singularity of `g3BMinus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3BMinus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3BMinus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  have hFb : Tendsto (fun w => Fb τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 (Fb τ τ)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using
      (differentiableAt_Fb_at_self h4 h6).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hB : Tendsto (fun w => BMinusKer τ (ModularGroup.S • ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 ((2 * I / π) * Fb τ τ)) := by
    refine (tendsto_const_nhds.mul (hFb.comp (tendsto_S_punctured τ))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp only [Function.comp_apply, BMinusKer, P0, S_ofComplex_eq hw]
  have hsq : Tendsto (fun w : ℂ => (ofComplex w : ℂ) ^ 2)
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 (((ModularGroup.S • τ : ℍ) : ℂ) ^ 2)) := by
    refine ((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact ⟨_, (hsq.mul hB).neg⟩

/-- Simple-pole expansion of `M₀(τ, ·)` at `z = τ`: `M₀(τ, w) - (1 / (2πi)) / (w - τ)` has a
finite limit as `w → τ`. -/
lemma exists_tendsto_M0_sub_pole {τ : ℍ} (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => M0 τ (ofComplex w) - (1 / (2 * π * I)) / (w - (τ : ℂ)))
      (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  let num : ℂ → ℂ := fun w => theta3 τ ^ 4 * theta4 τ ^ 4 * psi0 (ofComplex w)
  let den : ℂ → ℂ := fun w => K2 τ - K2 (ofComplex w)
  have hnum_anal : AnalyticAt ℂ num (τ : ℂ) :=
    (differentiableOn_psi0.const_mul (theta3 τ ^ 4 * theta4 τ ^ 4)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hden_anal : AnalyticAt ℂ den (τ : ℂ) :=
    ((differentiableOn_const (K2 τ)).sub differentiableOn_K2).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hden_d : HasDerivAt den
      (-(2 * π * I * (-psi0 τ * theta3 τ ^ 4 * theta4 τ ^ 4))) (τ : ℂ) :=
    hasDerivAt_const_sub_K2 τ
  have hden' : -(2 * π * I * (-psi0 τ * theta3 τ ^ 4 * theta4 τ ^ 4)) ≠ 0 :=
    neg_ne_zero.mpr (deriv_K2_ne_zero h6)
  have hres : num (τ : ℂ) / (-(2 * π * I * (-psi0 τ * theta3 τ ^ 4 * theta4 τ ^ 4))) =
      1 / (2 * π * I) := by
    simp only [num, UpperHalfPlane.ofComplex_apply]
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hpsi0_ne : psi0 τ ≠ 0 := fun h0 => hden' (by simp [h0])
    have h3 : theta3 τ ≠ 0 := theta3_ne_zero τ
    have h4 : theta4 τ ≠ 0 := theta4_ne_zero τ
    field_simp [h2pi, hpsi0_ne, h3, h4]
  obtain ⟨L, hL⟩ := exists_tendsto_sub_simple_pole hnum_anal hden_anal
    (by simp [den, UpperHalfPlane.ofComplex_apply]) hden_d hden'
  rw [hres] at hL
  exact ⟨L, hL⟩

/-- Simple-pole expansion of `τ⁻⁴ Q₀(S • τ, ·)` at `z = τ`. -/
lemma exists_tendsto_QS_sub_pole {τ : ℍ} (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => ((τ : ℂ) ^ 4)⁻¹ * Q0 (ModularGroup.S • τ) (ofComplex w) -
        (1 / (2 * π * I)) / (w - (τ : ℂ))) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  have h6S : E₆ (ModularGroup.S • τ) ≠ 0 := by
    rw [E₆_S_smul]; exact mul_ne_zero (pow_ne_zero 6 τ.ne_zero) h6
  obtain ⟨Lm, hLm⟩ := exists_tendsto_M0_sub_pole h6S
  have hS_tendsto : Tendsto (fun w : ℂ => (-w)⁻¹)
      (𝓝[≠] (τ : ℂ)) (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) := by
    have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := coe_S_smul τ
    have hcont : ContinuousAt (fun w : ℂ => (-w)⁻¹) (τ : ℂ) :=
      (continuousAt_id.neg).inv₀ (neg_ne_zero.mpr τ.ne_zero)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hScoe.symm ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw heq
    apply hw; rw [hScoe] at heq
    have := congrArg (fun u : ℂ => -u⁻¹) heq; simpa using this
  have hcomp := hLm.comp hS_tendsto
  have hpref : Tendsto (fun w : ℂ => ((τ : ℂ) ^ 4)⁻¹ * w ^ 2)
      (𝓝[≠] (τ : ℂ)) (𝓝 (((τ : ℂ) ^ 2)⁻¹)) := by
    have hsq : Tendsto (fun w : ℂ => w ^ 2) (𝓝[≠] (τ : ℂ)) (𝓝 ((τ : ℂ) ^ 2)) :=
      (continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := ((τ : ℂ) ^ 4)⁻¹)).mul hsq
    have heq : ((τ : ℂ) ^ 4)⁻¹ * (τ : ℂ) ^ 2 = ((τ : ℂ) ^ 2)⁻¹ := by
      have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero; field_simp
    rwa [heq] at h
  have hrem : Tendsto (fun w : ℂ => (1 / (2 * π * I)) *
      ((w ^ 2 + w * (τ : ℂ) + (τ : ℂ) ^ 2) / (τ : ℂ) ^ 3))
      (𝓝[≠] (τ : ℂ)) (𝓝 ((1 / (2 * π * I)) * (3 / (τ : ℂ)))) := by
    have hcont : ContinuousAt (fun w : ℂ => (1 / (2 * π * I)) *
        ((w ^ 2 + w * (τ : ℂ) + (τ : ℂ) ^ 2) / (τ : ℂ) ^ 3)) (τ : ℂ) := by fun_prop
    have hval : ((τ : ℂ) ^ 2 + (τ : ℂ) * (τ : ℂ) + (τ : ℂ) ^ 2) / (τ : ℂ) ^ 3 = 3 / (τ : ℂ) := by
      have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero; field_simp; ring
    simpa [hval] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  refine ⟨_, ((hpref.mul hcomp).add hrem).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)] with w hw hwm
  have hw_ne : w ≠ 0 := fun h => by
    have : 0 < w.im := hwm; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hwcoe : (ofComplex w : ℂ) = w := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hwm]
  have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := coe_S_smul τ
  simp only [Function.comp_apply, Q0, hwcoe, S_ofComplex_eq hwm, hScoe]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hsub : w - (τ : ℂ) ≠ 0 := sub_ne_zero.mpr hw
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hSsub : (-w)⁻¹ - (-(τ : ℂ))⁻¹ = (w - (τ : ℂ)) / (w * (τ : ℂ)) := by
    field_simp [hw_ne, hτ]; ring
  rw [hSsub]
  field_simp [hτ, hw_ne, hsub, h2pi]
  ring

/-- Removable singularity of `PhiMinus(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_PhiMinus_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => PhiMinus τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨_, _, hne3⟩ := K2_coset_ne_of_E₄_E₆_ne_zero h4 h6
  obtain ⟨Lh, hLh⟩ := exists_tendsto_H4_sub_pole h4 h6
  obtain ⟨Lq, hLq⟩ := exists_tendsto_QS_sub_pole h6
  have hP0_cont : Tendsto (fun w => Fb τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 (Fb τ τ)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using
      (differentiableAt_Fb_at_self h4 h6).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hQ1S_cont : Tendsto (fun w => Q0 (ModularGroup.S • τ) ((1 : ℝ) +ᵥ ofComplex w))
      (𝓝[≠] (τ : ℂ)) (𝓝 (Q0 (ModularGroup.S • τ) ((1 : ℝ) +ᵥ τ))) := by
    simpa [UpperHalfPlane.ofComplex_apply] using
      (differentiableAt_Q0_vadd_one_of_ne hne3).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hLS_diff : Tendsto (fun w => (L_S (ofComplex w) - L_S τ) / (w - (τ : ℂ)))
      (𝓝[≠] (τ : ℂ)) (𝓝 (-π * I * theta2 τ ^ 4)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using hasDerivAt_tendsto_div (hasDerivAt_L_S τ)
  have hLS_cont : Tendsto (fun w => L_S (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 (L_S τ)) := by
    simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
      (hasDerivAt_L_S τ).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hcomb : Tendsto (fun w =>
      (2 * I / π) * (
        L_S (ofComplex w) * (H4 τ (ofComplex w) - (1 / (2 * π * I)) / (w - (τ : ℂ))) +
        ((L_S (ofComplex w) - L_S τ) / (w - (τ : ℂ))) * (1 / (2 * π * I)) +
        L τ * Fb τ (ofComplex w) -
        L_S τ * (((τ : ℂ) ^ 4)⁻¹ * Q0 (ModularGroup.S • τ) (ofComplex w) -
          (1 / (2 * π * I)) / (w - (τ : ℂ))) +
        L_S τ * ((τ : ℂ) ^ 4)⁻¹ * Q0 (ModularGroup.S • τ) ((1 : ℝ) +ᵥ ofComplex w)))
      (𝓝[≠] (τ : ℂ))
      (𝓝 ((2 * I / π) * (
        L_S τ * Lh + (-π * I * theta2 τ ^ 4) * (1 / (2 * π * I)) +
        L τ * Fb τ τ - L_S τ * Lq +
        L_S τ * ((τ : ℂ) ^ 4)⁻¹ * Q0 (ModularGroup.S • τ) ((1 : ℝ) +ᵥ τ)))) :=
    tendsto_const_nhds.mul
      (((((hLS_cont.mul hLh).add (hLS_diff.mul tendsto_const_nhds)).add
        (tendsto_const_nhds.mul hP0_cont)).sub
        (tendsto_const_nhds.mul hLq)).add
        (tendsto_const_nhds.mul hQ1S_cont))
  refine ⟨_, hcomb.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [PhiMinus_eq]
  unfold P0 PS Fb
  have hsub : w - (τ : ℂ) ≠ 0 := sub_ne_zero.mpr hw
  field_simp [hsub]
  ring

/-- Removable singularity of `g3Minus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3Minus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3Minus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  obtain ⟨Lφ, hLφ⟩ := exists_tendsto_PhiMinus_at_self h4 h6
  have hcomp : Tendsto (fun w => PhiMinus τ (ModularGroup.S • ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 Lφ) := by
    refine (hLφ.comp (tendsto_S_punctured τ)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp only [Function.comp_apply, S_ofComplex_eq hw]
  have hsq : Tendsto (fun w : ℂ => (ofComplex w : ℂ) ^ 2)
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 (((ModularGroup.S • τ : ℍ) : ℂ) ^ 2)) := by
    refine ((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact ⟨_, (hsq.mul hcomp).neg⟩

/-- Removable singularity of `g3Minus(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3Minus_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3Minus τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨hne1, hne2, hne3⟩ := K2_coset_ne_of_E₄_E₆_ne_zero h4 h6
  obtain ⟨Lh, hLh⟩ := exists_tendsto_H4_sub_pole h4 h6
  obtain ⟨Lm, hLm⟩ := exists_tendsto_M0_sub_pole h6
  have hL_diff : Tendsto (fun w => (L (ofComplex w) - L τ) / (w - (τ : ℂ)))
      (𝓝[≠] (τ : ℂ)) (𝓝 (π * I * theta4 τ ^ 4)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using hasDerivAt_tendsto_div (hasDerivAt_L τ)
  have hL_cont : Tendsto (fun w => L (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 (L τ)) := by
    simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
      (hasDerivAt_L τ).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hMS_cont : Tendsto (fun w => M0 (ModularGroup.S • τ) (ofComplex w))
      (𝓝[≠] (τ : ℂ)) (𝓝 (M0 (ModularGroup.S • τ) τ)) := by
    have hcont : ContinuousAt (fun w => M0 (ModularGroup.S • τ) (ofComplex w)) (τ : ℂ) := by
      unfold M0
      refine (continuousAt_const.mul
        (differentiableOn_psi0.continuousOn.continuousAt
          (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos))).div
        (continuousAt_const.sub (differentiableOn_K2.continuousOn.continuousAt
          (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos))) ?_
      simp only [UpperHalfPlane.ofComplex_apply]; exact sub_ne_zero.mpr hne1.symm
    simpa [UpperHalfPlane.ofComplex_apply] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hQ1τ : Tendsto (fun w => Q0 τ ((-1 : ℝ) +ᵥ ofComplex w))
      (𝓝[≠] (τ : ℂ)) (𝓝 (Q0 τ ((1 : ℝ) +ᵥ τ))) := by
    simp_rw [Q0_z_vadd_neg_one]
    simpa [UpperHalfPlane.ofComplex_apply] using
      (differentiableAt_Q0_vadd_one_of_ne hne2).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hQ1S : Tendsto (fun w => Q0 (ModularGroup.S • τ) ((-1 : ℝ) +ᵥ ofComplex w))
      (𝓝[≠] (τ : ℂ)) (𝓝 (Q0 (ModularGroup.S • τ) ((1 : ℝ) +ᵥ τ))) := by
    simp_rw [Q0_z_vadd_neg_one]
    simpa [UpperHalfPlane.ofComplex_apply] using
      (differentiableAt_Q0_vadd_one_of_ne hne3).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hcomb : Tendsto (fun w =>
      (2 * I / π) * (
        -L (ofComplex w) * (H4 τ (ofComplex w) - (1 / (2 * π * I)) / (w - (τ : ℂ))) -
        ((L (ofComplex w) - L τ) / (w - (τ : ℂ))) * (1 / (2 * π * I)) +
        L τ * (M0 τ (ofComplex w) - (1 / (2 * π * I)) / (w - (τ : ℂ))) -
        L τ * Q0 τ ((-1 : ℝ) +ᵥ ofComplex w) +
        L_S τ * (((τ : ℂ) ^ 4)⁻¹ * (M0 (ModularGroup.S • τ) (ofComplex w) -
          Q0 (ModularGroup.S • τ) ((-1 : ℝ) +ᵥ ofComplex w)))))
      (𝓝[≠] (τ : ℂ))
      (𝓝 ((2 * I / π) * (
        -L τ * Lh - (π * I * theta4 τ ^ 4) * (1 / (2 * π * I)) +
        L τ * Lm - L τ * Q0 τ ((1 : ℝ) +ᵥ τ) +
        L_S τ * (((τ : ℂ) ^ 4)⁻¹ * (M0 (ModularGroup.S • τ) τ -
          Q0 (ModularGroup.S • τ) ((1 : ℝ) +ᵥ τ)))))) :=
    tendsto_const_nhds.mul
      (((((hL_cont.neg.mul hLh).sub (hL_diff.mul tendsto_const_nhds)).add
        (tendsto_const_nhds.mul hLm)).sub
        (tendsto_const_nhds.mul hQ1τ)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hMS_cont.sub hQ1S))))
  refine ⟨_, hcomb.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [g3Minus_eq]
  have hsub : w - (τ : ℂ) ≠ 0 := sub_ne_zero.mpr hw
  field_simp [hsub]
  ring

/-- Simple-pole expansion of `g3Minus(τ, ·)` at `z = τ + 1` (`2πi Res = +2`) and
`z = τ - 1` (`2πi Res = -2`) when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3Minus_sub_pole_pm_one {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ L : ℂ, Tendsto (fun w => g3Minus τ (ofComplex w) -
        ((s : ℂ) / (π * I)) / (w - ((τ : ℂ) + (s : ℂ))))
      (𝓝[≠] ((τ : ℂ) + (s : ℂ))) (𝓝 L) := by
  obtain ⟨hne1, _, _⟩ := K2_coset_ne_of_E₄_E₆_ne_zero h4 h6
  obtain ⟨Lh, hLh⟩ := exists_tendsto_H4_sub_pole h4 h6
  obtain ⟨Lm, hLm⟩ := exists_tendsto_M0_sub_pole h6
  obtain ⟨Lq, hLq⟩ := exists_tendsto_QS_sub_pole h6
  have hshift : Tendsto (fun w : ℂ => w - (s : ℂ)) (𝓝[≠] ((τ : ℂ) + (s : ℂ))) (𝓝[≠] (τ : ℂ)) := by
    have hcont : Tendsto (fun w : ℂ => w - (s : ℂ)) (𝓝[≠] ((τ : ℂ) + (s : ℂ))) (𝓝 (τ : ℂ)) := by
      have h1 : ContinuousAt (fun w : ℂ => w - (s : ℂ)) ((τ : ℂ) + (s : ℂ)) :=
        continuousAt_id.sub continuousAt_const
      simpa using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {((τ : ℂ) + (s : ℂ))}ᶜ))
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont ?_
    filter_upwards [self_mem_nhdsWithin] with w hw heq
    apply hw; exact Set.mem_singleton_iff.mpr (by linear_combination Set.mem_singleton_iff.mp heq)
  have hLs : ∀ u : ℍ, L ((s : ℝ) +ᵥ u) = L u - L_S u + (s : ℂ) * π * I := by
    intro u
    rcases hs with rfl | rfl
    · simpa using L_vadd_one u
    · have h1 := L_vadd_one ((-1 : ℝ) +ᵥ u)
      have h2 := L_S_vadd_one ((-1 : ℝ) +ᵥ u)
      have heq : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ u) = u := by apply UpperHalfPlane.ext; simp
      rw [heq] at h1 h2
      push_cast; linear_combination -h1 + h2
  have hQ0_shift : ∀ (t u : ℍ), Q0 t ((-1 : ℝ) +ᵥ ((s : ℝ) +ᵥ u)) = Q0 t u := by
    intro t u
    rcases hs with rfl | rfl
    · have heq : (-1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ u) = u := by apply UpperHalfPlane.ext; simp
      push_cast; rw [heq]
    · have heq : (2 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ u)) = u := by
        apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
      push_cast; rw [← Q0_z_vadd_two t, heq]
  have hper_s : ∀ (f : ℍ → ℂ), (∀ u, f ((1 : ℝ) +ᵥ u) = f u) →
      ∀ u, f ((s : ℝ) +ᵥ u) = f u := by
    intro f hf u
    rcases hs with rfl | rfl
    · simpa using hf u
    · have heq : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ u) = u := by apply UpperHalfPlane.ext; simp
      push_cast; rw [← hf ((-1 : ℝ) +ᵥ u), heq]
  have hMS_cont : Tendsto (fun u => M0 (ModularGroup.S • τ) (ofComplex u))
      (𝓝[≠] (τ : ℂ)) (𝓝 (M0 (ModularGroup.S • τ) τ)) := by
    have hcont : ContinuousAt (fun u => M0 (ModularGroup.S • τ) (ofComplex u)) (τ : ℂ) := by
      unfold M0
      refine (continuousAt_const.mul
        (differentiableOn_psi0.continuousOn.continuousAt
          (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos))).div
        (continuousAt_const.sub (differentiableOn_K2.continuousOn.continuousAt
          (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos))) ?_
      simp only [UpperHalfPlane.ofComplex_apply]; exact sub_ne_zero.mpr hne1.symm
    simpa [UpperHalfPlane.ofComplex_apply] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hQ0τ_cont : Tendsto (fun u => Q0 τ (ofComplex u)) (𝓝[≠] (τ : ℂ)) (𝓝 (Q0 τ τ)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using
      (differentiableAt_Q0_of_ne hne1).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hL_diff : Tendsto (fun u => (L (ofComplex u) - L τ) / (u - (τ : ℂ)))
      (𝓝[≠] (τ : ℂ)) (𝓝 (π * I * theta4 τ ^ 4)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using hasDerivAt_tendsto_div (hasDerivAt_L τ)
  have hLS_diff : Tendsto (fun u => (L_S (ofComplex u) - L_S τ) / (u - (τ : ℂ)))
      (𝓝[≠] (τ : ℂ)) (𝓝 (-π * I * theta2 τ ^ 4)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using hasDerivAt_tendsto_div (hasDerivAt_L_S τ)
  have hL_cont : Tendsto (fun u => L (ofComplex u)) (𝓝[≠] (τ : ℂ)) (𝓝 (L τ)) := by
    simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
      (hasDerivAt_L τ).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hLS_cont : Tendsto (fun u => L_S (ofComplex u)) (𝓝[≠] (τ : ℂ)) (𝓝 (L_S τ)) := by
    simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
      (hasDerivAt_L_S τ).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  have hlim_u : ∃ L0 : ℂ, Tendsto (fun u =>
      (2 * I / π) * (
        -(L (ofComplex u) - L_S (ofComplex u) + (s : ℂ) * π * I) *
          (H4 τ (ofComplex u) - (1 / (2 * π * I)) / (u - (τ : ℂ))) -
        ((L (ofComplex u) - L τ) / (u - (τ : ℂ))) * (1 / (2 * π * I)) +
        ((L_S (ofComplex u) - L_S τ) / (u - (τ : ℂ))) * (1 / (2 * π * I)) +
        L τ * (M0 τ (ofComplex u) - (1 / (2 * π * I)) / (u - (τ : ℂ))) -
        L τ * Q0 τ (ofComplex u) +
        L_S τ * ((τ : ℂ) ^ 4)⁻¹ * M0 (ModularGroup.S • τ) (ofComplex u) -
        L_S τ * (((τ : ℂ) ^ 4)⁻¹ * Q0 (ModularGroup.S • τ) (ofComplex u) -
          (1 / (2 * π * I)) / (u - (τ : ℂ)))))
      (𝓝[≠] (τ : ℂ)) (𝓝 L0) :=
    ⟨_, tendsto_const_nhds.mul
      ((((((hL_cont.sub hLS_cont).add tendsto_const_nhds).neg.mul hLh).sub
        (hL_diff.mul tendsto_const_nhds)).add
        (hLS_diff.mul tendsto_const_nhds)).add
        (tendsto_const_nhds.mul hLm) |>.sub
        (tendsto_const_nhds.mul hQ0τ_cont) |>.add
        (tendsto_const_nhds.mul hMS_cont) |>.sub
        (tendsto_const_nhds.mul hLq))⟩
  obtain ⟨L0, hL0⟩ := hlim_u
  refine ⟨L0, (hL0.comp hshift).congr' ?_⟩
  have hmem_im : 0 < ((τ : ℂ) + (s : ℂ)).im := by simp [τ.im_pos]
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hmem_im)] with w hw hwm
  have hwm' : w - (s : ℂ) ∈ upperHalfPlaneSet := by
    change 0 < (w - (s : ℂ)).im; simpa using hwm
  have hshift_pt : ofComplex w = (s : ℝ) +ᵥ ofComplex (w - (s : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hwm,
      UpperHalfPlane.ofComplex_apply_of_im_pos hwm']
    simp
  rw [g3Minus_eq, hshift_pt, hLs,
    hper_s (H4 τ) (H4_z_vadd_one τ),
    hper_s (M0 τ) (M0_z_vadd_one τ),
    hper_s (M0 (ModularGroup.S • τ)) (M0_z_vadd_one (ModularGroup.S • τ)),
    hQ0_shift τ, hQ0_shift (ModularGroup.S • τ)]
  have hsub_eq : w - ((τ : ℂ) + (s : ℂ)) = (w - (s : ℂ)) - (τ : ℂ) := by ring
  rw [hsub_eq]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hsub : (w - (s : ℂ)) - (τ : ℂ) ≠ 0 := by rw [← hsub_eq]; exact sub_ne_zero.mpr hw
  simp only [Function.comp_apply]
  field_simp [hpi, hI, hsub]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Removable singularity of `PhiPlus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_PhiPlus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => PhiPlus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  obtain ⟨Lg, hLg⟩ := exists_tendsto_g3Plus_sub_pole h4 h6 0
  have hLg' : Tendsto (fun w => g3Plus τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 Lg) := by
    simpa using hLg
  have hcomp : Tendsto (fun w => g3Plus τ (ModularGroup.S • ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 Lg) := by
    refine (hLg'.comp (tendsto_S_punctured τ)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp only [Function.comp_apply, S_ofComplex_eq hw]
  have hsq : Tendsto (fun w : ℂ => (ofComplex w : ℂ) ^ 2)
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 (((ModularGroup.S • τ : ℍ) : ℂ) ^ 2)) := by
    refine ((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  refine ⟨_, (hsq.mul hcomp).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds
    (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w _
  simp only [g3Plus, S_smul_S, coe_S_smul]
  have hw0 : (ofComplex w : ℂ) ≠ 0 := (ofComplex w).ne_zero
  field_simp [hw0]

/-- Removable singularity of `PhiMinus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_PhiMinus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => PhiMinus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  obtain ⟨Lg, hLg⟩ := exists_tendsto_g3Minus_at_self h4 h6
  have hcomp : Tendsto (fun w => g3Minus τ (ModularGroup.S • ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 Lg) := by
    refine (hLg.comp (tendsto_S_punctured τ)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp only [Function.comp_apply, S_ofComplex_eq hw]
  have hsq : Tendsto (fun w : ℂ => (ofComplex w : ℂ) ^ 2)
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 (((ModularGroup.S • τ : ℍ) : ℂ) ^ 2)) := by
    refine ((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  refine ⟨_, ((hsq.mul hcomp).neg).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds
    (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w _
  simp only [g3Minus, S_smul_S, coe_S_smul]
  have hw0 : (ofComplex w : ℂ) ≠ 0 := (ofComplex w).ne_zero
  field_simp [hw0]

/-- Second-difference identity for the plus-sector `B`-kernel. -/
theorem g3BPlus_second_diff (τ w : ℍ) :
    g3BPlus τ ((1 : ℝ) +ᵥ w) + g3BPlus τ ((-1 : ℝ) +ᵥ w) - 2 * g3BPlus τ w =
      2 * BPlusKer τ w := by
  have hdiff : ∀ u : ℍ, g3Plus ((1 : ℝ) +ᵥ τ) u - g3Plus τ u = π * I * g3BPlus τ u := by
    intro u; unfold g3Plus g3BPlus; rw [PhiPlus_tau_vadd_one]; ring
  have h1 := g3Plus_second_diff ((1 : ℝ) +ᵥ τ) w
  have h0 := g3Plus_second_diff τ w
  have hpi : (π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  apply mul_left_cancel₀ hpi
  linear_combination h1 - h0 - hdiff ((1 : ℝ) +ᵥ w) - hdiff ((-1 : ℝ) +ᵥ w) + 2 * hdiff w +
    2 * PhiPlus_tau_vadd_one τ w

/-- Second-difference identity for the minus-sector `B`-kernel. -/
theorem g3BMinus_second_diff (τ w : ℍ) :
    g3BMinus τ ((1 : ℝ) +ᵥ w) + g3BMinus τ ((-1 : ℝ) +ᵥ w) - 2 * g3BMinus τ w =
      2 * BMinusKer τ w := by
  have hB : ∀ u : ℍ, g3BMinus τ u = (2 * I / π) * (M0 τ u - Q0 τ ((-1 : ℝ) +ᵥ u)) := by
    intro u
    unfold g3BMinus BMinusKer P0
    have h := neg_z_sq_mul_Fb_S_smul τ u
    linear_combination (2 * I / π) * h
  have hMneg : M0 τ ((-1 : ℝ) +ᵥ w) = M0 τ w := by
    have heq : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w) = w := by apply UpperHalfPlane.ext; simp
    rw [← M0_z_vadd_one τ ((-1 : ℝ) +ᵥ w), heq]
  have ha : (-1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ w) = w := by apply UpperHalfPlane.ext; simp
  have hb : (2 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w)) = w := by
    apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
  have hQb : Q0 τ ((-1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w)) = Q0 τ w := by rw [← Q0_z_vadd_two τ, hb]
  rw [hB ((1 : ℝ) +ᵥ w), hB ((-1 : ℝ) +ᵥ w), hB w, M0_z_vadd_one, hMneg, ha, hQb, Q0_z_vadd_neg_one]
  unfold BMinusKer P0 Fb
  ring

/-! ### Section 3: Uniform bounds via cusp factorizations, strip separation, and Maximum Modulus -/

/-! #### Section 3A: Cusp numerator bounds and leading asymptotics on `{Im z ≥ 1/2}` -/

private lemma norm_cexp_two_pi_I_mul (z : ℍ) :
    ‖cexp (2 * π * I * (z : ℂ))‖ = Real.exp (-2 * π * z.im) := by
  rw [Complex.norm_exp]; congr 1
  have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring

private lemma norm_cexp_neg_two_pi_I_mul (z : ℍ) :
    ‖cexp (-2 * π * I * (z : ℂ))‖ = Real.exp (2 * π * z.im) := by
  rw [Complex.norm_exp]; congr 1
  have : (-2 * π * I * (z : ℂ)) = ((-2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring

private lemma norm_cexp_pi_I_mul (z : ℍ) :
    ‖cexp (π * I * (z : ℂ))‖ = Real.exp (-π * z.im) := by
  rw [Complex.norm_exp]; congr 1
  have : (π * I * (z : ℂ)) = ((π : ℝ) : ℂ) * (I * (z : ℂ)) := by ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring

private lemma exp_neg_two_pi_le_exp_neg_pi {y : ℝ} (hy : 1 / 2 ≤ y) :
    Real.exp (-2 * π * y) ≤ Real.exp (-π * y) := by
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

/-- Uniform upper bounds on `psiA`, `psiB1`, `psiB2` on `{Im z ≥ 1/2}`. -/
theorem norm_psiA_psiB1_psiB2_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖psiA z‖ ≤ (2 : ℝ) ^ 90 ∧ ‖psiB1 z‖ ≤ (2 : ℝ) ^ 90 ∧ ‖psiB2 z‖ ≤ (2 : ℝ) ^ 90 := by
  obtain ⟨b2, b4, b6⟩ := norm_E2_E₄_E₆_le_of_half_le hz
  obtain ⟨c1, c2, c3⟩ := norm_eisenstein_cusp_combos_le_of_half_le hz
  have hΔ := (norm_discriminant_bounds_of_half_le hz).1
  have hΔpos : 0 < (1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im) := by positivity
  have hexp : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · unfold psiA
    rw [norm_div, norm_mul]
    calc ‖E₄ z‖ * ‖E2 z * E₆ z - E₄ z ^ 2‖ / ‖ModularForm.discriminant z‖
        ≤ (400 * (6000000 * Real.exp (-2 * π * z.im))) /
            ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im)) := by
          gcongr
      _ = 400 * 6000000 * (2 : ℝ) ^ 40 := by field_simp [hexp.ne']
      _ ≤ (2 : ℝ) ^ 90 := by norm_num
  · unfold psiB1
    rw [norm_div, norm_mul, norm_pow]
    calc ‖E₄ z‖ ^ 2 * ‖E2 z ^ 2 - E₄ z‖ / ‖ModularForm.discriminant z‖
        ≤ (400 ^ 2 * (40000 * Real.exp (-2 * π * z.im))) /
            ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im)) := by
          gcongr
      _ = 400 ^ 2 * 40000 * (2 : ℝ) ^ 40 := by field_simp [hexp.ne']
      _ ≤ (2 : ℝ) ^ 90 := by norm_num
  · unfold psiB2
    rw [norm_div, norm_mul, norm_pow]
    have hnum : ‖E₆ z * (E2 z ^ 2 - E₄ z) + 2 * E₄ z * (E₆ z - E2 z * E₄ z)‖ ≤
        300000000 * Real.exp (-2 * π * z.im) := by
      have htri := norm_add_le (E₆ z * (E2 z ^ 2 - E₄ z)) (2 * E₄ z * (E₆ z - E2 z * E₄ z))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at htri
      have hm1 : ‖E₆ z‖ * ‖E2 z ^ 2 - E₄ z‖ ≤ 800 * (40000 * Real.exp (-2 * π * z.im)) := by
        gcongr
      have hm2 : 2 * ‖E₄ z‖ * ‖E₆ z - E2 z * E₄ z‖ ≤
          2 * 400 * (300000 * Real.exp (-2 * π * z.im)) := by gcongr
      linarith
    calc ‖E₄ z‖ ^ 2 * ‖E₆ z * (E2 z ^ 2 - E₄ z) + 2 * E₄ z * (E₆ z - E2 z * E₄ z)‖ /
            ‖ModularForm.discriminant z‖
        ≤ (400 ^ 2 * (300000000 * Real.exp (-2 * π * z.im))) /
            ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im)) := by
          gcongr
      _ = 400 ^ 2 * 300000000 * (2 : ℝ) ^ 40 := by field_simp [hexp.ne']
      _ ≤ (2 : ℝ) ^ 90 := by norm_num

/-- Uniform upper bounds on `thetaQA` and `thetaQB` on `{Im z ≥ 1/2}`. -/
theorem norm_thetaQA_thetaQB_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖thetaQA z‖ ≤ (2 : ℝ) ^ 32 ∧ ‖thetaQB z‖ ≤ (2 : ℝ) ^ 32 := by
  obtain ⟨h3lo, h3hi⟩ := norm_theta3_bounds_of_half_le hz
  obtain ⟨h4lo, h4hi⟩ := norm_theta4_bounds_of_half_le hz
  have h24 := (norm_theta2_pow_four_bounds_of_half_le hz).2
  have hexp : Real.exp (-π * z.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h24' : ‖theta2 z ^ 4‖ ≤ 81 := by linarith
  have h34 : ‖theta3 z ^ 4‖ ≤ 16 := by rw [norm_pow]; calc ‖theta3 z‖ ^ 4 ≤ 2 ^ 4 := by gcongr
    _ = 16 := by norm_num
  have h44 : ‖theta4 z ^ 4‖ ≤ 16 := by rw [norm_pow]; calc ‖theta4 z‖ ^ 4 ≤ 2 ^ 4 := by gcongr
    _ = 16 := by norm_num
  have h38 : (1 / 4 : ℝ) ^ 8 ≤ ‖theta3 z ^ 8‖ := by rw [norm_pow]; gcongr
  have h48 : (1 / 4 : ℝ) ^ 8 ≤ ‖theta4 z ^ 8‖ := by rw [norm_pow]; gcongr
  refine ⟨?_, ?_⟩
  · unfold thetaQA
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have hsum : ‖theta3 z ^ 4 + theta2 z ^ 4‖ ≤ 97 := by
      linarith [norm_add_le (theta3 z ^ 4) (theta2 z ^ 4)]
    calc 128 * ‖theta3 z ^ 4 + theta2 z ^ 4‖ / ‖theta4 z ^ 8‖
        ≤ 128 * 97 / (1 / 4 : ℝ) ^ 8 := by gcongr
      _ ≤ (2 : ℝ) ^ 32 := by norm_num
  · unfold thetaQB
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have hsub : ‖theta4 z ^ 4 - theta2 z ^ 4‖ ≤ 97 := by
      linarith [norm_sub_le (theta4 z ^ 4) (theta2 z ^ 4)]
    calc 128 * ‖theta4 z ^ 4 - theta2 z ^ 4‖ / ‖theta3 z ^ 8‖
        ≤ 128 * 97 / (1 / 4 : ℝ) ^ 8 := by gcongr
      _ ≤ (2 : ℝ) ^ 32 := by norm_num

/-- Uniform lower and upper bounds on `‖K2 z‖` on `{Im z ≥ 1/2}`. -/
theorem norm_K2_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    (1 / (2 : ℝ) ^ 24) * Real.exp (2 * π * z.im) ≤ ‖K2 z‖ ∧
      ‖K2 z‖ ≤ (2 : ℝ) ^ 16 * Real.exp (2 * π * z.im) := by
  obtain ⟨h3lo, h3hi⟩ := norm_theta3_bounds_of_half_le hz
  obtain ⟨h4lo, h4hi⟩ := norm_theta4_bounds_of_half_le hz
  obtain ⟨h2lo, h2hi⟩ := norm_theta2_pow_four_bounds_of_half_le hz
  have h28_eq : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  have hexp_sq : Real.exp (-π * z.im) ^ 2 = Real.exp (-2 * π * z.im) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_inv : (Real.exp (-2 * π * z.im))⁻¹ = Real.exp (2 * π * z.im) := by
    rw [← Real.exp_neg]; congr 1; ring
  have h28_lo : Real.exp (-2 * π * z.im) ≤ ‖theta2 z ^ 8‖ := by
    rw [h28_eq, norm_pow, ← hexp_sq]; gcongr
  have h28_hi : ‖theta2 z ^ 8‖ ≤ 6561 * Real.exp (-2 * π * z.im) := by
    rw [h28_eq, norm_pow]
    calc ‖theta2 z ^ 4‖ ^ 2 ≤ (81 * Real.exp (-π * z.im)) ^ 2 := by gcongr
      _ = 6561 * Real.exp (-π * z.im) ^ 2 := by ring
      _ = 6561 * Real.exp (-2 * π * z.im) := by rw [hexp_sq]
  unfold K2
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow]
  have h28_pos : 0 < ‖theta2 z ^ 8‖ := lt_of_lt_of_le (Real.exp_pos _) h28_lo
  constructor
  · calc (1 / (2 : ℝ) ^ 24) * Real.exp (2 * π * z.im)
        ≤ (256 * (1 / 4 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4) / (6561 * Real.exp (-2 * π * z.im)) := by
          have hnum : (1 / (2 : ℝ) ^ 24) ≤ (256 * (1 / 4 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4) / 6561 := by
            norm_num
          calc (1 / (2 : ℝ) ^ 24) * Real.exp (2 * π * z.im)
              ≤ ((256 * (1 / 4 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4) / 6561) * Real.exp (2 * π * z.im) := by
                gcongr
            _ = (256 * (1 / 4 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4) / (6561 * Real.exp (-2 * π * z.im)) := by
                rw [div_eq_mul_inv _ (6561 * Real.exp (-2 * π * z.im)), mul_inv, hexp_inv]; ring
      _ ≤ 256 * ‖theta3 z‖ ^ 4 * ‖theta4 z‖ ^ 4 / ‖theta2 z ^ 8‖ := by gcongr
  · calc 256 * ‖theta3 z‖ ^ 4 * ‖theta4 z‖ ^ 4 / ‖theta2 z ^ 8‖
        ≤ 256 * 2 ^ 4 * 2 ^ 4 / Real.exp (-2 * π * z.im) := by gcongr
      _ = (2 : ℝ) ^ 16 * Real.exp (2 * π * z.im) := by
          rw [div_eq_mul_inv, hexp_inv]; norm_num

/-- Uniform lower and upper bounds on `‖K2 (S • z)‖` and `‖K2 (S • (1 +ᵥ z))‖` on `{Im z ≥ 1/2}`. -/
theorem norm_K2_S_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    (1 / 256 : ℝ) * Real.exp (-π * z.im) ≤ ‖K2 (ModularGroup.S • z)‖ ∧
    ‖K2 (ModularGroup.S • z)‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * z.im) ∧
    (1 / 256 : ℝ) * Real.exp (-π * z.im) ≤ ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ∧
    ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by
  obtain ⟨h3lo, h3hi⟩ := norm_theta3_bounds_of_half_le hz
  obtain ⟨h4lo, h4hi⟩ := norm_theta4_bounds_of_half_le hz
  obtain ⟨h2lo, h2hi⟩ := norm_theta2_pow_four_bounds_of_half_le hz
  have hpos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have hnum : (256 * 2 ^ 4 * 81 : ℝ) / (1 / 4 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 36 := by norm_num
  rw [K2_S_smul, K2_S_smul_vadd_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow (theta3 z), norm_pow (theta4 z)]
    calc (1 / 256 : ℝ) * Real.exp (-π * z.im)
        = 256 * (1 / 4 : ℝ) ^ 4 * Real.exp (-π * z.im) / (2 : ℝ) ^ 8 := by ring
      _ ≤ 256 * ‖theta3 z‖ ^ 4 * ‖theta2 z ^ 4‖ / ‖theta4 z‖ ^ 8 := by gcongr
  · rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow (theta3 z), norm_pow (theta4 z)]
    calc 256 * ‖theta3 z‖ ^ 4 * ‖theta2 z ^ 4‖ / ‖theta4 z‖ ^ 8
        ≤ 256 * 2 ^ 4 * (81 * Real.exp (-π * z.im)) / (1 / 4 : ℝ) ^ 8 := by gcongr
      _ = ((256 * 2 ^ 4 * 81 : ℝ) / (1 / 4 : ℝ) ^ 8) * Real.exp (-π * z.im) := by ring
      _ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by gcongr
  · rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      norm_pow (theta4 z), norm_pow (theta3 z)]
    calc (1 / 256 : ℝ) * Real.exp (-π * z.im)
        = 256 * (1 / 4 : ℝ) ^ 4 * Real.exp (-π * z.im) / (2 : ℝ) ^ 8 := by ring
      _ ≤ 256 * ‖theta4 z‖ ^ 4 * ‖theta2 z ^ 4‖ / ‖theta3 z‖ ^ 8 := by gcongr
  · rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      norm_pow (theta4 z), norm_pow (theta3 z)]
    calc 256 * ‖theta4 z‖ ^ 4 * ‖theta2 z ^ 4‖ / ‖theta3 z‖ ^ 8
        ≤ 256 * 2 ^ 4 * (81 * Real.exp (-π * z.im)) / (1 / 4 : ℝ) ^ 8 := by gcongr
      _ = ((256 * 2 ^ 4 * 81 : ℝ) / (1 / 4 : ℝ) ^ 8) * Real.exp (-π * z.im) := by ring
      _ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by gcongr

/-- Leading asymptotic of `jInv` on `{Im z ≥ 1/2}`:
`‖jInv z - cexp (-2πi z)‖ ≤ 2^75 * exp (π Im z)`. -/
theorem norm_jInv_sub_exp_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖jInv z - cexp (-2 * π * I * (z : ℂ))‖ ≤ (2 : ℝ) ^ 75 * Real.exp (π * z.im) := by
  set q := cexp (2 * π * I * (z : ℂ))
  set qinv := cexp (-2 * π * I * (z : ℂ))
  set r := ModularForm.discriminant z / q
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hmul_q : q * qinv = 1 := by
    simp only [q, qinv, ← Complex.exp_add]; convert Complex.exp_zero; ring
  have hΔ_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have heq : jInv z - qinv = qinv * ((E₄ z ^ 3 - 1) - (r - 1)) / r := by
    unfold jInv
    simp only [r]
    field_simp [hΔ_ne, hq_ne]
    linear_combination -E₄ z ^ 3 * hmul_q
  rw [heq, norm_div, norm_mul, norm_cexp_neg_two_pi_I_mul]
  have hr_lo : (1 / (2 : ℝ) ^ 40) ≤ ‖r‖ := by
    simp only [r, norm_div]
    rw [show ‖q‖ = Real.exp (-2 * π * z.im) from norm_cexp_two_pi_I_mul z,
      le_div_iff₀ (Real.exp_pos _)]
    exact (norm_discriminant_bounds_of_half_le hz).1
  have hr_sub : ‖r - 1‖ ≤ (2 : ℝ) ^ 30 * Real.exp (-π * z.im) :=
    norm_discriminant_div_q_sub_one_le_of_half_le hz
  have hE4_b : ‖E₄ z‖ ≤ 400 := (norm_E2_E₄_E₆_le_of_half_le hz).2.1
  have hE4_1 : ‖E₄ z - 1‖ ≤ 6000 * Real.exp (-2 * π * z.im) :=
    norm_E₄_sub_one_le_of_half_le hz
  have hE4_3 : ‖E₄ z ^ 3 - 1‖ ≤ (2 : ℝ) ^ 30 * Real.exp (-π * z.im) := by
    have hfac : E₄ z ^ 3 - 1 = (E₄ z - 1) * (E₄ z ^ 2 + E₄ z + 1) := by ring
    rw [hfac, norm_mul]
    have hpoly : ‖E₄ z ^ 2 + E₄ z + 1‖ ≤ 170000 := by
      have h1 := norm_add_le (E₄ z ^ 2 + E₄ z) 1
      have h2 := norm_add_le (E₄ z ^ 2) (E₄ z)
      rw [norm_one] at h1; rw [norm_pow] at h2
      nlinarith [norm_nonneg (E₄ z)]
    have hle := exp_neg_two_pi_le_exp_neg_pi hz
    have hm : ‖E₄ z - 1‖ * ‖E₄ z ^ 2 + E₄ z + 1‖ ≤
        (6000 * Real.exp (-2 * π * z.im)) * 170000 := by gcongr
    have hpos : 0 ≤ Real.exp (-π * z.im) := (Real.exp_pos _).le
    nlinarith
  have hnum : ‖(E₄ z ^ 3 - 1) - (r - 1)‖ ≤ (2 : ℝ) ^ 31 * Real.exp (-π * z.im) := by
    have htri := norm_sub_le (E₄ z ^ 3 - 1) (r - 1)
    linarith
  have hexp_prod : Real.exp (2 * π * z.im) * Real.exp (-π * z.im) = Real.exp (π * z.im) := by
    rw [← Real.exp_add]; congr 1; ring
  have h71 : (2 : ℝ) ^ 71 ≤ (2 : ℝ) ^ 75 := by norm_num
  calc Real.exp (2 * π * z.im) * ‖(E₄ z ^ 3 - 1) - (r - 1)‖ / ‖r‖
      ≤ Real.exp (2 * π * z.im) * ((2 : ℝ) ^ 31 * Real.exp (-π * z.im)) / (1 / (2 : ℝ) ^ 40) := by
        gcongr
    _ = (2 : ℝ) ^ 71 * (Real.exp (2 * π * z.im) * Real.exp (-π * z.im)) := by ring
    _ = (2 : ℝ) ^ 71 * Real.exp (π * z.im) := by rw [hexp_prod]
    _ ≤ (2 : ℝ) ^ 75 * Real.exp (π * z.im) := by gcongr

private lemma norm_pow_sub_one_le {w : ℂ} {ε : ℝ} (hw : ‖w‖ ≤ 2) (h1 : ‖w - 1‖ ≤ ε) :
    ∀ n : ℕ, ‖w ^ n - 1‖ ≤ (3 : ℝ) ^ n * ε := by
  intro n
  have hε : 0 ≤ ε := (norm_nonneg _).trans h1
  induction n with
  | zero => simp only [pow_zero, sub_self, norm_zero, one_mul]; exact hε
  | succ k ih =>
    have heq : w ^ (k + 1) - 1 = w * (w ^ k - 1) + (w - 1) := by ring
    rw [heq]
    have h1k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc ‖w * (w ^ k - 1) + (w - 1)‖
        ≤ ‖w‖ * ‖w ^ k - 1‖ + ‖w - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 2 * ((3 : ℝ) ^ k * ε) + ε := by gcongr
      _ ≤ 2 * ((3 : ℝ) ^ k * ε) + (3 : ℝ) ^ k * ε := by nlinarith
      _ = (3 : ℝ) ^ (k + 1) * ε := by rw [pow_succ']; ring

/-- Leading asymptotics of `K2 (S • z)` and `K2 (S • (1 +ᵥ z))` on `{Im z ≥ 1/2}`:
`K2 (S • z) = 4096 e^{πi z} + O(e^{-2π Im z})` and
`K2 (S • (1 +ᵥ z)) = -4096 e^{πi z} + O(e^{-2π Im z})`. -/
theorem norm_K2_S_sub_exp_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖K2 (ModularGroup.S • z) - 4096 * cexp (π * I * (z : ℂ))‖ ≤
        (2 : ℝ) ^ 46 * Real.exp (-2 * π * z.im) ∧
    ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) - (-4096 * cexp (π * I * (z : ℂ)))‖ ≤
        (2 : ℝ) ^ 46 * Real.exp (-2 * π * z.im) := by
  set w2 := theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))
  set e := cexp (π * I * (z : ℂ))
  have h24 : theta2 z ^ 4 = 16 * e * w2 ^ 4 := by
    have hexp4 : (2 * cexp (π * I * (z : ℂ) / 4)) ^ 4 = 16 * e := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : (4 : ℕ) * (π * I * (z : ℂ) / 4) = π * I * (z : ℂ) := by push_cast; ring
      rw [harg]; norm_num; rfl
    simp only [w2, div_pow, hexp4]
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    field_simp [he_ne]
  have hw2_1 : ‖w2 - 1‖ ≤ 2 * Real.exp (-π * z.im) := by
    have h1 := norm_theta2_div_two_exp_sub_one_le_of_half_le hz
    have h2 := exp_neg_two_pi_le_exp_neg_pi hz
    linarith
  have hw2_le : ‖w2‖ ≤ 2 := by
    have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hq : Real.exp (-2 * π * z.im) ≤ 1 / 2 := by
      have hle : Real.exp (-2 * π * z.im) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.exp_neg] at hle
      exact hle.trans ((inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith))
    have htri := norm_add_le (w2 - 1) 1
    simp only [sub_add_cancel, norm_one] at htri
    linarith [norm_theta2_div_two_exp_sub_one_le_of_half_le hz]
  obtain ⟨h3lo, h3hi⟩ := norm_theta3_bounds_of_half_le hz
  obtain ⟨h4lo, h4hi⟩ := norm_theta4_bounds_of_half_le hz
  have h3_1 := norm_theta3_sub_one_le_of_half_le hz
  have h4_1 := norm_theta4_sub_one_le_of_half_le hz
  have hw2_4 : ‖w2 ^ 4 - 1‖ ≤ 162 * Real.exp (-π * z.im) := by
    have := norm_pow_sub_one_le hw2_le hw2_1 4; linarith
  have hw2_4b : ‖w2 ^ 4‖ ≤ 16 := by rw [norm_pow]; calc ‖w2‖ ^ 4 ≤ 2 ^ 4 := by gcongr
    _ = 16 := by norm_num
  have h3_4 : ‖theta3 z ^ 4 - 1‖ ≤ 243 * Real.exp (-π * z.im) := by
    have := norm_pow_sub_one_le h3hi h3_1 4; linarith
  have h4_4 : ‖theta4 z ^ 4 - 1‖ ≤ 243 * Real.exp (-π * z.im) := by
    have := norm_pow_sub_one_le h4hi h4_1 4; linarith
  have h3_8 : ‖theta3 z ^ 8 - 1‖ ≤ 19683 * Real.exp (-π * z.im) := by
    have := norm_pow_sub_one_le h3hi h3_1 8; linarith
  have h4_8 : ‖theta4 z ^ 8 - 1‖ ≤ 19683 * Real.exp (-π * z.im) := by
    have := norm_pow_sub_one_le h4hi h4_1 8; linarith
  have hexp_sq : Real.exp (-π * z.im) * Real.exp (-π * z.im) = Real.exp (-2 * π * z.im) := by
    rw [← Real.exp_add]; congr 1; ring
  have hquot : ∀ (a b : ℂ), (1 / 4 : ℝ) ≤ ‖b‖ →
      ‖a ^ 4 - 1‖ ≤ 243 * Real.exp (-π * z.im) → ‖b ^ 8 - 1‖ ≤ 19683 * Real.exp (-π * z.im) →
      ‖a ^ 4 * w2 ^ 4 / b ^ 8 - 1‖ ≤ (2 : ℝ) ^ 33 * Real.exp (-π * z.im) := by
    intro a b hblo ha4 hb8
    have hb_ne : b ≠ 0 := fun h0 => by rw [h0, norm_zero] at hblo; norm_num at hblo
    have hb8_lo : (1 / 4 : ℝ) ^ 8 ≤ ‖b ^ 8‖ := by rw [norm_pow]; gcongr
    have heq : a ^ 4 * w2 ^ 4 / b ^ 8 - 1 =
        ((a ^ 4 - 1) * w2 ^ 4 + (w2 ^ 4 - 1) - (b ^ 8 - 1)) / b ^ 8 := by
      field_simp [hb_ne]; ring
    rw [heq, norm_div]
    have hpos : 0 ≤ Real.exp (-π * z.im) := (Real.exp_pos _).le
    have hnum : ‖(a ^ 4 - 1) * w2 ^ 4 + (w2 ^ 4 - 1) - (b ^ 8 - 1)‖ ≤
        25000 * Real.exp (-π * z.im) := by
      have h1 := norm_sub_le ((a ^ 4 - 1) * w2 ^ 4 + (w2 ^ 4 - 1)) (b ^ 8 - 1)
      have h2 := norm_add_le ((a ^ 4 - 1) * w2 ^ 4) (w2 ^ 4 - 1)
      rw [norm_mul] at h2
      have hm : ‖a ^ 4 - 1‖ * ‖w2 ^ 4‖ ≤ (243 * Real.exp (-π * z.im)) * 16 := by gcongr
      linarith
    have hc : (25000 : ℝ) / (1 / 4 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 33 := by norm_num
    calc ‖(a ^ 4 - 1) * w2 ^ 4 + (w2 ^ 4 - 1) - (b ^ 8 - 1)‖ / ‖b ^ 8‖
        ≤ (25000 * Real.exp (-π * z.im)) / (1 / 4 : ℝ) ^ 8 := by gcongr
      _ = ((25000 : ℝ) / (1 / 4 : ℝ) ^ 8) * Real.exp (-π * z.im) := by ring
      _ ≤ (2 : ℝ) ^ 33 * Real.exp (-π * z.im) := by gcongr
  rw [K2_S_smul, K2_S_smul_vadd_one, h24]
  refine ⟨?_, ?_⟩
  · have heq : 256 * theta3 z ^ 4 * (16 * e * w2 ^ 4) / theta4 z ^ 8 - 4096 * e =
        4096 * e * (theta3 z ^ 4 * w2 ^ 4 / theta4 z ^ 8 - 1) := by ring
    rw [heq, norm_mul, norm_mul, Complex.norm_ofNat, norm_cexp_pi_I_mul]
    have hq := hquot (theta3 z) (theta4 z) h4lo h3_4 h4_8
    have hc : (4096 : ℝ) * (2 : ℝ) ^ 33 ≤ (2 : ℝ) ^ 46 := by norm_num
    calc 4096 * Real.exp (-π * z.im) * ‖theta3 z ^ 4 * w2 ^ 4 / theta4 z ^ 8 - 1‖
        ≤ 4096 * Real.exp (-π * z.im) * ((2 : ℝ) ^ 33 * Real.exp (-π * z.im)) := by gcongr
      _ = (4096 * (2 : ℝ) ^ 33) * (Real.exp (-π * z.im) * Real.exp (-π * z.im)) := by ring
      _ = (4096 * (2 : ℝ) ^ 33) * Real.exp (-2 * π * z.im) := by rw [hexp_sq]
      _ ≤ (2 : ℝ) ^ 46 * Real.exp (-2 * π * z.im) := by gcongr
  · have heq : -256 * theta4 z ^ 4 * (16 * e * w2 ^ 4) / theta3 z ^ 8 - -4096 * e =
        -(4096 * e * (theta4 z ^ 4 * w2 ^ 4 / theta3 z ^ 8 - 1)) := by ring
    rw [heq, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, norm_cexp_pi_I_mul]
    have hq := hquot (theta4 z) (theta3 z) h3lo h4_4 h3_8
    have hc : (4096 : ℝ) * (2 : ℝ) ^ 33 ≤ (2 : ℝ) ^ 46 := by norm_num
    calc 4096 * Real.exp (-π * z.im) * ‖theta4 z ^ 4 * w2 ^ 4 / theta3 z ^ 8 - 1‖
        ≤ 4096 * Real.exp (-π * z.im) * ((2 : ℝ) ^ 33 * Real.exp (-π * z.im)) := by gcongr
      _ = (4096 * (2 : ℝ) ^ 33) * (Real.exp (-π * z.im) * Real.exp (-π * z.im)) := by ring
      _ = (4096 * (2 : ℝ) ^ 33) * Real.exp (-2 * π * z.im) := by rw [hexp_sq]
      _ ≤ (2 : ℝ) ^ 46 * Real.exp (-2 * π * z.im) := by gcongr

/-! #### Section 3B: Master phase-separation denominator bounds and kernel consumer -/

/-- Phase-separation lower bound: if `dist(β - α, ℤ) ≥ δ₀` (`0 < δ₀ ≤ 1/2`), then
`‖a e^{2πi α} - b e^{2πi β}‖ ≥ sin(π δ₀) * (a + b)` for all `a, b ≥ 0`. -/
private lemma norm_sub_cexp_ge_of_phase_sep {a b α β δ₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ₀ : 0 < δ₀) (hδ₀2 : δ₀ ≤ 1 / 2) (hsep : ∀ m : ℤ, δ₀ ≤ |(β - α) - m|) :
    Real.sin (π * δ₀) * (a + b) ≤
      ‖(a : ℂ) * cexp (2 * π * I * (α : ℂ)) - (b : ℂ) * cexp (2 * π * I * (β : ℂ))‖ := by
  set θ := β - α
  set k : ℤ := ⌊θ⌋
  set t := θ - (k : ℝ)
  have ht0 : 0 ≤ t := Int.fract_nonneg θ
  have ht1 : t < 1 := Int.fract_lt_one θ
  have ht_lo : δ₀ ≤ t := by
    have h := hsep k
    rwa [abs_of_nonneg ht0] at h
  have ht_hi : t ≤ 1 - δ₀ := by
    have h := hsep (k + 1)
    have heq : θ - ((k + 1 : ℤ) : ℝ) = -(1 - t) := by simp [t]; ring
    rw [heq, abs_neg, abs_of_nonneg (by linarith)] at h
    linarith
  have hsin_pos : 0 < Real.sin (π * δ₀) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_le_one : Real.sin (π * δ₀) ≤ 1 := Real.sin_le_one _
  have hsin_ge : Real.sin (π * δ₀) ≤ |Real.sin (π * θ)| := by
    have hper : Real.sin (π * θ) = (-1 : ℝ) ^ k * Real.sin (π * t) := by
      have heq : π * θ = π * t + (k : ℝ) * π := by simp only [t]; ring
      rw [heq, Real.sin_add_int_mul_pi]
    rw [hper, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hst_nn : 0 ≤ Real.sin (π * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [abs_of_nonneg hst_nn]
    by_cases hhalf : t ≤ 1 / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    · push Not at hhalf
      have heq : Real.sin (π * t) = Real.sin (π * (1 - t)) := by
        rw [← Real.sin_pi_sub]; congr 1; ring
      rw [heq]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  set w : ℂ := (a : ℂ) * cexp (2 * π * I * (α : ℂ)) - (b : ℂ) * cexp (2 * π * I * (β : ℂ))
  have hcexp_eq : ∀ x : ℝ, cexp (2 * π * I * (x : ℂ)) =
      (Real.cos (2 * π * x) : ℂ) + (Real.sin (2 * π * x) : ℂ) * I := fun x => by
    have harg : 2 * π * I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hw_eq : w = (a : ℂ) * ((Real.cos (2 * π * α) : ℂ) + (Real.sin (2 * π * α) : ℂ) * I) -
      (b : ℂ) * ((Real.cos (2 * π * β) : ℂ) + (Real.sin (2 * π * β) : ℂ) * I) := by
    simp only [w, hcexp_eq]
  have hre : w.re = a * Real.cos (2 * π * α) - b * Real.cos (2 * π * β) := by
    rw [hw_eq]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : w.im = a * Real.sin (2 * π * α) - b * Real.sin (2 * π * β) := by
    rw [hw_eq]
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hnormSq : Complex.normSq w = (a - b) ^ 2 + 4 * a * b * Real.sin (π * θ) ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    have hcs1 := Real.sin_sq_add_cos_sq (2 * π * α)
    have hcs2 := Real.sin_sq_add_cos_sq (2 * π * β)
    have hsub := Real.cos_sub (2 * π * β) (2 * π * α)
    have h2 : Real.cos (2 * π * β - 2 * π * α) = 1 - 2 * Real.sin (π * θ) ^ 2 := by
      have heq : 2 * π * β - 2 * π * α = 2 * (π * θ) := by simp only [θ]; ring
      rw [heq, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (π * θ)]
    linear_combination a ^ 2 * hcs1 + b ^ 2 * hcs2 + 2 * a * b * (hsub - h2)
  have hsq : (Real.sin (π * δ₀) * (a + b)) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, hnormSq]
    have hsin_sq : Real.sin (π * δ₀) ^ 2 ≤ Real.sin (π * θ) ^ 2 := by
      have h1 : Real.sin (π * δ₀) ^ 2 ≤ |Real.sin (π * θ)| ^ 2 := by gcongr
      rwa [sq_abs] at h1
    have hab : 0 ≤ 4 * a * b := by positivity
    have hstep1 : (a - b) ^ 2 + 4 * a * b * Real.sin (π * δ₀) ^ 2 ≤
        (a - b) ^ 2 + 4 * a * b * Real.sin (π * θ) ^ 2 := by nlinarith
    have hstep2 : (Real.sin (π * δ₀) * (a + b)) ^ 2 ≤
        (a - b) ^ 2 + 4 * a * b * Real.sin (π * δ₀) ^ 2 := by
      have hdiff : ((a - b) ^ 2 + 4 * a * b * Real.sin (π * δ₀) ^ 2) -
          (Real.sin (π * δ₀) * (a + b)) ^ 2 = (1 - Real.sin (π * δ₀) ^ 2) * (a - b) ^ 2 := by ring
      have h1s : 0 ≤ 1 - Real.sin (π * δ₀) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (a - b)]
    linarith
  nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - Real.sin (π * δ₀) * (a + b)),
    mul_nonneg hsin_pos.le (add_nonneg ha hb)]

private lemma norm_cexp_neg_sub_ge_of_phase_sep {τ z : ℍ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀2 : δ₀ ≤ 1 / 2)
    (hsep : ∀ m : ℤ, δ₀ ≤ |(z.re - τ.re) - m|) :
    Real.sin (π * δ₀) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤
      ‖cexp (-2 * π * I * (τ : ℂ)) - cexp (-2 * π * I * (z : ℂ))‖ := by
  have hdecomp : ∀ u : ℍ, cexp (-2 * π * I * (u : ℂ)) =
      (Real.exp (2 * π * u.im) : ℂ) * cexp (2 * π * I * ((-u.re : ℝ) : ℂ)) := fun u => by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (u : ℂ)]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination -2 * (π : ℂ) * (u.im : ℂ) * hI2
  rw [hdecomp τ, hdecomp z]
  refine norm_sub_cexp_ge_of_phase_sep (Real.exp_pos _).le (Real.exp_pos _).le hδ₀ hδ₀2 fun m => ?_
  have h := hsep (-m)
  have heq : (-z.re - -τ.re) - (m : ℝ) = -((z.re - τ.re) - ((-m : ℤ) : ℝ)) := by push_cast; ring
  rwa [heq, abs_neg]

private lemma norm_cexp_pos_sub_ge_of_phase_sep {τ z : ℍ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀2 : δ₀ ≤ 1 / 2)
    (hsep : ∀ m : ℤ, δ₀ ≤ |(z.re - τ.re) - m|) :
    Real.sin (π * δ₀) * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) ≤
      ‖cexp (2 * π * I * (τ : ℂ)) - cexp (2 * π * I * (z : ℂ))‖ := by
  have hdecomp : ∀ u : ℍ, cexp (2 * π * I * (u : ℂ)) =
      (Real.exp (-2 * π * u.im) : ℂ) * cexp (2 * π * I * ((u.re : ℝ) : ℂ)) := fun u => by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (u : ℂ)]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination 2 * (π : ℂ) * (u.im : ℂ) * hI2
  rw [hdecomp τ, hdecomp z]
  exact norm_sub_cexp_ge_of_phase_sep (Real.exp_pos _).le (Real.exp_pos _).le hδ₀ hδ₀2 hsep

/-- Closed rectangular box `[a, b] × [y₁, y₂]` in `ℍ`. -/
def boxSet (a b y₁ y₂ : ℝ) : Set ℍ :=
  {z : ℍ | a ≤ z.re ∧ z.re ≤ b ∧ y₁ ≤ z.im ∧ z.im ≤ y₂}

lemma isCompact_boxSet {a b y₁ y₂ : ℝ} (hy₁ : 0 < y₁) : IsCompact (boxSet a b y₁ y₂) := by
  have heq : boxSet a b y₁ y₂ = UpperHalfPlane.ofComplex '' (Set.Icc a b ×ℂ Set.Icc y₁ y₂) := by
    ext z; constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(z : ℂ), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, UpperHalfPlane.ofComplex_apply z⟩
    · rintro ⟨w, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      have hw : 0 < w.im := lt_of_lt_of_le hy₁ h3
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      exact ⟨h1, h2, h3, h4⟩
  rw [heq]
  refine (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn ?_
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  exact continuous_subtype_val.congr fun ⟨w, hw⟩ => by
    have hwpos : 0 < w.im := lt_of_lt_of_le hy₁ hw.2.1
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hwpos]

/-- Combined denominator lower bounds `(D1), (D2), (D3)` at a pair `(τ, z)`. -/
def DenomLowerBound (c : ℝ) (τ z : ℍ) : Prop :=
  c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) ≤ ‖jInv τ - jInv z‖ ∧
  c * Real.exp (4 * π * τ.im) ≤
    ‖(K2 τ - K2 (ModularGroup.S • z)) * (K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ ∧
  c * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) ≤
    ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
      (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖

lemma DenomLowerBound.mono {c c' : ℝ} {τ z : ℍ} (h : DenomLowerBound c τ z) (hle : c' ≤ c) :
    DenomLowerBound c' τ z := by
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans h.1
  · exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans h.2.1
  · exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans h.2.2

private lemma continuous_jInv : Continuous jInv := by
  have h : jInv = (jInv ∘ ofComplex) ∘ UpperHalfPlane.coe := by ext z; simp
  rw [h]
  exact differentiableOn_jInv.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    fun z => z.im_pos

private lemma continuous_K2 : Continuous K2 := by
  have h : K2 = (K2 ∘ ofComplex) ∘ UpperHalfPlane.coe := by ext z; simp
  rw [h]
  exact differentiableOn_K2.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    fun z => z.im_pos

private lemma continuous_S_smul : Continuous (fun z : ℍ => ModularGroup.S • z) :=
  continuous_const_smul (ModularGroup.S : GL (Fin 2) ℝ)

private lemma continuous_ST_smul : Continuous (fun z : ℍ => ModularGroup.S • ((1 : ℝ) +ᵥ z)) := by
  have h : (fun z : ℍ => ModularGroup.S • ((1 : ℝ) +ᵥ z)) =
      fun z : ℍ => (ModularGroup.S * ModularGroup.T) • z := by
    ext z; rw [mul_smul, UpperHalfPlane.modular_T_smul]
  rw [h]
  exact continuous_const_smul ((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) : GL (Fin 2) ℝ)

private lemma denom_ne_zero_of_orbit_disjoint {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    jInv τ - jInv z ≠ 0 ∧
    (K2 τ - K2 (ModularGroup.S • z)) * (K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))) ≠ 0 ∧
    (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
      (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))) ≠ 0 := by
  have hne_K : ∀ (g₁ g₂ : SL(2, ℤ)), K2 (g₁ • τ) - K2 (g₂ • z) ≠ 0 := fun g₁ g₂ h0 => by
    obtain ⟨γ, hγ⟩ := K2_eq_imp_orbit (sub_eq_zero.mp h0)
    have hz : z = (g₂⁻¹ * γ⁻¹ * g₁) • τ := by
      calc z = g₂⁻¹ • (g₂ • z) := by rw [inv_smul_smul]
        _ = g₂⁻¹ • (γ⁻¹ • (g₁ • τ)) := by rw [hγ, inv_smul_smul γ (g₂ • z)]
        _ = (g₂⁻¹ * γ⁻¹ * g₁) • τ := by rw [smul_smul, smul_smul]
    exact hdisj _ hz
  have hT : ∀ u : ℍ, (1 : ℝ) +ᵥ u = ModularGroup.T • u := fun u => by
    apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_T_smul]
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := (jInv_eq_iff z τ).mp (sub_eq_zero.mp h0).symm
    exact hdisj γ hγ
  · rw [hT z, ← mul_smul]
    exact mul_ne_zero (by simpa using hne_K 1 ModularGroup.S)
      (by simpa using hne_K 1 (ModularGroup.S * ModularGroup.T))
  · rw [hT z, ← mul_smul]
    exact mul_ne_zero (hne_K ModularGroup.S ModularGroup.S)
      (hne_K ModularGroup.S (ModularGroup.S * ModularGroup.T))

private lemma exists_min_pos_of_compact_prod {K₁ K₂ : Set ℍ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) {f : ℍ × ℍ → ℂ} (hf : Continuous f)
    (hne : ∀ τ ∈ K₁, ∀ z ∈ K₂, f (τ, z) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ K₁, ∀ z ∈ K₂, δ ≤ ‖f (τ, z)‖ := by
  by_cases hemp : (K₁ ×ˢ K₂).Nonempty
  · obtain ⟨p, hp, hmin⟩ := (hK₁.prod hK₂).exists_isMinOn hemp hf.norm.continuousOn
    refine ⟨‖f p‖, norm_pos_iff.mpr (hne p.1 hp.1 p.2 hp.2), fun τ hτ z hz => ?_⟩
    exact isMinOn_iff.mp hmin (τ, z) ⟨hτ, hz⟩
  · exact ⟨1, one_pos, fun τ hτ z hz => (hemp ⟨(τ, z), hτ, hz⟩).elim⟩

private lemma continuous_denom1 : Continuous (fun p : ℍ × ℍ => jInv p.1 - jInv p.2) :=
  (continuous_jInv.comp continuous_fst).sub (continuous_jInv.comp continuous_snd)

private lemma continuous_denom2 :
    Continuous (fun p : ℍ × ℍ =>
      (K2 p.1 - K2 (ModularGroup.S • p.2)) *
        (K2 p.1 - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ p.2)))) :=
  ((continuous_K2.comp continuous_fst).sub
      (continuous_K2.comp (continuous_S_smul.comp continuous_snd))).mul
    ((continuous_K2.comp continuous_fst).sub
      (continuous_K2.comp (continuous_ST_smul.comp continuous_snd)))

private lemma continuous_denom3 :
    Continuous (fun p : ℍ × ℍ =>
      (K2 (ModularGroup.S • p.1) - K2 (ModularGroup.S • p.2)) *
        (K2 (ModularGroup.S • p.1) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ p.2)))) :=
  ((continuous_K2.comp (continuous_S_smul.comp continuous_fst)).sub
      (continuous_K2.comp (continuous_S_smul.comp continuous_snd))).mul
    ((continuous_K2.comp (continuous_S_smul.comp continuous_fst)).sub
      (continuous_K2.comp (continuous_ST_smul.comp continuous_snd)))

private lemma exists_denom_bounds_compact_box {K₁ K₂ : Set ℍ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hdisj : ∀ τ ∈ K₁, ∀ z ∈ K₂, ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ K₁, ∀ z ∈ K₂, DenomLowerBound c τ z := by
  obtain ⟨δ₁, hδ₁, h1_min⟩ := exists_min_pos_of_compact_prod hK₁ hK₂ continuous_denom1
    fun τ hτ z hz => (denom_ne_zero_of_orbit_disjoint (hdisj τ hτ z hz)).1
  obtain ⟨δ₂, hδ₂, h2_min⟩ := exists_min_pos_of_compact_prod hK₁ hK₂ continuous_denom2
    fun τ hτ z hz => (denom_ne_zero_of_orbit_disjoint (hdisj τ hτ z hz)).2.1
  obtain ⟨δ₃, hδ₃, h3_min⟩ := exists_min_pos_of_compact_prod hK₁ hK₂ continuous_denom3
    fun τ hτ z hz => (denom_ne_zero_of_orbit_disjoint (hdisj τ hτ z hz)).2.2
  obtain ⟨M₁, hM₁⟩ := hK₁.exists_bound_of_continuousOn UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK₂.exists_bound_of_continuousOn UpperHalfPlane.continuous_im.continuousOn
  let M : ℝ := max (max M₁ M₂) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  let δ : ℝ := min (min δ₁ δ₂) δ₃
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  refine ⟨δ / (2 * Real.exp (4 * π * M)), by positivity, fun τ hτ z hz => ?_⟩
  have hτM : τ.im ≤ M := by
    have := hM₁ τ hτ; rw [Real.norm_of_nonneg τ.im_pos.le] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hzM : z.im ≤ M := by
    have := hM₂ z hz; rw [Real.norm_of_nonneg z.im_pos.le] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  have he1 : Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im) ≤ 2 * Real.exp (4 * π * M) := by
    have ha : Real.exp (2 * π * τ.im) ≤ Real.exp (4 * π * M) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, τ.im_pos])
    have hb : Real.exp (2 * π * z.im) ≤ Real.exp (4 * π * M) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, z.im_pos])
    linarith
  have he2 : Real.exp (4 * π * τ.im) ≤ 2 * Real.exp (4 * π * M) := by
    have ha : Real.exp (4 * π * τ.im) ≤ Real.exp (4 * π * M) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith [Real.exp_pos (4 * π * M)]
  have he3 : Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im) ≤
      2 * Real.exp (4 * π * M) := by
    have ha : Real.exp (-2 * π * τ.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, τ.im_pos])
    have hb : Real.exp (-2 * π * z.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, z.im_pos])
    have hc : (1 : ℝ) ≤ Real.exp (4 * π * M) := Real.one_le_exp (by positivity)
    linarith
  have hdiv : ∀ x : ℝ, x ≤ 2 * Real.exp (4 * π * M) →
      δ / (2 * Real.exp (4 * π * M)) * x ≤ δ := fun x hx => by
    calc δ / (2 * Real.exp (4 * π * M)) * x
        ≤ δ / (2 * Real.exp (4 * π * M)) * (2 * Real.exp (4 * π * M)) := by gcongr
      _ = δ := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · exact (hdiv _ he1).trans (((min_le_left _ _).trans (min_le_left _ _)).trans (h1_min τ hτ z hz))
  · exact (hdiv _ he2).trans (((min_le_left _ _).trans (min_le_right _ _)).trans (h2_min τ hτ z hz))
  · exact (hdiv _ he3).trans ((min_le_right _ _).trans (h3_min τ hτ z hz))

private lemma exists_denom_bounds_high_tau_compact_z {K_z : Set ℍ} (hK : IsCompact K_z)
    (hK_im : ∀ z ∈ K_z, 1 / 2 ≤ z.im) :
    ∃ (Y₁ c : ℝ), 1 / 2 ≤ Y₁ ∧ 0 < c ∧ ∀ τ : ℍ, Y₁ ≤ τ.im → ∀ z ∈ K_z, DenomLowerBound c τ z := by
  by_cases hemp : K_z.Nonempty
  · obtain ⟨Mz, hMz⟩ := hK.exists_bound_of_continuousOn continuous_jInv.continuousOn
    obtain ⟨M_im, hM_im⟩ :=
      hK.exists_bound_of_continuousOn UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨z₀, hz₀, hmin_z⟩ := hK.exists_isMinOn hemp
      ((continuous_K2.comp continuous_S_smul).norm.min
        (continuous_K2.comp continuous_ST_smul).norm).continuousOn
    have hδz_pos : 0 < min ‖K2 (ModularGroup.S • z₀)‖
        ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z₀))‖ :=
      lt_min (norm_pos_iff.mpr (K2_ne_zero _)) (norm_pos_iff.mpr (K2_ne_zero _))
    set δz := min ‖K2 (ModularGroup.S • z₀)‖ ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z₀))‖
    set Mz' := max Mz 1
    set M_im' := max M_im (1 / 2)
    have hMz'_pos : 0 < Mz' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set Y₁ := max (max (max (M_im' + 1)
      ((Real.log ((2 : ℝ) ^ 76) / π) + 1))
      ((Real.log (4 * Mz' + (2 : ℝ) ^ 62) / (2 * π)) + 1))
      ((Real.log ((2 : ℝ) ^ 37 / δz) / π) + 1)
    have hY₁_half : 1 / 2 ≤ Y₁ := by
      have : 1 / 2 ≤ M_im' + 1 := by linarith [le_max_right M_im (1 / 2 : ℝ)]
      exact this.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    refine ⟨Y₁, min (1 / 8) (min (1 / (2 : ℝ) ^ 50) (δz ^ 2 / 8)), hY₁_half,
      lt_min (by norm_num) (lt_min (by positivity) (by positivity)), fun τ hτ z hz => ?_⟩
    have hτ_half : 1 / 2 ≤ τ.im := hY₁_half.trans hτ
    have hz_half : 1 / 2 ≤ z.im := hK_im z hz
    have hz_im : z.im ≤ M_im' := by
      have := hM_im z hz; rw [Real.norm_of_nonneg z.im_pos.le] at this
      exact this.trans (le_max_left _ _)
    have hτ_gt_z : M_im' + 1 ≤ τ.im :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hτ
    have hτ_j : (2 : ℝ) ^ 76 ≤ Real.exp (π * τ.im) := by
      have h1 : Real.log ((2 : ℝ) ^ 76) / π < τ.im := by
        have := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hτ
        linarith
      have h2 : Real.log ((2 : ℝ) ^ 76) < π * τ.im := by
        rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at h1
      exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
    have hτ_2 : 4 * Mz' + (2 : ℝ) ^ 62 ≤ Real.exp (2 * π * τ.im) := by
      have h1 : Real.log (4 * Mz' + (2 : ℝ) ^ 62) / (2 * π) < τ.im := by
        have := ((le_max_right _ _).trans (le_max_left _ _)).trans hτ
        linarith
      have h2 : Real.log (4 * Mz' + (2 : ℝ) ^ 62) < 2 * π * τ.im := by
        rw [div_lt_iff₀ (by positivity)] at h1; linarith
      exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
    have hτ_3 : (2 : ℝ) ^ 37 / δz ≤ Real.exp (π * τ.im) := by
      have h1 : Real.log ((2 : ℝ) ^ 37 / δz) / π < τ.im := by
        have := (le_max_right _ _).trans hτ
        linarith
      have h2 : Real.log ((2 : ℝ) ^ 37 / δz) < π * τ.im := by
        rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at h1
      exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
    refine DenomLowerBound.mono (c := min (1 / 8) (min (1 / (2 : ℝ) ^ 50) (δz ^ 2 / 8))) ?_ le_rfl
    refine ⟨?_, ?_, ?_⟩
    · -- (D1): `‖jInv τ‖ ≥ (1/2) e^{2π τ.im}`, `‖jInv z‖ ≤ Mz'`
      have hj_err := norm_jInv_sub_exp_le_of_half_le hτ_half
      have htri := norm_sub_norm_le (cexp (-2 * π * I * (τ : ℂ))) (jInv τ)
      rw [norm_sub_rev, norm_cexp_neg_two_pi_I_mul] at htri
      have hexp2 : Real.exp (2 * π * τ.im) = Real.exp (π * τ.im) * Real.exp (π * τ.im) := by
        rw [← Real.exp_add]; congr 1; ring
      have hjτ_ge : (1 / 2 : ℝ) * Real.exp (2 * π * τ.im) ≤ ‖jInv τ‖ := by
        have hpos : 0 < Real.exp (π * τ.im) := Real.exp_pos _
        rw [hexp2] at htri ⊢; nlinarith
      have hjz_le : ‖jInv z‖ ≤ Mz' := (hMz z hz).trans (le_max_left _ _)
      have htri2 := norm_sub_norm_le (jInv τ) (jInv z)
      have hez_le : Real.exp (2 * π * z.im) ≤ Real.exp (2 * π * τ.im) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hc : min (1 / 8 : ℝ) (min (1 / (2 : ℝ) ^ 50) (δz ^ 2 / 8)) ≤ 1 / 8 := min_le_left _ _
      have hpos : 0 ≤ Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im) := by positivity
      calc min (1 / 8 : ℝ) (min (1 / (2 : ℝ) ^ 50) (δz ^ 2 / 8)) *
              (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))
          ≤ (1 / 8 : ℝ) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) := by gcongr
        _ ≤ (1 / 4 : ℝ) * Real.exp (2 * π * τ.im) := by linarith
        _ ≤ ‖jInv τ - jInv z‖ := by linarith
    · -- (D2): `‖K2 τ‖ ≥ 2^{-24} e^{2π τ.im}`, `‖K2(S•z)‖, ‖K2(S•(1+ᵥz))‖ ≤ 2^{36}`
      have hKτ := (norm_K2_bounds_of_half_le hτ_half).1
      obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz_half
      have he1 : Real.exp (-π * z.im) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      have hfac1 : (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤
          ‖K2 τ - K2 (ModularGroup.S • z)‖ := by
        have htri := norm_sub_norm_le (K2 τ) (K2 (ModularGroup.S • z))
        nlinarith
      have hfac2 : (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤
          ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by
        have htri := norm_sub_norm_le (K2 τ) (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
        nlinarith
      rw [norm_mul]
      have hexp4 : Real.exp (4 * π * τ.im) = Real.exp (2 * π * τ.im) * Real.exp (2 * π * τ.im) := by
        rw [← Real.exp_add]; congr 1; ring
      have hc : min (1 / 8 : ℝ) (min (1 / (2 : ℝ) ^ 50) (δz ^ 2 / 8)) ≤ 1 / (2 : ℝ) ^ 50 :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc min (1 / 8 : ℝ) (min (1 / (2 : ℝ) ^ 50) (δz ^ 2 / 8)) * Real.exp (4 * π * τ.im)
          ≤ (1 / (2 : ℝ) ^ 50) * Real.exp (4 * π * τ.im) := by gcongr
        _ = ((1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im)) *
              ((1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im)) := by rw [hexp4]; ring
        _ ≤ ‖K2 τ - K2 (ModularGroup.S • z)‖ *
              ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by gcongr
    · -- (D3): `‖K2(S•τ)‖ ≤ δz / 2`, `‖K2(S•z)‖, ‖K2(S•(1+ᵥz))‖ ≥ δz`
      have hKτS := (norm_K2_S_bounds_of_half_le hτ_half).2.1
      have hKτS_le : ‖K2 (ModularGroup.S • τ)‖ ≤ δz / 2 := by
        have hinv : Real.exp (-π * τ.im) ≤ δz / (2 : ℝ) ^ 37 := by
          rw [show -π * τ.im = -(π * τ.im) by ring, Real.exp_neg,
            inv_le_comm₀ (Real.exp_pos _) (by positivity)]
          simpa [inv_div] using hτ_3
        calc ‖K2 (ModularGroup.S • τ)‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * τ.im) := hKτS
          _ ≤ (2 : ℝ) ^ 36 * (δz / (2 : ℝ) ^ 37) := by gcongr
          _ = δz / 2 := by ring
      have hmin_ge := hmin_z hz
      have hz1 : δz ≤ ‖K2 (ModularGroup.S • z)‖ := hmin_ge.trans (min_le_left _ _)
      have hz2 : δz ≤ ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := hmin_ge.trans (min_le_right _ _)
      have hd1 : δz / 2 ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)‖ := by
        have htri := norm_sub_norm_le (K2 (ModularGroup.S • z)) (K2 (ModularGroup.S • τ))
        rw [norm_sub_rev] at htri; linarith
      have hd2 : δz / 2 ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by
        have htri := norm_sub_norm_le (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
          (K2 (ModularGroup.S • τ))
        rw [norm_sub_rev] at htri; linarith
      rw [norm_mul]
      have hsum_le : Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im) ≤ 2 := by
        have ha : Real.exp (-2 * π * τ.im) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, τ.im_pos])
        have hb : Real.exp (-2 * π * z.im) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, z.im_pos])
        linarith
      have hc : min (1 / 8 : ℝ) (min (1 / (2 : ℝ) ^ 50) (δz ^ 2 / 8)) ≤ δz ^ 2 / 8 :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc min (1 / 8 : ℝ) (min (1 / (2 : ℝ) ^ 50) (δz ^ 2 / 8)) *
              (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im))
          ≤ (δz ^ 2 / 8) * 2 := by gcongr
        _ = (δz / 2) * (δz / 2) := by ring
        _ ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)‖ *
              ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by gcongr
  · refine ⟨1, 1, by norm_num, one_pos, fun _ _ z hz => (hemp ⟨z, hz⟩).elim⟩

private lemma exists_denom_bounds_compact_tau_high_z {K_τ : Set ℍ} (hK : IsCompact K_τ)
    (hK_im : ∀ τ ∈ K_τ, 1 / 2 ≤ τ.im) :
    ∃ (Y₂ c : ℝ), 1 / 2 ≤ Y₂ ∧ 0 < c ∧ ∀ τ ∈ K_τ, ∀ z : ℍ, Y₂ ≤ z.im → DenomLowerBound c τ z := by
  by_cases hemp : K_τ.Nonempty
  · obtain ⟨Mτ, hMτ⟩ := hK.exists_bound_of_continuousOn continuous_jInv.continuousOn
    obtain ⟨M_im, hM_im⟩ :=
      hK.exists_bound_of_continuousOn UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨τ₀, hτ₀, hmin_τ⟩ := hK.exists_isMinOn hemp
      (continuous_K2.norm.min (continuous_K2.comp continuous_S_smul).norm).continuousOn
    set δτ := min ‖K2 τ₀‖ ‖K2 (ModularGroup.S • τ₀)‖
    have hδτ_pos : 0 < δτ := lt_min (norm_pos_iff.mpr (K2_ne_zero _))
      (norm_pos_iff.mpr (K2_ne_zero _))
    set Mτ' := max Mτ 1
    set M_im' := max M_im (1 / 2)
    have hMτ'_pos : 0 < Mτ' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set Y₂ := max (max (max (M_im' + 1)
      ((Real.log ((2 : ℝ) ^ 76) / π) + 1))
      ((Real.log (4 * Mτ') / (2 * π)) + 1))
      ((Real.log ((2 : ℝ) ^ 37 / δτ) / π) + 1)
    have hY₂_half : 1 / 2 ≤ Y₂ := by
      have : 1 / 2 ≤ M_im' + 1 := by linarith [le_max_right M_im (1 / 2 : ℝ)]
      exact this.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    set c₀ := min (1 / 8) (min (δτ ^ 2 / (4 * Real.exp (4 * π * M_im'))) (δτ ^ 2 / 8))
    refine ⟨Y₂, c₀, hY₂_half,
      lt_min (by norm_num) (lt_min (by positivity) (by positivity)), fun τ hτ z hz => ?_⟩
    have hz_half : 1 / 2 ≤ z.im := hY₂_half.trans hz
    have hτ_half : 1 / 2 ≤ τ.im := hK_im τ hτ
    have hτ_im : τ.im ≤ M_im' := by
      have := hM_im τ hτ; rw [Real.norm_of_nonneg τ.im_pos.le] at this
      exact this.trans (le_max_left _ _)
    have hz_gt_τ : M_im' + 1 ≤ z.im :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hz
    have hz_j : (2 : ℝ) ^ 76 ≤ Real.exp (π * z.im) := by
      have h1 : Real.log ((2 : ℝ) ^ 76) / π < z.im := by
        have := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hz
        linarith
      have h2 : Real.log ((2 : ℝ) ^ 76) < π * z.im := by
        rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at h1
      exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
    have hz_2 : 4 * Mτ' ≤ Real.exp (2 * π * z.im) := by
      have h1 : Real.log (4 * Mτ') / (2 * π) < z.im := by
        have := ((le_max_right _ _).trans (le_max_left _ _)).trans hz
        linarith
      have h2 : Real.log (4 * Mτ') < 2 * π * z.im := by
        rw [div_lt_iff₀ (by positivity)] at h1; linarith
      exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
    have hz_3 : (2 : ℝ) ^ 37 / δτ ≤ Real.exp (π * z.im) := by
      have h1 : Real.log ((2 : ℝ) ^ 37 / δτ) / π < z.im := by
        have := (le_max_right _ _).trans hz
        linarith
      have h2 : Real.log ((2 : ℝ) ^ 37 / δτ) < π * z.im := by
        rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at h1
      exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
    obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz_half
    have hinv_z : Real.exp (-π * z.im) ≤ δτ / (2 : ℝ) ^ 37 := by
      rw [show -π * z.im = -(π * z.im) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      simpa [inv_div] using hz_3
    have hKS1_le : ‖K2 (ModularGroup.S • z)‖ ≤ δτ / 2 := by
      calc ‖K2 (ModularGroup.S • z)‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := hKS1
        _ ≤ (2 : ℝ) ^ 36 * (δτ / (2 : ℝ) ^ 37) := by gcongr
        _ = δτ / 2 := by ring
    have hKS2_le : ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤ δτ / 2 := by
      calc ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := hKS2
        _ ≤ (2 : ℝ) ^ 36 * (δτ / (2 : ℝ) ^ 37) := by gcongr
        _ = δτ / 2 := by ring
    have hτ_K : δτ ≤ ‖K2 τ‖ := (hmin_τ hτ).trans (min_le_left _ _)
    have hτ_KS : δτ ≤ ‖K2 (ModularGroup.S • τ)‖ := (hmin_τ hτ).trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · have hj_err := norm_jInv_sub_exp_le_of_half_le hz_half
      have htri := norm_sub_norm_le (cexp (-2 * π * I * (z : ℂ))) (jInv z)
      rw [norm_sub_rev, norm_cexp_neg_two_pi_I_mul] at htri
      have hexp2 : Real.exp (2 * π * z.im) = Real.exp (π * z.im) * Real.exp (π * z.im) := by
        rw [← Real.exp_add]; congr 1; ring
      have hjz_ge : (1 / 2 : ℝ) * Real.exp (2 * π * z.im) ≤ ‖jInv z‖ := by
        have hpos : 0 < Real.exp (π * z.im) := Real.exp_pos _
        rw [hexp2] at htri ⊢; nlinarith
      have hjτ_le : ‖jInv τ‖ ≤ Mτ' := (hMτ τ hτ).trans (le_max_left _ _)
      have htri2 := norm_sub_norm_le (jInv z) (jInv τ)
      rw [norm_sub_rev] at htri2
      have heτ_le : Real.exp (2 * π * τ.im) ≤ Real.exp (2 * π * z.im) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hc : c₀ ≤ 1 / 8 := min_le_left _ _
      calc c₀ * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))
          ≤ (1 / 8 : ℝ) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) := by gcongr
        _ ≤ (1 / 4 : ℝ) * Real.exp (2 * π * z.im) := by linarith
        _ ≤ ‖jInv τ - jInv z‖ := by linarith
    · have hd1 : δτ / 2 ≤ ‖K2 τ - K2 (ModularGroup.S • z)‖ := by
        have htri := norm_sub_norm_le (K2 τ) (K2 (ModularGroup.S • z)); linarith
      have hd2 : δτ / 2 ≤ ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by
        have htri := norm_sub_norm_le (K2 τ) (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))); linarith
      rw [norm_mul]
      have he4 : Real.exp (4 * π * τ.im) ≤ Real.exp (4 * π * M_im') :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hc : c₀ ≤ δτ ^ 2 / (4 * Real.exp (4 * π * M_im')) :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc c₀ * Real.exp (4 * π * τ.im)
          ≤ (δτ ^ 2 / (4 * Real.exp (4 * π * M_im'))) * Real.exp (4 * π * M_im') := by gcongr
        _ = (δτ / 2) * (δτ / 2) := by field_simp; ring
        _ ≤ ‖K2 τ - K2 (ModularGroup.S • z)‖ *
              ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by gcongr
    · have hd1 : δτ / 2 ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)‖ := by
        have htri := norm_sub_norm_le (K2 (ModularGroup.S • τ)) (K2 (ModularGroup.S • z)); linarith
      have hd2 : δτ / 2 ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by
        have htri := norm_sub_norm_le (K2 (ModularGroup.S • τ))
          (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
        linarith
      rw [norm_mul]
      have hsum_le : Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im) ≤ 2 := by
        have ha : Real.exp (-2 * π * τ.im) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, τ.im_pos])
        have hb : Real.exp (-2 * π * z.im) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, z.im_pos])
        linarith
      have hc : c₀ ≤ δτ ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
      calc c₀ * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im))
          ≤ (δτ ^ 2 / 8) * 2 := by gcongr
        _ = (δτ / 2) * (δτ / 2) := by ring
        _ ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)‖ *
              ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by gcongr
  · refine ⟨1, 1, by norm_num, one_pos, fun τ hτ => (hemp ⟨τ, hτ⟩).elim⟩

private lemma both_high_D3 {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀2 : δ₀ ≤ 1 / 2) {τ z : ℍ}
    (hτ_half : 1 / 2 ≤ τ.im) (hz_half : 1 / 2 ≤ z.im)
    (hτ_exp : (2 : ℝ) ^ 97 / Real.sin (π * δ₀) ≤ Real.exp (π * τ.im))
    (hz_exp : (2 : ℝ) ^ 97 / Real.sin (π * δ₀) ≤ Real.exp (π * z.im))
    (hsep : ∀ m : ℤ, δ₀ ≤ |(z.re - τ.re) - m|) :
    min (Real.sin (π * δ₀) / 2) (1 / (2 : ℝ) ^ 50) *
      (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) ≤
      ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
        (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ := by
  set s := Real.sin (π * δ₀)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs_le1 : s ≤ 1 := Real.sin_le_one _
  set u : ℂ := 4096 * cexp (π * I * (τ : ℂ))
  set v : ℂ := 4096 * cexp (π * I * (z : ℂ))
  set e₁ : ℂ := (K2 (ModularGroup.S • τ) - u) - (K2 (ModularGroup.S • z) - v)
  set e₂ : ℂ := (K2 (ModularGroup.S • τ) - u) - (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) - (-v))
  have hprod : (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
      (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))) =
      (u ^ 2 - v ^ 2) + ((u - v) * e₂ + (u + v) * e₁ + e₁ * e₂) := by
    simp only [e₁, e₂]; ring
  have huv_sq : u ^ 2 - v ^ 2 =
      (4096 ^ 2 : ℂ) * (cexp (2 * π * I * (τ : ℂ)) - cexp (2 * π * I * (z : ℂ))) := by
    simp only [u, v, mul_pow, ← Complex.exp_nat_mul]
    have h1 : (2 : ℕ) * (π * I * (τ : ℂ)) = 2 * π * I * (τ : ℂ) := by push_cast; ring
    have h2 : (2 : ℕ) * (π * I * (z : ℂ)) = 2 * π * I * (z : ℂ) := by push_cast; ring
    rw [h1, h2]; ring
  have hmain : (4096 : ℝ) ^ 2 * s * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) ≤
      ‖u ^ 2 - v ^ 2‖ := by
    rw [huv_sq, norm_mul, norm_pow, Complex.norm_ofNat]
    have h := norm_cexp_pos_sub_ge_of_phase_sep hδ₀ hδ₀2 hsep
    nlinarith only [h]
  set M := max (Real.exp (-π * τ.im)) (Real.exp (-π * z.im))
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hM_sq : M ^ 2 ≤ Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im) := by
    have hτs : Real.exp (-π * τ.im) ^ 2 = Real.exp (-2 * π * τ.im) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hzs : Real.exp (-π * z.im) ^ 2 = Real.exp (-2 * π * z.im) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rcases le_total (Real.exp (-π * τ.im)) (Real.exp (-π * z.im)) with hle | hle
    · simp only [M]; rw [max_eq_right hle, hzs]; linarith only [Real.exp_pos (-2 * π * τ.im)]
    · simp only [M]; rw [max_eq_left hle, hτs]; linarith only [Real.exp_pos (-2 * π * z.im)]
  have hM_le : M ≤ s / (2 : ℝ) ^ 97 := by
    refine max_le ?_ ?_
    · rw [show -π * τ.im = -(π * τ.im) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      simpa [inv_div] using hτ_exp
    · rw [show -π * z.im = -(π * z.im) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      simpa [inv_div] using hz_exp
  have hM_le1 : M ≤ 1 := hM_le.trans (by
    have : s / (2 : ℝ) ^ 97 ≤ 1 / (2 : ℝ) ^ 97 := by gcongr
    linarith only [this, show (1 / (2 : ℝ) ^ 97) ≤ 1 by norm_num])
  have hu_le : ‖u‖ ≤ 4096 * M := by
    simp only [u, norm_mul, Complex.norm_ofNat, norm_cexp_pi_I_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hv_le : ‖v‖ ≤ 4096 * M := by
    simp only [v, norm_mul, Complex.norm_ofNat, norm_cexp_pi_I_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hτ_err := (norm_K2_S_sub_exp_le_of_half_le hτ_half).1
  obtain ⟨hz_err1, hz_err2⟩ := norm_K2_S_sub_exp_le_of_half_le hz_half
  have hτ2_le : Real.exp (-2 * π * τ.im) ≤ M ^ 2 := by
    have : Real.exp (-2 * π * τ.im) = Real.exp (-π * τ.im) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left _ _) 2
  have hz2_le : Real.exp (-2 * π * z.im) ≤ M ^ 2 := by
    have : Real.exp (-2 * π * z.im) = Real.exp (-π * z.im) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) 2
  have hpow47 : (2 : ℝ) ^ 46 + (2 : ℝ) ^ 46 = (2 : ℝ) ^ 47 := by norm_num
  have h1_46 : (2 : ℝ) ^ 46 * Real.exp (-2 * π * τ.im) + (2 : ℝ) ^ 46 * Real.exp (-2 * π * z.im) ≤
      (2 : ℝ) ^ 47 * M ^ 2 := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 46 := by positivity
    nlinarith only [hτ2_le, hz2_le, hpow47, hpos]
  have he1_le : ‖e₁‖ ≤ (2 : ℝ) ^ 47 * M ^ 2 := by
    have htri := norm_sub_le (K2 (ModularGroup.S • τ) - u) (K2 (ModularGroup.S • z) - v)
    linarith only [htri, hτ_err, hz_err1, h1_46]
  have he2_le : ‖e₂‖ ≤ (2 : ℝ) ^ 47 * M ^ 2 := by
    have htri := norm_sub_le (K2 (ModularGroup.S • τ) - u)
      (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) - (-v))
    have hz2' : ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) - (-v)‖ ≤
        (2 : ℝ) ^ 46 * Real.exp (-2 * π * z.im) := by
      simpa [v, neg_mul] using hz_err2
    linarith only [htri, hτ_err, hz2', h1_46]
  have hpow96 :
      8192 * (2 : ℝ) ^ 47 + 8192 * (2 : ℝ) ^ 47 + (2 : ℝ) ^ 47 * (2 : ℝ) ^ 47 ≤ (2 : ℝ) ^ 96 := by
    norm_num
  have herr_le : ‖(u - v) * e₂ + (u + v) * e₁ + e₁ * e₂‖ ≤
      (2 : ℝ) ^ 96 * M * M ^ 2 := by
    have ht1 := norm_add_le ((u - v) * e₂ + (u + v) * e₁) (e₁ * e₂)
    have ht2 := norm_add_le ((u - v) * e₂) ((u + v) * e₁)
    rw [norm_mul] at ht1; rw [norm_mul, norm_mul] at ht2
    have hsub_le : ‖u - v‖ ≤ 8192 * M := by linarith only [norm_sub_le u v, hu_le, hv_le]
    have hadd_le : ‖u + v‖ ≤ 8192 * M := by linarith only [norm_add_le u v, hu_le, hv_le]
    have hm1 : ‖u - v‖ * ‖e₂‖ ≤ (8192 * M) * ((2 : ℝ) ^ 47 * M ^ 2) := by gcongr
    have hm2 : ‖u + v‖ * ‖e₁‖ ≤ (8192 * M) * ((2 : ℝ) ^ 47 * M ^ 2) := by gcongr
    have hm3 : ‖e₁‖ * ‖e₂‖ ≤ ((2 : ℝ) ^ 47 * M ^ 2) * ((2 : ℝ) ^ 47 * M ^ 2) := by gcongr
    have hM4 : M ^ 2 * M ^ 2 ≤ M * M ^ 2 := by nlinarith only [hM_pos, hM_le1, sq_nonneg M]
    have hpow47_sq : (0 : ℝ) ≤ (2 : ℝ) ^ 47 * (2 : ℝ) ^ 47 := by positivity
    have hm3' : ((2 : ℝ) ^ 47 * M ^ 2) * ((2 : ℝ) ^ 47 * M ^ 2) ≤
        ((2 : ℝ) ^ 47 * (2 : ℝ) ^ 47) * (M * M ^ 2) := by nlinarith only [hM4, hpow47_sq]
    have hsum : (8192 * M) * ((2 : ℝ) ^ 47 * M ^ 2) + (8192 * M) * ((2 : ℝ) ^ 47 * M ^ 2) +
        ((2 : ℝ) ^ 47 * (2 : ℝ) ^ 47) * (M * M ^ 2) =
        (8192 * (2 : ℝ) ^ 47 + 8192 * (2 : ℝ) ^ 47 + (2 : ℝ) ^ 47 * (2 : ℝ) ^ 47) *
          (M * M ^ 2) := by ring
    have hM3 : 0 ≤ M * M ^ 2 := by positivity
    calc ‖(u - v) * e₂ + (u + v) * e₁ + e₁ * e₂‖
        ≤ (8192 * M) * ((2 : ℝ) ^ 47 * M ^ 2) + (8192 * M) * ((2 : ℝ) ^ 47 * M ^ 2) +
            ((2 : ℝ) ^ 47 * (2 : ℝ) ^ 47) * (M * M ^ 2) := by
          linarith only [ht1, ht2, hm1, hm2, hm3, hm3']
      _ = (8192 * (2 : ℝ) ^ 47 + 8192 * (2 : ℝ) ^ 47 + (2 : ℝ) ^ 47 * (2 : ℝ) ^ 47) *
            (M * M ^ 2) := hsum
      _ ≤ (2 : ℝ) ^ 96 * (M * M ^ 2) := by gcongr
      _ = (2 : ℝ) ^ 96 * M * M ^ 2 := by ring
  have herr_half : ‖(u - v) * e₂ + (u + v) * e₁ + e₁ * e₂‖ ≤
      (s / 2) * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) := by
    have hdiv97 : (2 : ℝ) ^ 96 / (2 : ℝ) ^ 97 = 1 / 2 := by norm_num
    calc ‖(u - v) * e₂ + (u + v) * e₁ + e₁ * e₂‖
        ≤ (2 : ℝ) ^ 96 * M * M ^ 2 := herr_le
      _ ≤ (2 : ℝ) ^ 96 * (s / (2 : ℝ) ^ 97) *
            (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) := by gcongr
      _ = ((2 : ℝ) ^ 96 / (2 : ℝ) ^ 97) * s *
            (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) := by ring
      _ = (s / 2) * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) := by rw [hdiv97]; ring
  rw [hprod]
  have htri := norm_sub_norm_le (u ^ 2 - v ^ 2) (-((u - v) * e₂ + (u + v) * e₁ + e₁ * e₂))
  rw [sub_neg_eq_add, norm_neg] at htri
  have hc : min (s / 2) (1 / (2 : ℝ) ^ 50) ≤ s / 2 := min_le_left _ _
  have hpos : 0 ≤ Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im) := by positivity
  have hbig : s * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) ≤
      (4096 : ℝ) ^ 2 * s * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) := by
    have h1 : (1 : ℝ) ≤ (4096 : ℝ) ^ 2 := by norm_num
    nlinarith only [h1, hs, hpos]
  calc min (s / 2) (1 / (2 : ℝ) ^ 50) * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im))
      ≤ (s / 2) * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) := by gcongr
    _ ≤ ‖u ^ 2 - v ^ 2 + ((u - v) * e₂ + (u + v) * e₁ + e₁ * e₂)‖ := by
        linarith only [htri, hmain, herr_half, hbig]

private lemma exists_denom_bounds_both_high {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀2 : δ₀ ≤ 1 / 2) :
    ∃ (Y₀ c : ℝ), 1 / 2 ≤ Y₀ ∧ 0 < c ∧ ∀ τ z : ℍ, Y₀ ≤ τ.im → Y₀ ≤ z.im →
      (∀ m : ℤ, δ₀ ≤ |(z.re - τ.re) - m|) → DenomLowerBound c τ z := by
  set s := Real.sin (π * δ₀)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  set Y₀ := max (max (1 / 2 : ℝ) ((Real.log ((2 : ℝ) ^ 97 / s) / π) + 1))
    ((Real.log ((2 : ℝ) ^ 62) / (2 * π)) + 1)
  have hY₀_half : 1 / 2 ≤ Y₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨Y₀, min (s / 2) (1 / (2 : ℝ) ^ 50), hY₀_half,
    lt_min (by positivity) (by positivity), fun τ z hτ hz hsep => ?_⟩
  have hτ_half : 1 / 2 ≤ τ.im := hY₀_half.trans hτ
  have hz_half : 1 / 2 ≤ z.im := hY₀_half.trans hz
  have hY_exp : ∀ y : ℝ, Y₀ ≤ y → (2 : ℝ) ^ 97 / s ≤ Real.exp (π * y) := fun y hy => by
    have h1 : Real.log ((2 : ℝ) ^ 97 / s) / π < y := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans hy; linarith
    have h2 : Real.log ((2 : ℝ) ^ 97 / s) < π * y := by
      rw [div_lt_iff₀ Real.pi_pos] at h1; linarith
    exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
  have hY_exp2 : ∀ y : ℝ, Y₀ ≤ y → (2 : ℝ) ^ 62 ≤ Real.exp (2 * π * y) := fun y hy => by
    have h1 : Real.log ((2 : ℝ) ^ 62) / (2 * π) < y := by
      have := (le_max_right _ _).trans hy; linarith
    have h2 : Real.log ((2 : ℝ) ^ 62) < 2 * π * y := by
      rw [div_lt_iff₀ (by positivity)] at h1; linarith
    exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
  refine ⟨?_, ?_, both_high_D3 hδ₀ hδ₀2 hτ_half hz_half (hY_exp τ.im hτ) (hY_exp z.im hz) hsep⟩
  · -- (D1)
    have hmain := norm_cexp_neg_sub_ge_of_phase_sep hδ₀ hδ₀2 hsep
    have heτ := norm_jInv_sub_exp_le_of_half_le hτ_half
    have hez := norm_jInv_sub_exp_le_of_half_le hz_half
    have htri := norm_sub_norm_le
      (cexp (-2 * π * I * (τ : ℂ)) - cexp (-2 * π * I * (z : ℂ)))
      ((cexp (-2 * π * I * (τ : ℂ)) - jInv τ) - (cexp (-2 * π * I * (z : ℂ)) - jInv z))
    have heq : (cexp (-2 * π * I * (τ : ℂ)) - cexp (-2 * π * I * (z : ℂ))) -
        ((cexp (-2 * π * I * (τ : ℂ)) - jInv τ) - (cexp (-2 * π * I * (z : ℂ)) - jInv z)) =
        jInv τ - jInv z := by ring
    rw [heq] at htri
    have hpow76 : 2 * (2 : ℝ) ^ 75 ≤ (2 : ℝ) ^ 97 := by norm_num
    have herr : ‖(cexp (-2 * π * I * (τ : ℂ)) - jInv τ) -
        (cexp (-2 * π * I * (z : ℂ)) - jInv z)‖ ≤
        (s / 2) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) := by
      have ht := norm_sub_le (cexp (-2 * π * I * (τ : ℂ)) - jInv τ)
        (cexp (-2 * π * I * (z : ℂ)) - jInv z)
      rw [norm_sub_rev (cexp _), norm_sub_rev (cexp _)] at ht
      have hτe : (2 : ℝ) ^ 75 * Real.exp (π * τ.im) ≤ (s / 2) * Real.exp (2 * π * τ.im) := by
        have h1 := hY_exp τ.im hτ
        have h2 : Real.exp (2 * π * τ.im) = Real.exp (π * τ.im) * Real.exp (π * τ.im) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : 2 * (2 : ℝ) ^ 75 ≤ s * Real.exp (π * τ.im) :=
          hpow76.trans ((div_le_iff₀ hs).mp h1 |>.trans_eq (mul_comm _ _))
        rw [h2]; nlinarith only [h3, Real.exp_pos (π * τ.im)]
      have hze : (2 : ℝ) ^ 75 * Real.exp (π * z.im) ≤ (s / 2) * Real.exp (2 * π * z.im) := by
        have h1 := hY_exp z.im hz
        have h2 : Real.exp (2 * π * z.im) = Real.exp (π * z.im) * Real.exp (π * z.im) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : 2 * (2 : ℝ) ^ 75 ≤ s * Real.exp (π * z.im) :=
          hpow76.trans ((div_le_iff₀ hs).mp h1 |>.trans_eq (mul_comm _ _))
        rw [h2]; nlinarith only [h3, Real.exp_pos (π * z.im)]
      linarith only [ht, heτ, hez, hτe, hze]
    have hc : min (s / 2) (1 / (2 : ℝ) ^ 50) ≤ s / 2 := min_le_left _ _
    calc min (s / 2) (1 / (2 : ℝ) ^ 50) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))
        ≤ (s / 2) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) := by gcongr
      _ ≤ ‖jInv τ - jInv z‖ := by linarith only [htri, hmain, herr]
  · -- (D2)
    have hKτ := (norm_K2_bounds_of_half_le hτ_half).1
    obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz_half
    have hτ2 := hY_exp2 τ.im hτ
    have he1 : Real.exp (-π * z.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, z.im_pos])
    have hpow62 : (2 : ℝ) ^ 36 ≤ (1 / (2 : ℝ) ^ 24 - 1 / (2 : ℝ) ^ 25) * (2 : ℝ) ^ 62 := by
      norm_num
    have hsub : (1 / (2 : ℝ) ^ 24 - 1 / (2 : ℝ) ^ 25) * (2 : ℝ) ^ 62 ≤
        (1 / (2 : ℝ) ^ 24 - 1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) := by
      have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 24 - 1 / (2 : ℝ) ^ 25 := by norm_num
      gcongr
    have hKS1' : ‖K2 (ModularGroup.S • z)‖ ≤ (2 : ℝ) ^ 36 := by
      calc ‖K2 (ModularGroup.S • z)‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := hKS1
        _ ≤ (2 : ℝ) ^ 36 * 1 := by gcongr
        _ = (2 : ℝ) ^ 36 := by ring
    have hKS2' : ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤ (2 : ℝ) ^ 36 := by
      calc ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := hKS2
        _ ≤ (2 : ℝ) ^ 36 * 1 := by gcongr
        _ = (2 : ℝ) ^ 36 := by ring
    have hfac1 : (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤
        ‖K2 τ - K2 (ModularGroup.S • z)‖ := by
      have htri := norm_sub_norm_le (K2 τ) (K2 (ModularGroup.S • z))
      linarith only [htri, hKτ, hKS1', hpow62, hsub]
    have hfac2 : (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤
        ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by
      have htri := norm_sub_norm_le (K2 τ) (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
      linarith only [htri, hKτ, hKS2', hpow62, hsub]
    rw [norm_mul]
    have hexp4 : Real.exp (4 * π * τ.im) = Real.exp (2 * π * τ.im) * Real.exp (2 * π * τ.im) := by
      rw [← Real.exp_add]; congr 1; ring
    have hc : min (s / 2) (1 / (2 : ℝ) ^ 50) ≤ 1 / (2 : ℝ) ^ 50 := min_le_right _ _
    calc min (s / 2) (1 / (2 : ℝ) ^ 50) * Real.exp (4 * π * τ.im)
        ≤ (1 / (2 : ℝ) ^ 50) * Real.exp (4 * π * τ.im) := by gcongr
      _ = ((1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im)) *
            ((1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im)) := by rw [hexp4]; ring
      _ ≤ ‖K2 τ - K2 (ModularGroup.S • z)‖ *
            ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by gcongr

/-- Master denominator bounds for `τ` in a half-strip `[a₁, b₁] × [y₁, ∞)` and `z` in a
compact set `K_z ⊆ {Im ≥ 1/2}` with zero `SL(2, ℤ)`-orbit collisions. -/
theorem exists_denom_bounds_compact_z {a₁ b₁ y₁ : ℝ} (hy₁ : 1 / 2 ≤ y₁)
    {K_z : Set ℍ} (hK : IsCompact K_z) (hK_im : ∀ z ∈ K_z, 1 / 2 ≤ z.im)
    (hdisj : ∀ τ : ℍ, a₁ ≤ τ.re → τ.re ≤ b₁ → y₁ ≤ τ.im → ∀ z ∈ K_z,
      ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ : ℍ, a₁ ≤ τ.re → τ.re ≤ b₁ → y₁ ≤ τ.im →
      ∀ z ∈ K_z, DenomLowerBound c τ z := by
  obtain ⟨Y₁, c₁, _, hc₁, hhi⟩ := exists_denom_bounds_high_tau_compact_z hK hK_im
  obtain ⟨c₂, hc₂, hbox⟩ := exists_denom_bounds_compact_box
    (isCompact_boxSet (a := a₁) (b := b₁) (y₁ := y₁) (y₂ := max Y₁ y₁) (by linarith)) hK
    (fun τ hτ z hz γ => hdisj τ hτ.1 hτ.2.1 hτ.2.2.1 z hz γ)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun τ ha hb hy z hz => ?_⟩
  by_cases hY : Y₁ ≤ τ.im
  · exact (hhi τ hY z hz).mono (min_le_left _ _)
  · push Not at hY
    exact (hbox τ ⟨ha, hb, hy, hY.le.trans (le_max_left _ _)⟩ z hz).mono (min_le_right _ _)

/-- Master denominator bounds for `τ` in a compact set `K_τ ⊆ {Im ≥ 1/2}` and `z` in a
half-strip `[a₂, b₂] × [y₂, ∞)` with zero `SL(2, ℤ)`-orbit collisions. -/
theorem exists_denom_bounds_compact_tau {K_τ : Set ℍ} (hK : IsCompact K_τ)
    (hK_im : ∀ τ ∈ K_τ, 1 / 2 ≤ τ.im) {a₂ b₂ y₂ : ℝ} (hy₂ : 1 / 2 ≤ y₂)
    (hdisj : ∀ τ ∈ K_τ, ∀ z : ℍ, a₂ ≤ z.re → z.re ≤ b₂ → y₂ ≤ z.im →
      ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ K_τ, ∀ z : ℍ, a₂ ≤ z.re → z.re ≤ b₂ → y₂ ≤ z.im →
      DenomLowerBound c τ z := by
  obtain ⟨Y₂, c₁, _, hc₁, hhi⟩ := exists_denom_bounds_compact_tau_high_z hK hK_im
  obtain ⟨c₂, hc₂, hbox⟩ := exists_denom_bounds_compact_box hK
    (isCompact_boxSet (a := a₂) (b := b₂) (y₁ := y₂) (y₂ := max Y₂ y₂) (by linarith))
    (fun τ hτ z hz γ => hdisj τ hτ z hz.1 hz.2.1 hz.2.2.1 γ)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun τ hτ z ha hb hy => ?_⟩
  by_cases hY : Y₂ ≤ z.im
  · exact (hhi τ hτ z hY).mono (min_le_left _ _)
  · push Not at hY
    exact (hbox τ hτ z ⟨ha, hb, hy, hY.le.trans (le_max_left _ _)⟩).mono (min_le_right _ _)

/-- Master denominator bounds for two phase-separated, orbit-disjoint half-strips. -/
theorem exists_denom_bounds_on_strips {a₁ b₁ y₁ a₂ b₂ y₂ δ₀ : ℝ}
    (hy₁ : 1 / 2 ≤ y₁) (hy₂ : 1 / 2 ≤ y₂) (hδ₀ : 0 < δ₀) (hδ₀2 : δ₀ ≤ 1 / 2)
    (hdisj : ∀ τ z : ℍ, a₁ ≤ τ.re → τ.re ≤ b₁ → y₁ ≤ τ.im →
      a₂ ≤ z.re → z.re ≤ b₂ → y₂ ≤ z.im → ∀ γ : SL(2, ℤ), z ≠ γ • τ)
    (hsep : ∀ τ z : ℍ, a₁ ≤ τ.re → τ.re ≤ b₁ → y₁ ≤ τ.im →
      a₂ ≤ z.re → z.re ≤ b₂ → y₂ ≤ z.im → ∀ m : ℤ, δ₀ ≤ |(z.re - τ.re) - m|) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ z : ℍ, a₁ ≤ τ.re → τ.re ≤ b₁ → y₁ ≤ τ.im →
      a₂ ≤ z.re → z.re ≤ b₂ → y₂ ≤ z.im → DenomLowerBound c τ z := by
  obtain ⟨Y₀, c₀, _, hc₀, hboth⟩ := exists_denom_bounds_both_high hδ₀ hδ₀2
  have hKτ_cpt : IsCompact (boxSet a₁ b₁ y₁ (max Y₀ y₁)) := isCompact_boxSet (by linarith)
  have hKz_cpt : IsCompact (boxSet a₂ b₂ y₂ (max Y₀ y₂)) := isCompact_boxSet (by linarith)
  obtain ⟨c₁, hc₁, h1⟩ := exists_denom_bounds_compact_z hy₁ hKz_cpt
    (fun z hz => hy₂.trans hz.2.2.1)
    (fun τ ha hb hy z hz γ => hdisj τ z ha hb hy hz.1 hz.2.1 hz.2.2.1 γ)
  obtain ⟨c₂, hc₂, h2⟩ := exists_denom_bounds_compact_tau hKτ_cpt
    (fun τ hτ => hy₁.trans hτ.2.2.1) hy₂
    (fun τ hτ z ha hb hy γ => hdisj τ z hτ.1 hτ.2.1 hτ.2.2.1 ha hb hy γ)
  refine ⟨min c₀ (min c₁ c₂), lt_min hc₀ (lt_min hc₁ hc₂),
    fun τ z ha₁ hb₁ hτy ha₂ hb₂ hzy => ?_⟩
  by_cases hτY : Y₀ ≤ τ.im
  · by_cases hzY : Y₀ ≤ z.im
    · exact (hboth τ z hτY hzY (hsep τ z ha₁ hb₁ hτy ha₂ hb₂ hzy)).mono (min_le_left _ _)
    · push Not at hzY
      exact (h1 τ ha₁ hb₁ hτy z ⟨ha₂, hb₂, hzy, hzY.le.trans (le_max_left _ _)⟩).mono
        ((min_le_right _ _).trans (min_le_left _ _))
  · push Not at hτY
    exact (h2 τ ⟨ha₁, hb₁, hτy, hτY.le.trans (le_max_left _ _)⟩ z ha₂ hb₂ hzy).mono
      ((min_le_right _ _).trans (min_le_right _ _))

/-- Height-separated denominator bounds for the top edge of the Maximum Modulus rectangle:
there exist universal `M₀ > 0` and `c > 0` such that `1/2 ≤ τ.im` and `τ.im + M₀ ≤ z.im` imply
`DenomLowerBound c τ z`. -/
theorem exists_denom_bounds_high_z :
    ∃ (M₀ c : ℝ), 1 ≤ M₀ ∧ 0 < c ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → τ.im + M₀ ≤ z.im →
      DenomLowerBound c τ z := by
  set M₀ : ℝ := max (max (1 : ℝ) (Real.log ((2 : ℝ) ^ 80) / π + 1))
    (Real.log ((2 : ℝ) ^ 46) / π + 1)
  have hM₀_ge : 1 ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨M₀, 1 / (2 : ℝ) ^ 50, hM₀_ge, by positivity, fun τ z hτ hz_hi => ?_⟩
  have hz_half : 1 / 2 ≤ z.im := by linarith
  have hgap1 : (2 : ℝ) ^ 80 ≤ Real.exp (π * (z.im - τ.im)) := by
    have h1 : Real.log ((2 : ℝ) ^ 80) / π < z.im - τ.im := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans (show M₀ ≤ z.im - τ.im by linarith)
      linarith
    have h2 : Real.log ((2 : ℝ) ^ 80) < π * (z.im - τ.im) := by
      rw [div_lt_iff₀ Real.pi_pos] at h1; linarith
    exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
  have hgap2 : (2 : ℝ) ^ 46 ≤ Real.exp (π * (z.im - τ.im)) := by
    have h1 : Real.log ((2 : ℝ) ^ 46) / π < z.im - τ.im := by
      have := (le_max_right _ _).trans (show M₀ ≤ z.im - τ.im by linarith)
      linarith
    have h2 : Real.log ((2 : ℝ) ^ 46) < π * (z.im - τ.im) := by
      rw [div_lt_iff₀ Real.pi_pos] at h1; linarith
    exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2.le)
  have hgap_z : (2 : ℝ) ^ 80 ≤ Real.exp (π * z.im) :=
    hgap1.trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
  refine ⟨?_, ?_, ?_⟩
  · -- (D1): `‖jInv z‖ ≥ (1/2) e^{2π z.im}` and `‖jInv τ‖ ≤ 2^76 e^{2π τ.im} ≤ (1/4) e^{2π z.im}`
    have hjz_err := norm_jInv_sub_exp_le_of_half_le hz_half
    have htri_z := norm_sub_norm_le (cexp (-2 * π * I * (z : ℂ))) (jInv z)
    rw [norm_sub_rev, norm_cexp_neg_two_pi_I_mul] at htri_z
    have hexp2z : Real.exp (2 * π * z.im) = Real.exp (π * z.im) * Real.exp (π * z.im) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow75 : 2 * (2 : ℝ) ^ 75 ≤ (2 : ℝ) ^ 80 := by norm_num
    have hjz_ge : (1 / 2 : ℝ) * Real.exp (2 * π * z.im) ≤ ‖jInv z‖ := by
      rw [hexp2z] at htri_z ⊢; nlinarith [Real.exp_pos (π * z.im)]
    have hjτ_err := norm_jInv_sub_exp_le_of_half_le hτ
    have htri_τ := norm_add_le (jInv τ - cexp (-2 * π * I * (τ : ℂ))) (cexp (-2 * π * I * (τ : ℂ)))
    rw [sub_add_cancel, norm_cexp_neg_two_pi_I_mul] at htri_τ
    have heτ_le : Real.exp (π * τ.im) ≤ Real.exp (2 * π * τ.im) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hpow76 : (2 : ℝ) ^ 75 + 1 ≤ (2 : ℝ) ^ 76 := by norm_num
    have hjτ_le : ‖jInv τ‖ ≤ (2 : ℝ) ^ 76 * Real.exp (2 * π * τ.im) := by
      have hpos75 : (0 : ℝ) ≤ (2 : ℝ) ^ 75 := by positivity
      nlinarith [Real.exp_pos (2 * π * τ.im)]
    have hratio : (2 : ℝ) ^ 80 * Real.exp (2 * π * τ.im) ≤ Real.exp (2 * π * z.im) := by
      have hsq : Real.exp (2 * π * (z.im - τ.im)) =
          Real.exp (π * (z.im - τ.im)) * Real.exp (π * (z.im - τ.im)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul : Real.exp (2 * π * z.im) =
          Real.exp (2 * π * (z.im - τ.im)) * Real.exp (2 * π * τ.im) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1le : (1 : ℝ) ≤ Real.exp (π * (z.im - τ.im)) :=
        Real.one_le_exp (by nlinarith [Real.pi_pos])
      have hge : (2 : ℝ) ^ 80 ≤ Real.exp (2 * π * (z.im - τ.im)) := by
        rw [hsq]; nlinarith [Real.exp_pos (π * (z.im - τ.im))]
      rw [hmul]; gcongr
    have htri := norm_sub_norm_le (jInv z) (jInv τ)
    rw [norm_sub_rev] at htri
    have hnum : (1 / (2 : ℝ) ^ 50) ≤ (1 / 8 : ℝ) := by norm_num
    have h80_1 : (1 : ℝ) ≤ (2 : ℝ) ^ 80 := by norm_num
    have h76_80 : 4 * (2 : ℝ) ^ 76 ≤ (2 : ℝ) ^ 80 := by norm_num
    have heτ_lt_ez : Real.exp (2 * π * τ.im) ≤ Real.exp (2 * π * z.im) := by
      nlinarith [Real.exp_pos (2 * π * τ.im)]
    have hjτ_quarter : ‖jInv τ‖ ≤ (1 / 4 : ℝ) * Real.exp (2 * π * z.im) := by
      nlinarith [Real.exp_pos (2 * π * τ.im)]
    calc (1 / (2 : ℝ) ^ 50) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))
        ≤ (1 / 8 : ℝ) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) := by gcongr
      _ ≤ (1 / 4 : ℝ) * Real.exp (2 * π * z.im) := by linarith
      _ ≤ ‖jInv τ - jInv z‖ := by linarith
  · -- (D2): `‖K2 τ‖ ≥ 2^{-24} e^{2π τ.im}`, `‖K2(S•z)‖ ≤ 2^{36} e^{-π z.im} ≤ 2^{-25} e^{2π τ.im}`
    have hKτ := (norm_K2_bounds_of_half_le hτ).1
    obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz_half
    have hKS_small : (2 : ℝ) ^ 36 * Real.exp (-π * z.im) ≤
        (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) := by
      have hinv : Real.exp (-π * z.im) ≤ 1 / (2 : ℝ) ^ 80 := by
        rw [show -π * z.im = -(π * z.im) by ring, Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        simpa using hgap_z
      have h1 : (1 : ℝ) ≤ Real.exp (2 * π * τ.im) := Real.one_le_exp (by positivity)
      have hnum : (2 : ℝ) ^ 36 * (1 / (2 : ℝ) ^ 80) ≤ 1 / (2 : ℝ) ^ 25 := by norm_num
      calc (2 : ℝ) ^ 36 * Real.exp (-π * z.im)
          ≤ (2 : ℝ) ^ 36 * (1 / (2 : ℝ) ^ 80) := by gcongr
        _ ≤ 1 / (2 : ℝ) ^ 25 := hnum
        _ ≤ (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) := by nlinarith
    have hd1 : (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤
        ‖K2 τ - K2 (ModularGroup.S • z)‖ := by
      have htri := norm_sub_norm_le (K2 τ) (K2 (ModularGroup.S • z)); linarith
    have hd2 : (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤
        ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by
      have htri := norm_sub_norm_le (K2 τ) (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))); linarith
    rw [norm_mul]
    have hexp4 : Real.exp (4 * π * τ.im) = Real.exp (2 * π * τ.im) * Real.exp (2 * π * τ.im) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / (2 : ℝ) ^ 50) * Real.exp (4 * π * τ.im)
        = ((1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im)) *
            ((1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im)) := by rw [hexp4]; ring
      _ ≤ ‖K2 τ - K2 (ModularGroup.S • z)‖ *
            ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by gcongr
  · -- (D3): `‖K2(S•τ)‖ ≥ (1/256) e^{-π τ.im}`, `‖K2(S•z)‖ ≤ (1/512) e^{-π τ.im}`
    have hKτS := (norm_K2_S_bounds_of_half_le hτ).1
    obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz_half
    have hratio : Real.exp (-π * z.im) ≤ (1 / (2 : ℝ) ^ 46) * Real.exp (-π * τ.im) := by
      have heq : Real.exp (-π * z.im) = Real.exp (-(π * (z.im - τ.im))) * Real.exp (-π * τ.im) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      have hinv : Real.exp (-(π * (z.im - τ.im))) ≤ 1 / (2 : ℝ) ^ 46 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        simpa using hgap2
      gcongr
    have hsmall : (2 : ℝ) ^ 36 * Real.exp (-π * z.im) ≤ (1 / 512 : ℝ) * Real.exp (-π * τ.im) := by
      calc (2 : ℝ) ^ 36 * Real.exp (-π * z.im)
          ≤ (2 : ℝ) ^ 36 * ((1 / (2 : ℝ) ^ 46) * Real.exp (-π * τ.im)) := by gcongr
        _ = (1 / 1024 : ℝ) * Real.exp (-π * τ.im) := by ring
        _ ≤ (1 / 512 : ℝ) * Real.exp (-π * τ.im) := by
          have hpos : 0 ≤ Real.exp (-π * τ.im) := (Real.exp_pos _).le; linarith
    have hd1 : (1 / 512 : ℝ) * Real.exp (-π * τ.im) ≤
        ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)‖ := by
      have htri := norm_sub_norm_le (K2 (ModularGroup.S • τ)) (K2 (ModularGroup.S • z)); linarith
    have hd2 : (1 / 512 : ℝ) * Real.exp (-π * τ.im) ≤
        ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by
      have htri := norm_sub_norm_le (K2 (ModularGroup.S • τ))
        (K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
      linarith
    rw [norm_mul]
    have hsq : Real.exp (-π * τ.im) * Real.exp (-π * τ.im) = Real.exp (-2 * π * τ.im) := by
      rw [← Real.exp_add]; congr 1; ring
    have hez_le : Real.exp (-2 * π * z.im) ≤ Real.exp (-2 * π * τ.im) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hnum : (1 / (2 : ℝ) ^ 50) * 2 ≤ (1 / 512 : ℝ) * (1 / 512 : ℝ) := by norm_num
    calc (1 / (2 : ℝ) ^ 50) * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im))
        ≤ (1 / (2 : ℝ) ^ 50) * (2 * Real.exp (-2 * π * τ.im)) := by gcongr; linarith
      _ = ((1 / (2 : ℝ) ^ 50) * 2) * Real.exp (-2 * π * τ.im) := by ring
      _ ≤ ((1 / 512 : ℝ) * (1 / 512 : ℝ)) * Real.exp (-2 * π * τ.im) := by gcongr
      _ = ((1 / 512 : ℝ) * Real.exp (-π * τ.im)) * ((1 / 512 : ℝ) * Real.exp (-π * τ.im)) := by
        rw [← hsq]; ring
      _ ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)‖ *
            ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ := by gcongr

private lemma norm_tau_le_exp_pi {R : ℝ} {τ : ℍ} (hR : 0 ≤ R) (hre : |τ.re| ≤ R) :
    ‖(τ : ℂ)‖ ≤ (R + 1) * Real.exp (π * τ.im) := by
  have h1 : ‖(τ : ℂ)‖ ≤ |τ.re| + |τ.im| := Complex.norm_le_abs_re_add_abs_im (τ : ℂ)
  rw [abs_of_pos τ.im_pos] at h1
  have h2 : 1 + τ.im ≤ Real.exp (π * τ.im) := by
    have := Real.add_one_le_exp (π * τ.im)
    nlinarith [Real.pi_gt_d2, τ.im_pos]
  have h3 : (1 : ℝ) ≤ Real.exp (π * τ.im) := Real.one_le_exp (by positivity)
  nlinarith

private lemma kernel_plus_bounds_of_denom_bounds {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → |τ.re| ≤ R →
      DenomLowerBound c τ z →
      ‖APlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiPlus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  set K_a : ℝ := 400 * (2 * (2 : ℝ) ^ 90) / c
  set K_b : ℝ := (800 * (2 : ℝ) ^ 90 + 2 * 40 * 400 * (2 : ℝ) ^ 90 + (2 : ℝ) ^ 90) / c
  set C₀ : ℝ := (π / 3) * K_a + (π / 18) * K_b + (π ^ 2 / 18) * (R + 1) * K_b
  refine ⟨C₀, by positivity [Real.pi_pos], fun τ z hτ hz hre hD => ?_⟩
  obtain ⟨hD1, _, _⟩ := hD
  have hj_ne : jInv τ ≠ jInv z := fun heq => by
    rw [heq, sub_self, norm_zero] at hD1
    linarith [mul_pos hc (add_pos (Real.exp_pos (2 * π * τ.im)) (Real.exp_pos (2 * π * z.im)))]
  obtain ⟨b2τ, b4τ, b6τ⟩ := norm_E2_E₄_E₆_le_of_half_le hτ
  obtain ⟨pAτ, _, pB2τ⟩ := norm_psiA_psiB1_psiB2_le_of_half_le hτ
  obtain ⟨pAz, pB1z, _⟩ := norm_psiA_psiB1_psiB2_le_of_half_le hz
  have hτ_norm := norm_tau_le_exp_pi hR hre
  have hamgm : Real.exp (π * τ.im) * Real.exp (π * z.im) ≤
      Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im) := by
    have ha : Real.exp (π * τ.im) ^ 2 = Real.exp (2 * π * τ.im) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hb : Real.exp (π * z.im) ^ 2 = Real.exp (2 * π * z.im) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    nlinarith only [ha, hb, sq_nonneg (Real.exp (π * τ.im) - Real.exp (π * z.im))]
  have hinv_z : (Real.exp (2 * π * z.im))⁻¹ ≤ Real.exp (-π * z.im) := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith only [Real.pi_pos, z.im_pos])
  have hGa : ‖Ga τ z‖ ≤ K_a * Real.exp (-π * z.im) := by
    rw [Ga_eq_cusp_factor τ z hj_ne, norm_div, norm_mul]
    have hsub : ‖psiA z - psiA τ‖ ≤ 2 * (2 : ℝ) ^ 90 := by
      linarith only [norm_sub_le (psiA z) (psiA τ), pAz, pAτ]
    have hd_ge : c * Real.exp (2 * π * z.im) ≤ ‖jInv τ - jInv z‖ := by
      have hpos : 0 < c * Real.exp (2 * π * τ.im) := mul_pos hc (Real.exp_pos _)
      linarith only [hD1, hpos]
    calc ‖E₄ τ‖ * ‖psiA z - psiA τ‖ / ‖jInv τ - jInv z‖
        ≤ (400 * (2 * (2 : ℝ) ^ 90)) / (c * Real.exp (2 * π * z.im)) := by gcongr
      _ = K_a * (Real.exp (2 * π * z.im))⁻¹ := by simp only [K_a]; field_simp
      _ ≤ K_a * Real.exp (-π * z.im) := by gcongr
  have hGb_raw : ‖Gb τ z‖ ≤ K_b * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))⁻¹ := by
    rw [Gb_eq_cusp_factor τ z hj_ne, norm_div]
    have hnum : ‖E₆ τ * psiB1 z - 2 * E2 τ * E₄ τ * psiA z + psiB2 τ‖ ≤
        800 * (2 : ℝ) ^ 90 + 2 * 40 * 400 * (2 : ℝ) ^ 90 + (2 : ℝ) ^ 90 := by
      have ht1 := norm_add_le (E₆ τ * psiB1 z - 2 * E2 τ * E₄ τ * psiA z) (psiB2 τ)
      have ht2 := norm_sub_le (E₆ τ * psiB1 z) (2 * E2 τ * E₄ τ * psiA z)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at ht2
      have hm1 : ‖E₆ τ‖ * ‖psiB1 z‖ ≤ 800 * (2 : ℝ) ^ 90 := by gcongr
      have hm2 : 2 * ‖E2 τ‖ * ‖E₄ τ‖ * ‖psiA z‖ ≤ 2 * 40 * 400 * (2 : ℝ) ^ 90 := by gcongr
      linarith only [ht1, ht2, hm1, hm2, pB2τ]
    calc ‖E₆ τ * psiB1 z - 2 * E2 τ * E₄ τ * psiA z + psiB2 τ‖ / ‖jInv τ - jInv z‖
        ≤ (800 * (2 : ℝ) ^ 90 + 2 * 40 * 400 * (2 : ℝ) ^ 90 + (2 : ℝ) ^ 90) /
            (c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))) := by gcongr
      _ = K_b * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))⁻¹ := by
          simp only [K_b]; field_simp
  have hGb : ‖Gb τ z‖ ≤ K_b * Real.exp (-π * z.im) := by
    have hinv : (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))⁻¹ ≤ Real.exp (-π * z.im) := by
      refine (inv_anti₀ (Real.exp_pos _) ?_).trans hinv_z
      linarith only [Real.exp_pos (2 * π * τ.im)]
    exact hGb_raw.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
  have hτGb : ‖(τ : ℂ)‖ * ‖Gb τ z‖ ≤ (R + 1) * K_b * Real.exp (-π * z.im) := by
    have hfrac : Real.exp (π * τ.im) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))⁻¹ ≤
        Real.exp (-π * z.im) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hprod : Real.exp (-π * z.im) * Real.exp (π * z.im) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (π * τ.im)
          = Real.exp (-π * z.im) * (Real.exp (π * τ.im) * Real.exp (π * z.im)) := by
            rw [mul_left_comm (Real.exp (-π * z.im)), hprod, mul_one]
        _ ≤ Real.exp (-π * z.im) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) := by
            gcongr
    calc ‖(τ : ℂ)‖ * ‖Gb τ z‖
        ≤ ((R + 1) * Real.exp (π * τ.im)) *
            (K_b * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))⁻¹) := by gcongr
      _ = (R + 1) * K_b *
            (Real.exp (π * τ.im) * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))⁻¹) := by
          ring
      _ ≤ (R + 1) * K_b * Real.exp (-π * z.im) := by gcongr
  have hAPlus : ‖APlusKer τ z‖ ≤ (π / 3) * K_a * Real.exp (-π * z.im) := by
    unfold APlusKer
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    calc π / 3 * ‖Ga τ z‖ ≤ π / 3 * (K_a * Real.exp (-π * z.im)) := by gcongr
      _ = (π / 3) * K_a * Real.exp (-π * z.im) := by ring
  have hBPlus : ‖BPlusKer τ z‖ ≤ (π / 18) * K_b * Real.exp (-π * z.im) := by
    unfold BPlusKer
    rw [norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    calc π / 18 * ‖Gb τ z‖ ≤ π / 18 * (K_b * Real.exp (-π * z.im)) := by gcongr
      _ = (π / 18) * K_b * Real.exp (-π * z.im) := by ring
  have hPhiPlus : ‖PhiPlus τ z‖ ≤
      ((π / 3) * K_a + (π ^ 2 / 18) * (R + 1) * K_b) * Real.exp (-π * z.im) := by
    rw [PhiPlus_eq]
    have ht := norm_add_le ((I * π / 3) * Ga τ z) ((π ^ 2 / 18) * (τ : ℂ) * Gb τ z)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at ht
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at ht
    have h1 : π / 3 * ‖Ga τ z‖ ≤ (π / 3) * K_a * Real.exp (-π * z.im) := by
      calc π / 3 * ‖Ga τ z‖ ≤ π / 3 * (K_a * Real.exp (-π * z.im)) := by gcongr
        _ = (π / 3) * K_a * Real.exp (-π * z.im) := by ring
    have h2 : π ^ 2 / 18 * ‖(τ : ℂ)‖ * ‖Gb τ z‖ ≤
        (π ^ 2 / 18) * (R + 1) * K_b * Real.exp (-π * z.im) := by
      calc π ^ 2 / 18 * ‖(τ : ℂ)‖ * ‖Gb τ z‖
          = (π ^ 2 / 18) * (‖(τ : ℂ)‖ * ‖Gb τ z‖) := by ring
        _ ≤ (π ^ 2 / 18) * ((R + 1) * K_b * Real.exp (-π * z.im)) := by gcongr
        _ = (π ^ 2 / 18) * (R + 1) * K_b * Real.exp (-π * z.im) := by ring
    linarith only [ht, h1, h2]
  have hpos_e : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have hKa_nn : 0 ≤ (π / 3) * K_a := by positivity
  have hKb_nn : 0 ≤ (π / 18) * K_b := by positivity
  have hKbp_nn : 0 ≤ (π ^ 2 / 18) * (R + 1) * K_b := by positivity
  have hC0_def : C₀ = (π / 3) * K_a + (π / 18) * K_b + (π ^ 2 / 18) * (R + 1) * K_b := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hAPlus.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hC0_def, hKb_nn, hKbp_nn]) hpos_e.le)
  · exact hBPlus.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hC0_def, hKa_nn, hKbp_nn]) hpos_e.le)
  · exact hPhiPlus.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hC0_def, hKb_nn]) hpos_e.le)

private lemma kernel_minus_bounds_of_denom_bounds {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → |τ.re| ≤ R →
      DenomLowerBound c τ z →
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiMinus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  obtain ⟨CL, hCL, hL_bd⟩ := exists_bound_L_sub_pi_I_mul_of_half_le
  set K_h4 : ℝ := 400 * 400 * 800 * (2 : ℝ) ^ 40 / c
  set K_fb : ℝ := 256 * (CI * (2 : ℝ) ^ 16 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) / c
  set K_ps : ℝ := 81 * 16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) / c
  set C₀ : ℝ := (2 / π) * (81 * K_h4 + (CL + π * (R + 1)) * K_fb + K_ps)
  refine ⟨C₀, by positivity [Real.pi_pos], fun τ z hτ hz hre hD => ?_⟩
  obtain ⟨hD1, hD2, hD3⟩ := hD
  have hK1_ne : K2 τ ≠ K2 (ModularGroup.S • z) := fun heq => by
    rw [heq, sub_self, zero_mul, norm_zero] at hD2
    linarith [mul_pos hc (Real.exp_pos (4 * π * τ.im))]
  have hK2_ne : K2 τ ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) := fun heq => by
    rw [heq, sub_self, mul_zero, norm_zero] at hD2
    linarith [mul_pos hc (Real.exp_pos (4 * π * τ.im))]
  have hKS1_ne : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • z) := fun heq => by
    rw [heq, sub_self, zero_mul, norm_zero] at hD3
    linarith [mul_pos hc (add_pos (Real.exp_pos (-2 * π * τ.im)) (Real.exp_pos (-2 * π * z.im)))]
  have hKS2_ne : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) := fun heq => by
    rw [heq, sub_self, mul_zero, norm_zero] at hD3
    linarith [mul_pos hc (add_pos (Real.exp_pos (-2 * π * τ.im)) (Real.exp_pos (-2 * π * z.im)))]
  obtain ⟨_, b4τ, _⟩ := norm_E2_E₄_E₆_le_of_half_le hτ
  obtain ⟨_, b4z, b6z⟩ := norm_E2_E₄_E₆_le_of_half_le hz
  have hτ_norm := norm_tau_le_exp_pi hR hre
  have hH4 : ‖H4 τ z‖ ≤ K_h4 := by
    unfold H4
    rw [norm_div, norm_div, norm_mul, norm_mul]
    have hΔz := (norm_discriminant_bounds_of_half_le hz).1
    have hd_ge : c * Real.exp (2 * π * z.im) ≤ ‖jInv τ - jInv z‖ := by
      have hpos : 0 < c * Real.exp (2 * π * τ.im) := mul_pos hc (Real.exp_pos _)
      linarith only [hD1, hpos]
    have hexp_mul : Real.exp (-2 * π * z.im) * Real.exp (2 * π * z.im) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖E₄ τ‖ * ‖E₄ z‖ * ‖E₆ z‖ / ‖ModularForm.discriminant z‖ / ‖jInv τ - jInv z‖
        ≤ (400 * 400 * 800 / ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im))) /
            (c * Real.exp (2 * π * z.im)) := by gcongr
      _ = K_h4 / (Real.exp (-2 * π * z.im) * Real.exp (2 * π * z.im)) := by
          simp only [K_h4]; field_simp
      _ = K_h4 := by rw [hexp_mul, div_one]
  have hFb_raw : ‖Fb τ z‖ ≤ K_fb * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) := by
    rw [Fb_eq_cusp_factor τ z hK1_ne hK2_ne, norm_div, norm_mul]
    have h3τ : ‖theta3 τ ^ 4‖ ≤ 16 := by
      have h3 := (norm_theta3_bounds_of_half_le hτ).2
      rw [norm_pow]; calc ‖theta3 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
        _ = 16 := by norm_num
    have h4τ : ‖theta4 τ ^ 4‖ ≤ 16 := by
      have h4 := (norm_theta4_bounds_of_half_le hτ).2
      rw [norm_pow]; calc ‖theta4 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
        _ = 16 := by norm_num
    have hKτ := (norm_K2_bounds_of_half_le hτ).2
    obtain ⟨hQA, hQB⟩ := norm_thetaQA_thetaQB_le_of_half_le hz
    obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz
    have hI := hpsiI z hz
    have he1 : (1 : ℝ) ≤ Real.exp (2 * π * τ.im) := Real.one_le_exp (by positivity)
    have hnum : ‖psiI z * K2 τ - (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
        thetaQB z * K2 (ModularGroup.S • z))‖ ≤
        (CI * (2 : ℝ) ^ 16 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) *
          Real.exp (2 * π * τ.im) * Real.exp (-π * z.im) := by
      have ht1 := norm_sub_le (psiI z * K2 τ)
        (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) - thetaQB z * K2 (ModularGroup.S • z))
      have ht2 := norm_sub_le (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
        (thetaQB z * K2 (ModularGroup.S • z))
      rw [norm_mul] at ht1; rw [norm_mul, norm_mul] at ht2
      have hm1 : ‖psiI z‖ * ‖K2 τ‖ ≤
          (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 16 * Real.exp (2 * π * τ.im)) := by gcongr
      have hm2 : ‖thetaQA z‖ * ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤
          (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by gcongr
      have hm3 : ‖thetaQB z‖ * ‖K2 (ModularGroup.S • z)‖ ≤
          (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by gcongr
      have h1 : (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) ≤
          (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36 * Real.exp (2 * π * τ.im) * Real.exp (-π * z.im) := by
        calc (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im))
            = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36 * 1 * Real.exp (-π * z.im) := by ring
          _ ≤ (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36 * Real.exp (2 * π * τ.im) * Real.exp (-π * z.im) := by
              gcongr
      calc ‖psiI z * K2 τ - (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
              thetaQB z * K2 (ModularGroup.S • z))‖
          ≤ (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 16 * Real.exp (2 * π * τ.im)) +
              (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36 * Real.exp (2 * π * τ.im) * Real.exp (-π * z.im) +
              (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36 * Real.exp (2 * π * τ.im) * Real.exp (-π * z.im) := by
            linarith only [ht1, ht2, hm1, hm2, hm3, h1]
        _ = (CI * (2 : ℝ) ^ 16 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) *
              Real.exp (2 * π * τ.im) * Real.exp (-π * z.im) := by ring
    have h34 : ‖theta3 τ ^ 4 * theta4 τ ^ 4‖ ≤ 256 := by
      rw [norm_mul]
      calc ‖theta3 τ ^ 4‖ * ‖theta4 τ ^ 4‖ ≤ 16 * 16 := by gcongr
        _ = 256 := by norm_num
    have hexp_ratio : Real.exp (2 * π * τ.im) / Real.exp (4 * π * τ.im) =
        Real.exp (-2 * π * τ.im) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc ‖theta3 τ ^ 4 * theta4 τ ^ 4‖ *
            ‖psiI z * K2 τ - (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
              thetaQB z * K2 (ModularGroup.S • z))‖ /
            ‖(K2 τ - K2 (ModularGroup.S • z)) * (K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖
        ≤ (256 * ((CI * (2 : ℝ) ^ 16 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) *
              Real.exp (2 * π * τ.im) * Real.exp (-π * z.im))) /
            (c * Real.exp (4 * π * τ.im)) := by gcongr
      _ = K_fb * (Real.exp (2 * π * τ.im) / Real.exp (4 * π * τ.im)) * Real.exp (-π * z.im) := by
          simp only [K_fb]; field_simp
      _ = K_fb * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) := by rw [hexp_ratio]
  have hFb : ‖Fb τ z‖ ≤ K_fb * Real.exp (-π * z.im) := by
    have he1 : Real.exp (-2 * π * τ.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, τ.im_pos])
    calc ‖Fb τ z‖ ≤ K_fb * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im) := hFb_raw
      _ ≤ K_fb * 1 * Real.exp (-π * z.im) := by gcongr
      _ = K_fb * Real.exp (-π * z.im) := by ring
  have hτFb : ‖(τ : ℂ)‖ * ‖Fb τ z‖ ≤ (R + 1) * K_fb * Real.exp (-π * z.im) := by
    have hprod : Real.exp (π * τ.im) * Real.exp (-2 * π * τ.im) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, τ.im_pos])
    calc ‖(τ : ℂ)‖ * ‖Fb τ z‖
        ≤ ((R + 1) * Real.exp (π * τ.im)) *
            (K_fb * Real.exp (-2 * π * τ.im) * Real.exp (-π * z.im)) := by gcongr
      _ = (R + 1) * K_fb * (Real.exp (π * τ.im) * Real.exp (-2 * π * τ.im)) *
            Real.exp (-π * z.im) := by ring
      _ ≤ (R + 1) * K_fb * 1 * Real.exp (-π * z.im) := by gcongr
      _ = (R + 1) * K_fb * Real.exp (-π * z.im) := by ring
  have hLSPS : ‖L_S τ * PS τ z‖ ≤ K_ps * Real.exp (-π * z.im) := by
    rw [PS_eq_cusp_factor τ z hKS1_ne hKS2_ne, norm_mul, norm_div, norm_mul]
    have hLSτ := norm_L_S_le_of_half_le hτ
    have h3τ : ‖theta3 τ ^ 4‖ ≤ 16 := by
      have h3 := (norm_theta3_bounds_of_half_le hτ).2
      rw [norm_pow]; calc ‖theta3 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
        _ = 16 := by norm_num
    have h2τ := (norm_theta2_pow_four_bounds_of_half_le hτ).2
    have hKτS := (norm_K2_S_bounds_of_half_le hτ).2.1
    obtain ⟨hQA, hQB⟩ := norm_thetaQA_thetaQB_le_of_half_le hz
    obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz
    have hI := hpsiI z hz
    have heτ1 : Real.exp (-π * τ.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, τ.im_pos])
    have hnum : ‖psiI z * K2 (ModularGroup.S • τ) -
        (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
          thetaQB z * K2 (ModularGroup.S • z))‖ ≤
        (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) * Real.exp (-π * z.im) := by
      have ht1 := norm_sub_le (psiI z * K2 (ModularGroup.S • τ))
        (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) - thetaQB z * K2 (ModularGroup.S • z))
      have ht2 := norm_sub_le (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
        (thetaQB z * K2 (ModularGroup.S • z))
      rw [norm_mul] at ht1; rw [norm_mul, norm_mul] at ht2
      have hm1 : ‖psiI z‖ * ‖K2 (ModularGroup.S • τ)‖ ≤
          (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im)) := by gcongr
      have hm1' : (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im)) ≤
          CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by
        calc (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im))
            = CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) * Real.exp (-π * τ.im) := by ring
          _ ≤ CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) * 1 := by gcongr
          _ = CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by ring
      have hm2 : ‖thetaQA z‖ * ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤
          (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by gcongr
      have hm3 : ‖thetaQB z‖ * ‖K2 (ModularGroup.S • z)‖ ≤
          (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by gcongr
      calc ‖psiI z * K2 (ModularGroup.S • τ) -
              (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
                thetaQB z * K2 (ModularGroup.S • z))‖
          ≤ CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) +
              (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) +
              (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by
            linarith only [ht1, ht2, hm1, hm1', hm2, hm3]
        _ = (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) * Real.exp (-π * z.im) := by ring
    have h32 : ‖theta3 τ ^ 4 * theta2 τ ^ 4‖ ≤ 16 * 81 * Real.exp (-π * τ.im) := by
      rw [norm_mul]
      calc ‖theta3 τ ^ 4‖ * ‖theta2 τ ^ 4‖ ≤ 16 * (81 * Real.exp (-π * τ.im)) := by gcongr
        _ = 16 * 81 * Real.exp (-π * τ.im) := by ring
    have hd_ge : c * Real.exp (-2 * π * τ.im) ≤
        ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
          (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ := by
      have hpos_ez : 0 < c * Real.exp (-2 * π * z.im) := mul_pos hc (Real.exp_pos _)
      linarith only [hD3, hpos_ez]
    have hsq : Real.exp (-π * τ.im) * Real.exp (-π * τ.im) = Real.exp (-2 * π * τ.im) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos_e : 0 < Real.exp (-2 * π * τ.im) := Real.exp_pos _
    calc ‖L_S τ‖ * (‖theta3 τ ^ 4 * theta2 τ ^ 4‖ *
            ‖psiI z * K2 (ModularGroup.S • τ) -
              (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
                thetaQB z * K2 (ModularGroup.S • z))‖ /
            ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
              (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖)
        ≤ (81 * Real.exp (-π * τ.im)) *
            ((16 * 81 * Real.exp (-π * τ.im)) *
              ((CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) * Real.exp (-π * z.im)) /
              (c * Real.exp (-2 * π * τ.im))) := by gcongr
      _ = K_ps * ((Real.exp (-π * τ.im) * Real.exp (-π * τ.im)) /
            Real.exp (-2 * π * τ.im)) * Real.exp (-π * z.im) := by
          simp only [K_ps]; field_simp [hpos_e.ne']
      _ = K_ps * Real.exp (-π * z.im) := by rw [hsq, div_self hpos_e.ne', mul_one]
  have hBMinus : ‖BMinusKer τ z‖ ≤ (2 / π) * K_fb * Real.exp (-π * z.im) := by
    unfold BMinusKer P0
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc 2 / π * ‖Fb τ z‖ ≤ 2 / π * (K_fb * Real.exp (-π * z.im)) := by gcongr
      _ = (2 / π) * K_fb * Real.exp (-π * z.im) := by ring
  have hAMinus :
      ‖AMinusKer τ z‖ ≤ (2 / π) * (81 * K_h4 + CL * K_fb + K_ps) * Real.exp (-π * z.im) := by
    unfold AMinusKer P0
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have ht1 := norm_add_le (L_S z * H4 τ z + (L τ - π * I * (τ : ℂ)) * Fb τ z) (L_S τ * PS τ z)
    have ht2 := norm_add_le (L_S z * H4 τ z) ((L τ - π * I * (τ : ℂ)) * Fb τ z)
    rw [norm_mul, norm_mul] at ht2
    have hLSz := norm_L_S_le_of_half_le hz
    have hLτ := hL_bd τ hτ
    have hm1 : ‖L_S z‖ * ‖H4 τ z‖ ≤ (81 * Real.exp (-π * z.im)) * K_h4 := by gcongr
    have hm2 : ‖L τ - π * I * (τ : ℂ)‖ * ‖Fb τ z‖ ≤ CL * (K_fb * Real.exp (-π * z.im)) := by gcongr
    have hsum : ‖L_S z * H4 τ z + (L τ - π * I * (τ : ℂ)) * Fb τ z + L_S τ * PS τ z‖ ≤
        (81 * K_h4 + CL * K_fb + K_ps) * Real.exp (-π * z.im) := by
      linarith only [ht1, ht2, hm1, hm2, hLSPS]
    calc 2 / π * ‖L_S z * H4 τ z + (L τ - π * I * (τ : ℂ)) * Fb τ z + L_S τ * PS τ z‖
        ≤ 2 / π * ((81 * K_h4 + CL * K_fb + K_ps) * Real.exp (-π * z.im)) := by gcongr
      _ = 2 / π * (81 * K_h4 + CL * K_fb + K_ps) * Real.exp (-π * z.im) := by ring
  have hPhiMinus : ‖PhiMinus τ z‖ ≤ C₀ * Real.exp (-π * z.im) := by
    unfold PhiMinus
    have ht := norm_add_le (AMinusKer τ z) (π * I * (τ : ℂ) * BMinusKer τ z)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one] at ht
    have hBM : ‖BMinusKer τ z‖ = (2 / π) * ‖Fb τ z‖ := by
      unfold BMinusKer P0
      rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [hBM] at ht
    have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hterm : π * ‖(τ : ℂ)‖ * (2 / π * ‖Fb τ z‖) ≤
        (2 / π) * (π * (R + 1) * K_fb) * Real.exp (-π * z.im) := by
      have heq1 : π * ‖(τ : ℂ)‖ * (2 / π * ‖Fb τ z‖) = 2 * (‖(τ : ℂ)‖ * ‖Fb τ z‖) := by
        field_simp [hpi_ne]
      have heq2 : (2 / π) * (π * (R + 1) * K_fb) * Real.exp (-π * z.im) =
          2 * ((R + 1) * K_fb * Real.exp (-π * z.im)) := by field_simp [hpi_ne]
      rw [heq1, heq2]; linarith only [hτFb]
    have hC0_eq : (2 / π) * (81 * K_h4 + CL * K_fb + K_ps) * Real.exp (-π * z.im) +
        (2 / π) * (π * (R + 1) * K_fb) * Real.exp (-π * z.im) = C₀ * Real.exp (-π * z.im) := by
      simp only [C₀]; ring
    linarith only [ht, hAMinus, hterm, hC0_eq]
  have hpos_e : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have hpi : 0 < π := Real.pi_pos
  have hKh4_nn : 0 ≤ 81 * K_h4 := by positivity
  have hKfb_nn : 0 ≤ K_fb := by positivity
  have hKps_nn : 0 ≤ K_ps := by positivity
  have hCL_nn : 0 ≤ CL := hCL.le
  have h1_le : (1 : ℝ) ≤ CL + π * (R + 1) := by
    have : 3 < π := by linarith only [Real.pi_gt_d2]
    nlinarith only [this, hR, hCL_nn]
  refine ⟨?_, ?_, hPhiMinus⟩
  · exact hAMinus.trans (mul_le_mul_of_nonneg_right (by
      change (2 / π) * (81 * K_h4 + CL * K_fb + K_ps) ≤
        (2 / π) * (81 * K_h4 + (CL + π * (R + 1)) * K_fb + K_ps)
      gcongr; nlinarith only [hpi, hR, hKfb_nn]) hpos_e.le)
  · exact hBMinus.trans (mul_le_mul_of_nonneg_right (by
      change (2 / π) * K_fb ≤ (2 / π) * (81 * K_h4 + (CL + π * (R + 1)) * K_fb + K_ps)
      gcongr; nlinarith only [hKh4_nn, hKps_nn, hKfb_nn, h1_le]) hpos_e.le)

/-- **Master algebraic consumer:** given `1/2 ≤ τ.im`, `1/2 ≤ z.im`, `|τ.re| ≤ R`, and
`DenomLowerBound c τ z`, all six generating kernels decay like `O(exp (-π Im z))` uniformly. -/
theorem kernel_bounds_of_denom_bounds {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ z : ℍ, 1 / 2 ≤ τ.im → 1 / 2 ≤ z.im → |τ.re| ≤ R →
      DenomLowerBound c τ z →
      ‖APlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiPlus τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiMinus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨C₁, hC₁, hP⟩ := kernel_plus_bounds_of_denom_bounds hR hc
  obtain ⟨C₂, hC₂, hM⟩ := kernel_minus_bounds_of_denom_bounds hR hc
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun τ z hτ hz hre hD => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hP τ z hτ hz hre hD
  obtain ⟨h4, h5, h6⟩ := hM τ z hτ hz hre hD
  have he : 0 ≤ Real.exp (-π * z.im) := (Real.exp_pos _).le
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
    h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
    h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
    h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
    h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩

/-! #### Section 3C: Continuity, holomorphy, orbit geometry, MMP, and exported contour bounds -/

/-- Set of pairs `(τ, z) ∈ ℍ × ℍ` whose `SL(2, ℤ)`-orbits are disjoint. -/
def orbitDisjointSet : Set (ℍ × ℍ) :=
  {p : ℍ × ℍ | ∀ γ : SL(2, ℤ), p.2 ≠ γ • p.1}

private lemma continuous_of_differentiableOn {f : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet) : Continuous f := by
  have h : f = (f ∘ ofComplex) ∘ UpperHalfPlane.coe := by ext z; simp
  rw [h]
  exact hf.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos

private lemma continuous_E2 : Continuous E2 := continuous_of_differentiableOn differentiableOn_E2
private lemma continuous_E₄ : Continuous E₄ := continuous_of_differentiableOn differentiableOn_E₄
private lemma continuous_E₆ : Continuous E₆ := continuous_of_differentiableOn differentiableOn_E₆
private lemma continuous_discriminant : Continuous (fun z : ℍ => ModularForm.discriminant z) :=
  continuous_of_differentiableOn differentiableOn_discriminant
private lemma continuous_theta3 : Continuous theta3 :=
  continuous_of_differentiableOn differentiableOn_theta3
private lemma continuous_theta4 : Continuous theta4 :=
  continuous_of_differentiableOn differentiableOn_theta4
private lemma continuous_psi0 : Continuous psi0 :=
  continuous_of_differentiableOn differentiableOn_psi0
private lemma continuous_L : Continuous L := continuous_of_differentiableOn differentiableOn_L
private lemma continuous_L_S : Continuous L_S := continuous_of_differentiableOn differentiableOn_L_S

private lemma continuous_vadd_one : Continuous (fun z : ℍ => (1 : ℝ) +ᵥ z) := by
  have h : (fun z : ℍ => (1 : ℝ) +ᵥ z) = fun z : ℍ => ModularGroup.T • z := by
    ext z; exact (UpperHalfPlane.modular_T_smul z).symm ▸ rfl
  rw [h]
  exact continuous_const_smul (ModularGroup.T : GL (Fin 2) ℝ)

private lemma continuousOn_plus_kernels :
    ContinuousOn (fun p : ℍ × ℍ => APlusKer p.1 p.2) orbitDisjointSet ∧
    ContinuousOn (fun p : ℍ × ℍ => BPlusKer p.1 p.2) orbitDisjointSet ∧
    ContinuousOn (fun p : ℍ × ℍ => PhiPlus p.1 p.2) orbitDisjointSet := by
  have hden : ContinuousOn (fun p : ℍ × ℍ => jInv p.1 - jInv p.2) orbitDisjointSet :=
    continuous_denom1.continuousOn
  have hden_ne : ∀ p ∈ orbitDisjointSet, jInv p.1 - jInv p.2 ≠ 0 :=
    fun p hp => (denom_ne_zero_of_orbit_disjoint hp).1
  have hH6 : ContinuousOn (fun p : ℍ × ℍ => H6 p.1 p.2) orbitDisjointSet := by
    unfold H6
    exact (((continuous_E₆.comp continuous_fst).mul ((continuous_E₄.comp continuous_snd).pow 2)).div
      (continuous_discriminant.comp continuous_snd)
      (fun p => ModularForm.discriminant_ne_zero p.2)).continuousOn.div hden hden_ne
  have hH4 : ContinuousOn (fun p : ℍ × ℍ => H4 p.1 p.2) orbitDisjointSet := by
    unfold H4
    exact ((((continuous_E₄.comp continuous_fst).mul (continuous_E₄.comp continuous_snd)).mul
      (continuous_E₆.comp continuous_snd)).div (continuous_discriminant.comp continuous_snd)
      (fun p => ModularForm.discriminant_ne_zero p.2)).continuousOn.div hden hden_ne
  have hH2 : ContinuousOn (fun p : ℍ × ℍ => H2 p.1 p.2) orbitDisjointSet := by
    unfold H2
    exact ((((continuous_E₄.comp continuous_fst).pow 2).mul (continuous_E₆.comp continuous_fst)).div
      (continuous_discriminant.comp continuous_fst)
      (fun p => ModularForm.discriminant_ne_zero p.1)).continuousOn.div hden hden_ne
  have hGa : ContinuousOn (fun p : ℍ × ℍ => Ga p.1 p.2) orbitDisjointSet := by
    unfold Ga
    exact (((continuous_E2.comp continuous_snd).continuousOn.mul hH4).sub
      ((continuous_E2.comp continuous_fst).continuousOn.mul hH2)).add
      (continuous_E₄.comp continuous_fst).continuousOn
  have hGb : ContinuousOn (fun p : ℍ × ℍ => Gb p.1 p.2) orbitDisjointSet := by
    unfold Gb
    have t1 : ContinuousOn (fun p : ℍ × ℍ => E2 p.2 ^ 2 * H6 p.1 p.2) orbitDisjointSet :=
      ((continuous_E2.comp continuous_snd).pow 2).continuousOn.mul hH6
    have t2 : ContinuousOn (fun p : ℍ × ℍ => 2 * E2 p.1 * E2 p.2 * H4 p.1 p.2) orbitDisjointSet :=
      (((continuous_const (y := (2 : ℂ))).mul (continuous_E2.comp continuous_fst)).mul
        (continuous_E2.comp continuous_snd)).continuousOn.mul hH4
    have t3 : ContinuousOn (fun p : ℍ × ℍ => E2 p.1 ^ 2 * H2 p.1 p.2) orbitDisjointSet :=
      ((continuous_E2.comp continuous_fst).pow 2).continuousOn.mul hH2
    have t4 : ContinuousOn (fun p : ℍ × ℍ => E₆ p.1 - 2 * E2 p.1 * E₄ p.1) orbitDisjointSet :=
      ((continuous_E₆.comp continuous_fst).sub
        (((continuous_const (y := (2 : ℂ))).mul (continuous_E2.comp continuous_fst)).mul
          (continuous_E₄.comp continuous_fst))).continuousOn
    exact ((t1.sub t2).add t3).add t4
  have hA : ContinuousOn (fun p : ℍ × ℍ => APlusKer p.1 p.2) orbitDisjointSet := by
    unfold APlusKer; exact continuousOn_const.mul hGa
  have hB : ContinuousOn (fun p : ℍ × ℍ => BPlusKer p.1 p.2) orbitDisjointSet := by
    unfold BPlusKer; exact continuousOn_const.mul hGb
  refine ⟨hA, hB, ?_⟩
  unfold PhiPlus
  exact hA.add ((continuousOn_const.mul
    (UpperHalfPlane.continuous_coe.comp continuous_fst).continuousOn).mul hB)

private lemma continuousOn_minus_kernels :
    ContinuousOn (fun p : ℍ × ℍ => AMinusKer p.1 p.2) orbitDisjointSet ∧
    ContinuousOn (fun p : ℍ × ℍ => BMinusKer p.1 p.2) orbitDisjointSet ∧
    ContinuousOn (fun p : ℍ × ℍ => PhiMinus p.1 p.2) orbitDisjointSet := by
  have hH4 : ContinuousOn (fun p : ℍ × ℍ => H4 p.1 p.2) orbitDisjointSet := by
    unfold H4
    exact ((((continuous_E₄.comp continuous_fst).mul (continuous_E₄.comp continuous_snd)).mul
      (continuous_E₆.comp continuous_snd)).div (continuous_discriminant.comp continuous_snd)
      (fun p => ModularForm.discriminant_ne_zero p.2)).continuousOn.div
      continuous_denom1.continuousOn (fun p hp => (denom_ne_zero_of_orbit_disjoint hp).1)
  have hM0 : ContinuousOn (fun p : ℍ × ℍ => M0 p.1 p.2)
      {p : ℍ × ℍ | K2 p.1 - K2 p.2 ≠ 0} := by
    unfold M0
    exact ((((continuous_theta3.comp continuous_fst).pow 4).mul
      ((continuous_theta4.comp continuous_fst).pow 4)).mul
      (continuous_psi0.comp continuous_snd)).continuousOn.div
      ((continuous_K2.comp continuous_fst).sub (continuous_K2.comp continuous_snd)).continuousOn
      fun _ hp => hp
  have hQ0 : ContinuousOn (fun p : ℍ × ℍ => Q0 p.1 p.2) orbitDisjointSet := by
    unfold Q0
    refine ((UpperHalfPlane.continuous_coe.comp continuous_snd).pow 2).continuousOn.mul ?_
    refine hM0.comp (continuous_fst.prodMk (continuous_S_smul.comp continuous_snd)).continuousOn ?_
    intro p hp
    exact left_ne_zero_of_mul (denom_ne_zero_of_orbit_disjoint hp).2.1
  have hQ01 : ContinuousOn (fun p : ℍ × ℍ => Q0 p.1 ((1 : ℝ) +ᵥ p.2)) orbitDisjointSet := by
    unfold Q0
    refine ((UpperHalfPlane.continuous_coe.comp
      (continuous_vadd_one.comp continuous_snd)).pow 2).continuousOn.mul ?_
    refine hM0.comp (continuous_fst.prodMk (continuous_ST_smul.comp continuous_snd)).continuousOn ?_
    intro p hp
    exact right_ne_zero_of_mul (denom_ne_zero_of_orbit_disjoint hp).2.1
  have hFb : ContinuousOn (fun p : ℍ × ℍ => Fb p.1 p.2) orbitDisjointSet := by
    unfold Fb; exact hQ0.neg.add hQ01
  have hPS : ContinuousOn (fun p : ℍ × ℍ => PS p.1 p.2) orbitDisjointSet := by
    unfold PS
    refine (((UpperHalfPlane.continuous_coe.comp continuous_fst).pow 4).continuousOn.inv₀
      (fun p _ => pow_ne_zero 4 p.1.ne_zero)).mul ?_
    refine hFb.comp ((continuous_S_smul.comp continuous_fst).prodMk continuous_snd).continuousOn ?_
    intro p hp γ heq
    exact hp (γ * ModularGroup.S) (by rwa [mul_smul])
  have hA : ContinuousOn (fun p : ℍ × ℍ => AMinusKer p.1 p.2) orbitDisjointSet := by
    unfold AMinusKer P0
    have t1 := (continuous_L_S.comp continuous_snd).continuousOn.mul hH4
    have t2 : ContinuousOn (fun p : ℍ × ℍ => (L p.1 - π * I * (p.1 : ℂ)) * Fb p.1 p.2)
        orbitDisjointSet :=
      ((continuous_L.comp continuous_fst).sub
        ((continuous_const (y := (π * I : ℂ))).mul
          (UpperHalfPlane.continuous_coe.comp continuous_fst))).continuousOn.mul hFb
    have t3 := (continuous_L_S.comp continuous_fst).continuousOn.mul hPS
    exact continuousOn_const.mul ((t1.add t2).add t3)
  have hB : ContinuousOn (fun p : ℍ × ℍ => BMinusKer p.1 p.2) orbitDisjointSet := by
    unfold BMinusKer P0; exact continuousOn_const.mul hFb
  refine ⟨hA, hB, ?_⟩
  unfold PhiMinus
  exact hA.add ((continuousOn_const.mul
    (UpperHalfPlane.continuous_coe.comp continuous_fst).continuousOn).mul hB)

private lemma differentiableOn_comp_S {f : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet) :
    DifferentiableOn ℂ (fun w => f (ModularGroup.S • ofComplex w)) upperHalfPlaneSet := by
  intro w hw
  have hw_ne : w ≠ 0 := fun h => by
    have : 0 < w.im := hw; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hneg : (-w)⁻¹ ∈ upperHalfPlaneSet := by
    change 0 < (-w)⁻¹.im
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr (neg_ne_zero.mpr hw_ne))
  have hev : (fun u => f (ModularGroup.S • ofComplex u)) =ᶠ[𝓝 w]
      ((f ∘ ofComplex) ∘ fun u : ℂ => (-u)⁻¹) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    simp only [Function.comp_apply, S_ofComplex_eq hu]
  have h1 : DifferentiableAt ℂ (f ∘ ofComplex) (-w)⁻¹ :=
    hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hneg)
  have h2 : DifferentiableAt ℂ (fun u : ℂ => (-u)⁻¹) w :=
    (differentiableAt_id.neg).inv (neg_ne_zero.mpr hw_ne)
  exact ((h1.comp w h2).congr_of_eventuallyEq hev).differentiableWithinAt

/-- Complex differentiability in `z` of all six generating kernels off the `SL(2, ℤ)`-orbit of `τ`.
-/
theorem differentiableAt_kernels_z_of_orbit_disjoint {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => APlusKer τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => BPlusKer τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => PhiPlus τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => AMinusKer τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => BMinusKer τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => PhiMinus τ (ofComplex w)) (z : ℂ) := by
  have hzU : upperHalfPlaneSet ∈ 𝓝 (z : ℂ) := isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
  obtain ⟨hj_ne, hK_ne, hKS_ne⟩ := denom_ne_zero_of_orbit_disjoint hdisj
  have hd_j : DifferentiableAt ℂ (fun w => jInv τ - jInv (ofComplex w)) (z : ℂ) :=
    (differentiableAt_const _).sub (differentiableOn_jInv.differentiableAt hzU)
  have hj_ne' : jInv τ - jInv (ofComplex (z : ℂ)) ≠ 0 := by simpa using hj_ne
  have hd_E2 := differentiableOn_E2.differentiableAt hzU
  have hd_E4 := differentiableOn_E₄.differentiableAt hzU
  have hd_E6 := differentiableOn_E₆.differentiableAt hzU
  have hd_Δ := differentiableOn_discriminant.differentiableAt hzU
  have hΔ_ne : ModularForm.discriminant (ofComplex (z : ℂ)) ≠ 0 := by
    simpa using ModularForm.discriminant_ne_zero z
  have hd_H6 : DifferentiableAt ℂ (fun w => H6 τ (ofComplex w)) (z : ℂ) :=
    (((differentiableAt_const (E₆ τ)).mul (hd_E4.pow 2)).div hd_Δ hΔ_ne).div hd_j hj_ne'
  have hd_H4 : DifferentiableAt ℂ (fun w => H4 τ (ofComplex w)) (z : ℂ) :=
    ((((differentiableAt_const (E₄ τ)).mul hd_E4).mul hd_E6).div hd_Δ hΔ_ne).div hd_j hj_ne'
  have hd_H2 : DifferentiableAt ℂ (fun w => H2 τ (ofComplex w)) (z : ℂ) :=
    (differentiableAt_const _).div hd_j hj_ne'
  have hd_Ga : DifferentiableAt ℂ (fun w => Ga τ (ofComplex w)) (z : ℂ) :=
    ((hd_E2.mul hd_H4).sub ((differentiableAt_const _).mul hd_H2)).add (differentiableAt_const _)
  have hd_Gb : DifferentiableAt ℂ (fun w => Gb τ (ofComplex w)) (z : ℂ) :=
    ((((hd_E2.pow 2).mul hd_H6).sub (((differentiableAt_const _).mul hd_E2).mul hd_H4)).add
      ((differentiableAt_const _).mul hd_H2)).add (differentiableAt_const _)
  have hd_AP : DifferentiableAt ℂ (fun w => APlusKer τ (ofComplex w)) (z : ℂ) :=
    (differentiableAt_const _).mul hd_Ga
  have hd_BP : DifferentiableAt ℂ (fun w => BPlusKer τ (ofComplex w)) (z : ℂ) :=
    (differentiableAt_const _).mul hd_Gb
  have hd_PP : DifferentiableAt ℂ (fun w => PhiPlus τ (ofComplex w)) (z : ℂ) :=
    hd_AP.add ((differentiableAt_const _).mul hd_BP)
  have hd_Fb : DifferentiableAt ℂ (fun w => Fb τ (ofComplex w)) (z : ℂ) :=
    (differentiableAt_Q0_of_ne (sub_ne_zero.mp (left_ne_zero_of_mul hK_ne))).neg.add
      (differentiableAt_Q0_vadd_one_of_ne (sub_ne_zero.mp (right_ne_zero_of_mul hK_ne)))
  have hd_PS : DifferentiableAt ℂ (fun w => PS τ (ofComplex w)) (z : ℂ) :=
    (differentiableAt_const _).mul
      ((differentiableAt_Q0_of_ne (sub_ne_zero.mp (left_ne_zero_of_mul hKS_ne))).neg.add
        (differentiableAt_Q0_vadd_one_of_ne (sub_ne_zero.mp (right_ne_zero_of_mul hKS_ne))))
  have hd_LS := differentiableOn_L_S.differentiableAt hzU
  have hd_AM : DifferentiableAt ℂ (fun w => AMinusKer τ (ofComplex w)) (z : ℂ) :=
    (differentiableAt_const _).mul
      (((hd_LS.mul hd_H4).add ((differentiableAt_const _).mul hd_Fb)).add
        ((differentiableAt_const _).mul hd_PS))
  have hd_BM : DifferentiableAt ℂ (fun w => BMinusKer τ (ofComplex w)) (z : ℂ) :=
    (differentiableAt_const _).mul hd_Fb
  have hd_PM : DifferentiableAt ℂ (fun w => PhiMinus τ (ofComplex w)) (z : ℂ) :=
    hd_AM.add ((differentiableAt_const _).mul hd_BM)
  exact ⟨hd_AP, hd_BP, hd_PP, hd_AM, hd_BM, hd_PM⟩

/-- Complex differentiability in `τ` of all six generating kernels off the `SL(2, ℤ)`-orbit of `z`.
-/
theorem differentiableAt_kernels_tau_of_orbit_disjoint {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => APlusKer (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => BPlusKer (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => PhiPlus (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => AMinusKer (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => BMinusKer (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => PhiMinus (ofComplex w) z) (τ : ℂ) := by
  have hτU : upperHalfPlaneSet ∈ 𝓝 (τ : ℂ) := isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  obtain ⟨hj_ne, hK_ne, hKS_ne⟩ := denom_ne_zero_of_orbit_disjoint hdisj
  have hd_coe : DifferentiableAt ℂ (fun w : ℂ => (ofComplex w : ℂ)) (τ : ℂ) := by
    refine differentiableAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hτU] with w hw
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hw)
  have hd_j : DifferentiableAt ℂ (fun w => jInv (ofComplex w) - jInv z) (τ : ℂ) :=
    (differentiableOn_jInv.differentiableAt hτU).sub (differentiableAt_const _)
  have hj_ne' : jInv (ofComplex (τ : ℂ)) - jInv z ≠ 0 := by simpa using hj_ne
  have hd_E2 := differentiableOn_E2.differentiableAt hτU
  have hd_E4 := differentiableOn_E₄.differentiableAt hτU
  have hd_E6 := differentiableOn_E₆.differentiableAt hτU
  have hd_Δ := differentiableOn_discriminant.differentiableAt hτU
  have hΔ_ne : ModularForm.discriminant (ofComplex (τ : ℂ)) ≠ 0 := by
    simpa using ModularForm.discriminant_ne_zero τ
  have hd_H6 : DifferentiableAt ℂ (fun w => H6 (ofComplex w) z) (τ : ℂ) :=
    (((hd_E6.mul (differentiableAt_const _)).div_const _)).div hd_j hj_ne'
  have hd_H4 : DifferentiableAt ℂ (fun w => H4 (ofComplex w) z) (τ : ℂ) :=
    ((((hd_E4.mul (differentiableAt_const _)).mul (differentiableAt_const _)).div_const _)).div
      hd_j hj_ne'
  have hd_H2 : DifferentiableAt ℂ (fun w => H2 (ofComplex w) z) (τ : ℂ) :=
    (((hd_E4.pow 2).mul hd_E6).div hd_Δ hΔ_ne).div hd_j hj_ne'
  have hd_Ga : DifferentiableAt ℂ (fun w => Ga (ofComplex w) z) (τ : ℂ) :=
    (((differentiableAt_const _).mul hd_H4).sub (hd_E2.mul hd_H2)).add hd_E4
  have hd_Gb : DifferentiableAt ℂ (fun w => Gb (ofComplex w) z) (τ : ℂ) :=
    ((((differentiableAt_const _).mul hd_H6).sub
      ((((differentiableAt_const _).mul hd_E2).mul (differentiableAt_const _)).mul hd_H4)).add
      ((hd_E2.pow 2).mul hd_H2)).add
      (hd_E6.sub (((differentiableAt_const _).mul hd_E2).mul hd_E4))
  have hd_AP : DifferentiableAt ℂ (fun w => APlusKer (ofComplex w) z) (τ : ℂ) :=
    (differentiableAt_const _).mul hd_Ga
  have hd_BP : DifferentiableAt ℂ (fun w => BPlusKer (ofComplex w) z) (τ : ℂ) :=
    (differentiableAt_const _).mul hd_Gb
  have hd_PP : DifferentiableAt ℂ (fun w => PhiPlus (ofComplex w) z) (τ : ℂ) :=
    hd_AP.add (((differentiableAt_const _).mul hd_coe).mul hd_BP)
  have hd_t3 := differentiableOn_theta3.differentiableAt hτU
  have hd_t4 := differentiableOn_theta4.differentiableAt hτU
  have hd_K2 := differentiableOn_K2.differentiableAt hτU
  have hd_M0 : ∀ u : ℍ, K2 τ - K2 u ≠ 0 →
      DifferentiableAt ℂ (fun w => M0 (ofComplex w) u) (τ : ℂ) := fun u hu => by
    unfold M0
    exact (((hd_t3.pow 4).mul (hd_t4.pow 4)).mul (differentiableAt_const _)).div
      (hd_K2.sub (differentiableAt_const _)) (by simpa using hu)
  have hd_Fb : DifferentiableAt ℂ (fun w => Fb (ofComplex w) z) (τ : ℂ) := by
    unfold Fb Q0
    exact ((differentiableAt_const _).mul (hd_M0 _ (left_ne_zero_of_mul hK_ne))).neg.add
      ((differentiableAt_const _).mul (hd_M0 _ (right_ne_zero_of_mul hK_ne)))
  have hd_t3S := (differentiableOn_comp_S differentiableOn_theta3).differentiableAt hτU
  have hd_t4S := (differentiableOn_comp_S differentiableOn_theta4).differentiableAt hτU
  have hd_K2S := differentiableOn_K2_S.differentiableAt hτU
  have hd_M0S : ∀ u : ℍ, K2 (ModularGroup.S • τ) - K2 u ≠ 0 →
      DifferentiableAt ℂ (fun w => M0 (ModularGroup.S • ofComplex w) u) (τ : ℂ) := fun u hu => by
    unfold M0
    exact (((hd_t3S.pow 4).mul (hd_t4S.pow 4)).mul (differentiableAt_const _)).div
      (hd_K2S.sub (differentiableAt_const _)) (by simpa using hu)
  have hd_FbS : DifferentiableAt ℂ (fun w => Fb (ModularGroup.S • ofComplex w) z) (τ : ℂ) := by
    unfold Fb Q0
    exact ((differentiableAt_const _).mul (hd_M0S _ (left_ne_zero_of_mul hKS_ne))).neg.add
      ((differentiableAt_const _).mul (hd_M0S _ (right_ne_zero_of_mul hKS_ne)))
  have hd_PS : DifferentiableAt ℂ (fun w => PS (ofComplex w) z) (τ : ℂ) := by
    unfold PS
    exact ((hd_coe.pow 4).inv (by simpa using pow_ne_zero 4 τ.ne_zero)).mul hd_FbS
  have hd_L := differentiableOn_L.differentiableAt hτU
  have hd_LS := differentiableOn_L_S.differentiableAt hτU
  have hd_AM : DifferentiableAt ℂ (fun w => AMinusKer (ofComplex w) z) (τ : ℂ) :=
    (differentiableAt_const _).mul
      ((((differentiableAt_const _).mul hd_H4).add
        ((hd_L.sub ((differentiableAt_const _).mul hd_coe)).mul hd_Fb)).add (hd_LS.mul hd_PS))
  have hd_BM : DifferentiableAt ℂ (fun w => BMinusKer (ofComplex w) z) (τ : ℂ) :=
    (differentiableAt_const _).mul hd_Fb
  have hd_PM : DifferentiableAt ℂ (fun w => PhiMinus (ofComplex w) z) (τ : ℂ) :=
    hd_AM.add (((differentiableAt_const _).mul hd_coe).mul hd_BM)
  exact ⟨hd_AP, hd_BP, hd_PP, hd_AM, hd_BM, hd_PM⟩

/-- Removable singularity of `APlusKer(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_APlusKer_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => APlusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨La, hLa⟩ := exists_tendsto_Ga_at_self h4 h6
  exact ⟨(I * π / 3) * La, tendsto_const_nhds.mul hLa⟩

/-- Removable singularity of `BPlusKer(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_BPlusKer_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => BPlusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨Lb, hLb⟩ := exists_tendsto_Gb_at_self h4 h6
  exact ⟨(-I * π / 18) * Lb, tendsto_const_nhds.mul hLb⟩

/-- Removable singularity of `BMinusKer(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_BMinusKer_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => BMinusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  have hFb : Tendsto (fun w => Fb τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 (Fb τ τ)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using
      (differentiableAt_Fb_at_self h4 h6).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
  exact ⟨(2 * I / π) * Fb τ τ, tendsto_const_nhds.mul hFb⟩

/-- Removable singularity of `AMinusKer(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_AMinusKer_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => AMinusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨Lp, hLp⟩ := exists_tendsto_PhiMinus_at_self h4 h6
  obtain ⟨Lb, hLb⟩ := exists_tendsto_BMinusKer_at_self h4 h6
  refine ⟨Lp - π * I * (τ : ℂ) * Lb, (hLp.sub (tendsto_const_nhds.mul hLb)).congr fun w => ?_⟩
  unfold PhiMinus; ring

/-- Structural classification of `SL(2, ℤ)`-orbit points with `Im > 25/46` for `τ` in the
central strip `|Re τ| ≤ 2/25, Im τ ≥ 7/10`: every such point is an integer translate of `τ`
or of `S • τ`. -/
theorem sl2z_orbit_of_strip_im_gt {τ : ℍ} (him : 7 / 10 ≤ τ.im) (hre : |τ.re| ≤ 2 / 25)
    (γ : SL(2, ℤ)) (hw : 25 / 46 < (γ • τ).im) :
    ∃ m : ℤ, γ • τ = (m : ℝ) +ᵥ τ ∨ γ • τ = (m : ℝ) +ᵥ (ModularGroup.S • τ) := by
  obtain ⟨hDpos, _, him_eq⟩ := sl2z_re_im_eq γ τ
  rw [him_eq] at hw
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
  by_cases hc0 : γ 1 0 = 0
  · rw [hc0, mul_zero, sub_zero] at hdet
    have hd_cases : (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
    refine ⟨γ 0 1 * γ 1 1, Or.inl ?_⟩
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd]
    rcases hd_cases with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> simp [ha, hd, hc0] <;> ring
  · have hc_abs : |(γ 1 0 : ℤ)| = 1 := by
      by_contra hne1
      have hc2 : (2 : ℤ) ≤ |γ 1 0| := by have h1 := Int.one_le_abs hc0; omega
      have hc2_int : (4 : ℤ) ≤ (γ 1 0) ^ 2 := by nlinarith [sq_abs (γ 1 0)]
      have hc2R : (4 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by exact_mod_cast hc2_int
      have hDge : 4 * τ.im ^ 2 ≤
          ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
        nlinarith [sq_nonneg ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)), sq_pos_of_pos τ.im_pos]
      rw [lt_div_iff₀ hDpos] at hw
      nlinarith
    have hc2_int : (γ 1 0) ^ 2 = 1 := by nlinarith [sq_abs (γ 1 0), hc_abs]
    have hc2 : ((γ 1 0 : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast hc2_int
    have hc_absR : |((γ 1 0 : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, hc_abs, Int.cast_one]
    have hd0 : γ 1 1 = 0 := by
      by_contra hdne
      have hd1 : (1 : ℝ) ≤ |((γ 1 1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hdne
      have hcx_le : |((γ 1 0 : ℤ) : ℝ) * τ.re| ≤ 2 / 25 := by
        rw [abs_mul, hc_absR, one_mul]; exact hre
      have hlin : (23 / 25 : ℝ) ≤ |((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)| := by
        have htri := abs_sub_abs_le_abs_sub ((γ 1 1 : ℤ) : ℝ) (-(((γ 1 0 : ℤ) : ℝ) * τ.re))
        rw [abs_neg, sub_neg_eq_add, add_comm] at htri; linarith
      have hsq : (23 / 25 : ℝ) ^ 2 ≤ (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)) ^ 2 := by
        nlinarith [sq_abs (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ))]
      have hDge : (23 / 25 : ℝ) ^ 2 + τ.im ^ 2 ≤
          ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
        rw [mul_pow, hc2, one_mul]; linarith
      rw [lt_div_iff₀ hDpos] at hw
      nlinarith [sq_nonneg (τ.im - 23 / 25)]
    rw [hd0, mul_zero, zero_sub] at hdet
    have hbc_cases : (γ 0 1 = -1 ∧ γ 1 0 = 1) ∨ (γ 0 1 = 1 ∧ γ 1 0 = -1) := by
      have : γ 0 1 * (-γ 1 0) = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, by omega⟩
      · exact Or.inl ⟨h1, by omega⟩
    refine ⟨γ 0 0 * γ 1 0, Or.inr ?_⟩
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd, coe_S_smul]
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    rcases hbc_cases with ⟨hb, hc'⟩ | ⟨hb, hc'⟩
    · simp [hb, hc', hd0]; field_simp [hτ0]
    · simp [hb, hc', hd0]; field_simp [hτ0]; ring

/-- If `Im τ ≥ 11/10` and `10/11 < Im w < 11/10`, then `w` is `SL(2, ℤ)`-orbit-disjoint from `τ`. -/
theorem orbit_disjoint_of_im_between_hi {τ w : ℍ} (hτ : 11 / 10 ≤ τ.im)
    (hw1 : 10 / 11 < w.im) (hw2 : w.im < 11 / 10) (γ : SL(2, ℤ)) :
    w ≠ γ • τ := by
  intro heq
  obtain ⟨hDpos, _, him⟩ := sl2z_re_im_eq γ τ
  rw [← heq] at him
  by_cases hc : γ 1 0 = 0
  · have hdet := γ.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hd2 : ((γ 1 1 : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    have hD1 : ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 = 1 := by
      simp [hc, hd2]
    rw [hD1, div_one] at him; linarith
  · have hc2 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by nlinarith [Int.one_le_abs hc, sq_abs (γ 1 0)]
      exact_mod_cast h1
    have hDge : τ.im ^ 2 ≤
        ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
      nlinarith [sq_nonneg ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)), sq_pos_of_pos τ.im_pos]
    have hle : w.im ≤ 1 / τ.im := by
      rw [him, div_le_div_iff₀ hDpos τ.im_pos]; nlinarith
    have hinv : 1 / τ.im ≤ 10 / 11 := by rw [div_le_iff₀ τ.im_pos]; linarith
    linarith

/-- If `7/10 ≤ Im τ ≤ 7/5` and `Im w > 10/7`, then `w` is `SL(2, ℤ)`-orbit-disjoint from `τ`. -/
theorem orbit_disjoint_of_im_gt_ten_sevenths {τ w : ℍ} (hτ1 : 7 / 10 ≤ τ.im) (hτ2 : τ.im ≤ 7 / 5)
    (hw : 10 / 7 < w.im) (γ : SL(2, ℤ)) :
    w ≠ γ • τ := by
  intro heq
  have hle := sl2z_im_le_max γ τ
  rw [← heq] at hle
  have hinv : 1 / τ.im ≤ 10 / 7 := by rw [div_le_iff₀ τ.im_pos]; linarith
  have hmax : max τ.im (1 / τ.im) ≤ 10 / 7 := max_le (by linarith) hinv
  linarith

private lemma S_smul_im_gt_of_lo_box {τ : ℍ} (hre : |τ.re| ≤ 2 / 25)
    (hτ1 : 7 / 10 ≤ τ.im) (hτ2 : τ.im ≤ 7 / 5) :
    7 / 10 ≤ (ModularGroup.S • τ).im := by
  have him : (ModularGroup.S • τ).im = τ.im / (τ.re ^ 2 + τ.im ^ 2) := by
    rw [UpperHalfPlane.modular_S_smul]
    change ((-(τ : ℂ))⁻¹).im = _
    rw [Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg, Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
  rw [him, le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos τ.im_pos))]
  have hre2 : τ.re ^ 2 ≤ (2 / 25 : ℝ) ^ 2 := by nlinarith [sq_abs τ.re, abs_nonneg τ.re]
  nlinarith [mul_nonneg (sub_nonneg.mpr hτ1) (sub_nonneg.mpr hτ2)]

/-- If `|Re τ| ≤ 2/25`, `7/10 ≤ Im τ ≤ 7/5`, and `25/46 < Im w < 7/10`, then `w` is
`SL(2, ℤ)`-orbit-disjoint from `τ`. -/
theorem orbit_disjoint_strip_lo_im_band {τ w : ℍ} (hre : |τ.re| ≤ 2 / 25)
    (hτ1 : 7 / 10 ≤ τ.im) (hτ2 : τ.im ≤ 7 / 5) (hw1 : 25 / 46 < w.im) (hw2 : w.im < 7 / 10)
    (γ : SL(2, ℤ)) :
    w ≠ γ • τ := by
  intro heq
  obtain ⟨m, hm | hm⟩ := sl2z_orbit_of_strip_im_gt hτ1 hre γ (by rwa [← heq])
  · have : w.im = τ.im := by rw [heq, hm]; simp
    linarith
  · have : w.im = (ModularGroup.S • τ).im := by rw [heq, hm]; simp
    linarith [S_smul_im_gt_of_lo_box hre hτ1 hτ2]

/-- Inside the center MMP rectangle `{|Re w| < 2/5, Im w > 10/11}` for
`|Re τ| ≤ 2/25, Im τ ≥ 11/10`, the ONLY `SL(2, ℤ)`-orbit point of `τ` is `τ` itself. -/
theorem orbit_in_center_rect_hi {τ w : ℍ} (hre : |τ.re| ≤ 2 / 25) (hτ : 11 / 10 ≤ τ.im)
    (hwre : |w.re| < 2 / 5) (hwim : 10 / 11 < w.im) {γ : SL(2, ℤ)} (heq : w = γ • τ) :
    w = τ := by
  obtain ⟨m, hm | hm⟩ := sl2z_orbit_of_strip_im_gt (by linarith) hre γ (by rw [← heq]; linarith)
  · have hre_eq : w.re = (m : ℝ) + τ.re := by rw [heq, hm]; simp
    have hm0 : m = 0 := by
      have habs : |(m : ℝ)| < 1 := by
        have h1 : |w.re - τ.re| ≤ |w.re| + |τ.re| := abs_sub w.re τ.re
        rw [show w.re - τ.re = (m : ℝ) by linarith] at h1
        linarith
      rw [← Int.cast_abs] at habs
      have hm_int : |m| < 1 := by exact_mod_cast habs
      have ⟨h1, h2⟩ := abs_lt.mp hm_int
      omega
    rw [heq, hm, hm0]; simp
  · have him_eq : w.im = (ModularGroup.S • τ).im := by rw [heq, hm]; simp
    have hS_le : (ModularGroup.S • τ).im ≤ 1 / τ.im := by
      have hSim : (ModularGroup.S • τ).im = τ.im / (τ.re ^ 2 + τ.im ^ 2) := by
        rw [UpperHalfPlane.modular_S_smul]
        change ((-(τ : ℂ))⁻¹).im = _
        rw [Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg, Complex.normSq_apply]
        simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
      rw [hSim, div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos τ.im_pos))
        τ.im_pos]
      nlinarith [sq_nonneg τ.re]
    have hinv : 1 / τ.im ≤ 10 / 11 := by rw [div_le_iff₀ τ.im_pos]; linarith
    linarith

/-- Inside the center MMP rectangle `{|Re w| < 2/5, Im w > 25/46}` for `|Re τ| ≤ 2/25`,
`7/10 ≤ Im τ ≤ 7/5`, the ONLY `SL(2, ℤ)`-orbit points of `τ` are `τ` and `S • τ`. -/
theorem orbit_in_center_rect_lo {τ w : ℍ} (hre : |τ.re| ≤ 2 / 25)
    (hτ1 : 7 / 10 ≤ τ.im) (_hτ2 : τ.im ≤ 7 / 5)
    (hwre : |w.re| < 2 / 5) (hwim : 25 / 46 < w.im) {γ : SL(2, ℤ)} (heq : w = γ • τ) :
    w = τ ∨ w = ModularGroup.S • τ := by
  obtain ⟨m, hm | hm⟩ := sl2z_orbit_of_strip_im_gt hτ1 hre γ (by rwa [← heq])
  · left
    have hre_eq : w.re = (m : ℝ) + τ.re := by rw [heq, hm]; simp
    have hm0 : m = 0 := by
      have habs : |(m : ℝ)| < 1 := by
        have h1 : |w.re - τ.re| ≤ |w.re| + |τ.re| := abs_sub w.re τ.re
        rw [show w.re - τ.re = (m : ℝ) by linarith] at h1; linarith
      rw [← Int.cast_abs] at habs
      have hm_int : |m| < 1 := by exact_mod_cast habs
      have ⟨h1, h2⟩ := abs_lt.mp hm_int
      omega
    rw [heq, hm, hm0]; simp
  · right
    have hre_eq : w.re = (m : ℝ) + (ModularGroup.S • τ).re := by rw [heq, hm]; simp
    have hSre : |(ModularGroup.S • τ).re| ≤ 17 / 100 := by
      have hSre_eq : (ModularGroup.S • τ).re = -τ.re / (τ.re ^ 2 + τ.im ^ 2) := by
        rw [UpperHalfPlane.modular_S_smul]
        change ((-(τ : ℂ))⁻¹).re = _
        rw [Complex.inv_re, Complex.neg_re, Complex.normSq_neg, Complex.normSq_apply]
        simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
      have hden_pos : 0 < τ.re ^ 2 + τ.im ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos τ.im_pos)
      rw [hSre_eq, abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg τ.re]
    have hm0 : m = 0 := by
      have habs : |(m : ℝ)| < 1 := by
        have h1 : |w.re - (ModularGroup.S • τ).re| ≤ |w.re| + |(ModularGroup.S • τ).re| :=
          abs_sub w.re (ModularGroup.S • τ).re
        rw [show w.re - (ModularGroup.S • τ).re = (m : ℝ) by linarith] at h1; linarith
      rw [← Int.cast_abs] at habs
      have hm_int : |m| < 1 := by exact_mod_cast habs
      have ⟨h1, h2⟩ := abs_lt.mp hm_int
      omega
    rw [heq, hm, hm0]; simp

/-- Finite removable-singularity extension on an open set `V ⊆ ℂ`. -/
private lemma exists_holomorphic_extension_finset {s : Finset ℂ} :
    ∀ {V : Set ℂ}, IsOpen V → ∀ {f : ℂ → ℂ},
      DifferentiableOn ℂ f (V \ (s : Set ℂ)) →
      (∀ c ∈ s, ∃ L : ℂ, Tendsto f (𝓝[≠] c) (𝓝 L)) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ ∀ w, w ∉ s → g w = f w := by
  induction s using Finset.induction_on with
  | empty =>
    intro V _ f hd _
    exact ⟨f, by simpa using hd, fun _ _ => rfl⟩
  | @insert c s' hc_not ih =>
    intro V hV f hd hlim
    have hV' : IsOpen (V \ {c}) := hV.sdiff isClosed_singleton
    have hd' : DifferentiableOn ℂ f ((V \ {c}) \ (s' : Set ℂ)) := by
      refine hd.mono fun w hw => ?_
      simp only [Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, not_or] at hw ⊢
      exact ⟨hw.1.1, hw.1.2, hw.2⟩
    obtain ⟨g₁, hg₁_diff, hg₁_eq⟩ :=
      ih hV' hd' (fun x hx => hlim x (Finset.mem_insert_of_mem hx))
    obtain ⟨L, hL⟩ := hlim c (Finset.mem_insert_self c s')
    by_cases hcV : c ∈ V
    · let g : ℂ → ℂ := Function.update g₁ c L
      have hg₁_tend : Tendsto g₁ (𝓝[≠] c) (𝓝 L) := by
        refine hL.congr' ?_
        have hopen_s' : IsOpen ((s' : Set ℂ)ᶜ) := s'.finite_toSet.isClosed.isOpen_compl
        have hc_s' : c ∈ (s' : Set ℂ)ᶜ := hc_not
        filter_upwards [nhdsWithin_le_nhds (hopen_s'.mem_nhds hc_s')] with w hw
        exact (hg₁_eq w hw).symm
      have hg_diff : DifferentiableOn ℂ g V := by
        rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hV.mem_nhds hcV)]
        refine ⟨hg₁_diff.congr fun w hw => Function.update_of_ne hw.2 L g₁, ?_⟩
        exact continuousAt_update_same.mpr hg₁_tend
      refine ⟨g, hg_diff, fun w hw => ?_⟩
      have hne : w ≠ c := fun h => hw (h ▸ Finset.mem_insert_self c s')
      have hns' : w ∉ s' := fun h => hw (Finset.mem_insert_of_mem h)
      simp only [g]
      rw [Function.update_of_ne hne, hg₁_eq w hns']
    · refine ⟨g₁, ?_, fun w hw => hg₁_eq w fun h => hw (Finset.mem_insert_of_mem h)⟩
      refine hg₁_diff.mono fun w hw => ⟨hw, fun h => hcV (h ▸ hw)⟩

/-- Boundary characterization of an open rectangle `Set.Ioo a b ×ℂ Set.Ioo y₁ y₂`. -/
private lemma mem_frontier_reProdIm_Ioo {a b y₁ y₂ : ℝ} (hab : a < b) (hy : y₁ < y₂) {w : ℂ}
    (hw : w ∈ frontier (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂)) :
    (w.re = a ∧ y₁ ≤ w.im ∧ w.im ≤ y₂) ∨
    (w.re = b ∧ y₁ ≤ w.im ∧ w.im ≤ y₂) ∨
    (a ≤ w.re ∧ w.re ≤ b ∧ w.im = y₁) ∨
    (a ≤ w.re ∧ w.re ≤ b ∧ w.im = y₂) := by
  have hopen : IsOpen (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hcl : closure (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂) = Set.Icc a b ×ℂ Set.Icc y₁ y₂ := by
    rw [closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hy.ne]
  rw [frontier, hopen.interior_eq, hcl] at hw
  obtain ⟨⟨⟨ha, hb⟩, ⟨hy1, hy2⟩⟩, hnot⟩ := hw
  by_cases h1 : w.re = a
  · exact Or.inl ⟨h1, hy1, hy2⟩
  · by_cases h2 : w.re = b
    · exact Or.inr (Or.inl ⟨h2, hy1, hy2⟩)
    · by_cases h3 : w.im = y₁
      · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, h3⟩))
      · by_cases h4 : w.im = y₂
        · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, h4⟩))
        · exfalso
          exact hnot ⟨⟨lt_of_le_of_ne ha (Ne.symm h1), lt_of_le_of_ne hb h2⟩,
            ⟨lt_of_le_of_ne hy1 (Ne.symm h3), lt_of_le_of_ne hy2 h4⟩⟩

/-- **Universal Maximum Modulus Principle on a rectangle with finitely many removable
singularities:** if `f` is holomorphic on `V \ s` (for open `V ⊇ [a, b] × [y₁, y₂]` and
`s ⊆ (a, b) × (y₁, y₂)` finite), has finite punctured limits at every `c ∈ s`, and satisfies
`‖f w‖ ≤ C` on `frontier ((a, b) × (y₁, y₂))`, then `‖f z‖ ≤ C` for all
`z ∈ ([a, b] × [y₁, y₂]) \ s`. -/
private lemma norm_le_of_mmp_rect_removable {a b y₁ y₂ C : ℝ} (hab : a < b) (hy : y₁ < y₂)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_sub : (Set.Icc a b ×ℂ Set.Icc y₁ y₂) ⊆ V)
    {s : Finset ℂ} (hs_in : ∀ c ∈ s, c ∈ Set.Ioo a b ×ℂ Set.Ioo y₁ y₂)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (V \ (s : Set ℂ)))
    (hf_lim : ∀ c ∈ s, ∃ L : ℂ, Tendsto f (𝓝[≠] c) (𝓝 L))
    (hbd : ∀ w ∈ frontier (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂), ‖f w‖ ≤ C)
    {z : ℂ} (hz : z ∈ Set.Icc a b ×ℂ Set.Icc y₁ y₂) (hz_not : z ∉ s) :
    ‖f z‖ ≤ C := by
  obtain ⟨g, hg_diff, hg_eq⟩ := exists_holomorphic_extension_finset hV_open hf_diff hf_lim
  let U : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo y₁ y₂
  have hopen : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hcl : closure U = Set.Icc a b ×ℂ Set.Icc y₁ y₂ := by
    rw [closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hy.ne]
  have hbdd : Bornology.IsBounded U :=
    Metric.isBounded_Ioo a b |>.reProdIm (Metric.isBounded_Ioo y₁ y₂)
  have hdiffcl : DiffContOnCl ℂ g U :=
    ⟨hg_diff.mono (subset_closure.trans (hcl ▸ hV_sub)),
      (hg_diff.mono (hcl ▸ hV_sub)).continuousOn⟩
  have hfront : ∀ w ∈ frontier U, ‖g w‖ ≤ C := fun w hw => by
    have hnotU : w ∉ U := by rw [frontier, hopen.interior_eq] at hw; exact hw.2
    have hnot_s : w ∉ s := fun h => hnotU (hs_in w h)
    rw [hg_eq w hnot_s]
    exact hbd w hw
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hdiffcl hfront
    (hcl.symm ▸ hz)
  rwa [hg_eq z hz_not] at hle

private lemma exists_bound_six_kernels_compact {K₁ K₂ : Set ℍ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hdisj : ∀ τ ∈ K₁, ∀ z ∈ K₂, ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ K₁, ∀ z ∈ K₂,
      ‖APlusKer τ z‖ ≤ C ∧ ‖BPlusKer τ z‖ ≤ C ∧ ‖PhiPlus τ z‖ ≤ C ∧
      ‖AMinusKer τ z‖ ≤ C ∧ ‖BMinusKer τ z‖ ≤ C ∧ ‖PhiMinus τ z‖ ≤ C := by
  have hK : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  have hsub : K₁ ×ˢ K₂ ⊆ orbitDisjointSet := fun p hp => hdisj p.1 hp.1 p.2 hp.2
  obtain ⟨c1, c2, c3⟩ := continuousOn_plus_kernels
  obtain ⟨c4, c5, c6⟩ := continuousOn_minus_kernels
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (c1.mono hsub)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (c2.mono hsub)
  obtain ⟨M3, hM3⟩ := hK.exists_bound_of_continuousOn (c3.mono hsub)
  obtain ⟨M4, hM4⟩ := hK.exists_bound_of_continuousOn (c4.mono hsub)
  obtain ⟨M5, hM5⟩ := hK.exists_bound_of_continuousOn (c5.mono hsub)
  obtain ⟨M6, hM6⟩ := hK.exists_bound_of_continuousOn (c6.mono hsub)
  set C := max 1 (max (max (max M1 M2) M3) (max (max M4 M5) M6))
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun τ hτ z hz => ?_⟩
  have hm : (τ, z) ∈ K₁ ×ˢ K₂ := ⟨hτ, hz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hM1 _ hm).trans ((((le_max_left _ _).trans (le_max_left _ _)).trans
      (le_max_left _ _)).trans (le_max_right _ _))
  · exact (hM2 _ hm).trans ((((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_max_left _ _)).trans (le_max_right _ _))
  · exact (hM3 _ hm).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  · exact (hM4 _ hm).trans ((((le_max_left _ _).trans (le_max_left _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _))
  · exact (hM5 _ hm).trans ((((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _))
  · exact (hM6 _ hm).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma dist_pm_third_int_gt {x : ℝ} (hx : x = -1 / 3 ∨ x = 1 / 3) (m : ℤ) :
    17 / 100 < |x - (m : ℝ)| := by
  rcases hx with rfl | rfl
  · by_cases hm : m ≤ -1
    · have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hm0 : (0 : ℤ) ≤ m := by omega
      have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      rw [abs_of_nonpos (by linarith)]; linarith
  · by_cases hm : m ≤ 0
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hm1 : (1 : ℤ) ≤ m := by omega
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      rw [abs_of_nonpos (by linarith)]; linarith

private lemma orbit_disjoint_of_re_pm_third {τ z : ℍ} (hre : |τ.re| ≤ 2 / 25)
    (hτ : 7 / 10 ≤ τ.im) (hz_re : z.re = -1 / 3 ∨ z.re = 1 / 3) (hz_im : 3 / 5 ≤ z.im)
    (γ : SL(2, ℤ)) : z ≠ γ • τ := by
  intro heq
  obtain ⟨m, hm⟩ := sl2z_re_dist_int_of_im_ge hτ hre γ (heq ▸ hz_im)
  rw [← heq] at hm
  linarith [dist_pm_third_int_gt hz_re m]

/-- Uniform kernel bounds on the horizontal contour line `Im w = 1, Re w ∈ [-1, 1]` for all
`τ` with `|Re τ| ≤ 1/2, Im τ ≥ 11/10`. -/
theorem exists_bound_on_line_one :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
        let w : ℍ := ⟨(s : ℂ) + I, by simp⟩
        ‖APlusKer τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖BPlusKer τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖PhiPlus τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖AMinusKer τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖BMinusKer τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖PhiMinus τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖g3Plus τ w‖ ≤ C ∧ ‖g3Minus τ w‖ ≤ C ∧
        ‖g3BPlus τ w‖ ≤ C ∧ ‖g3BMinus τ w‖ ≤ C := by
  let K_w : Set ℍ := boxSet (-1) 1 1 1
  let K_z : Set ℍ := (fun w : ℍ => ModularGroup.S • w) '' K_w
  have hKz_cpt : IsCompact K_z := (isCompact_boxSet zero_lt_one).image continuous_S_smul
  have hKz_im : ∀ z ∈ K_z, 1 / 2 ≤ z.im := by
    rintro _ ⟨w, ⟨h1, h2, h3, h4⟩, rfl⟩
    have hwim : w.im = 1 := le_antisymm h4 h3
    have hSim : (ModularGroup.S • w).im = w.im / (w.re ^ 2 + w.im ^ 2) := by
      rw [UpperHalfPlane.modular_S_smul]
      change ((-(w : ℂ))⁻¹).im = _
      rw [Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg, Complex.normSq_apply]
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
    rw [hSim, hwim, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg w.re]
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := -1 / 2) (b₁ := 1 / 2) (y₁ := 11 / 10)
    (by norm_num) hKz_cpt hKz_im fun τ _ _ hτ _ hwz γ => by
      rcases hwz with ⟨w, ⟨_, _, h3, h4⟩, rfl⟩
      intro heq
      have hw : w = (ModularGroup.S⁻¹ * γ) • τ := by
        rw [mul_smul, ← heq, inv_smul_smul]
      exact orbit_disjoint_of_im_between_hi hτ (by linarith) (by linarith) _ hw
  obtain ⟨C₀, hC₀, hK⟩ := kernel_bounds_of_denom_bounds (R := 1 / 2) (by norm_num) hc
  refine ⟨2 * C₀, by positivity, fun τ hre hτ s hs1 hs2 => ?_⟩
  let w : ℍ := ⟨(s : ℂ) + I, by simp⟩
  have hw_mem : w ∈ K_w := ⟨by simp [w, hs1], by simp [w, hs2], by simp [w], by simp [w]⟩
  have hSw_mem : ModularGroup.S • w ∈ K_z := ⟨w, hw_mem, rfl⟩
  have hre' := abs_le.mp hre
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hK τ (ModularGroup.S • w) (by linarith)
    (hKz_im _ hSw_mem) hre (hD τ (by linarith [hre'.1]) hre'.2 hτ _ hSw_mem)
  have hexp1 : Real.exp (-π * (ModularGroup.S • w).im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, (ModularGroup.S • w).im_pos])
  have h1' : ‖APlusKer τ (ModularGroup.S • w)‖ ≤ C₀ := by nlinarith
  have h2' : ‖BPlusKer τ (ModularGroup.S • w)‖ ≤ C₀ := by nlinarith
  have h3' : ‖PhiPlus τ (ModularGroup.S • w)‖ ≤ C₀ := by nlinarith
  have h4' : ‖AMinusKer τ (ModularGroup.S • w)‖ ≤ C₀ := by nlinarith
  have h5' : ‖BMinusKer τ (ModularGroup.S • w)‖ ≤ C₀ := by nlinarith
  have h6' : ‖PhiMinus τ (ModularGroup.S • w)‖ ≤ C₀ := by nlinarith
  have hw2 : ‖(w : ℂ)‖ ^ 2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hwr : (w : ℂ).re = s := by simp [w]
    have hwi : (w : ℂ).im = 1 := by simp [w]
    rw [hwr, hwi]; nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_,
    ?_⟩
  · unfold g3Plus; rw [norm_mul, norm_pow]; nlinarith [norm_nonneg (PhiPlus τ (ModularGroup.S • w))]
  · unfold g3Minus
    rw [norm_neg, norm_mul, norm_pow]; nlinarith [norm_nonneg (PhiMinus τ (ModularGroup.S • w))]
  · unfold g3BPlus
    rw [norm_mul, norm_pow]; nlinarith [norm_nonneg (BPlusKer τ (ModularGroup.S • w))]
  · unfold g3BMinus
    rw [norm_neg, norm_mul, norm_pow]; nlinarith [norm_nonneg (BMinusKer τ (ModularGroup.S • w))]

/-- Uniform kernel bounds on the horizontal contour line `Im w = 3/2, Re w ∈ [-1, 1]` for all
`τ` with `|Re τ| ≤ 1, 7/10 ≤ Im τ ≤ 7/5`. -/
theorem exists_bound_on_line_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
        let w : ℍ := ⟨(s : ℂ) + (3 / 2 : ℝ) * I, by simp⟩
        ‖APlusKer τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖BPlusKer τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖PhiPlus τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖AMinusKer τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖BMinusKer τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖PhiMinus τ (ModularGroup.S • w)‖ ≤ C ∧
        ‖g3Plus τ w‖ ≤ C ∧ ‖g3Minus τ w‖ ≤ C ∧
        ‖g3BPlus τ w‖ ≤ C ∧ ‖g3BMinus τ w‖ ≤ C := by
  let K₁ : Set ℍ := boxSet (-1) 1 (7 / 10) (7 / 5)
  let K_w : Set ℍ := boxSet (-1) 1 (3 / 2) (3 / 2)
  let K₂ : Set ℍ := (fun w : ℍ => ModularGroup.S • w) '' K_w
  have hK₁ : IsCompact K₁ := isCompact_boxSet (by norm_num)
  have hK₂ : IsCompact K₂ :=
    (isCompact_boxSet (by norm_num) : IsCompact K_w).image continuous_S_smul
  obtain ⟨C₀, hC₀, hbd⟩ := exists_bound_six_kernels_compact hK₁ hK₂
    fun τ hτ _ hSw γ => by
      rcases hSw with ⟨w, ⟨_, _, h3, _⟩, rfl⟩
      intro heq
      have hw : w = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
      exact orbit_disjoint_of_im_gt_ten_sevenths hτ.2.2.1 hτ.2.2.2 (by linarith) _ hw
  refine ⟨4 * C₀, by positivity, fun τ hre hτ1 hτ2 s hs1 hs2 => ?_⟩
  let w : ℍ := ⟨(s : ℂ) + (3 / 2 : ℝ) * I, by simp⟩
  have hre' := abs_le.mp hre
  have hτ_mem : τ ∈ K₁ := ⟨hre'.1, hre'.2, hτ1, hτ2⟩
  have hSw_mem : ModularGroup.S • w ∈ K₂ :=
    ⟨w, ⟨by simp [w, hs1], by simp [w, hs2], by simp [w], by simp [w]⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbd τ hτ_mem _ hSw_mem
  have hw2 : ‖(w : ℂ)‖ ^ 2 ≤ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hwr : (w : ℂ).re = s := by simp [w]
    have hwi : (w : ℂ).im = 3 / 2 := by simp [w]
    rw [hwr, hwi]; nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_,
    ?_⟩
  · unfold g3Plus; rw [norm_mul, norm_pow]; nlinarith [norm_nonneg (PhiPlus τ (ModularGroup.S • w))]
  · unfold g3Minus
    rw [norm_neg, norm_mul, norm_pow]; nlinarith [norm_nonneg (PhiMinus τ (ModularGroup.S • w))]
  · unfold g3BPlus
    rw [norm_mul, norm_pow]; nlinarith [norm_nonneg (BPlusKer τ (ModularGroup.S • w))]
  · unfold g3BMinus
    rw [norm_neg, norm_mul, norm_pow]; nlinarith [norm_nonneg (BMinusKer τ (ModularGroup.S • w))]

/-- Uniform kernel bounds on the `lo` left detour `([-1/3, 0] × {2/3}) ∪ ({-1/3} × [2/3, 3/2]) ∪
([-1/3, 0] × {3/2})` and on the upper ray `i t` (`t ≥ 3/2`) for all `τ` in the central box
`|Re τ| ≤ 2/25, 7/10 ≤ Im τ ≤ 7/5`. -/
theorem exists_bound_on_detour_and_ray :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      (∀ z : ℍ,
        z ∈ boxSet (-1 / 3) 0 (2 / 3) (2 / 3) ∪
            boxSet (-1 / 3) (-1 / 3) (2 / 3) (3 / 2) ∪
            boxSet (-1 / 3) 0 (3 / 2) (3 / 2) →
        ‖APlusKer τ z‖ ≤ C ∧ ‖BPlusKer τ z‖ ≤ C ∧ ‖PhiPlus τ z‖ ≤ C ∧
        ‖AMinusKer τ z‖ ≤ C ∧ ‖BMinusKer τ z‖ ≤ C ∧ ‖PhiMinus τ z‖ ≤ C) ∧
      (∀ (t : ℝ) (ht : 0 < t), 3 / 2 ≤ t →
        ‖APlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BPlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiPlus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖AMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiMinus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t)) := by
  let K₁ : Set ℍ := boxSet (-2 / 25) (2 / 25) (7 / 10) (7 / 5)
  let K_det : Set ℍ :=
    boxSet (-1 / 3) 0 (2 / 3) (2 / 3) ∪
    boxSet (-1 / 3) (-1 / 3) (2 / 3) (3 / 2) ∪
    boxSet (-1 / 3) 0 (3 / 2) (3 / 2)
  have hK₁_cpt : IsCompact K₁ := isCompact_boxSet (by norm_num)
  have hKdet_cpt : IsCompact K_det :=
    ((isCompact_boxSet (by norm_num)).union (isCompact_boxSet (by norm_num))).union
      (isCompact_boxSet (by norm_num))
  obtain ⟨C₁, hC₁, hdet⟩ := exists_bound_six_kernels_compact hK₁_cpt hKdet_cpt
    fun τ hτ z hz γ => by
      have hre : |τ.re| ≤ 2 / 25 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2.1⟩
      rcases hz with (hz | hz) | hz
      · exact orbit_disjoint_strip_lo_im_band hre hτ.2.2.1 hτ.2.2.2 (by linarith [hz.2.2.1])
          (by linarith [hz.2.2.2]) γ
      · have hzre : z.re = -1 / 3 := le_antisymm hz.2.1 hz.1
        exact orbit_disjoint_of_re_pm_third hre hτ.2.2.1 (Or.inl hzre)
          (by linarith [hz.2.2.1]) γ
      · exact orbit_disjoint_of_im_gt_ten_sevenths hτ.2.2.1 hτ.2.2.2 (by linarith [hz.2.2.1]) γ
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_tau hK₁_cpt
    (fun τ hτ => by linarith [hτ.2.2.1]) (a₂ := 0) (b₂ := 0) (y₂ := 3 / 2) (by norm_num)
    fun τ hτ z _ _ hz γ =>
      orbit_disjoint_of_im_gt_ten_sevenths hτ.2.2.1 hτ.2.2.2 (by linarith) γ
  obtain ⟨C₂, hC₂, hray⟩ := kernel_bounds_of_denom_bounds (R := 2 / 25) (by norm_num) hc
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun τ hre hτ1 hτ2 => ?_⟩
  have hre' := abs_le.mp hre
  have hτ_mem : τ ∈ K₁ := ⟨by linarith [hre'.1], hre'.2, hτ1, hτ2⟩
  refine ⟨fun z hz => ?_, fun t ht ht3 => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdet τ hτ_mem z hz
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _),
      h4.trans (le_max_left _ _), h5.trans (le_max_left _ _), h6.trans (le_max_left _ _)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hray τ (imPt t ht) (by linarith) (by simp; linarith) hre
      (hD τ hτ_mem (imPt t ht) (by simp) (by simp) (by simp only [imPt_im]; exact ht3))
    have he : 0 ≤ Real.exp (-π * t) := (Real.exp_pos _).le
    simp only [imPt_im] at h1 h2 h3 h4 h5 h6
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩

/-- Uniform kernel bounds on the `hi` left detour at height `R ≥ 2` (`([-1/3, 0] × {1}) ∪
({-1/3} × [1, R + 1]) ∪ ([-1/3, 0] × {R + 1})`) and upper ray `t ≥ R + 1` for `|Re τ| ≤ 2/25`,
`11/10 ≤ Im τ ≤ R`. -/
theorem exists_bound_hi_on_detour_and_ray {R : ℝ} (hR : 2 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → τ.im ≤ R →
      (∀ z : ℍ,
        z ∈ boxSet (-1 / 3) 0 1 1 ∪
            boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∪
            boxSet (-1 / 3) 0 (R + 1) (R + 1) →
        ‖APlusKer τ z‖ ≤ C ∧ ‖BPlusKer τ z‖ ≤ C ∧ ‖PhiPlus τ z‖ ≤ C ∧
        ‖AMinusKer τ z‖ ≤ C ∧ ‖BMinusKer τ z‖ ≤ C ∧ ‖PhiMinus τ z‖ ≤ C) ∧
      (∀ (t : ℝ) (ht : 0 < t), R + 1 ≤ t →
        ‖APlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BPlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiPlus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖AMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiMinus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t)) := by
  let K₁ : Set ℍ := boxSet (-2 / 25) (2 / 25) (11 / 10) R
  let K_det : Set ℍ :=
    boxSet (-1 / 3) 0 1 1 ∪
    boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∪
    boxSet (-1 / 3) 0 (R + 1) (R + 1)
  have hK₁_cpt : IsCompact K₁ := isCompact_boxSet (by norm_num)
  have hKdet_cpt : IsCompact K_det :=
    ((isCompact_boxSet zero_lt_one).union (isCompact_boxSet zero_lt_one)).union
      (isCompact_boxSet (by linarith))
  have hdisj_top : ∀ τ ∈ K₁, ∀ z : ℍ, R + 1 ≤ z.im → ∀ γ : SL(2, ℤ), z ≠ γ • τ :=
    fun τ hτ z hz γ heq => by
      have hle := sl2z_im_le_max γ τ
      rw [← heq] at hle
      have hinv : 1 / τ.im ≤ 10 / 11 := by rw [div_le_iff₀ τ.im_pos]; linarith [hτ.2.2.1]
      have hmax : max τ.im (1 / τ.im) ≤ R := max_le hτ.2.2.2 (by linarith)
      linarith
  obtain ⟨C₁, hC₁, hdet⟩ := exists_bound_six_kernels_compact hK₁_cpt hKdet_cpt
    fun τ hτ z hz γ => by
      have hre : |τ.re| ≤ 2 / 25 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2.1⟩
      rcases hz with (hz | hz) | hz
      · exact orbit_disjoint_of_im_between_hi hτ.2.2.1 (by linarith [hz.2.2.1])
          (by linarith [hz.2.2.2]) γ
      · have hzre : z.re = -1 / 3 := le_antisymm hz.2.1 hz.1
        exact orbit_disjoint_of_re_pm_third hre (by linarith [hτ.2.2.1]) (Or.inl hzre)
          (by linarith [hz.2.2.1]) γ
      · exact hdisj_top τ hτ z hz.2.2.1 γ
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_tau hK₁_cpt
    (fun τ hτ => by linarith [hτ.2.2.1]) (a₂ := 0) (b₂ := 0) (y₂ := R + 1) (by linarith)
    fun τ hτ z _ _ hz γ => hdisj_top τ hτ z hz γ
  obtain ⟨C₂, hC₂, hray⟩ := kernel_bounds_of_denom_bounds (R := 2 / 25) (by norm_num) hc
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun τ hre hτ1 hτ2 => ?_⟩
  have hre' := abs_le.mp hre
  have hτ_mem : τ ∈ K₁ := ⟨by linarith [hre'.1], hre'.2, hτ1, hτ2⟩
  refine ⟨fun z hz => ?_, fun t ht htR => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdet τ hτ_mem z hz
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _),
      h4.trans (le_max_left _ _), h5.trans (le_max_left _ _), h6.trans (le_max_left _ _)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hray τ (imPt t ht) (by linarith) (by simp; linarith) hre
      (hD τ hτ_mem (imPt t ht) (by simp) (by simp) (by simp only [imPt_im]; exact htR))
    have he : 0 ≤ Real.exp (-π * t) := (Real.exp_pos _).le
    simp only [imPt_im] at h1 h2 h3 h4 h5 h6
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩

private lemma phase_sep_of_abs_bounds {x δ₀ : ℝ} (h1 : δ₀ ≤ |x|) (h2 : |x| ≤ 1 - δ₀) (m : ℤ) :
    δ₀ ≤ |x - (m : ℝ)| := by
  by_cases hm0 : m = 0
  · simpa [hm0] using h1
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
    have htri := abs_sub_abs_le_abs_sub (m : ℝ) x
    rw [abs_sub_comm] at htri
    linarith

private lemma norm_cexp_neg_pi_I_mul (w : ℂ) :
    ‖cexp (-π * I * w)‖ = Real.exp (π * w.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, zero_mul, sub_zero, zero_sub, neg_neg,
    Complex.mul_im, add_zero]

private lemma exists_bound_hi_on_ray_outer :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 2 / 25 ≤ |τ.re| → |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 ≤ t →
        ‖APlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BPlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiPlus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖AMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiMinus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  have hstrip : ∀ (a b : ℝ), (∀ x, a ≤ x → x ≤ b → 2 / 25 ≤ |x| ∧ |x| ≤ 1 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im →
        ∀ (t : ℝ) (ht : 0 < t), 1 ≤ t →
          ‖APlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
          ‖BPlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
          ‖PhiPlus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
          ‖AMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
          ‖BMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
          ‖PhiMinus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
    intro a b hab
    obtain ⟨c, hc, hD⟩ := exists_denom_bounds_on_strips (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
      (a₂ := 0) (b₂ := 0) (y₂ := 1) (δ₀ := 2 / 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun τ z ha hb hτ ha2 hb2 _ γ heq => by
        have hre := hab τ.re ha hb
        have hne : ∀ m : ℤ, τ.re ≠ m := fun m hm => by
          have := phase_sep_of_abs_bounds (δ₀ := 2 / 25) hre.1 (by linarith) m
          rw [hm, sub_self, abs_zero] at this; linarith
        have h0 : (γ • τ).re = 0 := by rw [← heq]; linarith
        exact sl2z_re_ne_int_of_im_gt_half (by linarith) hne γ 0 (by simpa using h0))
      (fun τ z ha hb _ ha2 hb2 _ m => by
        have hre := hab τ.re ha hb
        have hz0 : z.re = 0 := le_antisymm hb2 ha2
        rw [hz0, zero_sub]
        exact phase_sep_of_abs_bounds (by simpa using hre.1)
          (by simpa using (by linarith : |τ.re| ≤ 1 - 2 / 25)) m)
    obtain ⟨C, hC, hK⟩ := kernel_bounds_of_denom_bounds (R := 1 / 2) (by norm_num) hc
    refine ⟨C, hC, fun τ ha hb hτ t ht ht1 => ?_⟩
    have hbd := hK τ (imPt t ht) (by linarith) (by simp; linarith) (hab τ.re ha hb).2
      (hD τ (imPt t ht) ha hb hτ (by simp) (by simp) (by simp only [imPt_im]; exact ht1))
    simpa only [imPt_im] using hbd
  obtain ⟨C₁, hC₁, hL⟩ := hstrip (-1 / 2) (-2 / 25) fun x h1 h2 => by
    rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
  obtain ⟨C₂, hC₂, hR⟩ := hstrip (2 / 25) (1 / 2) fun x h1 h2 => by
    rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun τ hlo hhi hτ t ht ht1 => ?_⟩
  have he : 0 ≤ Real.exp (-π * t) := (Real.exp_pos _).le
  rcases le_or_gt 0 τ.re with h0 | h0
  · rw [abs_of_nonneg h0] at hlo hhi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR τ hlo hhi hτ t ht ht1
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩
  · rw [abs_of_neg h0] at hlo hhi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL τ (by linarith) (by linarith) hτ t ht ht1
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)⟩

private lemma exists_hi_mmp_edge_bounds :
    ∃ (M₀ C : ℝ), 1 ≤ M₀ ∧ 0 < C ∧ ∀ τ z : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im →
      (((z.re = -1 / 3 ∨ z.re = 1 / 3) ∧ 19 / 20 ≤ z.im) ∨
       (|z.re| ≤ 1 / 3 ∧ z.im = 19 / 20) ∨
       τ.im + M₀ ≤ z.im) →
      ‖APlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiPlus τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiMinus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  have hside : ∀ (x₀ : ℝ), (x₀ = -1 / 3 ∨ x₀ = 1 / 3) →
      ∃ c : ℝ, 0 < c ∧ ∀ τ z : ℍ, -2 / 25 ≤ τ.re → τ.re ≤ 2 / 25 → 11 / 10 ≤ τ.im →
        x₀ ≤ z.re → z.re ≤ x₀ → 19 / 20 ≤ z.im → DenomLowerBound c τ z := fun x₀ hx₀ =>
    exists_denom_bounds_on_strips (a₁ := -2 / 25) (b₁ := 2 / 25) (y₁ := 11 / 10)
      (a₂ := x₀) (b₂ := x₀) (y₂ := 19 / 20) (δ₀ := 19 / 75)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun τ z ha hb hτ ha2 hb2 hz γ =>
        orbit_disjoint_of_re_pm_third (abs_le.mpr ⟨by linarith, hb⟩) (by linarith)
          (by rw [le_antisymm hb2 ha2]; exact hx₀) (by linarith) γ)
      (fun τ z ha hb _ ha2 hb2 _ m => by
        have hzr : z.re = x₀ := le_antisymm hb2 ha2
        rw [hzr]
        rcases hx₀ with rfl | rfl
        · exact phase_sep_of_abs_bounds (by rw [abs_of_nonpos (by linarith)]; linarith)
            (by rw [abs_of_nonpos (by linarith)]; linarith) m
        · exact phase_sep_of_abs_bounds (by rw [abs_of_nonneg (by linarith)]; linarith)
            (by rw [abs_of_nonneg (by linarith)]; linarith) m)
  obtain ⟨cL, hcL, hDL⟩ := hside (-1 / 3) (Or.inl rfl)
  obtain ⟨cR, hcR, hDR⟩ := hside (1 / 3) (Or.inr rfl)
  let K_bot : Set ℍ := boxSet (-1 / 3) (1 / 3) (19 / 20) (19 / 20)
  have hKbot : IsCompact K_bot := isCompact_boxSet (by norm_num)
  obtain ⟨cB, hcB, hDB⟩ := exists_denom_bounds_compact_z (a₁ := -2 / 25) (b₁ := 2 / 25)
    (y₁ := 11 / 10) (by norm_num) hKbot
    (fun z hz => by linarith [hz.2.2.1])
    (fun τ _ _ hτ z hz γ => orbit_disjoint_of_im_between_hi hτ (by linarith [hz.2.2.1])
      (by linarith [hz.2.2.2]) γ)
  obtain ⟨M₀, cT, hM₀, hcT, hDT⟩ := exists_denom_bounds_high_z
  set c := min (min cL cR) (min cB cT)
  have hc : 0 < c := lt_min (lt_min hcL hcR) (lt_min hcB hcT)
  obtain ⟨C, hC, hK⟩ := kernel_bounds_of_denom_bounds (R := 2 / 25) (by norm_num) hc
  refine ⟨M₀, C, hM₀, hC, fun τ z hre hτ hcase => ?_⟩
  have hre' := abs_le.mp hre
  have hD : DenomLowerBound c τ z := by
    rcases hcase with ⟨hx | hx, hz⟩ | ⟨hx, hz⟩ | htop
    · exact (hDL τ z (by linarith [hre'.1]) hre'.2 hτ (by linarith) (by linarith) hz).mono
        ((min_le_left _ _).trans (min_le_left _ _))
    · exact (hDR τ z (by linarith [hre'.1]) hre'.2 hτ (by linarith) (by linarith) hz).mono
        ((min_le_left _ _).trans (min_le_right _ _))
    · have hx' := abs_le.mp hx
      exact (hDB τ (by linarith [hre'.1]) hre'.2 hτ z
        ⟨by linarith [hx'.1], hx'.2, by linarith, by linarith⟩).mono
        ((min_le_right _ _).trans (min_le_left _ _))
    · exact (hDT τ z (by linarith) htop).mono ((min_le_right _ _).trans (min_le_right _ _))
  have hz_half : 1 / 2 ≤ z.im := by
    rcases hcase with ⟨_, hz⟩ | ⟨_, hz⟩ | htop <;> linarith
  exact hK τ z (by linarith) hz_half hre hD

private lemma mmp_hi_apply {τ : ℍ} {M₀ C t : ℝ} (hM₀ : 1 ≤ M₀) (hre : |τ.re| ≤ 2 / 25)
    (hτ : 11 / 10 ≤ τ.im) (ht : 0 < t) (ht1 : 1 ≤ t) (hne : imPt t ht ≠ τ)
    {F : ℍ → ℂ}
    (hdiff : ∀ z : ℍ, (∀ γ : SL(2, ℤ), z ≠ γ • τ) →
      DifferentiableAt ℂ (fun w => F (ofComplex w)) (z : ℂ))
    (hlim : ∃ L : ℂ, Tendsto (fun w => F (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L))
    (hedge : ∀ z : ℍ,
      (((z.re = -1 / 3 ∨ z.re = 1 / 3) ∧ 19 / 20 ≤ z.im) ∨
       (|z.re| ≤ 1 / 3 ∧ z.im = 19 / 20) ∨
       τ.im + M₀ ≤ z.im) →
      ‖F z‖ ≤ C * Real.exp (-π * z.im)) :
    ‖F (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  let Y_top : ℝ := max (τ.im + M₀) (t + 1)
  have hY_top : 19 / 20 < Y_top := by linarith [le_max_right (τ.im + M₀) (t + 1)]
  let V : Set ℂ := Set.Ioo (-2 / 5) (2 / 5) ×ℂ Set.Ioo (47 / 50) (Y_top + 1 / 10)
  have hV_open : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hV_sub : (Set.Icc (-1 / 3 : ℝ) (1 / 3) ×ℂ Set.Icc (19 / 20 : ℝ) Y_top) ⊆ V := by
    rintro w ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let s : Finset ℂ := {(τ : ℂ)}
  have hs_in : ∀ c ∈ s, c ∈ Set.Ioo (-1 / 3 : ℝ) (1 / 3) ×ℂ Set.Ioo (19 / 20 : ℝ) Y_top := by
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    have hre' := abs_le.mp hre
    exact ⟨⟨by simp; linarith, by simp; linarith⟩,
      ⟨by simp; linarith, by simp; linarith [le_max_left (τ.im + M₀) (t + 1)]⟩⟩
  let f : ℂ → ℂ := fun w => cexp (-π * I * w) * F (ofComplex w)
  have hf_diff : DifferentiableOn ℂ f (V \ (s : Set ℂ)) := by
    intro w ⟨hwV, hws⟩
    have hwpos : 0 < w.im := by linarith [hwV.2.1]
    let z : ℍ := ⟨w, hwpos⟩
    have hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ := fun γ heq => by
      have hzre : |z.re| < 2 / 5 := abs_lt.mpr ⟨by change -(2 / 5) < w.re; linarith [hwV.1.1],
        by change w.re < 2 / 5; exact hwV.1.2⟩
      have hzim : 10 / 11 < z.im := by change 10 / 11 < w.im; linarith [hwV.2.1]
      have hz_eq := orbit_in_center_rect_hi hre hτ hzre hzim heq
      have : w = (τ : ℂ) := congrArg UpperHalfPlane.coe hz_eq
      exact hws (Finset.mem_coe.mpr (Finset.mem_singleton.mpr this))
    have hd1 : DifferentiableAt ℂ (fun u : ℂ => cexp (-π * I * u)) w :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp
    have hd2 : DifferentiableAt ℂ (fun u => F (ofComplex u)) w := hdiff z hdisj
    exact (hd1.mul hd2).differentiableWithinAt
  have hf_lim : ∀ c ∈ s, ∃ L : ℂ, Tendsto f (𝓝[≠] c) (𝓝 L) := by
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    obtain ⟨L, hL⟩ := hlim
    have he : Tendsto (fun w : ℂ => cexp (-π * I * w)) (𝓝[≠] (τ : ℂ))
        (𝓝 (cexp (-π * I * (τ : ℂ)))) :=
      ((continuous_const.mul continuous_id).cexp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨_, he.mul hL⟩
  have hbd : ∀ w ∈ frontier (Set.Ioo (-1 / 3 : ℝ) (1 / 3) ×ℂ Set.Ioo (19 / 20 : ℝ) Y_top),
      ‖f w‖ ≤ C := by
    intro w hw
    have hw_cases := mem_frontier_reProdIm_Ioo (by norm_num) hY_top hw
    have hwpos : 0 < w.im := by
      rcases hw_cases with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> linarith
    let z : ℍ := ⟨w, hwpos⟩
    have hof : ofComplex w = z := UpperHalfPlane.ofComplex_apply_of_im_pos hwpos
    have hzre_eq : z.re = w.re := rfl
    have hzim_eq : z.im = w.im := rfl
    have hz_case : ((z.re = -1 / 3 ∨ z.re = 1 / 3) ∧ 19 / 20 ≤ z.im) ∨
        (|z.re| ≤ 1 / 3 ∧ z.im = 19 / 20) ∨ τ.im + M₀ ≤ z.im := by
      rcases hw_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩ | ⟨_, _, h3⟩
      · exact Or.inl ⟨Or.inl (hzre_eq.trans h1), hzim_eq.symm ▸ h2⟩
      · exact Or.inl ⟨Or.inr (hzre_eq.trans h1), hzim_eq.symm ▸ h2⟩
      · exact Or.inr (Or.inl ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hzim_eq.trans h3⟩)
      · exact Or.inr (Or.inr (by linarith [le_max_left (τ.im + M₀) (t + 1)]))
    have hFz := hedge z hz_case
    rw [hzim_eq] at hFz
    simp only [f, hof, norm_mul, norm_cexp_neg_pi_I_mul]
    have hprod : Real.exp (π * w.im) * Real.exp (-π * w.im) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (π * w.im) * ‖F z‖
        ≤ Real.exp (π * w.im) * (C * Real.exp (-π * w.im)) := by gcongr
      _ = C * (Real.exp (π * w.im) * Real.exp (-π * w.im)) := by ring
      _ = C := by rw [hprod, mul_one]
  have hz_mem : ((imPt t ht : ℍ) : ℂ) ∈
      Set.Icc (-1 / 3 : ℝ) (1 / 3) ×ℂ Set.Icc (19 / 20 : ℝ) Y_top :=
    ⟨⟨by simp only [UpperHalfPlane.coe_re, imPt_re]; norm_num,
      by simp only [UpperHalfPlane.coe_re, imPt_re]; norm_num⟩,
      ⟨by simp only [UpperHalfPlane.coe_im, imPt_im]; linarith,
      by simp only [UpperHalfPlane.coe_im, imPt_im]; linarith [le_max_right (τ.im + M₀) (t + 1)]⟩⟩
  have hz_not : ((imPt t ht : ℍ) : ℂ) ∉ s := fun h =>
    hne (UpperHalfPlane.ext (Finset.mem_singleton.mp h))
  have hmmp := norm_le_of_mmp_rect_removable (by norm_num) hY_top hV_open hV_sub hs_in
    hf_diff hf_lim hbd hz_mem hz_not
  simp only [f, UpperHalfPlane.ofComplex_apply, norm_mul, norm_cexp_neg_pi_I_mul,
    UpperHalfPlane.coe_im, imPt_im] at hmmp
  have hprod : Real.exp (-π * t) * Real.exp (π * t) = 1 := by rw [← Real.exp_add]; simp
  calc ‖F (imPt t ht)‖
      = Real.exp (-π * t) * (Real.exp (π * t) * ‖F (imPt t ht)‖) := by
        rw [← mul_assoc, hprod, one_mul]
    _ ≤ Real.exp (-π * t) * C := by gcongr
    _ = C * Real.exp (-π * t) := by ring

/-- Uniform exponential decay of all six generating kernels on the vertical ray `z = i t`
(`t ≥ 1`, `i t ≠ τ`) for all `τ` with `|Re τ| ≤ 1/2, Im τ ≥ 11/10`. -/
theorem exists_bound_hi_on_ray :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 ≤ t → imPt t ht ≠ τ →
        ‖APlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BPlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiPlus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖AMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiMinus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨C₁, hC₁, hout⟩ := exists_bound_hi_on_ray_outer
  obtain ⟨M₀, C₂, hM₀, hC₂, hedge⟩ := exists_hi_mmp_edge_bounds
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun τ hre hτ t ht ht1 hne => ?_⟩
  have he : 0 ≤ Real.exp (-π * t) := (Real.exp_pos _).le
  by_cases hctr : |τ.re| ≤ 2 / 25
  · have h4 : E₄ τ ≠ 0 := E₄_ne_zero_of_im_gt_one (by linarith)
    have h6 : E₆ τ ≠ 0 := E₆_ne_zero_of_im_gt_one (by linarith)
    have h1 := mmp_hi_apply hM₀ hctr hτ ht ht1 hne
      (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).1)
      (exists_tendsto_APlusKer_at_self h4 h6) (fun z hz => (hedge τ z hctr hτ hz).1)
    have h2 := mmp_hi_apply hM₀ hctr hτ ht ht1 hne
      (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.1)
      (exists_tendsto_BPlusKer_at_self h4 h6) (fun z hz => (hedge τ z hctr hτ hz).2.1)
    have h3 := mmp_hi_apply hM₀ hctr hτ ht ht1 hne
      (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.2.1)
      (exists_tendsto_PhiPlus_at_self h4 h6) (fun z hz => (hedge τ z hctr hτ hz).2.2.1)
    have h4' := mmp_hi_apply hM₀ hctr hτ ht ht1 hne
      (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.2.2.1)
      (exists_tendsto_AMinusKer_at_self h4 h6) (fun z hz => (hedge τ z hctr hτ hz).2.2.2.1)
    have h5 := mmp_hi_apply hM₀ hctr hτ ht ht1 hne
      (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.2.2.2.1)
      (exists_tendsto_BMinusKer_at_self h4 h6) (fun z hz => (hedge τ z hctr hτ hz).2.2.2.2.1)
    have h6' := mmp_hi_apply hM₀ hctr hτ ht ht1 hne
      (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.2.2.2.2)
      (exists_tendsto_PhiMinus_at_self h4 h6) (fun z hz => (hedge τ z hctr hτ hz).2.2.2.2.2)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h4'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
      h6'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩
  · push Not at hctr
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hout τ hctr.le hre hτ t ht ht1
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      h6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)⟩

private lemma exists_lo_mmp_edge_bounds :
    ∃ (M₀ C : ℝ), 1 ≤ M₀ ∧ 0 < C ∧ ∀ τ z : ℍ, |τ.re| ≤ 2 / 25 →
      7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      (((z.re = -1 / 3 ∨ z.re = 1 / 3) ∧ 3 / 5 ≤ z.im) ∨
       (|z.re| ≤ 1 / 3 ∧ z.im = 3 / 5) ∨
       7 / 5 + M₀ ≤ z.im) →
      ‖PhiPlus τ z‖ ≤ C * Real.exp (-π * z.im) ∧
      ‖PhiMinus τ z‖ ≤ C * Real.exp (-π * z.im) := by
  let K₁ : Set ℍ := boxSet (-2 / 25) (2 / 25) (7 / 10) (7 / 5)
  have hK₁ : IsCompact K₁ := isCompact_boxSet (by norm_num)
  have hK₁_im : ∀ τ ∈ K₁, 1 / 2 ≤ τ.im := fun τ hτ => by linarith [hτ.2.2.1]
  obtain ⟨cL, hcL, hDL⟩ := exists_denom_bounds_compact_tau hK₁ hK₁_im
    (a₂ := -1 / 3) (b₂ := -1 / 3) (y₂ := 3 / 5) (by norm_num)
    (fun τ hτ z ha hb hz γ =>
      orbit_disjoint_of_re_pm_third (abs_le.mpr ⟨by linarith [hτ.1], hτ.2.1⟩) hτ.2.2.1
        (Or.inl (le_antisymm hb ha)) hz γ)
  obtain ⟨cR, hcR, hDR⟩ := exists_denom_bounds_compact_tau hK₁ hK₁_im
    (a₂ := 1 / 3) (b₂ := 1 / 3) (y₂ := 3 / 5) (by norm_num)
    (fun τ hτ z ha hb hz γ =>
      orbit_disjoint_of_re_pm_third (abs_le.mpr ⟨by linarith [hτ.1], hτ.2.1⟩) hτ.2.2.1
        (Or.inr (le_antisymm hb ha)) hz γ)
  obtain ⟨cB, hcB, hDB⟩ := exists_denom_bounds_compact_box hK₁
    (isCompact_boxSet (a := -1 / 3) (b := 1 / 3) (y₁ := 3 / 5) (y₂ := 3 / 5) (by norm_num))
    (fun τ hτ z hz γ =>
      orbit_disjoint_strip_lo_im_band (abs_le.mpr ⟨by linarith [hτ.1], hτ.2.1⟩)
        hτ.2.2.1 hτ.2.2.2 (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2]) γ)
  obtain ⟨M₀, cT, hM₀, hcT, hDT⟩ := exists_denom_bounds_high_z
  set c := min (min cL cR) (min cB cT)
  have hc : 0 < c := lt_min (lt_min hcL hcR) (lt_min hcB hcT)
  obtain ⟨C, hC, hK⟩ := kernel_bounds_of_denom_bounds (R := 2 / 25) (by norm_num) hc
  refine ⟨M₀, C, hM₀, hC, fun τ z hre hτ1 hτ2 hcase => ?_⟩
  have hre' := abs_le.mp hre
  have hτ_mem : τ ∈ K₁ := ⟨by linarith [hre'.1], hre'.2, hτ1, hτ2⟩
  have hD : DenomLowerBound c τ z := by
    rcases hcase with ⟨hx | hx, hz⟩ | ⟨hx, hz⟩ | htop
    · exact (hDL τ hτ_mem z (by linarith) (by linarith) hz).mono
        ((min_le_left _ _).trans (min_le_left _ _))
    · exact (hDR τ hτ_mem z (by linarith) (by linarith) hz).mono
        ((min_le_left _ _).trans (min_le_right _ _))
    · have hx' := abs_le.mp hx
      exact (hDB τ hτ_mem z ⟨by linarith [hx'.1], hx'.2, by linarith, by linarith⟩).mono
        ((min_le_right _ _).trans (min_le_left _ _))
    · exact (hDT τ z (by linarith) (by linarith)).mono
        ((min_le_right _ _).trans (min_le_right _ _))
  have hz_half : 1 / 2 ≤ z.im := by
    rcases hcase with ⟨_, hz⟩ | ⟨_, hz⟩ | htop <;> linarith
  have hbd := hK τ z (by linarith) hz_half hre hD
  exact ⟨hbd.2.2.1, hbd.2.2.2.2.2⟩

private lemma mmp_lo_apply {τ : ℍ} {M₀ C t : ℝ} (hM₀ : 1 ≤ M₀) (hre : |τ.re| ≤ 2 / 25)
    (hτ1 : 7 / 10 ≤ τ.im) (hτ2 : τ.im ≤ 7 / 5) (ht : 0 < t) (ht23 : 2 / 3 ≤ t)
    (hne1 : imPt t ht ≠ τ) (hne2 : imPt t ht ≠ ModularGroup.S • τ)
    {F : ℍ → ℂ}
    (hdiff : ∀ z : ℍ, (∀ γ : SL(2, ℤ), z ≠ γ • τ) →
      DifferentiableAt ℂ (fun w => F (ofComplex w)) (z : ℂ))
    (hlim1 : ∃ L : ℂ, Tendsto (fun w => F (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L))
    (hlim2 : ∃ L : ℂ, Tendsto (fun w => F (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L))
    (hedge : ∀ z : ℍ,
      (((z.re = -1 / 3 ∨ z.re = 1 / 3) ∧ 3 / 5 ≤ z.im) ∨
       (|z.re| ≤ 1 / 3 ∧ z.im = 3 / 5) ∨
       7 / 5 + M₀ ≤ z.im) →
      ‖F z‖ ≤ C * Real.exp (-π * z.im)) :
    ‖F (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  let Y_top : ℝ := max (7 / 5 + M₀) (t + 1)
  have hY_top : 3 / 5 < Y_top := by linarith [le_max_right (7 / 5 + M₀) (t + 1)]
  let V : Set ℂ := Set.Ioo (-2 / 5) (2 / 5) ×ℂ Set.Ioo (29 / 50) (Y_top + 1 / 10)
  have hV_open : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hV_sub : (Set.Icc (-1 / 3 : ℝ) (1 / 3) ×ℂ Set.Icc (3 / 5 : ℝ) Y_top) ⊆ V := by
    rintro w ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let s : Finset ℂ := {(τ : ℂ), ((ModularGroup.S • τ : ℍ) : ℂ)}
  have hs_in : ∀ c ∈ s, c ∈ Set.Ioo (-1 / 3 : ℝ) (1 / 3) ×ℂ Set.Ioo (3 / 5 : ℝ) Y_top := by
    intro c hc
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · have hre' := abs_le.mp hre
      exact ⟨⟨by simp; linarith, by simp; linarith⟩,
        ⟨by simp; linarith, by simp; linarith [le_max_left (7 / 5 + M₀) (t + 1)]⟩⟩
    · have hSre : |(ModularGroup.S • τ).re| ≤ 17 / 100 := by
        have hSre_eq : (ModularGroup.S • τ).re = -τ.re / (τ.re ^ 2 + τ.im ^ 2) := by
          rw [UpperHalfPlane.modular_S_smul]
          change ((-(τ : ℂ))⁻¹).re = _
          rw [Complex.inv_re, Complex.neg_re, Complex.normSq_neg, Complex.normSq_apply]
          simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
        have hden_pos : 0 < τ.re ^ 2 + τ.im ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos τ.im_pos)
        rw [hSre_eq, abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        nlinarith [sq_nonneg τ.re]
      have hSre' := abs_le.mp hSre
      have hSim_lo := S_smul_im_gt_of_lo_box hre hτ1 hτ2
      have hSim_hi : (ModularGroup.S • τ).im ≤ 10 / 7 := by
        have h1 := sl2z_im_le_max ModularGroup.S τ
        have hinv : 1 / τ.im ≤ 10 / 7 := by rw [div_le_iff₀ τ.im_pos]; linarith
        exact h1.trans (max_le (by linarith) hinv)
      exact ⟨⟨by rw [UpperHalfPlane.coe_re]; linarith [hSre'.1],
          by rw [UpperHalfPlane.coe_re]; linarith [hSre'.2]⟩,
        ⟨by rw [UpperHalfPlane.coe_im]; linarith,
          by rw [UpperHalfPlane.coe_im]; linarith [le_max_left (7 / 5 + M₀) (t + 1)]⟩⟩
  let f : ℂ → ℂ := fun w => cexp (-π * I * w) * F (ofComplex w)
  have hf_diff : DifferentiableOn ℂ f (V \ (s : Set ℂ)) := by
    intro w ⟨hwV, hws⟩
    have hwpos : 0 < w.im := by linarith [hwV.2.1]
    let z : ℍ := ⟨w, hwpos⟩
    have hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ := fun γ heq => by
      have hzre : |z.re| < 2 / 5 := abs_lt.mpr ⟨by change -(2 / 5) < w.re; linarith [hwV.1.1],
        by change w.re < 2 / 5; exact hwV.1.2⟩
      have hzim : 25 / 46 < z.im := by change 25 / 46 < w.im; linarith [hwV.2.1]
      have hz_eq := orbit_in_center_rect_lo hre hτ1 hτ2 hzre hzim heq
      rcases hz_eq with hz_eq | hz_eq
      · have : w = (τ : ℂ) := congrArg UpperHalfPlane.coe hz_eq
        exact hws (Finset.mem_coe.mpr (by simp [s, this]))
      · have : w = ((ModularGroup.S • τ : ℍ) : ℂ) := congrArg UpperHalfPlane.coe hz_eq
        exact hws (Finset.mem_coe.mpr (by simp [s, this]))
    have hd1 : DifferentiableAt ℂ (fun u : ℂ => cexp (-π * I * u)) w :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp
    have hd2 : DifferentiableAt ℂ (fun u => F (ofComplex u)) w := hdiff z hdisj
    exact (hd1.mul hd2).differentiableWithinAt
  have hf_lim : ∀ c ∈ s, ∃ L : ℂ, Tendsto f (𝓝[≠] c) (𝓝 L) := by
    intro c hc
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · obtain ⟨L, hL⟩ := hlim1
      have he : Tendsto (fun w : ℂ => cexp (-π * I * w)) (𝓝[≠] (τ : ℂ))
          (𝓝 (cexp (-π * I * (τ : ℂ)))) :=
        ((continuous_const.mul continuous_id).cexp).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      exact ⟨_, he.mul hL⟩
    · obtain ⟨L, hL⟩ := hlim2
      have he : Tendsto (fun w : ℂ => cexp (-π * I * w))
          (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ))
          (𝓝 (cexp (-π * I * ((ModularGroup.S • τ : ℍ) : ℂ)))) :=
        ((continuous_const.mul continuous_id).cexp).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      exact ⟨_, he.mul hL⟩
  have hbd : ∀ w ∈ frontier (Set.Ioo (-1 / 3 : ℝ) (1 / 3) ×ℂ Set.Ioo (3 / 5 : ℝ) Y_top),
      ‖f w‖ ≤ C := by
    intro w hw
    have hw_cases := mem_frontier_reProdIm_Ioo (by norm_num) hY_top hw
    have hwpos : 0 < w.im := by
      rcases hw_cases with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> linarith
    let z : ℍ := ⟨w, hwpos⟩
    have hof : ofComplex w = z := UpperHalfPlane.ofComplex_apply_of_im_pos hwpos
    have hzre_eq : z.re = w.re := rfl
    have hzim_eq : z.im = w.im := rfl
    have hz_case : ((z.re = -1 / 3 ∨ z.re = 1 / 3) ∧ 3 / 5 ≤ z.im) ∨
        (|z.re| ≤ 1 / 3 ∧ z.im = 3 / 5) ∨ 7 / 5 + M₀ ≤ z.im := by
      rcases hw_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩ | ⟨_, _, h3⟩
      · exact Or.inl ⟨Or.inl (hzre_eq.trans h1), hzim_eq.symm ▸ h2⟩
      · exact Or.inl ⟨Or.inr (hzre_eq.trans h1), hzim_eq.symm ▸ h2⟩
      · exact Or.inr (Or.inl ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hzim_eq.trans h3⟩)
      · exact Or.inr (Or.inr (by linarith [le_max_left (7 / 5 + M₀) (t + 1)]))
    have hFz := hedge z hz_case
    rw [hzim_eq] at hFz
    simp only [f, hof, norm_mul, norm_cexp_neg_pi_I_mul]
    have hprod : Real.exp (π * w.im) * Real.exp (-π * w.im) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (π * w.im) * ‖F z‖
        ≤ Real.exp (π * w.im) * (C * Real.exp (-π * w.im)) := by gcongr
      _ = C * (Real.exp (π * w.im) * Real.exp (-π * w.im)) := by ring
      _ = C := by rw [hprod, mul_one]
  have hz_mem : ((imPt t ht : ℍ) : ℂ) ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) ×ℂ Set.Icc (3 / 5 : ℝ) Y_top :=
    ⟨⟨by simp only [UpperHalfPlane.coe_re, imPt_re]; norm_num,
      by simp only [UpperHalfPlane.coe_re, imPt_re]; norm_num⟩,
      ⟨by simp only [UpperHalfPlane.coe_im, imPt_im]; linarith,
      by simp only [UpperHalfPlane.coe_im, imPt_im]; linarith [le_max_right (7 / 5 + M₀) (t + 1)]⟩⟩
  have hz_not : ((imPt t ht : ℍ) : ℂ) ∉ s := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hne1 (UpperHalfPlane.ext h), fun h => hne2 (UpperHalfPlane.ext h)⟩
  have hmmp := norm_le_of_mmp_rect_removable (by norm_num) hY_top hV_open hV_sub hs_in
    hf_diff hf_lim hbd hz_mem hz_not
  simp only [f, UpperHalfPlane.ofComplex_apply, norm_mul, norm_cexp_neg_pi_I_mul,
    UpperHalfPlane.coe_im, imPt_im] at hmmp
  have hprod : Real.exp (-π * t) * Real.exp (π * t) = 1 := by rw [← Real.exp_add]; simp
  calc ‖F (imPt t ht)‖
      = Real.exp (-π * t) * (Real.exp (π * t) * ‖F (imPt t ht)‖) := by
        rw [← mul_assoc, hprod, one_mul]
    _ ≤ Real.exp (-π * t) * C := by gcongr
    _ = C * Real.exp (-π * t) := by ring

/-- Uniform exponential decay of `PhiPlus` and `PhiMinus` on the vertical ray `z = i t`
(`t ≥ 2/3`, `i t ≠ τ`, `i t ≠ -1/τ`) for all `τ` in `|Re τ| ≤ 1 - δ, 7/10 ≤ Im τ ≤ 7/5`
(`0 < δ ≤ 1/2`), including the elliptic point `τ = I`. -/
theorem exists_bound_lo_on_ray {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 - δ → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∀ (t : ℝ) (ht : 0 < t), 2 / 3 ≤ t → imPt t ht ≠ τ → imPt t ht ≠ ModularGroup.S • τ →
        ‖PhiPlus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖PhiMinus τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  let K_out : Set ℍ :=
    boxSet (-(1 - δ)) (-2 / 25) (7 / 10) (7 / 5) ∪
    boxSet (2 / 25) (1 - δ) (7 / 10) (7 / 5)
  have hKout_cpt : IsCompact K_out :=
    (isCompact_boxSet (by norm_num)).union (isCompact_boxSet (by norm_num))
  obtain ⟨c_out, hc_out, hD_out⟩ := exists_denom_bounds_compact_tau hKout_cpt
    (fun τ hτ => by rcases hτ with hτ | hτ <;> linarith [hτ.2.2.1])
    (a₂ := 0) (b₂ := 0) (y₂ := 2 / 3) (by norm_num)
    (fun τ hτ z ha hb _ γ heq => by
      have hne_int : ∀ m : ℤ, τ.re ≠ m := fun m hm => by
        rcases hτ with hτ | hτ
        · have hmR : (m : ℝ) = τ.re := hm.symm
          have : -(1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 0 := ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩
          have h1 : (-1 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (0 : ℤ) := by exact_mod_cast this.2
          omega
        · have hmR : (m : ℝ) = τ.re := hm.symm
          have : (0 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩
          have h1 : (0 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (1 : ℤ) := by exact_mod_cast this.2
          omega
      have hτ_im : 1 / 2 < τ.im := by rcases hτ with hτ | hτ <;> linarith [hτ.2.2.1]
      have h0 : (γ • τ).re = 0 := by rw [← heq]; linarith
      exact sl2z_re_ne_int_of_im_gt_half hτ_im hne_int γ 0 (by simpa using h0))
  obtain ⟨C₁, hC₁, hK_out⟩ := kernel_bounds_of_denom_bounds (R := 1) (by norm_num) hc_out
  obtain ⟨M₀, C₂, hM₀, hC₂, hedge⟩ := exists_lo_mmp_edge_bounds
  have hctr_ne : ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      τ ≠ UpperHalfPlane.I →
      ∀ (t : ℝ) (ht : 0 < t), 2 / 3 ≤ t → imPt t ht ≠ τ → imPt t ht ≠ ModularGroup.S • τ →
        ‖PhiPlus τ (imPt t ht)‖ ≤ C₂ * Real.exp (-π * t) ∧
        ‖PhiMinus τ (imPt t ht)‖ ≤ C₂ * Real.exp (-π * t) := by
    intro τ hre hτ1 hτ2 hneI t ht ht23 hne1 hne2
    have h4 : E₄ τ ≠ 0 := E₄_ne_zero_of_strip hre hτ1
    have h6 : E₆ τ ≠ 0 := E₆_ne_zero_of_strip_ne_I hre hτ1 hneI
    exact ⟨mmp_lo_apply hM₀ hre hτ1 hτ2 ht ht23 hne1 hne2
        (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.2.1)
        (exists_tendsto_PhiPlus_at_self h4 h6) (exists_tendsto_PhiPlus_at_S h4 h6)
        (fun z hz => (hedge τ z hre hτ1 hτ2 hz).1),
      mmp_lo_apply hM₀ hre hτ1 hτ2 ht ht23 hne1 hne2
        (fun z hd => (differentiableAt_kernels_z_of_orbit_disjoint hd).2.2.2.2.2)
        (exists_tendsto_PhiMinus_at_self h4 h6) (exists_tendsto_PhiMinus_at_S h4 h6)
        (fun z hz => (hedge τ z hre hτ1 hτ2 hz).2)⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun τ hre hτ1 hτ2 t ht ht23 hne1 hne2 => ?_⟩
  have he : 0 ≤ Real.exp (-π * t) := (Real.exp_pos _).le
  by_cases hctr : |τ.re| ≤ 2 / 25
  · by_cases hI : τ = UpperHalfPlane.I
    · subst hI
      have hdisj_I : ∀ γ : SL(2, ℤ), imPt t ht ≠ γ • UpperHalfPlane.I := fun γ heq => by
        have hI_eq : UpperHalfPlane.I = imPt 1 one_pos := by
          apply UpperHalfPlane.ext; simp [imPt]
        have hre0 : (γ • imPt 1 one_pos).re = 0 := by rw [← hI_eq, ← heq]; simp
        have hneg_smul : ∀ (g : SL(2, ℤ)) (z : ℍ), (-g) • z = g • z := fun g z => by
          apply UpperHalfPlane.ext
          simp only [UpperHalfPlane.coe_specialLinearGroup_apply, Matrix.SpecialLinearGroup.coe_neg,
            Matrix.neg_apply, map_neg, Complex.ofReal_neg, neg_mul, ← neg_add, neg_div_neg_eq]
        rcases (sl2z_im_axis_re_eq_zero_iff γ one_pos).mp hre0 with rfl | rfl | rfl | rfl
        · exact hne1 (by simpa using heq)
        · exact hne1 (by rwa [hneg_smul, one_smul] at heq)
        · exact hne2 heq
        · exact hne2 (by rwa [hneg_smul] at heq)
      let τn : ℕ → ℍ := fun n => ⟨((1 / (25 * ((n : ℝ) + 1)) : ℝ) : ℂ) + I, by simp⟩
      have hτn_tend : Tendsto (fun n => (τn n : ℂ)) atTop (𝓝 ((UpperHalfPlane.I : ℍ) : ℂ)) := by
        have h0 : Tendsto (fun n : ℕ => (1 / (25 * ((n : ℝ) + 1)) : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h2 : Tendsto (fun n : ℕ => 25 * ((n : ℝ) + 1)) atTop atTop :=
            Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 25) h1
          have heq_f : (fun n : ℕ => (1 / (25 * ((n : ℝ) + 1)) : ℝ)) =
              (fun r : ℝ => r⁻¹) ∘ fun n : ℕ => 25 * ((n : ℝ) + 1) := by
            ext n; simp [one_div]
          rw [heq_f]
          exact tendsto_inv_atTop_zero.comp h2
        have hc := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [τn] using hc.add tendsto_const_nhds
      have hτn_bd : ∀ n : ℕ, ‖PhiPlus (τn n) (imPt t ht)‖ ≤ C₂ * Real.exp (-π * t) ∧
          ‖PhiMinus (τn n) (imPt t ht)‖ ≤ C₂ * Real.exp (-π * t) := fun n => by
        have hposn : (0 : ℝ) < 25 * ((n : ℝ) + 1) := by positivity
        have hτn_re : (τn n).re = 1 / (25 * ((n : ℝ) + 1)) := by
          simp only [τn, UpperHalfPlane.re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
            add_zero]
        have hre_pos : (0 : ℝ) < (τn n).re := by rw [hτn_re]; positivity
        have hre_le : |(τn n).re| ≤ 2 / 25 := by
          rw [abs_of_pos hre_pos, hτn_re, div_le_iff₀ hposn]
          linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
        have hneI : τn n ≠ UpperHalfPlane.I := fun heq => by
          have h0 : (τn n).re = 0 := by rw [heq]; simp
          linarith
        have hne1' : imPt t ht ≠ τn n := fun heq => by
          have := congrArg UpperHalfPlane.re heq; simp at this; linarith
        have hne2' : imPt t ht ≠ ModularGroup.S • τn n := fun heq => by
          have hSre_eq : (ModularGroup.S • τn n).re =
              -(τn n).re / ((τn n).re ^ 2 + (τn n).im ^ 2) := by
            rw [UpperHalfPlane.modular_S_smul]
            change ((-(τn n : ℂ))⁻¹).re = _
            rw [Complex.inv_re, Complex.neg_re, Complex.normSq_neg, Complex.normSq_apply]
            simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
          have h0 : (ModularGroup.S • τn n).re = 0 := by rw [← heq]; simp
          rw [hSre_eq, div_eq_zero_iff] at h0
          have hdpos : 0 < (τn n).re ^ 2 + (τn n).im ^ 2 :=
            add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (τn n).im_pos)
          have := h0.resolve_right hdpos.ne'
          linarith
        exact hctr_ne (τn n) hre_le (by simp [τn]; norm_num) (by simp [τn]; norm_num) hneI
          t ht ht23 hne1' hne2'
      have hd_tau := differentiableAt_kernels_tau_of_orbit_disjoint hdisj_I
      have hcontP : ContinuousAt (fun w => ‖PhiPlus (ofComplex w) (imPt t ht)‖)
          ((UpperHalfPlane.I : ℍ) : ℂ) := hd_tau.2.2.1.continuousAt.norm
      have hcontM : ContinuousAt (fun w => ‖PhiMinus (ofComplex w) (imPt t ht)‖)
          ((UpperHalfPlane.I : ℍ) : ℂ) := hd_tau.2.2.2.2.2.continuousAt.norm
      have hP_le : ‖PhiPlus UpperHalfPlane.I (imPt t ht)‖ ≤ C₂ * Real.exp (-π * t) := by
        have htend := hcontP.tendsto.comp hτn_tend
        simp only [Function.comp_def, UpperHalfPlane.ofComplex_apply] at htend
        exact le_of_tendsto htend (Eventually.of_forall fun n => (hτn_bd n).1)
      have hM_le : ‖PhiMinus UpperHalfPlane.I (imPt t ht)‖ ≤ C₂ * Real.exp (-π * t) := by
        have htend := hcontM.tendsto.comp hτn_tend
        simp only [Function.comp_def, UpperHalfPlane.ofComplex_apply] at htend
        exact le_of_tendsto htend (Eventually.of_forall fun n => (hτn_bd n).2)
      exact ⟨hP_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
        hM_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩
    · obtain ⟨hP, hM⟩ := hctr_ne τ hctr hτ1 hτ2 hI t ht ht23 hne1 hne2
      exact ⟨hP.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he),
        hM.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩
  · push Not at hctr
    have hτ_out : τ ∈ K_out := by
      rcases le_or_gt 0 τ.re with h0 | h0
      · rw [abs_of_nonneg h0] at hctr hre
        exact Or.inr ⟨hctr.le, hre, hτ1, hτ2⟩
      · rw [abs_of_neg h0] at hctr hre
        exact Or.inl ⟨by linarith, by linarith, hτ1, hτ2⟩
    have hbd := hK_out τ (imPt t ht) (by linarith) (by simp; linarith) (by linarith)
      (hD_out τ hτ_out (imPt t ht) (by simp) (by simp) (by simp only [imPt_im]; exact ht23))
    simp only [imPt_im] at hbd
    exact ⟨hbd.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),
      hbd.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)⟩

end

end MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
