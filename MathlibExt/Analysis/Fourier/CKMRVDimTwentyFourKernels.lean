/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
public import MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourEigenfuncs

/-!
# Dimension-24 CKMRV generating kernels

This file defines the plus-sector generating kernel `PhiPlus` of the Cohn–Kumar–Miller–
Radchenko–Viazovska radial Fourier interpolation formula in dimension 24 (`k = 12`, sampling from
`k₀ = 2`), together with its `1`-periodic `A`/`B` decomposition and the `S`-transformed kernel
`g3Plus τ z = z¹⁰ PhiPlus τ (-1/z)`, and proves the algebraic transformation laws:
- `1`-periodicity of the `A`/`B` blocks in `τ` and of all blocks in `z`;
- the `S`-law `PhiPlus (-1/τ) z = -τ¹² PhiPlus τ z`;
- the quadratic decomposition `g3Plus τ w = w² PhiPlus τ w + w P₁(τ, w) + P₂(τ, w)` with
  `1`-periodic coefficients, hence the second-difference identity
  `g3Plus(τ, w + 1) + g3Plus(τ, w - 1) - 2 g3Plus(τ, w) = 2 PhiPlus(τ, w)`.

The kernels are built from the three Cauchy kernels `K₁₀`, `K₁₂`, `K₁₄` (weights `(10, -8)`,
`(12, -10)`, `(14, -12)` in `(τ, z)`, each with residue `1 / (2πi)` on the diagonal) twisted by
`E₂(τ)`, `E₂(z)`, plus holomorphic corrections. Compared with dimension 8, the weight-`12`
`A`-block carries the extra term `Δ(τ) E₄(z) / Δ(z)`, which removes the `n = 1` mode, and the
correction `ω(z) = (E₄(z) - E₂(z)²) / (288 Δ(z))`. With these, both blocks vanish to order
`q_τ²` at `τ → i∞` and to order `q_z²` at `z → i∞` (the dimension-24 analogue of the order-`1`
vanishing in dimension 8); among the ansatz family these two conditions determine the
corrections uniquely.

Section 1B defines the minus-sector kernel `PhiMinus τ w = -2i w¹⁰ K₋(τ, -1/w)`, transcribed from
Cohn–Kumar–Miller–Radchenko–Viazovska (Ann. of Math. 2022, arXiv:1902.05438v3, §4.4). It is a
bilinear form `minusForm` in a weight-`(12, 10, 8)` `τ`-row `(Δ, E₄E₆ ψ₂, E₄² ψ₄)`, with the
logarithmic `Γ(2)` rows `ψ₂ = (θ₃⁴ + θ₄⁴) L - (θ₃⁴ + θ₂⁴) L_S` and
`ψ₄ = (θ₃⁸ + θ₄⁸ - 2θ₂⁸) L + (θ₃⁸ + θ₂⁸ - 2θ₄⁸) L_S`, against a `w`-column
`(E₄²E₆ L_S / Δ, -θ₂⁴, E₄E₆ (θ₃⁸ - θ₄⁸) / Δ)`, over the level-`1` denominator
`1728 π Δ(w) (j(τ) - j(w))`. Its laws, all unconditional:
- `Φ₋(τ + 1, w) = Φ₋(τ, w) + πi B₋(τ, w)` with `1`-periodic `A₋`, `B₋`;
- `Φ₋(τ, w + 1) = -Φ₋(τ, w)`;
- the `S`-law `Φ₋(-1/τ, w) = τ¹² Φ₋(τ, w)`;
- for `g3Minus τ w = -w¹⁰ Φ₋(τ, -1/w)`:
  `g3Minus(τ, w + 1) + g3Minus(τ, w - 1) - 2 g3Minus(τ, w) = 2 Φ₋(τ, w)`.
-/

open Complex Real Filter Topology
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup SlashInvariantForm
open MathlibExt.Analysis.Fourier.ViazovskaDimEight hiding imPt imPt_im
open MathlibExt.Analysis.Fourier.CKMRVModularTools
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane

noncomputable section

namespace MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels

@[expose] public section

private lemma coe_S_smul (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = (-(z : ℂ))⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]

private lemma disc_ne_zero (z : ℍ) : ModularForm.discriminant z ≠ 0 :=
  ModularForm.discriminant_ne_zero z

private lemma S_smul_S (z : ℍ) : ModularGroup.S • (ModularGroup.S • z) = z := by
  apply UpperHalfPlane.ext
  rw [coe_S_smul, coe_S_smul]; simp

private lemma vadd_neg_one_vadd_one (w : ℍ) : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ w) = w := by
  apply UpperHalfPlane.ext; simp

/-! ### Section 1: Kernel definitions and algebraic transformation laws -/

/-- Cauchy kernel of weight `10` in `τ` and `-8` in `z`:
`K₁₀(τ, z) = E₄(τ) E₆(τ) (E₄(z) / Δ(z)) / (j(τ) - j(z))`. -/
def K10 (τ z : ℍ) : ℂ :=
  (E₄ τ * E₆ τ * (E₄ z / ModularForm.discriminant z)) / (jInv τ - jInv z)

/-- Cauchy kernel of weight `12` in `τ` and `-10` in `z`:
`K₁₂(τ, z) = Δ(τ) (E₄(z)² E₆(z) / Δ(z)²) / (j(τ) - j(z))`. -/
def K12 (τ z : ℍ) : ℂ :=
  (ModularForm.discriminant τ * (E₄ z ^ 2 * E₆ z / ModularForm.discriminant z ^ 2)) /
    (jInv τ - jInv z)

/-- Cauchy kernel of weight `14` in `τ` and `-12` in `z`:
`K₁₄(τ, z) = E₄(τ)² E₆(τ) (1 / Δ(z)) / (j(τ) - j(z))`. -/
def K14 (τ z : ℍ) : ℂ :=
  (E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant z) / (jInv τ - jInv z)

/-- Weight-`(-8)`, depth-`2` correction `ω(z) = (E₄(z) - E₂(z)²) / (288 Δ(z)) = 1 + O(q)`. -/
def omega (z : ℍ) : ℂ :=
  (E₄ z - E2 z ^ 2) / (288 * ModularForm.discriminant z)

/-- Weight-`12` (in `τ`) block
`K_A(τ, z) = E₂(z) K₁₂ + Δ(τ) E₄(z)/Δ(z) + (E₄(τ)³ - 1008 Δ(τ)) ω(z)`. -/
def KA (τ z : ℍ) : ℂ :=
  E2 z * K12 τ z + ModularForm.discriminant τ * (E₄ z / ModularForm.discriminant z) +
    (E₄ τ ^ 3 - 1008 * ModularForm.discriminant τ) * omega z

/-- Weight-`10` (in `τ`) block `K_Z(τ, z) = K₁₀ + E₄(τ) E₆(τ) ω(z)`. -/
def KZ (τ z : ℍ) : ℂ :=
  K10 τ z + E₄ τ * E₆ τ * omega z

/-- Weight-`14` (in `τ`) block `K_B(τ, z) = E₂(z)² K₁₄ + E₄(τ)² E₆(τ) ω(z)`. -/
def KB (τ z : ℍ) : ℂ :=
  E2 z ^ 2 * K14 τ z + E₄ τ ^ 2 * E₆ τ * omega z

/-- Plus-sector `A`-block `G_a(τ, z) = K_A - E₂(τ) K_Z` (quasimodular of weight `12`, depth `1`
in `τ`). -/
def Ga (τ z : ℍ) : ℂ :=
  KA τ z - E2 τ * KZ τ z

/-- Plus-sector `B`-block `G_b(τ, z) = K_B - 2 E₂(τ) K_A + E₂(τ)² K_Z` (quasimodular of weight
`14`, depth `2` in `τ`). -/
def Gb (τ z : ℍ) : ℂ :=
  KB τ z - 2 * E2 τ * KA τ z + E2 τ ^ 2 * KZ τ z

/-- `1`-periodic `A`-component of `PhiPlus` in `τ`. -/
def APlusKer (τ z : ℍ) : ℂ := (I * π / 3) * Ga τ z

/-- `1`-periodic `B`-component of `PhiPlus` in `τ`. -/
def BPlusKer (τ z : ℍ) : ℂ := (-I * π / 18) * Gb τ z

/-- Plus-sector generating kernel `Φ₊(τ, z) = A₊(τ, z) + πi τ B₊(τ, z)`. -/
def PhiPlus (τ z : ℍ) : ℂ := APlusKer τ z + π * I * (τ : ℂ) * BPlusKer τ z

/-- `S`-transformed plus-sector kernel `g_{3,+}(τ, z) = z¹⁰ Φ₊(τ, -1/z)`. -/
def g3Plus (τ z : ℍ) : ℂ := (z : ℂ) ^ 10 * PhiPlus τ (ModularGroup.S • z)

/-- `S`-transformed `B`-component `g_{3,B,+}(τ, z) = z¹⁰ B₊(τ, -1/z)`. -/
def g3BPlus (τ z : ℍ) : ℂ := (z : ℂ) ^ 10 * BPlusKer τ (ModularGroup.S • z)

/-- `τ`-only coefficient `X(τ) = E₂²E₄E₆ - 2E₂E₄³ + E₄²E₆ + 2016 E₂Δ` of the quadratic
decomposition of `g3Plus`. -/
def Xc (τ : ℍ) : ℂ :=
  E2 τ ^ 2 * E₄ τ * E₆ τ - 2 * E2 τ * E₄ τ ^ 3 + E₄ τ ^ 2 * E₆ τ +
    2016 * E2 τ * ModularForm.discriminant τ

/-- `τ`-only coefficient `Y(τ) = 1008 Δ + E₂E₄E₆ - E₄³` of the quadratic decomposition of
`g3Plus`. -/
def Yc (τ : ℍ) : ℂ :=
  1008 * ModularForm.discriminant τ + E2 τ * E₄ τ * E₆ τ - E₄ τ ^ 3

/-- Linear coefficient `P₁(τ, w)` of `g3Plus τ w` (a `1`-periodic function of `w`). -/
def g3PlusP1 (τ w : ℍ) : ℂ :=
  2 * K12 τ w + (2 * π * I / 3) * (τ : ℂ) * (E2 τ * K12 τ w - E2 w * K14 τ w) +
    E2 w * (π * I * (τ : ℂ) * Xc τ + 6 * Yc τ) / (432 * ModularForm.discriminant w)

/-- Constant coefficient `P₂(τ, w)` of `g3Plus τ w` (a `1`-periodic function of `w`). -/
def g3PlusP2 (τ w : ℍ) : ℂ :=
  -2 * (τ : ℂ) * K14 τ w +
    ((τ : ℂ) * Xc τ / 144 - I * Yc τ / (24 * π)) / ModularForm.discriminant w

theorem PhiPlus_eq (τ z : ℍ) :
    PhiPlus τ z = (I * π / 3) * Ga τ z + (π ^ 2 / 18) * (τ : ℂ) * Gb τ z := by
  unfold PhiPlus APlusKer BPlusKer
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination -(π : ℂ) ^ 2 * (τ : ℂ) * Gb τ z / 18 * hI2

/-! #### `1`-periodicity and `S`-transformation laws of the Cauchy kernels and `ω` -/

theorem K10_tau_vadd_one (τ z : ℍ) : K10 ((1 : ℝ) +ᵥ τ) z = K10 τ z := by
  unfold K10; rw [E₄_vadd_one, E₆_vadd_one, jInv_vadd_one]

theorem K12_tau_vadd_one (τ z : ℍ) : K12 ((1 : ℝ) +ᵥ τ) z = K12 τ z := by
  unfold K12; rw [discriminant_vadd_one, jInv_vadd_one]

theorem K14_tau_vadd_one (τ z : ℍ) : K14 ((1 : ℝ) +ᵥ τ) z = K14 τ z := by
  unfold K14; rw [E₄_vadd_one, E₆_vadd_one, jInv_vadd_one]

theorem K10_z_vadd_one (τ z : ℍ) : K10 τ ((1 : ℝ) +ᵥ z) = K10 τ z := by
  unfold K10; rw [E₄_vadd_one, discriminant_vadd_one, jInv_vadd_one]

theorem K12_z_vadd_one (τ z : ℍ) : K12 τ ((1 : ℝ) +ᵥ z) = K12 τ z := by
  unfold K12; rw [E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one, jInv_vadd_one]

theorem K14_z_vadd_one (τ z : ℍ) : K14 τ ((1 : ℝ) +ᵥ z) = K14 τ z := by
  unfold K14; rw [discriminant_vadd_one, jInv_vadd_one]

theorem omega_vadd_one (z : ℍ) : omega ((1 : ℝ) +ᵥ z) = omega z := by
  unfold omega; rw [E₄_vadd_one, E2_vadd_one, discriminant_vadd_one]

theorem K10_tau_S_smul (τ z : ℍ) : K10 (ModularGroup.S • τ) z = (τ : ℂ) ^ 10 * K10 τ z := by
  unfold K10; rw [E₄_S_smul, E₆_S_smul, jInv_S_smul]; ring

theorem K12_tau_S_smul (τ z : ℍ) : K12 (ModularGroup.S • τ) z = (τ : ℂ) ^ 12 * K12 τ z := by
  unfold K12; rw [discriminant_S_smul, jInv_S_smul]; ring

theorem K14_tau_S_smul (τ z : ℍ) : K14 (ModularGroup.S • τ) z = (τ : ℂ) ^ 14 * K14 τ z := by
  unfold K14; rw [E₄_S_smul, E₆_S_smul, jInv_S_smul]; ring

theorem K10_z_S_smul (τ z : ℍ) : K10 τ (ModularGroup.S • z) = ((z : ℂ) ^ 8)⁻¹ * K10 τ z := by
  unfold K10; rw [E₄_S_smul, discriminant_S_smul, jInv_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hd := disc_ne_zero z
  field_simp

theorem K12_z_S_smul (τ z : ℍ) : K12 τ (ModularGroup.S • z) = ((z : ℂ) ^ 10)⁻¹ * K12 τ z := by
  unfold K12; rw [E₄_S_smul, E₆_S_smul, discriminant_S_smul, jInv_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hd := disc_ne_zero z
  field_simp

theorem K14_z_S_smul (τ z : ℍ) : K14 τ (ModularGroup.S • z) = ((z : ℂ) ^ 12)⁻¹ * K14 τ z := by
  unfold K14; rw [discriminant_S_smul, jInv_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hd := disc_ne_zero z
  field_simp

theorem E₄_div_discriminant_S_smul (z : ℍ) :
    E₄ (ModularGroup.S • z) / ModularForm.discriminant (ModularGroup.S • z) =
      ((z : ℂ) ^ 8)⁻¹ * (E₄ z / ModularForm.discriminant z) := by
  rw [E₄_S_smul, discriminant_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hd := disc_ne_zero z
  field_simp

/-- `S`-law of the depth-`2` correction:
`ω(-1/z) = z⁻⁸ ω(z) + (12 i z E₂(z) / π + 36 / π²) / (288 z¹⁰ Δ(z))`. -/
theorem omega_S_smul (z : ℍ) :
    omega (ModularGroup.S • z) = ((z : ℂ) ^ 8)⁻¹ * omega z +
      ((z : ℂ) ^ 10)⁻¹ * ((12 * I / π) * (z : ℂ) * E2 z + 36 / (π : ℂ) ^ 2) /
        (288 * ModularForm.discriminant z) := by
  unfold omega; rw [E₄_S_smul, E2_S_smul, discriminant_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hd := disc_ne_zero z
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  field_simp
  linear_combination (-36 : ℂ) * hI2

/-! #### `T`-laws and `S`-laws of the blocks and of `PhiPlus` -/

theorem KA_tau_vadd_one (τ z : ℍ) : KA ((1 : ℝ) +ᵥ τ) z = KA τ z := by
  unfold KA; rw [K12_tau_vadd_one, discriminant_vadd_one, E₄_vadd_one]

theorem KZ_tau_vadd_one (τ z : ℍ) : KZ ((1 : ℝ) +ᵥ τ) z = KZ τ z := by
  unfold KZ; rw [K10_tau_vadd_one, E₄_vadd_one, E₆_vadd_one]

theorem KB_tau_vadd_one (τ z : ℍ) : KB ((1 : ℝ) +ᵥ τ) z = KB τ z := by
  unfold KB; rw [K14_tau_vadd_one, E₄_vadd_one, E₆_vadd_one]

theorem KA_z_vadd_one (τ z : ℍ) : KA τ ((1 : ℝ) +ᵥ z) = KA τ z := by
  unfold KA
  rw [E2_vadd_one, K12_z_vadd_one, E₄_vadd_one, discriminant_vadd_one, omega_vadd_one]

theorem KZ_z_vadd_one (τ z : ℍ) : KZ τ ((1 : ℝ) +ᵥ z) = KZ τ z := by
  unfold KZ; rw [K10_z_vadd_one, omega_vadd_one]

theorem KB_z_vadd_one (τ z : ℍ) : KB τ ((1 : ℝ) +ᵥ z) = KB τ z := by
  unfold KB; rw [E2_vadd_one, K14_z_vadd_one, omega_vadd_one]

theorem KA_tau_S_smul (τ z : ℍ) : KA (ModularGroup.S • τ) z = (τ : ℂ) ^ 12 * KA τ z := by
  unfold KA; rw [K12_tau_S_smul, discriminant_S_smul, E₄_S_smul]; ring

theorem KZ_tau_S_smul (τ z : ℍ) : KZ (ModularGroup.S • τ) z = (τ : ℂ) ^ 10 * KZ τ z := by
  unfold KZ; rw [K10_tau_S_smul, E₄_S_smul, E₆_S_smul]; ring

theorem KB_tau_S_smul (τ z : ℍ) : KB (ModularGroup.S • τ) z = (τ : ℂ) ^ 14 * KB τ z := by
  unfold KB; rw [K14_tau_S_smul, E₄_S_smul, E₆_S_smul]; ring

theorem Ga_tau_vadd_one (τ z : ℍ) : Ga ((1 : ℝ) +ᵥ τ) z = Ga τ z := by
  unfold Ga; rw [KA_tau_vadd_one, E2_vadd_one, KZ_tau_vadd_one]

theorem Gb_tau_vadd_one (τ z : ℍ) : Gb ((1 : ℝ) +ᵥ τ) z = Gb τ z := by
  unfold Gb; rw [KB_tau_vadd_one, E2_vadd_one, KA_tau_vadd_one, KZ_tau_vadd_one]

theorem Ga_z_vadd_one (τ z : ℍ) : Ga τ ((1 : ℝ) +ᵥ z) = Ga τ z := by
  unfold Ga; rw [KA_z_vadd_one, KZ_z_vadd_one]

theorem Gb_z_vadd_one (τ z : ℍ) : Gb τ ((1 : ℝ) +ᵥ z) = Gb τ z := by
  unfold Gb; rw [KB_z_vadd_one, KA_z_vadd_one, KZ_z_vadd_one]

theorem APlusKer_tau_vadd_one (τ z : ℍ) : APlusKer ((1 : ℝ) +ᵥ τ) z = APlusKer τ z := by
  unfold APlusKer; rw [Ga_tau_vadd_one]

theorem BPlusKer_tau_vadd_one (τ z : ℍ) : BPlusKer ((1 : ℝ) +ᵥ τ) z = BPlusKer τ z := by
  unfold BPlusKer; rw [Gb_tau_vadd_one]

theorem APlusKer_z_vadd_one (τ z : ℍ) : APlusKer τ ((1 : ℝ) +ᵥ z) = APlusKer τ z := by
  unfold APlusKer; rw [Ga_z_vadd_one]

theorem BPlusKer_z_vadd_one (τ z : ℍ) : BPlusKer τ ((1 : ℝ) +ᵥ z) = BPlusKer τ z := by
  unfold BPlusKer; rw [Gb_z_vadd_one]

theorem PhiPlus_tau_vadd_one (τ z : ℍ) :
    PhiPlus ((1 : ℝ) +ᵥ τ) z = PhiPlus τ z + π * I * BPlusKer τ z := by
  unfold PhiPlus
  rw [APlusKer_tau_vadd_one, BPlusKer_tau_vadd_one, UpperHalfPlane.coe_vadd]
  push_cast; ring

theorem PhiPlus_z_vadd_one (τ z : ℍ) : PhiPlus τ ((1 : ℝ) +ᵥ z) = PhiPlus τ z := by
  unfold PhiPlus; rw [APlusKer_z_vadd_one, BPlusKer_z_vadd_one]

/-- `S`-law of the plus-sector kernel: `Φ₊(-1/τ, z) = -τ¹² Φ₊(τ, z)`. -/
theorem PhiPlus_tau_S_smul (τ z : ℍ) :
    PhiPlus (ModularGroup.S • τ) z = -(τ : ℂ) ^ 12 * PhiPlus τ z := by
  rw [PhiPlus_eq, PhiPlus_eq]
  unfold Ga Gb
  rw [KA_tau_S_smul, KZ_tau_S_smul, KB_tau_S_smul, E2_S_smul, coe_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf

theorem g3Plus_tau_S_smul (τ z : ℍ) :
    g3Plus (ModularGroup.S • τ) z = -(τ : ℂ) ^ 12 * g3Plus τ z := by
  unfold g3Plus; rw [PhiPlus_tau_S_smul]; ring

/-! #### Quadratic decomposition of `g3Plus` and the second-difference identity -/

theorem g3PlusP1_vadd_one (τ w : ℍ) : g3PlusP1 τ ((1 : ℝ) +ᵥ w) = g3PlusP1 τ w := by
  unfold g3PlusP1; rw [K12_z_vadd_one, K14_z_vadd_one, E2_vadd_one, discriminant_vadd_one]

theorem g3PlusP2_vadd_one (τ w : ℍ) : g3PlusP2 τ ((1 : ℝ) +ᵥ w) = g3PlusP2 τ w := by
  unfold g3PlusP2; rw [K14_z_vadd_one, discriminant_vadd_one]

/-- Quadratic decomposition of `g₃₊(τ, w)` with `1`-periodic coefficients in `w`. -/
theorem g3Plus_eq_quad (τ w : ℍ) :
    g3Plus τ w = (w : ℂ) ^ 2 * PhiPlus τ w + (w : ℂ) * g3PlusP1 τ w + g3PlusP2 τ w := by
  unfold g3Plus g3PlusP1 g3PlusP2 Xc Yc
  rw [PhiPlus_eq, PhiPlus_eq]
  unfold Ga Gb KA KZ KB
  rw [E2_S_smul, K10_z_S_smul, K12_z_S_smul, K14_z_S_smul, E₄_div_discriminant_S_smul,
    omega_S_smul]
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd := disc_ne_zero w
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  unfold omega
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
  rw [PhiPlus_z_vadd_one, g3PlusP1_vadd_one, g3PlusP2_vadd_one]
  rw [hshift_neg (PhiPlus τ) (PhiPlus_z_vadd_one τ),
    hshift_neg (g3PlusP1 τ) (g3PlusP1_vadd_one τ),
    hshift_neg (g3PlusP2 τ) (g3PlusP2_vadd_one τ)]
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-! ### Section 1B: Minus-sector kernel (CKMRV §4.4) and algebraic transformation laws -/

/-- Weight-`2` logarithmic `Γ(2)` row `ψ₂(τ) = (θ₃⁴ + θ₄⁴) L(τ) - (θ₃⁴ + θ₂⁴) L_S(τ)`. -/
def psi2 (τ : ℍ) : ℂ :=
  (theta3 τ ^ 4 + theta4 τ ^ 4) * L τ - (theta3 τ ^ 4 + theta2 τ ^ 4) * L_S τ

/-- Weight-`4` logarithmic `Γ(2)` row
`ψ₄(τ) = (θ₃⁸ + θ₄⁸ - 2θ₂⁸) L(τ) + (θ₃⁸ + θ₂⁸ - 2θ₄⁸) L_S(τ)`. -/
def psi4 (τ : ℍ) : ℂ :=
  ((theta3 τ ^ 4) ^ 2 + (theta4 τ ^ 4) ^ 2 - 2 * (theta2 τ ^ 4) ^ 2) * L τ +
    ((theta3 τ ^ 4) ^ 2 + (theta2 τ ^ 4) ^ 2 - 2 * (theta4 τ ^ 4) ^ 2) * L_S τ

/-- `B`-coefficient of `ψ₂`: `ψ₂(τ + 1) = ψ₂(τ) + πi (θ₃⁴ + θ₄⁴)(τ)`. -/
def psi2B (τ : ℍ) : ℂ := theta3 τ ^ 4 + theta4 τ ^ 4

/-- `B`-coefficient of `ψ₄`. -/
def psi4B (τ : ℍ) : ℂ :=
  (theta3 τ ^ 4) ^ 2 + (theta4 τ ^ 4) ^ 2 - 2 * (theta2 τ ^ 4) ^ 2

/-- `1`-periodic part `ψ₂(τ) - πiτ ψ₂ᴮ(τ)`. -/
def psi2A (τ : ℍ) : ℂ := psi2 τ - π * I * (τ : ℂ) * psi2B τ

/-- `1`-periodic part `ψ₄(τ) - πiτ ψ₄ᴮ(τ)`. -/
def psi4A (τ : ℍ) : ℂ := psi4 τ - π * I * (τ : ℂ) * psi4B τ

/-- `z`-side entry `b₀(w) = E₄(w)² E₆(w) L_S(w) / Δ(w)`. -/
def mb0 (w : ℍ) : ℂ := E₄ w ^ 2 * E₆ w / ModularForm.discriminant w * L_S w

/-- `z`-side entry `b₁(w) = -θ₂(w)⁴`. -/
def mb1 (w : ℍ) : ℂ := -theta2 w ^ 4

/-- `z`-side entry `b₂(w) = E₄(w) E₆(w) (θ₃⁸ - θ₄⁸)(w) / Δ(w)`. -/
def mb2 (w : ℍ) : ℂ :=
  E₄ w * E₆ w / ModularForm.discriminant w * ((theta3 w ^ 4) ^ 2 - (theta4 w ^ 4) ^ 2)

/-- The bilinear form underlying the minus-sector kernel: for a `τ`-row `(c, r₂, r₄)` and a
`w`-column `(b₀, b₁, b₂)`, with `J = j(τ) - j(w)` and `N = 1728`,
`-i / (N π Δ(w) J) · [c Δ(τ)(-2N b₀ - 2N J b₁) + E₄E₆(τ) r₂ ((j(τ) + 2J) b₁ - b₂)
  + E₄(τ)² r₄ ((N - 2J - j(τ)) b₁ + b₂)]`. -/
def minusForm (c r2 r4 b0 b1 b2 : ℂ) (τ w : ℍ) : ℂ :=
  -I / (1728 * π * ModularForm.discriminant w * (jInv τ - jInv w)) *
    (c * ModularForm.discriminant τ * (-2 * 1728 * b0 - 2 * 1728 * (jInv τ - jInv w) * b1) +
      E₄ τ * E₆ τ * r2 * ((jInv τ + 2 * (jInv τ - jInv w)) * b1 - b2) +
      E₄ τ ^ 2 * r4 * ((1728 - 2 * (jInv τ - jInv w) - jInv τ) * b1 + b2))

/-- `1`-periodic `A`-component of `PhiMinus` in `τ`. -/
def AMinusKer (τ w : ℍ) : ℂ := minusForm 1 (psi2A τ) (psi4A τ) (mb0 w) (mb1 w) (mb2 w) τ w

/-- `1`-periodic `B`-component of `PhiMinus` in `τ`. -/
def BMinusKer (τ w : ℍ) : ℂ := minusForm 0 (psi2B τ) (psi4B τ) (mb0 w) (mb1 w) (mb2 w) τ w

/-- Minus-sector generating kernel `Φ₋(τ, w) = A₋(τ, w) + πiτ B₋(τ, w)`; it equals
`-2i w¹⁰ K₋(τ, -1/w)` for the kernel `K₋` of CKMRV §4.4. -/
def PhiMinus (τ w : ℍ) : ℂ := AMinusKer τ w + π * I * (τ : ℂ) * BMinusKer τ w

/-- `S`-transformed minus-sector kernel `g_{3,-}(τ, z) = -z¹⁰ Φ₋(τ, -1/z)`. -/
def g3Minus (τ z : ℍ) : ℂ := -((z : ℂ) ^ 10 * PhiMinus τ (ModularGroup.S • z))

/-- `S`-transformed `B`-component `g_{3,B,-}(τ, z) = -z¹⁰ B₋(τ, -1/z)`. -/
def g3BMinus (τ z : ℍ) : ℂ := -((z : ℂ) ^ 10 * BMinusKer τ (ModularGroup.S • z))

theorem PhiMinus_eq (τ w : ℍ) :
    PhiMinus τ w = minusForm 1 (psi2 τ) (psi4 τ) (mb0 w) (mb1 w) (mb2 w) τ w := by
  unfold PhiMinus AMinusKer BMinusKer minusForm psi2A psi4A
  ring

/-! #### `T`-laws -/

theorem psi2A_vadd_one (τ : ℍ) : psi2A ((1 : ℝ) +ᵥ τ) = psi2A τ := by
  unfold psi2A psi2 psi2B
  rw [theta3_vadd_one, theta4_vadd_one, theta2_pow_four_vadd_one, L_vadd_one, L_S_vadd_one,
    UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  ring

theorem psi4A_vadd_one (τ : ℍ) : psi4A ((1 : ℝ) +ᵥ τ) = psi4A τ := by
  unfold psi4A psi4 psi4B
  rw [theta3_vadd_one, theta4_vadd_one, theta2_pow_four_vadd_one, L_vadd_one, L_S_vadd_one,
    UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  ring

theorem psi2B_vadd_one (τ : ℍ) : psi2B ((1 : ℝ) +ᵥ τ) = psi2B τ := by
  unfold psi2B; rw [theta3_vadd_one, theta4_vadd_one]; ring

theorem psi4B_vadd_one (τ : ℍ) : psi4B ((1 : ℝ) +ᵥ τ) = psi4B τ := by
  unfold psi4B; rw [theta3_vadd_one, theta4_vadd_one, theta2_pow_four_vadd_one]; ring

theorem mb0_vadd_one (w : ℍ) : mb0 ((1 : ℝ) +ᵥ w) = -mb0 w := by
  unfold mb0; rw [E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one, L_S_vadd_one]; ring

theorem mb1_vadd_one (w : ℍ) : mb1 ((1 : ℝ) +ᵥ w) = -mb1 w := by
  unfold mb1; rw [theta2_pow_four_vadd_one]

theorem mb2_vadd_one (w : ℍ) : mb2 ((1 : ℝ) +ᵥ w) = -mb2 w := by
  unfold mb2
  rw [E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one, theta3_vadd_one, theta4_vadd_one]
  ring

theorem minusForm_tau_vadd_one (c r2 r4 b0 b1 b2 : ℂ) (τ w : ℍ) :
    minusForm c r2 r4 b0 b1 b2 ((1 : ℝ) +ᵥ τ) w = minusForm c r2 r4 b0 b1 b2 τ w := by
  unfold minusForm; rw [discriminant_vadd_one, E₄_vadd_one, E₆_vadd_one, jInv_vadd_one]

/-- The form is odd under simultaneous negation of the `w`-column, with `w`-periodic
coefficients. -/
theorem minusForm_z_vadd_one (c r2 r4 b0 b1 b2 : ℂ) (τ w : ℍ) :
    minusForm c r2 r4 (-b0) (-b1) (-b2) τ ((1 : ℝ) +ᵥ w) = -minusForm c r2 r4 b0 b1 b2 τ w := by
  unfold minusForm; rw [discriminant_vadd_one, jInv_vadd_one]; ring

theorem AMinusKer_tau_vadd_one (τ w : ℍ) : AMinusKer ((1 : ℝ) +ᵥ τ) w = AMinusKer τ w := by
  unfold AMinusKer; rw [psi2A_vadd_one, psi4A_vadd_one, minusForm_tau_vadd_one]

theorem BMinusKer_tau_vadd_one (τ w : ℍ) : BMinusKer ((1 : ℝ) +ᵥ τ) w = BMinusKer τ w := by
  unfold BMinusKer; rw [psi2B_vadd_one, psi4B_vadd_one, minusForm_tau_vadd_one]

theorem AMinusKer_z_vadd_one (τ w : ℍ) : AMinusKer τ ((1 : ℝ) +ᵥ w) = -AMinusKer τ w := by
  unfold AMinusKer; rw [mb0_vadd_one, mb1_vadd_one, mb2_vadd_one, minusForm_z_vadd_one]

theorem BMinusKer_z_vadd_one (τ w : ℍ) : BMinusKer τ ((1 : ℝ) +ᵥ w) = -BMinusKer τ w := by
  unfold BMinusKer; rw [mb0_vadd_one, mb1_vadd_one, mb2_vadd_one, minusForm_z_vadd_one]

theorem PhiMinus_tau_vadd_one (τ w : ℍ) :
    PhiMinus ((1 : ℝ) +ᵥ τ) w = PhiMinus τ w + π * I * BMinusKer τ w := by
  unfold PhiMinus
  rw [AMinusKer_tau_vadd_one, BMinusKer_tau_vadd_one, UpperHalfPlane.coe_vadd,
    Complex.ofReal_one]
  ring

theorem PhiMinus_z_vadd_one (τ w : ℍ) : PhiMinus τ ((1 : ℝ) +ᵥ w) = -PhiMinus τ w := by
  unfold PhiMinus; rw [AMinusKer_z_vadd_one, BMinusKer_z_vadd_one]; ring

/-! #### `S`-laws -/

theorem psi2_S_smul (τ : ℍ) : psi2 (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * psi2 τ := by
  have hLS : L_S (ModularGroup.S • τ) = L τ := by unfold L_S; rw [S_smul_S]
  have hL : L (ModularGroup.S • τ) = L_S τ := rfl
  unfold psi2
  rw [theta3_S_smul_pow_four, theta4_S_smul_pow_four, theta2_S_smul_pow_four, hLS, hL]
  ring

theorem psi4_S_smul (τ : ℍ) : psi4 (ModularGroup.S • τ) = (τ : ℂ) ^ 4 * psi4 τ := by
  have hLS : L_S (ModularGroup.S • τ) = L τ := by unfold L_S; rw [S_smul_S]
  have hL : L (ModularGroup.S • τ) = L_S τ := rfl
  unfold psi4
  rw [theta3_S_smul_pow_four, theta4_S_smul_pow_four, theta2_S_smul_pow_four, hLS, hL]
  ring

/-- `S`-law of the minus-sector kernel: `Φ₋(-1/τ, w) = τ¹² Φ₋(τ, w)`. -/
theorem PhiMinus_tau_S_smul (τ w : ℍ) :
    PhiMinus (ModularGroup.S • τ) w = (τ : ℂ) ^ 12 * PhiMinus τ w := by
  rw [PhiMinus_eq, PhiMinus_eq, psi2_S_smul, psi4_S_smul]
  unfold minusForm
  rw [discriminant_S_smul, E₄_S_smul, E₆_S_smul, jInv_S_smul]
  ring

theorem g3Minus_tau_S_smul (τ z : ℍ) :
    g3Minus (ModularGroup.S • τ) z = (τ : ℂ) ^ 12 * g3Minus τ z := by
  unfold g3Minus; rw [PhiMinus_tau_S_smul]; ring

/-! #### Explicit `g3Minus` and the second-difference identity -/

/-- `w`-column of `g3Minus`: `b̃₀(w) = E₄(w)² E₆(w) L(w) / Δ(w)`. -/
def mc0 (w : ℍ) : ℂ := E₄ w ^ 2 * E₆ w / ModularForm.discriminant w * L w

/-- `w`-column of `g3Minus`: `b̃₁(w) = θ₄(w)⁴`. -/
def mc1 (w : ℍ) : ℂ := theta4 w ^ 4

/-- `w`-column of `g3Minus`: `b̃₂(w) = E₄(w) E₆(w) (θ₃⁸ - θ₂⁸)(w) / Δ(w)`. -/
def mc2 (w : ℍ) : ℂ :=
  E₄ w * E₆ w / ModularForm.discriminant w * ((theta3 w ^ 4) ^ 2 - (theta2 w ^ 4) ^ 2)

theorem minusForm_z_S_smul (c r2 r4 b0 b1 b2 : ℂ) (τ w : ℍ) :
    (w : ℂ) ^ 10 * minusForm c r2 r4 ((w : ℂ) ^ 2 * b0) ((w : ℂ) ^ 2 * b1) ((w : ℂ) ^ 2 * b2) τ
      (ModularGroup.S • w) = minusForm c r2 r4 b0 b1 b2 τ w := by
  unfold minusForm
  rw [discriminant_S_smul, jInv_S_smul]
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  field_simp

theorem g3Minus_eq (τ w : ℍ) :
    g3Minus τ w = -minusForm 1 (psi2 τ) (psi4 τ) (mc0 w) (mc1 w) (mc2 w) τ w := by
  have hLS : L_S (ModularGroup.S • w) = L w := by unfold L_S; rw [S_smul_S]
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  have hd := disc_ne_zero w
  have h0 : mb0 (ModularGroup.S • w) = (w : ℂ) ^ 2 * mc0 w := by
    unfold mb0 mc0; rw [E₄_S_smul, E₆_S_smul, discriminant_S_smul, hLS]; field_simp
  have h1 : mb1 (ModularGroup.S • w) = (w : ℂ) ^ 2 * mc1 w := by
    unfold mb1 mc1; rw [theta2_S_smul_pow_four]; ring
  have h2 : mb2 (ModularGroup.S • w) = (w : ℂ) ^ 2 * mc2 w := by
    unfold mb2 mc2
    rw [E₄_S_smul, E₆_S_smul, discriminant_S_smul, theta3_S_smul_pow_four,
      theta4_S_smul_pow_four]
    field_simp
  unfold g3Minus
  rw [PhiMinus_eq, h0, h1, h2, minusForm_z_S_smul]

theorem mc0_vadd_one (w : ℍ) : mc0 ((1 : ℝ) +ᵥ w) = mc0 w - mb0 w + π * I *
    (E₄ w ^ 2 * E₆ w / ModularForm.discriminant w) := by
  unfold mc0 mb0; rw [E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one, L_vadd_one]; ring

theorem mc1_vadd_one (w : ℍ) : mc1 ((1 : ℝ) +ᵥ w) = theta3 w ^ 4 := by
  unfold mc1; rw [theta4_vadd_one]

theorem mc2_vadd_one (w : ℍ) : mc2 ((1 : ℝ) +ᵥ w) =
    E₄ w * E₆ w / ModularForm.discriminant w * ((theta4 w ^ 4) ^ 2 - (theta2 w ^ 4) ^ 2) := by
  unfold mc2
  rw [E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one, theta3_vadd_one,
    theta2_pow_four_vadd_one]
  ring

/-- Second difference of the form in the `w`-column. -/
theorem minusForm_second_diff_col (c r2 r4 x0 x1 x2 y0 y1 y2 z0 z1 z2 b0 b1 b2 : ℂ)
    (τ w : ℍ) (h0 : x0 + y0 - 2 * z0 = -2 * b0) (h1 : x1 + y1 - 2 * z1 = -2 * b1)
    (h2 : x2 + y2 - 2 * z2 = -2 * b2) :
    minusForm c r2 r4 x0 x1 x2 τ w + minusForm c r2 r4 y0 y1 y2 τ w -
        2 * minusForm c r2 r4 z0 z1 z2 τ w = -2 * minusForm c r2 r4 b0 b1 b2 τ w := by
  unfold minusForm
  linear_combination -I / (1728 * π * ModularForm.discriminant w * (jInv τ - jInv w)) *
    (c * ModularForm.discriminant τ * (-2 * 1728) * h0 +
      (c * ModularForm.discriminant τ * (-2 * 1728 * (jInv τ - jInv w)) +
        E₄ τ * E₆ τ * r2 * (jInv τ + 2 * (jInv τ - jInv w)) +
        E₄ τ ^ 2 * r4 * (1728 - 2 * (jInv τ - jInv w) - jInv τ)) * h1 +
      (-(E₄ τ * E₆ τ * r2) + E₄ τ ^ 2 * r4) * h2)

theorem g3Minus_second_diff (τ w : ℍ) :
    g3Minus τ ((1 : ℝ) +ᵥ w) + g3Minus τ ((-1 : ℝ) +ᵥ w) - 2 * g3Minus τ w =
      2 * PhiMinus τ w := by
  set u : ℍ := (-1 : ℝ) +ᵥ w with hu
  have hw : (1 : ℝ) +ᵥ u = w := vadd_neg_one_vadd_one w
  have hform : ∀ (b0 b1 b2 : ℂ),
      minusForm 1 (psi2 τ) (psi4 τ) b0 b1 b2 τ ((1 : ℝ) +ᵥ w) =
        minusForm 1 (psi2 τ) (psi4 τ) b0 b1 b2 τ w ∧
      minusForm 1 (psi2 τ) (psi4 τ) b0 b1 b2 τ u =
        minusForm 1 (psi2 τ) (psi4 τ) b0 b1 b2 τ w := by
    intro b0 b1 b2
    have h1 := minusForm_z_vadd_one 1 (psi2 τ) (psi4 τ) (-b0) (-b1) (-b2) τ w
    have h2 := minusForm_z_vadd_one 1 (psi2 τ) (psi4 τ) (-b0) (-b1) (-b2) τ u
    simp only [neg_neg] at h1 h2
    rw [hw] at h2
    refine ⟨?_, ?_⟩
    · rw [h1]
      unfold minusForm; ring
    · have h3 : minusForm 1 (psi2 τ) (psi4 τ) (-b0) (-b1) (-b2) τ u =
          -minusForm 1 (psi2 τ) (psi4 τ) b0 b1 b2 τ u := by unfold minusForm; ring
      linear_combination h3 - h2
  have hE : ∀ k : ℕ, E₄ u ^ k * E₆ u / ModularForm.discriminant u =
      E₄ w ^ k * E₆ w / ModularForm.discriminant w := by
    intro k; rw [← hw, E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one]
  have hθ3 : theta3 u = theta4 w := by rw [← hw, theta4_vadd_one]
  have hθ4 : theta4 u = theta3 w := by rw [← hw, theta3_vadd_one]
  have hθ2 : theta2 u ^ 4 = -theta2 w ^ 4 := by
    rw [← hw, theta2_pow_four_vadd_one]; ring
  have hL : L u = L w - L_S w - π * I := by
    have h := L_vadd_one u
    have h' := L_S_vadd_one u
    rw [hw] at h h'
    linear_combination -h + h'
  have hJ := jacobi_abstruse_identity w
  have h0 : mc0 ((1 : ℝ) +ᵥ w) + mc0 u - 2 * mc0 w = -2 * mb0 w := by
    rw [mc0_vadd_one]
    unfold mc0 mb0
    have h := hE 2
    rw [h, hL]; ring
  have h1 : mc1 ((1 : ℝ) +ᵥ w) + mc1 u - 2 * mc1 w = -2 * mb1 w := by
    rw [mc1_vadd_one]
    unfold mc1 mb1
    rw [hθ4]
    linear_combination 2 * hJ
  have h2 : mc2 ((1 : ℝ) +ᵥ w) + mc2 u - 2 * mc2 w = -2 * mb2 w := by
    rw [mc2_vadd_one]
    unfold mc2 mb2
    have h := hE 1
    simp only [pow_one] at h
    rw [h, hθ3, hθ2]; ring
  have key := minusForm_second_diff_col 1 (psi2 τ) (psi4 τ) _ _ _ _ _ _ _ _ _ _ _ _ τ w h0 h1 h2
  rw [g3Minus_eq τ ((1 : ℝ) +ᵥ w), g3Minus_eq τ u, g3Minus_eq τ w,
    (hform (mc0 ((1 : ℝ) +ᵥ w)) (mc1 ((1 : ℝ) +ᵥ w)) (mc2 ((1 : ℝ) +ᵥ w))).1,
    (hform (mc0 u) (mc1 u) (mc2 u)).2, PhiMinus_eq]
  linear_combination -key

end

end MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels
