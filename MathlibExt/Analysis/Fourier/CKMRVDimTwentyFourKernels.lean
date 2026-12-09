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

Section 2 proves the removable singularities and residues used by the contour argument, for
`E₄(τ) ≠ 0, E₆(τ) ≠ 0`. All kernels share the level-`1` denominator `j(τ) - j(w)`, so one
simple-pole lemma `exists_tendsto_jpole` covers both sectors: `Φ₊, Φ₋` are removable at `w = τ`
and `w = -1/τ`; `g3Plus` has residue `m / (πi)` at `τ + m`; `g3Minus` is removable at `τ` and
`-1/τ` and has residue `±1 / (πi)` at `τ ± 1`. The minus-sector numerators vanish at `w = τ` by
polynomial identities in `θ₂⁴, θ₄⁴` (Jacobi), with `L`, `L_S` as free symbols.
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


/-! ### Section 2: Removable singularities and residues

Every kernel above is, near `w = τ`, of the form `N(w) / (j(τ) - j(w)) + R(w)` with `N`, `R`
holomorphic on `ℍ`: the Cauchy kernels `K₁₀, K₁₂, K₁₄` and the minus-sector form all share the
level-`1` denominator `j(τ) - j(w)`. So one simple-pole lemma (`exists_tendsto_jpole`) gives every
removable singularity and residue, once the numerator is evaluated at `w = τ`. -/

/-- Holomorphy of a function on `ℍ`, read through `ofComplex` on `upperHalfPlaneSet`. -/
def HolH (f : ℍ → ℂ) : Prop := DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet

namespace HolH

variable {f g : ℍ → ℂ}

lemma add (hf : HolH f) (hg : HolH g) : HolH (fun z => f z + g z) := DifferentiableOn.add hf hg

lemma sub (hf : HolH f) (hg : HolH g) : HolH (fun z => f z - g z) := DifferentiableOn.sub hf hg

lemma mul (hf : HolH f) (hg : HolH g) : HolH (fun z => f z * g z) := DifferentiableOn.mul hf hg

lemma neg (hf : HolH f) : HolH (fun z => -f z) := DifferentiableOn.neg hf

lemma pow (hf : HolH f) (n : ℕ) : HolH (fun z => f z ^ n) := DifferentiableOn.pow hf n

lemma const (c : ℂ) : HolH (fun _ => c) := differentiableOn_const c

lemma const_mul (hf : HolH f) (c : ℂ) : HolH (fun z => c * f z) := (const c).mul hf

lemma div (hf : HolH f) (hg : HolH g) (h0 : ∀ z, g z ≠ 0) : HolH (fun z => f z / g z) :=
  DifferentiableOn.div hf hg (fun _ _ => h0 _)

lemma coe : HolH (fun z : ℍ => (z : ℂ)) :=
  differentiableOn_id.congr fun w hw => by
    simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

end HolH

lemma holH_E2 : HolH E2 := differentiableOn_E2
lemma holH_E₄ : HolH E₄ := differentiableOn_E₄
lemma holH_E₆ : HolH E₆ := differentiableOn_E₆
lemma holH_disc : HolH ModularForm.discriminant := differentiableOn_discriminant
lemma holH_theta2 : HolH theta2 := differentiableOn_theta2
lemma holH_theta3 : HolH theta3 := differentiableOn_theta3
lemma holH_theta4 : HolH theta4 := differentiableOn_theta4
lemma holH_L : HolH L := differentiableOn_L
lemma holH_L_S : HolH L_S := differentiableOn_L_S

/-- `1 / Δ` is holomorphic on `ℍ`. -/
lemma holH_inv_disc : HolH fun z => (ModularForm.discriminant z)⁻¹ := by
  simpa [one_div] using (HolH.const 1).div holH_disc disc_ne_zero

/-- `-j'(τ) = 2πi E₄(τ)² E₆(τ) / Δ(τ)`, the derivative of `w ↦ j(τ) - j(w)` at `w = τ`. -/
def jDen (τ : ℍ) : ℂ := 2 * π * I * (E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ)

lemma jDen_ne_zero {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) : jDen τ ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (by simp [hpi, Complex.I_ne_zero])
    (div_ne_zero (mul_ne_zero (pow_ne_zero 2 h4) h6) (disc_ne_zero τ))

lemma hasDerivAt_jden (τ : ℍ) :
    HasDerivAt (fun w : ℂ => jInv τ - jInv (ofComplex w)) (jDen τ) (τ : ℂ) := by
  have h := (hasDerivAt_jInv τ).const_sub (jInv τ)
  unfold jDen
  exact h.congr_deriv (by ring)

/-- Near `w = τ` (punctured), `j(w) ≠ j(τ)`. -/
lemma eventually_jInv_ne {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (τ : ℂ), jInv τ ≠ jInv (ofComplex w) := by
  have hd := hasDerivAt_jden τ
  have hq : Tendsto (fun w => (jInv τ - jInv (ofComplex w)) / (w - (τ : ℂ))) (𝓝[≠] (τ : ℂ))
      (𝓝 (jDen τ)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd
    refine h.congr' (Eventually.of_forall fun w => ?_)
    rw [slope_def_field]; simp
  filter_upwards [hq.eventually (isOpen_ne.mem_nhds (jDen_ne_zero h4 h6))] with w hw heq
  rw [heq, sub_self, zero_div] at hw; exact hw rfl

/-- Simple pole of `N(w) / (j(τ) - j(w)) + R(w)` at `w = τ`, residue `N(τ) / jDen τ`. -/
theorem exists_tendsto_jpole {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) {N R : ℍ → ℂ}
    (hN : HolH N) (hR : HolH R) :
    ∃ L : ℂ, Tendsto (fun w => N (ofComplex w) / (jInv τ - jInv (ofComplex w)) +
      R (ofComplex w) - (N τ / jDen τ) / (w - (τ : ℂ))) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  have hτ : upperHalfPlaneSet ∈ 𝓝 (τ : ℂ) := isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hden : AnalyticAt ℂ (fun w : ℂ => jInv τ - jInv (ofComplex w)) (τ : ℂ) :=
    ((differentiableOn_const (jInv τ)).sub differentiableOn_jInv).analyticAt hτ
  obtain ⟨L, hL⟩ := CKMRVDimEightKernels.exists_tendsto_sub_simple_pole
    (DifferentiableOn.analyticAt hN hτ) hden (by simp) (hasDerivAt_jden τ) (jDen_ne_zero h4 h6)
  have hRc : Tendsto (fun w => R (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 (R τ)) := by
    have h := ((DifferentiableOn.differentiableAt hR hτ).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
    have hRτ : (R ∘ ofComplex) (τ : ℂ) = R τ := by simp
    rw [hRτ] at h
    exact h
  refine ⟨L + R τ, ?_⟩
  have hNτ : (N ∘ ofComplex) (τ : ℂ) = N τ := by simp
  rw [hNτ] at hL
  refine (hL.add hRc).congr' (Eventually.of_forall fun w => ?_)
  simp only [Function.comp]; ring

/-- Removable case of `exists_tendsto_jpole`: `N(τ) = 0`. -/
theorem exists_tendsto_jpole_of_eq_zero {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) {N R : ℍ → ℂ}
    (hN : HolH N) (hR : HolH R) (hN0 : N τ = 0) :
    ∃ L : ℂ, Tendsto (fun w => N (ofComplex w) / (jInv τ - jInv (ofComplex w)) +
      R (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_jpole h4 h6 hN hR
  exact ⟨L, by simpa [hN0] using hL⟩

private lemma exists_tendsto_congr {f g : ℂ → ℂ} {l : Filter ℂ} (h : ∀ᶠ w in l, g w = f w)
    (hg : ∃ L, Tendsto g l (𝓝 L)) : ∃ L, Tendsto f l (𝓝 L) :=
  let ⟨L, hL⟩ := hg; ⟨L, hL.congr' h⟩

/-- Translating a simple-pole expansion at `τ` to one at `τ + m`. -/
lemma tendsto_shift_pole {τ m c L : ℂ} {F : ℂ → ℂ}
    (h : Tendsto (fun u => F u - c / (u - τ)) (𝓝[≠] τ) (𝓝 L)) :
    Tendsto (fun w => F (w - m) - c / (w - (τ + m))) (𝓝[≠] (τ + m)) (𝓝 L) := by
  have hshift : Tendsto (fun w : ℂ => w - m) (𝓝[≠] (τ + m)) (𝓝[≠] τ) := by
    have hcont : Tendsto (fun w : ℂ => w - m) (𝓝[≠] (τ + m)) (𝓝 τ) := by
      have h1 : ContinuousAt (fun w : ℂ => w - m) (τ + m) :=
        continuousAt_id.sub continuousAt_const
      simpa using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {τ + m}ᶜ))
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont ?_
    filter_upwards [self_mem_nhdsWithin] with w hw heq
    apply hw
    exact Set.mem_singleton_iff.mpr (by linear_combination Set.mem_singleton_iff.mp heq)
  refine (h.comp hshift).congr' (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply]
  rw [show w - m - τ = w - (τ + m) by ring]

private lemma vadd_int_of_periodic (f : ℍ → ℂ) (hf : ∀ u, f ((1 : ℝ) +ᵥ u) = f u) (k : ℤ)
    (u : ℍ) : f ((k : ℝ) +ᵥ u) = f u := by
  induction k using Int.induction_on generalizing u with
  | zero => simp
  | succ n ih =>
    have h : ((((n : ℤ) + 1 : ℤ) : ℝ) +ᵥ u : ℍ) = (1 : ℝ) +ᵥ (((n : ℤ) : ℝ) +ᵥ u) := by
      apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
    rw [h, hf, ih]
  | pred n ih =>
    have h : (1 : ℝ) +ᵥ (((-(n : ℤ) - 1 : ℤ) : ℝ) +ᵥ u : ℍ) = ((-(n : ℤ) : ℤ) : ℝ) +ᵥ u := by
      apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
    rw [← hf, h, ih]

private lemma ofComplex_sub_vadd {w : ℂ} (m : ℤ) (hw : 0 < w.im) :
    ofComplex w = (m : ℝ) +ᵥ ofComplex (w - (m : ℂ)) := by
  have hwm : 0 < (w - (m : ℂ)).im := by simpa using hw
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos hwm]
  simp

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

/-- Transport of a removable singularity at `τ` of `f(τ, ·)` to `-1/τ` of `w ↦ c w^k f(τ, S w)`. -/
private lemma exists_tendsto_S_of_self {τ : ℍ} {f : ℍ → ℂ} (c : ℂ) (k : ℕ)
    (hf : ∃ L, Tendsto (fun w => f (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L)) :
    ∃ L, Tendsto (fun w => c * ((ofComplex w : ℂ) ^ k * f (ModularGroup.S • ofComplex w)))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  obtain ⟨Lf, hLf⟩ := hf
  have hcomp : Tendsto (fun w => f (ModularGroup.S • ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 Lf) := by
    refine (hLf.comp (tendsto_S_punctured τ)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp only [Function.comp_apply, S_ofComplex_eq hw]
  have hpow : Tendsto (fun w : ℂ => (ofComplex w : ℂ) ^ k)
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 (((ModularGroup.S • τ : ℍ) : ℂ) ^ k)) := by
    refine ((continuousAt_id.pow k).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (ModularGroup.S • τ).im_pos)] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact ⟨_, tendsto_const_nhds.mul (hpow.mul hcomp)⟩

/-! #### Plus sector -/

/-- Pole numerator of `Ga(τ, ·)`. -/
def numGa (τ z : ℍ) : ℂ :=
  E2 z * (ModularForm.discriminant τ * (E₄ z ^ 2 * E₆ z / ModularForm.discriminant z ^ 2)) -
    E2 τ * (E₄ τ * E₆ τ * (E₄ z / ModularForm.discriminant z))

/-- Holomorphic part of `Ga(τ, ·)`. -/
def regGa (τ z : ℍ) : ℂ :=
  ModularForm.discriminant τ * (E₄ z / ModularForm.discriminant z) +
    (E₄ τ ^ 3 - 1008 * ModularForm.discriminant τ) * omega z - E2 τ * (E₄ τ * E₆ τ * omega z)

/-- Pole numerator of `Gb(τ, ·)`. -/
def numGb (τ z : ℍ) : ℂ :=
  E2 z ^ 2 * (E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant z) -
    2 * E2 τ * (E2 z * (ModularForm.discriminant τ *
      (E₄ z ^ 2 * E₆ z / ModularForm.discriminant z ^ 2))) +
    E2 τ ^ 2 * (E₄ τ * E₆ τ * (E₄ z / ModularForm.discriminant z))

/-- Holomorphic part of `Gb(τ, ·)`. -/
def regGb (τ z : ℍ) : ℂ :=
  E₄ τ ^ 2 * E₆ τ * omega z - 2 * E2 τ * (ModularForm.discriminant τ *
    (E₄ z / ModularForm.discriminant z) + (E₄ τ ^ 3 - 1008 * ModularForm.discriminant τ) *
      omega z) + E2 τ ^ 2 * (E₄ τ * E₆ τ * omega z)

theorem Ga_eq_split (τ z : ℍ) : Ga τ z = numGa τ z / (jInv τ - jInv z) + regGa τ z := by
  unfold Ga KA KZ K10 K12 numGa regGa; ring

theorem Gb_eq_split (τ z : ℍ) : Gb τ z = numGb τ z / (jInv τ - jInv z) + regGb τ z := by
  unfold Gb KA KZ KB K10 K12 K14 numGb regGb; ring

theorem numGa_self (τ : ℍ) : numGa τ τ = 0 := by
  unfold numGa; have := disc_ne_zero τ; field_simp; ring

theorem numGb_self (τ : ℍ) : numGb τ τ = 0 := by
  unfold numGb; have := disc_ne_zero τ; field_simp; ring

lemma holH_omega : HolH omega := by
  have h := ((holH_E₄.sub (holH_E2.pow 2)).div ((holH_disc).const_mul 288)
    (fun z => mul_ne_zero (by norm_num) (disc_ne_zero z)))
  exact h

/-- `E₄ / Δ` and its relatives are holomorphic on `ℍ`. -/
lemma holH_E₄_div_disc : HolH fun z => E₄ z / ModularForm.discriminant z :=
  holH_E₄.div holH_disc disc_ne_zero

lemma holH_N12 : HolH fun z => E₄ z ^ 2 * E₆ z / ModularForm.discriminant z ^ 2 :=
  ((holH_E₄.pow 2).mul holH_E₆).div (holH_disc.pow 2) fun z => pow_ne_zero 2 (disc_ne_zero z)

lemma holH_numGa (τ : ℍ) : HolH (numGa τ) :=
  (holH_E2.mul (holH_N12.const_mul _)).sub (holH_E₄_div_disc.const_mul _ |>.const_mul _)

lemma holH_regGa (τ : ℍ) : HolH (regGa τ) :=
  ((holH_E₄_div_disc.const_mul _).add (holH_omega.const_mul _)).sub
    ((holH_omega.const_mul _).const_mul _)

lemma holH_numGb (τ : ℍ) : HolH (numGb τ) :=
  (((holH_E2.pow 2).mul ((HolH.const _).div holH_disc disc_ne_zero)).sub
    ((holH_E2.mul (holH_N12.const_mul _)).const_mul _)).add
    ((holH_E₄_div_disc.const_mul _).const_mul _)

lemma holH_regGb (τ : ℍ) : HolH (regGb τ) :=
  ((holH_omega.const_mul _).sub (((holH_E₄_div_disc.const_mul _).add
    (holH_omega.const_mul _)).const_mul _)).add ((holH_omega.const_mul _).const_mul _)

/-- Removable singularity of `Ga(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_Ga_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => Ga τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  simp_rw [Ga_eq_split]
  exact exists_tendsto_jpole_of_eq_zero h4 h6 (holH_numGa τ) (holH_regGa τ) (numGa_self τ)

/-- Removable singularity of `Gb(τ, ·)` at `z = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_Gb_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => Gb τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  simp_rw [Gb_eq_split]
  exact exists_tendsto_jpole_of_eq_zero h4 h6 (holH_numGb τ) (holH_regGb τ) (numGb_self τ)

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
  have hB : ∃ L, Tendsto (fun w => BPlusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) :=
    ⟨_, tendsto_const_nhds.mul hLb⟩
  simpa [g3BPlus] using exists_tendsto_S_of_self (f := BPlusKer τ) 1 10 hB

/-- Removable singularity of `g3Plus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3Plus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3Plus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  simpa [g3Plus] using exists_tendsto_S_of_self (f := PhiPlus τ) 1 10
    (exists_tendsto_PhiPlus_at_self h4 h6)

/-- Pole numerator of `g3Plus(τ, m + ·)` (a function of the shifted point). -/
def numG3Plus (m : ℤ) (τ z : ℍ) : ℂ :=
  ((z : ℂ) + m) ^ 2 * ((I * π / 3) * numGa τ z + (π ^ 2 / 18) * (τ : ℂ) * numGb τ z) +
    ((z : ℂ) + m) * (2 * (ModularForm.discriminant τ *
      (E₄ z ^ 2 * E₆ z / ModularForm.discriminant z ^ 2)) + (2 * π * I / 3) * (τ : ℂ) *
      (E2 τ * (ModularForm.discriminant τ * (E₄ z ^ 2 * E₆ z / ModularForm.discriminant z ^ 2)) -
        E2 z * (E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant z))) +
    -2 * (τ : ℂ) * (E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant z)

/-- Holomorphic part of `g3Plus(τ, m + ·)`. -/
def regG3Plus (m : ℤ) (τ z : ℍ) : ℂ :=
  ((z : ℂ) + m) ^ 2 * ((I * π / 3) * regGa τ z + (π ^ 2 / 18) * (τ : ℂ) * regGb τ z) +
    ((z : ℂ) + m) * (E2 z * (π * I * (τ : ℂ) * Xc τ + 6 * Yc τ) /
      (432 * ModularForm.discriminant z)) +
    ((τ : ℂ) * Xc τ / 144 - I * Yc τ / (24 * π)) / ModularForm.discriminant z

theorem g3Plus_vadd_int_eq_split (m : ℤ) (τ z : ℍ) :
    g3Plus τ ((m : ℝ) +ᵥ z) = numG3Plus m τ z / (jInv τ - jInv z) + regG3Plus m τ z := by
  rw [g3Plus_eq_quad, vadd_int_of_periodic _ (PhiPlus_z_vadd_one τ),
    vadd_int_of_periodic _ (g3PlusP1_vadd_one τ), vadd_int_of_periodic _ (g3PlusP2_vadd_one τ),
    PhiPlus_eq, Ga_eq_split, Gb_eq_split, UpperHalfPlane.coe_vadd]
  unfold g3PlusP1 g3PlusP2 numG3Plus regG3Plus K12 K14
  push_cast
  ring

lemma holH_numG3Plus (m : ℤ) (τ : ℍ) : HolH (numG3Plus m τ) := by
  have hc : HolH fun z : ℍ => (z : ℂ) + m := HolH.coe.add (HolH.const _)
  have h14 : HolH fun z => E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant z :=
    (HolH.const _).div holH_disc disc_ne_zero
  exact (((hc.pow 2).mul (((holH_numGa τ).const_mul _).add ((holH_numGb τ).const_mul _))).add
    (hc.mul ((holH_N12.const_mul _ |>.const_mul _).add (((holH_N12.const_mul _).const_mul _ |>.sub
      (holH_E2.mul h14)).const_mul _)))).add (h14.const_mul _)

lemma holH_regG3Plus (m : ℤ) (τ : ℍ) : HolH (regG3Plus m τ) := by
  have hc : HolH fun z : ℍ => (z : ℂ) + m := HolH.coe.add (HolH.const _)
  exact (((hc.pow 2).mul (((holH_regGa τ).const_mul _).add ((holH_regGb τ).const_mul _))).add
    (hc.mul ((holH_E2.mul (HolH.const _)).div (holH_disc.const_mul _)
      fun z => mul_ne_zero (by norm_num) (disc_ne_zero z)))).add
    ((HolH.const _).div holH_disc disc_ne_zero)

theorem numG3Plus_self_div {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) (m : ℤ) :
    numG3Plus m τ τ / jDen τ = (m : ℂ) / (π * I) := by
  have h0a := numGa_self τ
  have h0b := numGb_self τ
  unfold numG3Plus jDen
  rw [h0a, h0b]
  have hd := disc_ne_zero τ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Simple-pole expansion of `g3Plus(τ, ·)` at `z = τ + m` (`m : ℤ`):
`g3Plus(τ, w) - (m / (πi)) / (w - (τ + m))` has a finite limit as `w → τ + m`. -/
theorem exists_tendsto_g3Plus_sub_pole {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) (m : ℤ) :
    ∃ L : ℂ, Tendsto (fun w => g3Plus τ (ofComplex w) -
        ((m : ℂ) / (π * I)) / (w - ((τ : ℂ) + (m : ℂ))))
      (𝓝[≠] ((τ : ℂ) + (m : ℂ))) (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_jpole h4 h6 (holH_numG3Plus m τ) (holH_regG3Plus m τ)
  rw [numG3Plus_self_div h4 h6] at hL
  refine ⟨L, (tendsto_shift_pole (m := (m : ℂ)) hL).congr' ?_⟩
  have hmem : 0 < ((τ : ℂ) + (m : ℂ)).im := by simp [τ.im_pos]
  filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hmem)] with w hw
  have hw' : 0 < w.im := hw
  rw [ofComplex_sub_vadd m hw', g3Plus_vadd_int_eq_split]

/-- Removable singularity of `PhiPlus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_PhiPlus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => PhiPlus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  obtain ⟨Lg, hLg⟩ := exists_tendsto_g3Plus_sub_pole h4 h6 0
  have hLg' : ∃ L, Tendsto (fun w => g3Plus τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) :=
    ⟨Lg, by simpa using hLg⟩
  refine exists_tendsto_congr ?_ (exists_tendsto_S_of_self (f := g3Plus τ) 1 10 hLg')
  filter_upwards with w
  simp only [g3Plus, S_smul_S, coe_S_smul]
  have hw0 : (ofComplex w : ℂ) ≠ 0 := (ofComplex w).ne_zero
  field_simp

/-! #### Minus sector -/

/-- Pole numerator of `minusForm`: the bracket at `J = 0`, with the prefactor. -/
def mNum (c r2 r4 b0 b1 b2 : ℂ) (τ w : ℍ) : ℂ :=
  -I / (1728 * π * ModularForm.discriminant w) *
    (c * ModularForm.discriminant τ * (-2 * 1728 * b0) +
      E₄ τ * E₆ τ * r2 * (jInv τ * b1 - b2) + E₄ τ ^ 2 * r4 * ((1728 - jInv τ) * b1 + b2))

/-- Holomorphic part of `minusForm`: the `J`-coefficient of the bracket, with the prefactor. -/
def mReg (c r2 r4 b1 : ℂ) (τ w : ℍ) : ℂ :=
  -I / (1728 * π * ModularForm.discriminant w) *
    (c * ModularForm.discriminant τ * (-2 * 1728 * b1) + E₄ τ * E₆ τ * r2 * (2 * b1) +
      E₄ τ ^ 2 * r4 * (-2 * b1))

theorem minusForm_eq_split (c r2 r4 b0 b1 b2 : ℂ) {τ w : ℍ} (hJ : jInv τ ≠ jInv w) :
    minusForm c r2 r4 b0 b1 b2 τ w =
      mNum c r2 r4 b0 b1 b2 τ w / (jInv τ - jInv w) + mReg c r2 r4 b1 τ w := by
  have hJ' : jInv τ - jInv w ≠ 0 := sub_ne_zero.mpr hJ
  unfold minusForm mNum mReg
  field_simp
  ring

private lemma holH_prefactor : HolH fun w => -I / (1728 * π * ModularForm.discriminant w) :=
  (HolH.const _).div (holH_disc.const_mul _) fun w =>
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (disc_ne_zero w)

lemma holH_mNum (c r2 r4 : ℂ) {b0 b1 b2 : ℍ → ℂ} (h0 : HolH b0) (h1 : HolH b1) (h2 : HolH b2)
    (τ : ℍ) : HolH fun w => mNum c r2 r4 (b0 w) (b1 w) (b2 w) τ w :=
  holH_prefactor.mul ((((h0.const_mul _).const_mul _).add
    (((h1.const_mul _).sub h2).const_mul _)).add (((h1.const_mul _).add h2).const_mul _))

lemma holH_mReg (c r2 r4 : ℂ) {b1 : ℍ → ℂ} (h1 : HolH b1) (τ : ℍ) :
    HolH fun w => mReg c r2 r4 (b1 w) τ w :=
  holH_prefactor.mul ((((h1.const_mul _).const_mul _).add ((h1.const_mul _).const_mul _)).add
    ((h1.const_mul _).const_mul _))

/-- Simple pole of the minus-sector form at `w = τ` with a holomorphic `w`-column. -/
theorem exists_tendsto_minusForm_sub_pole {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0)
    (c r2 r4 : ℂ) {b0 b1 b2 : ℍ → ℂ} (h0 : HolH b0) (h1 : HolH b1) (h2 : HolH b2) :
    ∃ L : ℂ, Tendsto (fun w => minusForm c r2 r4 (b0 (ofComplex w)) (b1 (ofComplex w))
        (b2 (ofComplex w)) τ (ofComplex w) -
        (mNum c r2 r4 (b0 τ) (b1 τ) (b2 τ) τ τ / jDen τ) / (w - (τ : ℂ)))
      (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_jpole h4 h6 (holH_mNum c r2 r4 h0 h1 h2 τ)
    (holH_mReg c r2 r4 h1 τ)
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [eventually_jInv_ne h4 h6] with w hw
  rw [minusForm_eq_split _ _ _ _ _ _ hw]

/-- Removable case of `exists_tendsto_minusForm_sub_pole`. -/
theorem exists_tendsto_minusForm_of_eq_zero {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0)
    (c r2 r4 : ℂ) {b0 b1 b2 : ℍ → ℂ} (h0 : HolH b0) (h1 : HolH b1) (h2 : HolH b2)
    (hz : mNum c r2 r4 (b0 τ) (b1 τ) (b2 τ) τ τ = 0) :
    ∃ L : ℂ, Tendsto (fun w => minusForm c r2 r4 (b0 (ofComplex w)) (b1 (ofComplex w))
        (b2 (ofComplex w)) τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_minusForm_sub_pole h4 h6 c r2 r4 h0 h1 h2
  exact ⟨L, by simpa [hz] using hL⟩

lemma holH_E₄E₆_div_disc (k : ℕ) : HolH fun w => E₄ w ^ k * E₆ w / ModularForm.discriminant w :=
  ((holH_E₄.pow k).mul holH_E₆).div holH_disc disc_ne_zero

lemma holH_mb0 : HolH mb0 := (holH_E₄E₆_div_disc 2).mul holH_L_S

lemma holH_mb1 : HolH mb1 := (holH_theta2.pow 4).neg

lemma holH_E₄E₆_div_disc' : HolH fun w => E₄ w * E₆ w / ModularForm.discriminant w :=
  (holH_E₄.mul holH_E₆).div holH_disc disc_ne_zero

lemma holH_mb2 : HolH mb2 :=
  holH_E₄E₆_div_disc'.mul (((holH_theta3.pow 4).pow 2).sub ((holH_theta4.pow 4).pow 2))

lemma holH_mc0 : HolH mc0 := (holH_E₄E₆_div_disc 2).mul holH_L

lemma holH_mc1 : HolH mc1 := holH_theta4.pow 4

lemma holH_mc2 : HolH mc2 :=
  holH_E₄E₆_div_disc'.mul (((holH_theta3.pow 4).pow 2).sub ((holH_theta2.pow 4).pow 2))

/-- `E₄, E₆, Δ, θ₃⁴` in terms of `a = θ₂⁴`, `b = θ₄⁴` (Jacobi: `θ₃⁴ = a + b`). -/
private lemma theta_forms (τ : ℍ) :
    theta3 τ ^ 4 = theta2 τ ^ 4 + theta4 τ ^ 4 ∧
    E₄ τ = ((theta2 τ ^ 4) ^ 2 + (theta2 τ ^ 4 + theta4 τ ^ 4) ^ 2 + (theta4 τ ^ 4) ^ 2) / 2 ∧
    E₆ τ = (theta2 τ ^ 4 + theta4 τ ^ 4 + theta4 τ ^ 4) *
      (theta2 τ ^ 4 + theta4 τ ^ 4 + theta2 τ ^ 4) * (theta4 τ ^ 4 - theta2 τ ^ 4) / 2 ∧
    ModularForm.discriminant τ =
      ((theta2 τ ^ 4) * (theta2 τ ^ 4 + theta4 τ ^ 4) * (theta4 τ ^ 4)) ^ 2 / 256 := by
  have hJ := jacobi_abstruse_identity τ
  refine ⟨hJ, ?_, ?_, ?_⟩
  · rw [E₄_eq_theta, show theta3 τ ^ 8 = (theta3 τ ^ 4) ^ 2 by ring, hJ]; ring
  · rw [E₆_eq_theta, hJ]
  · rw [discriminant_eq_theta, show (theta2 τ * theta3 τ * theta4 τ) ^ 8 =
      (theta2 τ ^ 4 * theta3 τ ^ 4 * theta4 τ ^ 4) ^ 2 by ring, hJ]

private lemma theta_ne (τ : ℍ) :
    theta2 τ ^ 4 ≠ 0 ∧ theta4 τ ^ 4 ≠ 0 ∧ theta2 τ ^ 4 + theta4 τ ^ 4 ≠ 0 := by
  refine ⟨pow_ne_zero 4 (theta2_ne_zero τ), pow_ne_zero 4 (theta4_ne_zero τ), ?_⟩
  rw [← jacobi_abstruse_identity]; exact pow_ne_zero 4 (theta3_ne_zero τ)

theorem mNum_PhiMinus_self (τ : ℍ) :
    mNum 1 (psi2 τ) (psi4 τ) (mb0 τ) (mb1 τ) (mb2 τ) τ τ = 0 := by
  obtain ⟨hJ, hE4, hE6, hD⟩ := theta_forms τ
  obtain ⟨ha, hb, hab⟩ := theta_ne τ
  unfold mNum psi2 psi4 mb0 mb1 mb2 jInv
  rw [hE4, hE6, hD, hJ]
  generalize theta2 τ ^ 4 = a at ha hab ⊢
  generalize theta4 τ ^ 4 = b at hb hab ⊢
  field_simp
  ring

theorem mNum_BMinus_self (τ : ℍ) :
    mNum 0 (psi2B τ) (psi4B τ) (mb0 τ) (mb1 τ) (mb2 τ) τ τ = 0 := by
  obtain ⟨hJ, hE4, hE6, hD⟩ := theta_forms τ
  obtain ⟨ha, hb, hab⟩ := theta_ne τ
  unfold mNum psi2B psi4B mb0 mb1 mb2 jInv
  rw [hE4, hE6, hD, hJ]
  generalize theta2 τ ^ 4 = a at ha hab ⊢
  generalize theta4 τ ^ 4 = b at hb hab ⊢
  field_simp
  ring

theorem mNum_g3Minus_self (τ : ℍ) :
    mNum 1 (psi2 τ) (psi4 τ) (mc0 τ) (mc1 τ) (mc2 τ) τ τ = 0 := by
  obtain ⟨hJ, hE4, hE6, hD⟩ := theta_forms τ
  obtain ⟨ha, hb, hab⟩ := theta_ne τ
  unfold mNum psi2 psi4 mc0 mc1 mc2 jInv
  rw [hE4, hE6, hD, hJ]
  generalize theta2 τ ^ 4 = a at ha hab ⊢
  generalize theta4 τ ^ 4 = b at hb hab ⊢
  field_simp
  ring

/-- Removable singularity of `PhiMinus(τ, ·)` at `w = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_PhiMinus_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => PhiMinus τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  simp_rw [PhiMinus_eq]
  exact exists_tendsto_minusForm_of_eq_zero h4 h6 _ _ _ holH_mb0 holH_mb1 holH_mb2
    (mNum_PhiMinus_self τ)

/-- Removable singularity of `BMinusKer(τ, ·)` at `w = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_BMinusKer_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => BMinusKer τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) :=
  exists_tendsto_minusForm_of_eq_zero h4 h6 _ _ _ holH_mb0 holH_mb1 holH_mb2
    (mNum_BMinus_self τ)

/-- Removable singularity of `g3Minus(τ, ·)` at `w = τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3Minus_at_self {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3Minus τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  simp_rw [g3Minus_eq]
  obtain ⟨L, hL⟩ := exists_tendsto_minusForm_of_eq_zero h4 h6 _ _ _ holH_mc0 holH_mc1 holH_mc2
    (mNum_g3Minus_self τ)
  exact ⟨-L, hL.neg⟩

/-- Removable singularity of `g3BMinus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3BMinus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3BMinus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  refine exists_tendsto_congr (Eventually.of_forall fun w => ?_)
    (exists_tendsto_S_of_self (f := BMinusKer τ) (-1) 10 (exists_tendsto_BMinusKer_at_self h4 h6))
  simp [g3BMinus]

/-- Removable singularity of `g3Minus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3Minus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3Minus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  refine exists_tendsto_congr (Eventually.of_forall fun w => ?_)
    (exists_tendsto_S_of_self (f := PhiMinus τ) (-1) 10 (exists_tendsto_PhiMinus_at_self h4 h6))
  simp [g3Minus]

/-- Removable singularity of `PhiMinus(τ, ·)` at `z = -1/τ` when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_PhiMinus_at_S {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => PhiMinus τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  refine exists_tendsto_congr (Eventually.of_forall fun w => ?_)
    (exists_tendsto_S_of_self (f := g3Minus τ) (-1) 10 (exists_tendsto_g3Minus_at_self h4 h6))
  simp only [g3Minus, S_smul_S, coe_S_smul]
  have hw0 : (ofComplex w : ℂ) ≠ 0 := (ofComplex w).ne_zero
  field_simp

/-- `w`-column of `g3Minus(τ, 1 + ·)`. -/
def mcp0 (w : ℍ) : ℂ :=
  mc0 w - mb0 w + π * I * (E₄ w ^ 2 * E₆ w / ModularForm.discriminant w)

/-- `w`-column of `g3Minus(τ, 1 + ·)`. -/
def mcp2 (w : ℍ) : ℂ :=
  E₄ w * E₆ w / ModularForm.discriminant w * ((theta4 w ^ 4) ^ 2 - (theta2 w ^ 4) ^ 2)

theorem g3Minus_vadd_one_eq (τ w : ℍ) :
    g3Minus τ ((1 : ℝ) +ᵥ w) =
      -minusForm 1 (psi2 τ) (psi4 τ) (mcp0 w) (theta3 w ^ 4) (mcp2 w) τ w := by
  rw [g3Minus_eq, mc0_vadd_one, mc1_vadd_one, mc2_vadd_one]
  unfold minusForm mcp0 mcp2
  rw [discriminant_vadd_one, jInv_vadd_one]

theorem mNum_g3Minus_vadd_one_self_div {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    -(mNum 1 (psi2 τ) (psi4 τ) (mcp0 τ) (theta3 τ ^ 4) (mcp2 τ) τ τ / jDen τ) =
      1 / (π * I) := by
  obtain ⟨hJ, hE4, hE6, hD⟩ := theta_forms τ
  obtain ⟨ha, hb, hab⟩ := theta_ne τ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4' := h4
  have h6' := h6
  rw [hE4] at h4'
  rw [hE6] at h6'
  unfold mNum psi2 psi4 mcp0 mcp2 mc0 mb0 jInv jDen
  rw [hE4, hE6, hD, hJ]
  generalize theta2 τ ^ 4 = a at ha hab h4' h6' ⊢
  generalize theta4 τ ^ 4 = b at hb hab h4' h6' ⊢
  have hq : a ^ 2 + (a + b) ^ 2 + b ^ 2 ≠ 0 := fun h => h4' (by rw [h]; simp)
  have h6'' : (a + b + b) * (a + b + a) * (b - a) ≠ 0 := fun h => h6' (by rw [h]; simp)
  obtain ⟨⟨hx, hy⟩, hz⟩ := (mul_ne_zero_iff.mp h6'').imp_left mul_ne_zero_iff.mp
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Simple pole of `g3Minus(τ, 1 + ·)` at `τ`, residue `1 / (πi)`. -/
lemma exists_tendsto_g3Minus_vadd_one_sub_pole {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun u => g3Minus τ ((1 : ℝ) +ᵥ ofComplex u) -
      (1 / (π * I)) / (u - (τ : ℂ))) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  have hmcp0 : HolH mcp0 :=
    ((holH_mc0.sub holH_mb0).add ((holH_E₄E₆_div_disc 2).const_mul _))
  have hmcp2 : HolH mcp2 :=
    holH_E₄E₆_div_disc'.mul (((holH_theta4.pow 4).pow 2).sub ((holH_theta2.pow 4).pow 2))
  obtain ⟨L, hL⟩ := exists_tendsto_minusForm_sub_pole h4 h6 1 (psi2 τ) (psi4 τ) hmcp0
    (holH_theta3.pow 4) hmcp2
  refine ⟨-L, hL.neg.congr' (Eventually.of_forall fun u => ?_)⟩
  dsimp only
  rw [g3Minus_vadd_one_eq, ← mNum_g3Minus_vadd_one_self_div h4 h6]
  ring

/-- Simple pole of `g3Minus(τ, -1 + ·)` at `τ`, residue `-1 / (πi)`, from the second
difference identity. -/
lemma exists_tendsto_g3Minus_vadd_neg_one_sub_pole {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun u => g3Minus τ ((-1 : ℝ) +ᵥ ofComplex u) -
      (-1 / (π * I)) / (u - (τ : ℂ))) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  obtain ⟨Lp, hLp⟩ := exists_tendsto_PhiMinus_at_self h4 h6
  obtain ⟨Lg, hLg⟩ := exists_tendsto_g3Minus_at_self h4 h6
  obtain ⟨L1, hL1⟩ := exists_tendsto_g3Minus_vadd_one_sub_pole h4 h6
  refine ⟨2 * Lp + 2 * Lg - L1, ((((tendsto_const_nhds (x := (2 : ℂ))).mul hLp).add
    ((tendsto_const_nhds (x := (2 : ℂ))).mul hLg)).sub hL1).congr'
    (Eventually.of_forall fun u => ?_)⟩
  have h := g3Minus_second_diff τ (ofComplex u)
  linear_combination (-1 : ℂ) * h

/-- Simple-pole expansion of `g3Minus(τ, ·)` at `z = τ + 1` (`2πi Res = +2`) and
`z = τ - 1` (`2πi Res = -2`) when `E₄(τ) ≠ 0, E₆(τ) ≠ 0`. -/
theorem exists_tendsto_g3Minus_sub_pole_pm_one {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ L : ℂ, Tendsto (fun w => g3Minus τ (ofComplex w) -
        ((s : ℂ) / (π * I)) / (w - ((τ : ℂ) + (s : ℂ))))
      (𝓝[≠] ((τ : ℂ) + (s : ℂ))) (𝓝 L) := by
  have hmem : 0 < ((τ : ℂ) + (s : ℂ)).im := by simp [τ.im_pos]
  have hev : ∀ᶠ w in 𝓝[≠] ((τ : ℂ) + (s : ℂ)),
      ofComplex w = (s : ℝ) +ᵥ ofComplex (w - (s : ℂ)) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hmem)] with w hw
    exact ofComplex_sub_vadd s hw
  rcases hs with rfl | rfl
  · obtain ⟨L, hL⟩ := exists_tendsto_g3Minus_vadd_one_sub_pole h4 h6
    refine ⟨L, (tendsto_shift_pole (m := ((1 : ℤ) : ℂ)) hL).congr' ?_⟩
    filter_upwards [hev] with w hw
    rw [hw]; push_cast; rfl
  · obtain ⟨L, hL⟩ := exists_tendsto_g3Minus_vadd_neg_one_sub_pole h4 h6
    refine ⟨L, (tendsto_shift_pole (m := ((-1 : ℤ) : ℂ)) hL).congr' ?_⟩
    filter_upwards [hev] with w hw
    rw [hw]; push_cast; rfl

end

end MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels
